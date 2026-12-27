import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s30665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178773) (lf 134155988795496) (lf 57349)) (node (lf 85837127663780156267462668) (lf 9664364560) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564855) (lf 990896931314827284) (lf 1564855) (lf 1564855)) (node (lf 134155989721284) (lf 7748434228663000907788) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 9740205143287027277828) (lf 3342661) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 319523) (lf 11677630510) (lf 319523) (lf 319523)) (node (lf 13490512009) (lf 1004410480989077554) (lf 13490512009) (lf 13490512009)) (node (lf 16040943823) (lf 972892978165727252) (lf 16040943823) (lf 16040943823))) (node (node (lf 7600842263877932630150) (lf 3375485) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1974465) (lf 119860189937736) (lf 1974465) (lf 1974465)) (node (lf 50033483997203) (lf 1098987173548294214) (lf 50033483997203) (lf 50033483997203)) (node (lf 2039929) (lf 115459861659686) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 864793393975787578) (lf 12282159251) (lf 12282159251)) (node (lf 12416639129) (lf 118760074706952) (lf 12416639129) (lf 12416639129)) (node (lf 120410684874907) (lf 9127100424) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609204125884) (lf 108864268189756) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1335435) (lf 3408159) (lf 1335435) (lf 1335435)) (node (lf 121508719730837) (lf 9297996766251510611992) (lf 121508719730837) (lf 121508719730837)) (node (lf 581699) (lf 107758515421220) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 107761535320076) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885787659) (lf 3440975) (lf 2885787659) (lf 2885787659)) (node (lf 8486322024707295297670) (lf 100061195894838) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033081294923) (lf 1004410481391730744) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974505) (lf 846770192460890148) (lf 1974505) (lf 1974505))) (node (node (lf 10805715085) (lf 819744752043212816) (lf 10805715085) (lf 10805715085)) (node (lf 12685090995) (lf 1117024657037197388) (lf 12685090995) (lf 12685090995)) (node (lf 46734814781461) (lf 1044950569250971730) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641238745) (lf 103365502009386) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 101715094462613) (lf 1080973872671359048) (lf 101715094462613) (lf 101715094462613)) (node (lf 94902964506261946789871642) (lf 1004393985764278284) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51132995575837) (lf 7748515291257270468616) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105535) (lf 8560235113882099269700) (lf 2105535) (lf 2105535)))) (node (node (node (lf 9463472261) (lf 3457325) (lf 9463472261) (lf 9463472261)) (node (lf 516111) (lf 138548666662936) (lf 516111) (lf 516111)) (node (lf 109964384813188) (lf 1826852) (lf 109964384813188) (lf 109964384813188)) (node (lf 16712016103) (lf 882786895388770324) (lf 16712016103) (lf 16712016103))) (node (node (lf 1140957195) (lf 3318163) (lf 1140957195) (lf 1140957195)) (node (lf 102816082649227) (lf 1135009369000869946) (lf 102816082649227) (lf 102816082649227)) (node (lf 1053962173196812426) (lf 118759873044540) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9224480056519836713138) (lf 1098986069003108388) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 10939990040) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796967) (lf 131956025983066) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441649815) (lf 1044956066809110620) (lf 119311441649815) (lf 119311441649815)) (node (lf 8255332411) (lf 108863597101106) (lf 8255332411) (lf 8255332411))) (node (node (lf 7969822190145161576596) (lf 1135020368882270286) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227824150620029082) (lf 122610043158540) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827023) (lf 9003001974662858768392) (lf 1827023) (lf 1827023)) (node (lf 8657969217) (lf 990910678565617734) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 13355786375) (lf 13355786375)) (node (lf 8191210140627507527822) (lf 10469605404) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118211393151111) (lf 860285396771553322) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943787) (lf 101165002326036) (lf 16040943787) (lf 16040943787))) (node (node (lf 85771571798148) (lf 3457393) (lf 85771571798148) (lf 85771571798148)) (node (lf 11142112669538808283150) (lf 12885590080) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13893197967) (lf 13154902084) (lf 13893197967) (lf 13893197967)) (node (lf 16712114405) (lf 1098999263142838308) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537312403) (lf 900827139535339566) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 1004384089891045384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311374549144) (lf 6936606350433440595976) (lf 119311374549144) (lf 119311374549144)) (node (lf 14020102025499227619388) (lf 9002902921859335503928) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14698111123) (lf 16913031292) (lf 14698111123) (lf 14698111123)) (node (lf 139101174472891) (lf 1004400583371014164) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990891) (lf 6936723446222775697420) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 14497235026) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 286739) (lf 3326229) (lf 286739) (lf 286739)) (node (lf 121506572230805) (lf 9298275985030361579536) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705601592) (lf 1044916484390510612) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274567) (lf 7231952416195958210572) (lf 7047274567) (lf 7047274567))) (node (node (lf 110511187370119) (lf 3342663) (lf 110511187370119) (lf 110511187370119)) (node (lf 1466531) (lf 138550143057966) (lf 1466531) (lf 1466531)) (node (lf 14564270277) (lf 118760075051058) (lf 14564270277) (lf 14564270277)) (node (lf 16040714415) (lf 9002956945263654748180) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035172900632860393480) (lf 3473789) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 32439284424723) (lf 981897974504865868) (lf 32439284424723) (lf 32439284424723)) (node (lf 102158438020455122562727954) (lf 1044946171204460618) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 70926621024313) (lf 14496874534) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 14429905047) (lf 12483584058) (lf 14429905047) (lf 14429905047)) (node (lf 12953526425) (lf 990866691188293640) (lf 12953526425) (lf 12953526425)) (node (lf 8191345281055680184474) (lf 6567806576947399835656) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056863) (lf 1044953873423073340) (lf 1056863) (lf 1056863)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8117414157133615939732) (lf 9298023787849274884120) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630403) (lf 115461539381284) (lf 1630403) (lf 1630403)) (node (lf 66527500755017) (lf 111060070252556) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5033517067) (lf 3195219) (lf 5033517067) (lf 5033517067)) (node (lf 12416508041) (lf 119858981978166) (lf 12416508041) (lf 12416508041)) (node (lf 58829174300683) (lf 1004418177973239864) (lf 58829174300683) (lf 58829174300683)) (node (lf 7852679219) (lf 118759604289572) (lf 7852679219) (lf 7852679219))) (node (node (lf 1319057) (lf 864780748316999696) (lf 1319057) (lf 1319057)) (node (lf 16443220147) (lf 131955220676686) (lf 16443220147) (lf 16443220147)) (node (lf 64327672045589) (lf 1098993770618060882) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303956054201) (lf 111062083518506) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 119309428007063) (lf 13086916684) (lf 119309428007063) (lf 119309428007063)) (node (lf 103916399648939) (lf 860288693293219852) (lf 103916399648939) (lf 103916399648939)) (node (lf 16913244378) (lf 9002893888271801679880) (lf 16913244378) (lf 16913244378)) (node (lf 2056383) (lf 1044953873959944260) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13221601413) (lf 3457327) (lf 13221601413) (lf 13221601413)) (node (lf 1319063) (lf 837755297698627612) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 1004403883113906214) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 9932406804) (lf 16712016101) (lf 16712016101))) (node (node (lf 42333143965709) (lf 3228003) (lf 42333143965709) (lf 42333143965709)) (node (lf 1053944579064422562) (lf 136351925076026) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132458688525) (lf 891820484734795844) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727329300565) (lf 990902974870536228) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14161436819) (lf 878297595318222876) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 138554572243056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 1098999268176199772) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980599003) (lf 127555295051826) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269787) (lf 138551552344148) (lf 1269787) (lf 1269787)) (node (lf 4362575931) (lf 9395757068) (lf 4362575931) (lf 4362575931)) (node (lf 942183) (lf 7231790286609372577804) (lf 942183) (lf 942183)) (node (lf 17249018097) (lf 9003002008747719229510) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 13355901063) (lf 13355901063)) (node (lf 2214797329) (lf 119857237147676) (lf 2214797329) (lf 2214797329)) (node (lf 8486466154191170060422) (lf 882798991828877354) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1126030764498567338) (lf 972885281584218132) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 3154255887) (lf 3178869) (lf 3154255887) (lf 3154255887)) (node (lf 11745452199) (lf 136352327729216) (lf 11745452199) (lf 11745452199)) (node (lf 8781650092016033906830) (lf 1099000917779185732) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147447) (lf 7231889380094826070054) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312389) (lf 13087653934) (lf 10537312389) (lf 10537312389)) (node (lf 66524279136281) (lf 860280996443275272) (lf 66524279136281) (lf 66524279136281)) (node (lf 136354006106264) (lf 8559919828922833928200) (lf 136354006106264) (lf 136354006106264)) (node (lf 14020102025498824769596) (lf 115461069619256) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 8043618171440365453450) (lf 7379400270195359711248) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559197) (lf 882810540257738772) (lf 12953559197) (lf 12953559197)) (node (lf 1990819) (lf 972868788372684812) (lf 1990819) (lf 1990819)) (node (lf 3227913) (lf 127557442535506) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3522841) (lf 1204357) (lf 1204357)) (node (lf 88521223348365) (lf 9297861658262689251352) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559225) (lf 1098983322371915796) (lf 12953559225) (lf 12953559225)) (node (lf 16040927463) (lf 9002839847275296391180) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268778629) (lf 3260747) (lf 10268778629) (lf 10268778629)) (node (lf 10846928735012479320070) (lf 7379562420672666271798) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119310502109321) (lf 990889780932476978) (lf 119310502109321) (lf 119310502109321)) (node (lf 202317723713640) (lf 1098997066267262996) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1224996691971768328) (lf 3383707) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 11289920813158002606098) (lf 688204) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 981902380672499858) (lf 1098989372571549770) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872528070710259417144) (lf 134151559610406) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 31337759301641) (lf 1135009371618508858) (lf 31337759301641) (lf 31337759301641)) (node (lf 16711622809) (lf 9127583752) (lf 16711622809) (lf 16711622809)) (node (lf 1810525) (lf 7231952413996934955016) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 127555966140476) (lf 974959) (lf 974959)))) (node (node (node (lf 2483101701) (lf 3326245) (lf 2483101701) (lf 2483101701)) (node (lf 270363) (lf 9150485864056349065240) (lf 270363) (lf 270363)) (node (lf 46734412161093) (lf 14496292900) (lf 46734412161093) (lf 46734412161093)) (node (lf 108807751488355205487820872) (lf 990910674673303564) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13624254603) (lf 3359063) (lf 13624254603) (lf 13624254603)) (node (lf 1908921) (lf 7379562422871689527354) (lf 1908921) (lf 1908921)) (node (lf 99740291233316286277107722) (lf 990896933730746424) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846332147) (lf 118759872757796) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570207763) (lf 927848735286345744) (lf 5570207763) (lf 5570207763)) (node (lf 16443187349) (lf 14362001492) (lf 16443187349) (lf 16443187349)) (node (lf 47834326425623) (lf 127557845901416) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302812229816) (lf 14496907306) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 101715094446217) (lf 131954482479180) (lf 101715094446217) (lf 101715094446217)) (node (lf 138001394393259) (lf 891817738975625228) (lf 138001394393259) (lf 138001394393259)) (node (lf 138553297944732) (lf 972892977360420872) (lf 138553297944732) (lf 138553297944732)) (node (lf 1958111) (lf 120959433146436) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2617319431) (lf 3195187) (lf 2617319431) (lf 2617319431)) (node (lf 1269911) (lf 864776895462899740) (lf 1269911) (lf 1269911)) (node (lf 98530627489893313900199942) (lf 118758396649510) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175145161) (lf 91269397528596) (lf 16175145161) (lf 16175145161))) (node (node (lf 81000833945388945089052676) (lf 3211625) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4093992997) (lf 9150485886046581620800) (lf 4093992997) (lf 4093992997)) (node (lf 1495245658989821964) (lf 945863686705791044) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 13724918087124272316500) (lf 990907372917112868) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 46731190542357) (lf 900827138327379996) (lf 46731190542357) (lf 46731190542357)) (node (lf 100617327796375) (lf 122608700391487) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 15571083368) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846250203) (lf 7748515317645549535288) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959644179) (lf 1135024766928781398) (lf 3959644179) (lf 3959644179)) (node (lf 8389107771) (lf 1098983321835044876) (lf 8389107771) (lf 8389107771)) (node (lf 1925349) (lf 747674506507878412) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 115462277578826) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13745036271623) (lf 3473729) (lf 13745036271623) (lf 13745036271623)) (node (lf 10805813393) (lf 9150666010240467468316) (lf 10805813393) (lf 10805813393)) (node (lf 40136939708425) (lf 990896932791222314) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211023) (lf 9002893894868871446548) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956875) (lf 3342709) (lf 9731956875) (lf 9731956875)) (node (lf 16040452263) (lf 13422395464) (lf 16040452263) (lf 16040452263)) (node (lf 16174882961) (lf 118760544919622) (lf 16174882961) (lf 16174882961)) (node (lf 16712130775) (lf 7748515307749944885286) (lf 16712130775) (lf 16712130775))) (node (node (lf 3691192343) (lf 878304194132918326) (lf 3691192343) (lf 3691192343)) (node (lf 1405189058262908952) (lf 1004403881100640264) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 104576584825608357357961242) (lf 7231790284410349322248) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719069) (lf 127555697705016) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51129505521677) (lf 100065222246416) (lf 51129505521677) (lf 51129505521677)) (node (lf 1135012671898730652) (lf 1004411578487455764) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047258181) (lf 6567806579146423091212) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 14765719644) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 1204359) (lf 1204359)) (node (lf 121506840682637) (lf 100065759117336) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953526433) (lf 97862910623780) (lf 12953526433) (lf 12953526433)) (node (lf 16040911047) (lf 7305793435686459179020) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187435657) (lf 3440973) (lf 110511187435657) (lf 110511187435657)) (node (lf 12282355879) (lf 8855301946572114755638) (lf 12282355879) (lf 12282355879)) (node (lf 15638012041) (lf 11946156082) (lf 15638012041) (lf 15638012041)) (node (lf 16175194345) (lf 127553281785876) (lf 16175194345) (lf 16175194345))) (node (node (lf 1187983) (lf 3539327) (lf 1187983) (lf 1187983)) (node (lf 16308953267) (lf 14630469708) (lf 16308953267) (lf 16308953267)) (node (lf 51132995625029) (lf 122610043732050) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775456473) (lf 6936804527508742930474) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10330320810210796666888) (lf 1135012670153392192) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16711622809) (lf 860268902083624972) (lf 16711622809) (lf 16711622809)) (node (lf 68725718605901) (lf 972880882732335112) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105595) (lf 8117477227315245695044) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630618117) (lf 3309863) (lf 4630618117) (lf 4630618117)) (node (lf 221199) (lf 10201235480) (lf 221199) (lf 221199)) (node (lf 97926681115941660810297348) (lf 127550328922148) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196226605860044872) (lf 120955675049996) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 13624369291) (lf 3440987) (lf 13624369291) (lf 13624369291)) (node (lf 1400875) (lf 9298023806540972556346) (lf 1400875) (lf 1400875)) (node (lf 129206509461643) (lf 12348809272) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577880243) (lf 118760409694244) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 1134996725959720976) (lf 10134659219) (lf 10134659219)) (node (lf 134152768077972) (lf 16643981396) (lf 134152768077972) (lf 134152768077972)) (node (lf 119311441748167) (lf 1769567) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056315) (lf 134151828045866) (lf 2056315) (lf 2056315))) (node (node (lf 119309428072601) (lf 981897981551394894) (lf 119309428072601) (lf 119309428072601)) (node (lf 138001260109979) (lf 945860934504169484) (lf 138001260109979) (lf 138001260109979)) (node (lf 778327) (lf 1044953869933412360) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 134153572876356) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4765048839) (lf 3506487) (lf 4765048839) (lf 4765048839)) (node (lf 1237135) (lf 900805692481929244) (lf 1237135) (lf 1237135)) (node (lf 118211393167559) (lf 12819152934) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449960523) (lf 97866467393556) (lf 7449960523) (lf 7449960523))) (node (node (lf 702640716170477700) (lf 3285391) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 164930771042340) (lf 1080969471202000960) (lf 164930771042340) (lf 164930771042340)) (node (lf 12322920488879339945998) (lf 122610043617348) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712114419) (lf 127557845188644) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182981046450943836164) (lf 13087506460) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7010591510958326464662) (lf 860264503768612872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441666201) (lf 5460866824533992112136) (lf 119311441666201) (lf 119311441666201)) (node (lf 68727732084829) (lf 107764488110136) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10537361547) (lf 16107462768) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311901) (lf 1004393986301149204) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 1044912086343516172) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 9003002010946742485066) (lf 3260675) (lf 3260675)))) (node (node (node (lf 79791760533807327459983364) (lf 3178821) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12953329809) (lf 109962840309806) (lf 12953329809) (lf 12953329809)) (node (lf 119310502125765) (lf 14966669354) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194347) (lf 972888580119150612) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706443) (lf 3506553) (lf 13892706443) (lf 13892706443)) (node (lf 1581231) (lf 981894675970031688) (lf 1581231) (lf 1581231)) (node (lf 131955221397648) (lf 1004423676470984774) (lf 131955221397648) (lf 131955221397648)) (node (lf 16577781975) (lf 972886382303821862) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893331) (lf 13087719478) (lf 10268893331) (lf 10268893331)) (node (lf 12416639129) (lf 891787499385962504) (lf 12416639129) (lf 12416639129)) (node (lf 121510733439131) (lf 9002677715489687502856) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606975708) (lf 972885284268572732) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51131384569869) (lf 900799095412162576) (lf 51131384569869) (lf 51131384569869)) (node (lf 516151) (lf 1004418175557320724) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 93467883945996) (lf 6778560549) (lf 6778560549)) (node (lf 3440913) (lf 16376332404) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 155653) (lf 3195157) (lf 155653) (lf 155653)) (node (lf 85837127663781805736230924) (lf 119856431841296) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564847) (lf 990873288258060308) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 972875385442549772) (lf 1892455) (lf 1892455))) (node (node (lf 84122371432583) (lf 3162439) (lf 84122371432583) (lf 84122371432583)) (node (lf 417827) (lf 117659421818926) (lf 417827) (lf 417827)) (node (lf 128107668906183) (lf 891817741525762098) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943791) (lf 8117513229723985657876) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (node (lf 1974417) (lf 131954818023496) (lf 1974417) (lf 1974417)) (node (lf 102158438020456222141603906) (lf 1099000917913403462) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528440393833) (lf 9002956955159259398182) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429642899) (lf 900827140340645946) (lf 14429642899) (lf 14429642899)) (node (lf 16711622839) (lf 118756383383560) (lf 16711622839) (lf 16711622839)) (node (lf 138003407855771) (lf 6272640657369000624136) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056891) (lf 8117477222917199183932) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1597579) (lf 3473695) (lf 1597579) (lf 1597579)) (node (lf 121508719730829) (lf 7379562404179991855128) (lf 121508719730829) (lf 121508719730829)) (node (lf 614467) (lf 122608700391460) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 8560181039900245147660) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033271307) (lf 3490127) (lf 5033271307) (lf 5033271307)) (node (lf 1515687) (lf 12214435894) (lf 1515687) (lf 1515687)) (node (lf 58829174317131) (lf 891817741928415288) (lf 58829174317131) (lf 58829174317131)) (node (lf 2105585) (lf 11408850980) (lf 2105585) (lf 2105585))) (node (node (lf 10805715085) (lf 878301992559493136) (lf 10805715085) (lf 10805715085)) (node (lf 12416606357) (lf 13825114190) (lf 12416606357) (lf 12416606357)) (node (lf 64327135158293) (lf 14094426194) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641238713) (lf 8117450191423830261802) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 119307280507029) (lf 1080973874818842696) (lf 119307280507029) (lf 119307280507029)) (node (lf 94905178124558541550665770) (lf 860280996711710732) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718556701) (lf 972885280778911752) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056439) (lf 115461874925636) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10000343173) (lf 3506477) (lf 10000343173) (lf 10000343173)) (node (lf 778255) (lf 95667980976156) (lf 778255) (lf 778255)) (node (lf 1026930679425286276) (lf 134153237332004) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257865) (lf 945837291111481364) (lf 15638257865) (lf 15638257865))) (node (node (lf 42332338626571) (lf 3514795) (lf 42332338626571) (lf 42332338626571)) (node (lf 129205167055019) (lf 12482936890) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058124478159274122) (lf 12819333180) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007157) (lf 118760543928356) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 10201096216) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508519) (lf 136354072559706) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415255) (lf 14765514844) (lf 135804250415255) (lf 135804250415255)) (node (lf 8255135803) (lf 115460666966066) (lf 8255135803) (lf 8255135803))) (node (node (lf 7969822186296669536392) (lf 119859854393428) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9224227824150619963546) (lf 990896930777956364) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843877) (lf 127552476479496) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 1044953874094161990) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11208351879) (lf 3391803) (lf 11208351879) (lf 11208351879)) (node (lf 2214830105) (lf 113260167282716) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489772093634) (lf 860288695306485802) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846250187) (lf 9002839851673342902292) (lf 16846250187) (lf 16846250187))) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (node (lf 11142328850567594852390) (lf 117660629778496) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040714439) (lf 13154115652) (lf 16040714439) (lf 16040714439)) (node (lf 16980549861) (lf 15570108452) (lf 16980549861) (lf 16980549861))) (node (node (lf 86321931657349) (lf 107214061273134) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515577) (lf 74773166325768) (lf 1515577) (lf 1515577)) (node (lf 136354006220952) (lf 7231754255613330292744) (lf 136354006220952) (lf 136354006220952)) (node (lf 114852675792889672658288700) (lf 111063023042616) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627467) (lf 1135039060579942512) (lf 12550627467) (lf 12550627467)) (node (lf 12685107357) (lf 860288693830090772) (lf 12685107357) (lf 12685107357)) (node (lf 1925315) (lf 7231871351402665394188) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 1098997070428012626) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375385) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103914386186381) (lf 7084252369413516525592) (lf 103914386186381) (lf 103914386186381)) (node (lf 96718788228421268288241696) (lf 12819005460) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274535) (lf 7305739392490930634764) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490004103) (lf 3162443) (lf 13490004103) (lf 13490004103)) (node (lf 1315106069256880132) (lf 9298276001523035996206) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15638012101) (lf 118759201955890) (lf 15638012101) (lf 15638012101)) (node (lf 8855513644349823500462) (lf 990910675210174484) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1224988445433233416) (lf 3506557) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 63225878437907) (lf 13825065036) (lf 63225878437907) (lf 63225878437907)) (node (lf 102158438020456222074355730) (lf 13557555274) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070710259515496) (lf 1098997067475222566) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 7896026202252887867526) (lf 13087752250) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711688377) (lf 1044940126038065160) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675162) (lf 6936741458422261956616) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007735) (lf 14497054780) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1089541) (lf 3195173) (lf 1089541) (lf 1089541)) (node (lf 8117414157133615939724) (lf 900803493458673688) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663171) (lf 115455096930340) (lf 1663171) (lf 1663171)) (node (lf 66528037642341) (lf 972892977628856332) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9597722763) (lf 3277139) (lf 9597722763) (lf 9597722763)) (node (lf 15637880999) (lf 131953610063926) (lf 15637880999) (lf 15637880999)) (node (lf 99740291233317385855918146) (lf 118760075100216) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8255332403) (lf 1044936275599491108) (lf 8255332403) (lf 8255332403))) (node (node (lf 1204243) (lf 900827137522073616) (lf 1204243) (lf 1204243)) (node (lf 16443138197) (lf 136353267253326) (lf 16443138197) (lf 16443138197)) (node (lf 64327135043605) (lf 1099000918718709842) (lf 64327135043605) (lf 64327135043605)) (node (lf 136904835801273) (lf 8117513241818613563434) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88520954912905) (lf 1335372) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916399648923) (lf 1004403881369075724) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832844956) (lf 972886380290555912) (lf 14832844956) (lf 14832844956)) (node (lf 2023663) (lf 14497120324) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221666949) (lf 3506479) (lf 13221666949) (lf 13221666949)) (node (lf 1319055) (lf 102265050841116) (lf 1319055) (lf 1319055)) (node (lf 47834058006599) (lf 1004410480183771174) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241481) (lf 7231871355800711905300) (lf 15638241481) (lf 15638241481))) (node (node (lf 5167521805) (lf 3260771) (lf 5167521805) (lf 5167521805)) (node (lf 1053937981793255562) (lf 138550948364346) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132458639373) (lf 1004411581708681284) (lf 51132458639373) (lf 51132458639373)) (node (lf 112434676557187077582389332) (lf 13556596772) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7748434236364146507923) (lf 837759151358033948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 138555109113976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116066455) (lf 1099000919389798492) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980598971) (lf 134152364916786) (lf 16980598971) (lf 16980598971))) (node (node (lf 1946378251) (lf 981902379597906006) (lf 1946378251) (lf 1946378251)) (node (lf 35738222026781) (lf 12818939916) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 972858892767887372) (lf 942187) (lf 942187)) (node (lf 17249018049) (lf 127556637229126) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 13356032135) (lf 13356032135)) (node (lf 4362346521) (lf 131951865233436) (lf 4362346521) (lf 4362346521)) (node (lf 8486466157489704943750) (lf 1004411579963850794) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 8117450179329202356244) (lf 1957999) (lf 1957999))) (node (node (lf 5301739535) (lf 3195253) (lf 5301739535) (lf 5301739535)) (node (lf 11745452175) (lf 138551351017536) (lf 11745452175) (lf 11745452175)) (node (lf 16174932169) (lf 1004413780866187334) (lf 16174932169) (lf 16174932169)) (node (lf 7986667575) (lf 7305676356389798494246) (lf 7986667575) (lf 7986667575))) (node (node (lf 702645114753925252) (lf 1080971124630487086) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524816023577) (lf 860285394489851912) (lf 66524816023577) (lf 66524816023577)) (node (lf 1794139) (lf 76974940848136) (lf 1794139) (lf 1794139)) (node (lf 139105067245789) (lf 9002956965054864048184) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1286173) (lf 85771570872336) (lf 1286173) (lf 1286173)) (node (lf 16980123837) (lf 882786897200971796) (lf 16980123837) (lf 16980123837)) (node (lf 8929278100447367282850) (lf 8560036924712169029644) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260681) (lf 9003056058540317540434) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 1335429) (lf 1335429)) (node (lf 103914654638229) (lf 95667712540696) (lf 103914654638229) (lf 103914654638229)) (node (lf 141300197728441) (lf 1099000914557960212) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577798375) (lf 7231970430594467725324) (lf 16577798375) (lf 16577798375))) (node (node (lf 110511187370117) (lf 3293515) (lf 110511187370117) (lf 110511187370117)) (node (lf 10847144912193109418018) (lf 864791189114060854) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 128106595131529) (lf 1044940128856637490) (lf 128106595131529) (lf 128106595131529)) (node (lf 202318730371182) (lf 8560280123490093989908) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 79724190736521) (lf 3441023) (lf 79724190736521) (lf 79724190736521)) (node (lf 11289920815357025861650) (lf 136347495596108) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1089988771729391762) (lf 1099000918181838922) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13872528070710125199416) (lf 6936777505910978658346) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 31337759285257) (lf 1135014320964337722) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526425) (lf 14966390792) (lf 12953526425) (lf 12953526425)) (node (lf 51133398294605) (lf 7305739390291907379208) (lf 51133398294605) (lf 51133398294605)) (node (lf 974943) (lf 134153036005436) (lf 974943) (lf 974943)))) (node (node (node (lf 4630585349) (lf 3162407) (lf 4630585349) (lf 4630585349)) (node (lf 270351) (lf 10201169944) (lf 270351) (lf 270351)) (node (lf 55531042086981) (lf 14967046180) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282196226605860044900) (lf 1044953870201847820) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11476787339) (lf 3424599) (lf 11476787339) (lf 11476787339)) (node (lf 1908873) (lf 864793388137316410) (lf 1908873) (lf 1908873)) (node (lf 99740291233317385788735498) (lf 1044940129259290680) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662547) (lf 12616957988) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422773267) (lf 10939924496) (lf 3422773267) (lf 3422773267)) (node (lf 16443220117) (lf 14630469716) (lf 16443220117) (lf 16443220117)) (node (lf 12618104422856248672326) (lf 127557845188703) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9187586568371679461560) (lf 120957688315946) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 119307280490633) (lf 138551552344140) (lf 119307280490633) (lf 119307280490633)) (node (lf 138001394393243) (lf 891789698409218060) (lf 138001394393243) (lf 138001394393243)) (node (lf 16913244316) (lf 8117513223126915891208) (lf 16913244316) (lf 16913244316)) (node (lf 1958079) (lf 9003002007648207601732) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4764803079) (lf 3277107) (lf 4764803079) (lf 4764803079)) (node (lf 1269903) (lf 105563585773596) (lf 1269903) (lf 1269903)) (node (lf 98531217785703672605851654) (lf 122610043371558) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016073) (lf 9002758786880050085908) (lf 16712016073) (lf 16712016073))) (node (node (lf 86321394720907) (lf 3260777) (lf 86321394720907) (lf 86321394720907)) (node (lf 2885984269) (lf 9298059838636526469184) (lf 2885984269) (lf 2885984269)) (node (lf 1695823) (lf 945863680263340100) (lf 1695823) (lf 1695823)) (node (lf 13724936101522781798484) (lf 14093533220) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10182728842672787832836) (lf 107212853379100) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135801968418983) (lf 107764958093380) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061472918) (lf 1099005865245966440) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846250171) (lf 972885284000137272) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959644171) (lf 14631329882) (lf 3959644171) (lf 3959644171)) (node (lf 68723570860061) (lf 105013292859412) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 882782497342259212) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 14497169482) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13745036271621) (lf 3506497) (lf 13745036271621) (lf 13745036271621)) (node (lf 12953329821) (lf 819750795330633774) (lf 12953329821) (lf 12953329821)) (node (lf 57729259986953) (lf 1044940128319766570) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584210991) (lf 972886381095862292) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956871) (lf 3252619) (lf 9731956871) (lf 9731956871)) (node (lf 96218744414351) (lf 927851480038883400) (lf 96218744414351) (lf 96218744414351)) (node (lf 16107815112) (lf 118760544133190) (lf 16107815112) (lf 16107815112)) (node (lf 16712130743) (lf 972885282792177702) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838675991) (lf 864791194952532022) (lf 5838675991) (lf 5838675991)) (node (lf 1405189058732695576) (lf 882810539452432392) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 104576584825608357357895706) (lf 7748299118475156291592) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719037) (lf 9003056044246666379320) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 33537050976269) (lf 837748701165731856) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564735) (lf 909832138022010900) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 6789167508031340363788) (lf 7047258149) (lf 7047258149)) (node (lf 3326221) (lf 1098999269853921372) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 1335431) (lf 1335431)) (node (lf 121508719763613) (lf 7084387477402337886232) (lf 121508719763613) (lf 121508719763613)) (node (lf 9445602264933595545760) (lf 122607492284452) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040911015) (lf 972885281047347212) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490069641) (lf 3490125) (lf 13490069641) (lf 13490069641)) (node (lf 15503581351) (lf 900819986669961270) (lf 15503581351) (lf 15503581351)) (node (lf 128107668906121) (lf 1098983324385181746) (lf 128107668906121) (lf 128107668906121)) (node (lf 1974511) (lf 9003056024455457079316) (lf 1974511) (lf 1974511))) (node (node (lf 88520417976457) (lf 138549404860483) (lf 88520417976457) (lf 88520417976457)) (node (lf 12550824083) (lf 16107044940) (lf 12550824083) (lf 12550824083)) (node (lf 64327672045651) (lf 990907373118521426) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775325369) (lf 101166478721066) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10330428900450345598996) (lf 109962102210632) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1531963) (lf 666609717040283660) (lf 1531963) (lf 1531963)) (node (lf 51133398229021) (lf 8117414143935113560072) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105591) (lf 111063828348996) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483200005) (lf 3326247) (lf 2483200005) (lf 2483200005)) (node (lf 778267) (lf 119856968712216) (lf 778267) (lf 778267)) (node (lf 97926681115943859833552900) (lf 516132) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196226605860028488) (lf 9003001976861882023948) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 13624500363) (lf 3473755) (lf 13624500363) (lf 13624500363)) (node (lf 3959808043) (lf 109963645616186) (lf 3959808043) (lf 3959808043)) (node (lf 1053962173398212802) (lf 1098983324787834936) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846315731) (lf 990899676335603748) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403094675) (lf 1135014318145765392) (lf 10403094675) (lf 10403094675)) (node (lf 134153036513428) (lf 16912449620) (lf 134153036513428) (lf 134153036513428)) (node (lf 135804250415315) (lf 1827032) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389615723) (lf 7748515314347014651954) (lf 8389615723) (lf 8389615723))) (node (node (lf 119309428007049) (lf 13825064995) (lf 119309428007049) (lf 119309428007049)) (node (lf 138001260044443) (lf 945832893937762316) (lf 138001260044443) (lf 138001260044443)) (node (lf 778319) (lf 14496628744) (lf 778319) (lf 778319)) (node (lf 8658067521) (lf 111063962566726) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9597689991) (lf 3211577) (lf 9597689991) (lf 9597689991)) (node (lf 1564823) (lf 900805693018800156) (lf 1564823) (lf 1564823)) (node (lf 127007486189767) (lf 11140849702) (lf 127007486189767) (lf 127007486189767)) (node (lf 8255266891) (lf 7231952420594004721684) (lf 8255266891) (lf 8255266891))) (node (node (lf 79174300680324) (lf 3375473) (lf 79174300680324) (lf 79174300680324)) (node (lf 164930771042316) (lf 1116998268757835840) (lf 164930771042316) (lf 164930771042316)) (node (lf 12322920488879339913230) (lf 990899676537126980) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980549875) (lf 1769508) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182981046451145187332) (lf 1134996726765027356) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 9076653869361651925158) (lf 630578720997998600) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136903762043033) (lf 630578717038575624) (lf 136903762043033) (lf 136903762043033)) (node (lf 68727732084797) (lf 9002893914660080746552) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12550643867) (lf 16107724912) (lf 12550643867) (lf 12550643867)) (node (lf 8389107741) (lf 860280997248581652) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 9395535884) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 127556905664586) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205138888510980100) (lf 3195205) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 864779649611399312) (lf 11677564974) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 110514274869385) (lf 1098983323848310826) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194343) (lf 8117477200926966628372) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222791) (lf 3539321) (lf 11745222791) (lf 11745222791)) (node (lf 1433745) (lf 13422461000) (lf 1433745) (lf 1433745)) (node (lf 16107765904) (lf 13289119814) (lf 16107765904) (lf 16107765904)) (node (lf 16577781943) (lf 8117459196424061763622) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893319) (lf 1080971125167358006) (lf 10268893319) (lf 10268893319)) (node (lf 16711622839) (lf 1004411577682149384) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139083) (lf 882780298319003656) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606975676) (lf 8117450201319434911804) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 85837127537679366701088780) (lf 109960827043856) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516143) (lf 118760074805268) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 6936777489418304241676) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 127558113624156) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 155655) (lf 3277077) (lf 155655) (lf 155655)) (node (lf 86322065875085) (lf 136349106503696) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 1004423673115541524) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 97865930522636) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731907719) (lf 3211591) (lf 9731907719) (lf 9731907719)) (node (lf 1368227) (lf 131953073193006) (lf 1368227) (lf 1368227)) (node (lf 119310502125705) (lf 1004411580500721714) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911055) (lf 8560235087493820203028) (lf 16040911055) (lf 16040911055))) (node (node (lf 9346855575561) (lf 3416479) (lf 9346855575561) (lf 9346855575561)) (node (lf 131954281660560) (lf 136352864600136) (lf 131954281660560) (lf 131954281660560)) (node (lf 102157552558725185994768402) (lf 118760812568650) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 70926621122665) (lf 990910676418134054) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12282159239) (lf 102265520816186) (lf 12282159239) (lf 12282159239)) (node (lf 136901614297241) (lf 122610043125768) (lf 136901614297241) (lf 136901614297241)) (node (lf 138003407790235) (lf 7231871349203642138632) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056887) (lf 111063291478076) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1335443) (lf 3490079) (lf 1335443) (lf 1335443)) (node (lf 6936696433977169445004) (lf 864774696439644184) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 680003) (lf 108864469516324) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 108861046964236) (lf 1908841) (lf 1908841))) (node (node (lf 2885804043) (lf 3539279) (lf 2885804043) (lf 2885804043)) (node (lf 1368201) (lf 1116992771199696950) (lf 1368201) (lf 1368201)) (node (lf 58829979623499) (lf 1004411580903374904) (lf 58829979623499) (lf 58829979623499)) (node (lf 1990771) (lf 11945787428) (lf 1990771) (lf 1990771))) (node (node (lf 1187981) (lf 837759150552727568) (lf 1187981) (lf 1187981)) (node (lf 16443187379) (lf 117661569302606) (lf 16443187379) (lf 16443187379)) (node (lf 64327672045637) (lf 14093639762) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641107641) (lf 107763548586026) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 101715094462601) (lf 1135017070347386952) (lf 101715094462601) (lf 101715094462601)) (node (lf 94905178124558541550665754) (lf 765688908842614796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718491165) (lf 8117450172732132589576) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056431) (lf 9002956971651933814852) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221568645) (lf 3359023) (lf 13221568645) (lf 13221568645)) (node (lf 86441664369572614215221262) (lf 100066027552796) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1026930679425286276) (lf 134155384815652) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803301) (lf 118757188206612) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 42333143932939) (lf 3162467) (lf 42333143932939) (lf 42333143932939)) (node (lf 129204361715851) (lf 119859250413626) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132458688581) (lf 12617244732) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727597867123) (lf 990900775847247908) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013756563) (lf 13087473688) (lf 12013756563) (lf 12013756563)) (node (lf 30239992635415) (lf 138553095848026) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164807) (lf 14764728412) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599027) (lf 14496972850) (lf 16980599027) (lf 16980599027))) (node (node (lf 7969822190145161576584) (lf 1597524) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9224227823600260169882) (lf 1044940126306500620) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942181) (lf 134149546344456) (lf 942181) (lf 942181)) (node (lf 17249050865) (lf 14497136710) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13355835527) (lf 3506491) (lf 13355835527) (lf 13355835527)) (node (lf 2214830097) (lf 10469670940) (lf 2214830097) (lf 2214830097)) (node (lf 7896134315035445444742) (lf 846770194809847850) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846250155) (lf 103364025614356) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140973579) (lf 3506545) (lf 1140973579) (lf 1140973579)) (node (lf 11142328850567594852366) (lf 119859653066816) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13893165199) (lf 14966882372) (lf 13893165199) (lf 13893165199)) (node (lf 1135043461982863588) (lf 16375513124) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537345173) (lf 927848737299611694) (lf 10537345173) (lf 10537345173)) (node (lf 35737953558553) (lf 122604673597448) (lf 35737953558553) (lf 35737953558553)) (node (lf 1117012018962432152) (lf 7305541231908302716936) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14020102025499227422780) (lf 8117513249515194957880) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14698111115) (lf 1135043456478969976) (lf 14698111115) (lf 14698111115)) (node (lf 16980091067) (lf 828743701672427540) (lf 16980091067) (lf 16980091067)) (node (lf 1925283) (lf 7305658327697637818380) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 8560280157574954451026) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 1106053) (lf 1106053)) (node (lf 121506572230797) (lf 7379400274593406222360) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806492703664705601568) (lf 9932890132) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449927719) (lf 8560117989505461846028) (lf 7449927719) (lf 7449927719))) (node (node (lf 84122371432581) (lf 3195211) (lf 84122371432581) (lf 84122371432581)) (node (lf 1368103) (lf 837769591886659638) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 122610043469874) (lf 13490495625) (lf 13490495625)) (node (lf 1974385) (lf 1044953870738718740) (lf 1974385) (lf 1974385))) (node (node (lf 1224996691971784716) (lf 3539325) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11289668611578869858322) (lf 1080977167783411788) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 120410953375891) (lf 13556768842) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259515448) (lf 9003001991155533185062) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1253401) (lf 1080966176089964602) (lf 1253401) (lf 1253401)) (node (lf 1515673) (lf 1044909887320743944) (lf 1515673) (lf 1515673)) (node (lf 9224371956933029609626) (lf 93467615510536) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007727) (lf 8560280145480326545468) (lf 1007727) (lf 1007727)))) (node (node (node (lf 872488965) (lf 3260709) (lf 872488965) (lf 872488965)) (node (lf 8117414155484147122316) (lf 900803493995544600) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 122609640030244) (lf 1728707) (lf 1728707)) (node (lf 66527500738633) (lf 8117513225325939146764) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403029131) (lf 3293523) (lf 10403029131) (lf 10403029131)) (node (lf 15637733513) (lf 136351656640566) (lf 15637733513) (lf 15637733513)) (node (lf 99739700883462732043010058) (lf 118759604609080) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7718199347) (lf 12348489764) (lf 7718199347) (lf 7718199347))) (node (node (lf 1812111379) (lf 89619861962768) (lf 1812111379) (lf 1812111379)) (node (lf 12685090965) (lf 138552290541646) (lf 12685090965) (lf 12685090965)) (node (lf 1761367) (lf 120960776134748) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812360920) (lf 115460130095146) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 101715631349909) (lf 1597516) (lf 101715631349909) (lf 101715631349909)) (node (lf 138001394393267) (lf 882810539720867852) (lf 138001394393267) (lf 138001394393267)) (node (lf 138553297944732) (lf 108860778528776) (lf 138553297944732) (lf 138553297944732)) (node (lf 2023647) (lf 1098997069488488516) (lf 2023647) (lf 2023647)))) (node (node (node (lf 882786900221427845) (lf 3522863) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1564833) (lf 9150422815860589019164) (lf 1564833) (lf 1564833)) (node (lf 47833655336967) (lf 1004411579695415334) (lf 47833655336967) (lf 47833655336967)) (node (lf 136905372803273) (lf 7748380189865518874644) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1946263557) (lf 3309923) (lf 1946263557) (lf 1946263557)) (node (lf 1053944578863022218) (lf 900825484228100160) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1495237412451287052) (lf 909834883244310596) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 13724936103172250681444) (lf 1098989367538040868) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1220629) (lf 878304192388087836) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 105012756471820) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571270) (lf 15570821224) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846315739) (lf 103366441533496) (lf 16846315739) (lf 16846315739))) (node (node (lf 3959660571) (lf 14362894422) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311931) (lf 9396019212) (lf 68723839311931) (lf 68723839311931)) (node (lf 106994141370981130044981282) (lf 8117234002149041668108) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952513) (lf 134153707094086) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362346513) (lf 136349911810076) (lf 4362346513) (lf 4362346513)) (node (lf 1646665) (lf 118760074985514) (lf 1646665) (lf 1646665)) (node (lf 7584211051) (lf 8560172037099036901396) (lf 7584211051) (lf 7584211051))) (node (node (lf 3154239495) (lf 3277173) (lf 3154239495) (lf 3154239495)) (node (lf 16040452267) (lf 109956800544840) (lf 16040452267) (lf 16040452267)) (node (lf 13893181585) (lf 945864786217418822) (lf 13893181585) (lf 13893181585)) (node (lf 16712130803) (lf 93469628776486) (lf 16712130803) (lf 16712130803))) (node (node (lf 1237015) (lf 1135014320159031342) (lf 1237015) (lf 1237015)) (node (lf 1405158271937331224) (lf 801715506838388744) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 51133398278219) (lf 9002641686692668473352) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245757) (lf 14497022008) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15944730714125) (lf 9150287701274697891856) (lf 15944730714125) (lf 15944730714125)) (node (lf 139101174472861) (lf 1004410478975811604) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876069) (lf 91268860657676) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 134154512400466) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 1597573) (lf 1597573)) (node (lf 121506840682645) (lf 7379517368183718068248) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953559201) (lf 122606686879780) (lf 12953559201) (lf 12953559201)) (node (lf 15638257863) (lf 8560136003903971360780) (lf 15638257863) (lf 15638257863))) (node (node (lf 13490004101) (lf 3342667) (lf 13490004101) (lf 13490004101)) (node (lf 10847144907794593103878) (lf 864791189650931766) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15638143177) (lf 1044932977064927282) (lf 15638143177) (lf 15638143177)) (node (lf 1657395039200723048) (lf 120956211920916) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731956877) (lf 3473791) (lf 9731956877) (lf 9731956877)) (node (lf 12550856883) (lf 981902372551442508) (lf 12550856883) (lf 12550856883)) (node (lf 1089990970752647314) (lf 118761350226002) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775554793) (lf 7231925411090868355114) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 31338296188937) (lf 12886237248) (lf 31338296188937) (lf 31338296188937)) (node (lf 16711688377) (lf 1098983321566609416) (lf 16711688377) (lf 16711688377)) (node (lf 68725718605909) (lf 8560117987306438590472) (lf 68725718605909) (lf 68725718605909)) (node (lf 909407) (lf 972886384317087812) (lf 909407) (lf 909407)))) (node (node (node (lf 1409392645) (lf 3211559) (lf 1409392645) (lf 1409392645)) (node (lf 778273) (lf 1116976278525280280) (lf 778273) (lf 778273)) (node (lf 46734412128261) (lf 120952655151140) (lf 46734412128261) (lf 46734412128261)) (node (lf 13282160193960349040712) (lf 14496661516) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624270987) (lf 3490135) (lf 13624270987) (lf 13624270987)) (node (lf 15637880969) (lf 105565599039546) (lf 15637880969) (lf 15637880969)) (node (lf 129207314800843) (lf 1044936275599810616) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443662515) (lf 891820483057057828) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570256915) (lf 13087408144) (lf 5570256915) (lf 5570256915)) (node (lf 103366442500244) (lf 1117012562409111636) (lf 103366442500244) (lf 103366442500244)) (node (lf 12618104422856248672278) (lf 1769535) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445854497302006923448) (lf 9003001993354556440618) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 119309428007061) (lf 113262784577614) (lf 119309428007061) (lf 119309428007061)) (node (lf 102816351084699) (lf 1004411577950584844) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 115457848393736) (lf 1826911) (lf 1826911)) (node (lf 9445859000902036996286) (lf 127556503011396) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2617368583) (lf 3309875) (lf 2617368583) (lf 2617368583)) (node (lf 1564827) (lf 9150449837458353291292) (lf 1564827) (lf 1564827)) (node (lf 98531217821732469624815622) (lf 1004423674323501094) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052579048063176) (lf 93468420816916) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 86321394720901) (lf 3309929) (lf 86321394720901) (lf 86321394720901)) (node (lf 4093992973) (lf 105558754033728) (lf 4093992973) (lf 4093992973)) (node (lf 61028197556295) (lf 1004418178778546244) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936103172250566740) (lf 1098993765584617508) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10182981046451145187346) (lf 10469269532) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 135801968418967) (lf 14967046207) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798001593970114710) (lf 16376127604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 8117450199120411656248) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107389979) (lf 1135026963804553306) (lf 6107389979) (lf 6107389979)) (node (lf 4362575901) (lf 81370236092436) (lf 4362575901) (lf 4362575901)) (node (lf 1876163) (lf 891789696731217932) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 1098997069891141706) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40133852274697) (lf 3522881) (lf 40133852274697) (lf 40133852274697)) (node (lf 10805780625) (lf 864786791604420654) (lf 10805780625) (lf 10805780625)) (node (lf 57729259970569) (lf 12819185706) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960527) (lf 8117459186528457113620) (lf 7449960527) (lf 7449960527))) (node (node (lf 13892722831) (lf 3424633) (lf 13892722831) (lf 13892722831)) (node (lf 131403384971431) (lf 113263120072776) (lf 131403384971431) (lf 131403384971431)) (node (lf 13826064528) (lf 122610043633734) (lf 13826064528) (lf 13826064528)) (node (lf 16577880279) (lf 107763280150566) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838659603) (lf 900827140072210486) (lf 5838659603) (lf 5838659603)) (node (lf 12953526455) (lf 882780300131205128) (lf 12953526455) (lf 12953526455)) (node (lf 121510733439179) (lf 8117233999950018412552) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224522429) (lf 134152767569976) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51129237020685) (lf 102264245534736) (lf 51129237020685) (lf 51129237020685)) (node (lf 532543) (lf 1004413777510744084) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 6936741460621285212172) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 15571026024) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597575) (lf 3522845) (lf 1597575) (lf 1597575)) (node (lf 103914386137229) (lf 837753099212242968) (lf 103914386137229) (lf 103914386137229)) (node (lf 1597507) (lf 122607894986788) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 8117450174931155845132) (lf 16577781959) (lf 16577781959))) (node (node (lf 13490135177) (lf 3359055) (lf 13490135177) (lf 13490135177)) (node (lf 12282290311) (lf 109963377180726) (lf 12282290311) (lf 12282290311)) (node (lf 8560262138234951729288) (lf 882810542673657912) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 17248952553) (lf 134150351650836) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731940489) (lf 734172510832263184) (lf 9731940489) (lf 9731940489)) (node (lf 16308986035) (lf 16643981388) (lf 16308986035) (lf 16308986035)) (node (lf 51132995624981) (lf 1004423677276291154) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303956283625) (lf 7748479281151949111338) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10330428900450345598984) (lf 13423108168) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33539064487979) (lf 76972189581324) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 103363220307976) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 972892981386952772) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630683653) (lf 3375405) (lf 4630683653) (lf 4630683653)) (node (lf 188431) (lf 131951596797976) (lf 188431) (lf 188431)) (node (lf 125907571875973) (lf 1564708) (lf 125907571875973) (lf 125907571875973)) (node (lf 136905372803303) (lf 127552744914956) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 32438747488267) (lf 9298059835337991585850) (lf 32438747488267) (lf 32438747488267)) (node (lf 981897982089117834) (lf 1099000916973879352) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846315699) (lf 1044942872669356068) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 837759151089598488) (lf 12013707411) (lf 12013707411)) (node (lf 134153036562580) (lf 119861129461846) (lf 134153036562580) (lf 134153036562580)) (node (lf 119311441748119) (lf 134154915668084) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389615707) (lf 107764085456946) (lf 8389615707) (lf 8389615707))) (node (node (lf 6789122479188201341064) (lf 13826023502) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7010609527555859234970) (lf 118760074739724) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827035) (lf 1098997065461956616) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 972892981521170502) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10134560903) (lf 3277113) (lf 10134560903) (lf 10134560903)) (node (lf 1826967) (lf 8043681221830785957916) (lf 1826967) (lf 1826967)) (node (lf 127008023060679) (lf 14966636582) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181262891) (lf 7748461254658811691028) (lf 7181262891) (lf 7181262891))) (node (node (lf 85771571798154) (lf 3408241) (lf 85771571798154) (lf 85771571798154)) (node (lf 164930770993164) (lf 1135012667535753280) (lf 164930770993164) (lf 164930770993164)) (node (lf 13893198023) (lf 1044942878508122180) (lf 13893198023) (lf 13893198023)) (node (lf 139104933028069) (lf 134154915053604) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 86321931657363) (lf 1135014318951071772) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925142) (lf 860268901815189512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903761928345) (lf 6124949611188743929864) (lf 136903761928345) (lf 136903761928345)) (node (lf 70926889558109) (lf 7748524324844804292664) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14698127515) (lf 16644595832) (lf 14698127515) (lf 14698127515)) (node (lf 12953559227) (lf 860285395295158292) (lf 12953559227) (lf 12953559227)) (node (lf 1892547) (lf 1098955282677268492) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 134153975529546) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740205143286557491204) (lf 3260741) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1335331) (lf 1080959575597350958) (lf 1335331) (lf 1335331)) (node (lf 14564270279) (lf 860288695843356722) (lf 14564270279) (lf 14564270279)) (node (lf 16175194319) (lf 111060607123476) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706439) (lf 3187075) (lf 13892706439) (lf 13892706439)) (node (lf 1974447) (lf 1117002666804412488) (lf 1974447) (lf 1974447)) (node (lf 1728595) (lf 13288333382) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 108862791794726) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282175639) (lf 1135007172595253302) (lf 12282175639) (lf 12282175639)) (node (lf 12953526455) (lf 945860934235734024) (lf 12953526455) (lf 12953526455)) (node (lf 121510733373595) (lf 118756382900232) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606779068) (lf 107764756545596) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 85837127663781805736280084) (lf 9664299024) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581247) (lf 118757188689940) (lf 1581247) (lf 1581247)) (node (lf 15638241477) (lf 7231925394598193938444) (lf 15638241477) (lf 15638241477)) (node (lf 3490065) (lf 9003056064037875679324) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 155659) (lf 3293461) (lf 155659) (lf 155659)) (node (lf 103914386186389) (lf 138548129792016) (lf 103914386186389) (lf 103914386186389)) (node (lf 11806208975238779568160) (lf 1044940126843371540) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7986815079) (lf 6936804511016068513804) (lf 7986815079) (lf 7986815079))) (node (node (lf 10268778631) (lf 3293511) (lf 10268778631) (lf 10268778631)) (node (lf 1400995) (lf 136351119769646) (lf 1400995) (lf 1400995)) (node (lf 128106595147913) (lf 945860937054306354) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911023) (lf 115458653700116) (lf 16040911023) (lf 16040911023))) (node (node (lf 18143082815497) (lf 3441021) (lf 18143082815497) (lf 18143082815497)) (node (lf 1466419) (lf 138551887888456) (lf 1466419) (lf 1466419)) (node (lf 102158438002440724053245970) (lf 122610043666506) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306077753) (lf 1044953871946678310) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642887) (lf 963872585778118714) (lf 14429642887) (lf 14429642887)) (node (lf 1581241) (lf 990896930509520904) (lf 1581241) (lf 1581241)) (node (lf 9224371956933029675210) (lf 91268592222216) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056879) (lf 115461338054716) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1597587) (lf 3522847) (lf 1597587) (lf 1597587)) (node (lf 8117288054694580748428) (lf 105563317338136) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 122608834625572) (lf 1614019) (lf 1614019)) (node (lf 66528037642343) (lf 8117477196528920117260) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5033287691) (lf 3162451) (lf 5033287691) (lf 5033287691)) (node (lf 1908903) (lf 12214501430) (lf 1908903) (lf 1908903)) (node (lf 58829979639883) (lf 945860937456959544) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852679251) (lf 891813885987192868) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187977) (lf 878304191582781456) (lf 1187977) (lf 1187977)) (node (lf 12685041813) (lf 119860592590926) (lf 12685041813) (lf 12685041813)) (node (lf 51132995510293) (lf 14966997074) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303956185305) (lf 108863060230186) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 119307280507017) (lf 113262784528460) (lf 119307280507017) (lf 119307280507017)) (node (lf 94905178124558541550600218) (lf 860285394758287372) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766813) (lf 107761266884616) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056415) (lf 990910678431400004) (lf 2056415) (lf 2056415)))) (node (node (node (lf 10000375941) (lf 3408175) (lf 10000375941) (lf 10000375941)) (node (lf 1319067) (lf 7084387479601361141788) (lf 1319067) (lf 1319067)) (node (lf 125357547602052) (lf 1004400584578973734) (lf 125357547602052) (lf 125357547602052)) (node (lf 136904835899593) (lf 990873288056274964) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1946296333) (lf 3195235) (lf 1946296333) (lf 1946296333)) (node (lf 837765199679471754) (lf 131953878499386) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 42336231399437) (lf 14966816828) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727597867093) (lf 13288128548) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161240211) (lf 1134996726496591896) (lf 14161240211) (lf 14161240211)) (node (lf 65424633258023) (lf 136355548954736) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211661586583) (lf 14967079004) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599019) (lf 9003001997752602951730) (lf 16980599019) (lf 16980599019))) (node (node (lf 7969822190145161560200) (lf 131954482479188) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1548349) (lf 1044912086343999500) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 666609713080860684) (lf 876647) (lf 876647)) (node (lf 17249050817) (lf 120959567364166) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208417415) (lf 3522875) (lf 11208417415) (lf 11208417415)) (node (lf 4362346525) (lf 117658213859356) (lf 4362346525) (lf 4362346525)) (node (lf 8486430125394151096454) (lf 882810541734133802) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772246187) (lf 7748515297854340235284) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973575) (lf 3539313) (lf 1140973575) (lf 1140973575)) (node (lf 11142328850567594819598) (lf 131954281152576) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 113813078204559) (lf 1098986074036666436) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147479) (lf 6936741474914936373286) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268876933) (lf 11678277678) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023607) (lf 1004393985495842824) (lf 66524816023607) (lf 66524816023607)) (node (lf 1117012018962432152) (lf 972854494452875272) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14020088513050675216444) (lf 8560235107285029503032) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14698373275) (lf 83572547584016) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021021) (lf 1004403881905946644) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990851) (lf 7748380185467472363532) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 9003002015344788996178) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3490073) (lf 1138821) (lf 1138821)) (node (lf 121508719730843) (lf 85772107743256) (lf 121508719730843) (lf 121508719730843)) (node (lf 11806492703664705568800) (lf 14966489108) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6912794663) (lf 101164465455116) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731907717) (lf 3244363) (lf 9731907717) (lf 9731907717)) (node (lf 30239724199943) (lf 102266795671606) (lf 30239724199943) (lf 30239724199943)) (node (lf 128107668906181) (lf 990896933328093234) (lf 128107668906181) (lf 128107668906181)) (node (lf 1657395039200723048) (lf 14496727060) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1224996691971784712) (lf 3359103) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11289920815357227327522) (lf 119852807913548) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1089990970954113218) (lf 14966931530) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872496543863466164280) (lf 127554489745446) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 13745439023113) (lf 1116994973108994106) (lf 13745439023113) (lf 13745439023113)) (node (lf 2039993) (lf 12818907144) (lf 2039993) (lf 2039993)) (node (lf 9224371956382669815962) (lf 7231925392399170682888) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007711) (lf 120958896275516) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1409359877) (lf 3309861) (lf 1409359877) (lf 1409359877)) (node (lf 8117414157133615890572) (lf 109961363914776) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613893) (lf 14497079332) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 115458116829196) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476770955) (lf 3342675) (lf 11476770955) (lf 11476770955)) (node (lf 1515657) (lf 138550679928886) (lf 1515657) (lf 1515657)) (node (lf 99740291179273090748661770) (lf 122610043519032) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577896691) (lf 891816085010481188) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422724115) (lf 107212048007184) (lf 3422724115) (lf 3422724115)) (node (lf 16443220153) (lf 9298276019115222040654) (lf 16443220153) (lf 16443220153)) (node (lf 65426781003847) (lf 120960775348316) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302812360888) (lf 990910676686569514) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 119307817394325) (lf 131952334995532) (lf 119307817394325) (lf 119307817394325)) (node (lf 103916399583387) (lf 1004410478438940684) (lf 103916399583387) (lf 103916399583387)) (node (lf 138553297944732) (lf 111059801817096) (lf 138553297944732) (lf 138553297944732)) (node (lf 2023615) (lf 8560280149878373056580) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1105927) (lf 3162419) (lf 1105927) (lf 1105927)) (node (lf 1826977) (lf 9297996768450533867548) (lf 1826977) (lf 1826977)) (node (lf 98531217821735768226848834) (lf 1004418176765280294) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16712081641) (lf 972868788909555732) (lf 16712081641) (lf 16712081641))) (node (node (lf 5167620109) (lf 3178857) (lf 5167620109) (lf 5167620109)) (node (lf 8633913991695749628042) (lf 109964048269376) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1495245658989871116) (lf 1004413780731969604) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 13724936103172250681428) (lf 118761349333028) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 46730922074131) (lf 864780749122306076) (lf 46730922074131) (lf 46730922074131)) (node (lf 101717107957911) (lf 122605479125012) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191327264458147414166) (lf 15570108511) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846315707) (lf 7305793459875714990136) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107144219) (lf 1080981571400237142) (lf 6107144219) (lf 6107144219)) (node (lf 4094124061) (lf 14966423564) (lf 4094124061) (lf 4094124061)) (node (lf 1892581) (lf 81373255860236) (lf 1892581) (lf 1892581)) (node (lf 1157563659344281792) (lf 8117513259410799607882) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 1122313) (lf 3440961) (lf 1122313) (lf 1122313)) (node (lf 10805813401) (lf 138548935098396) (lf 10805813401) (lf 10805813401)) (node (lf 57729259987013) (lf 118758665084970) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584211047) (lf 107762072190996) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301985295) (lf 3309941) (lf 5301985295) (lf 5301985295)) (node (lf 11745419407) (lf 981894675969966152) (lf 11745419407) (lf 11745419407)) (node (lf 16174932113) (lf 1004418178912763974) (lf 16174932113) (lf 16174932113)) (node (lf 16712130791) (lf 103365233573926) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677910035) (lf 837769597188259894) (lf 1677910035) (lf 1677910035)) (node (lf 1405189058732695606) (lf 860288693024784392) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 67626206978123) (lf 666607514057605128) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067049149) (lf 120958627840056) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 18143888187405) (lf 95667175669776) (lf 18143888187405) (lf 18143888187405)) (node (lf 16980091037) (lf 891817739512496148) (lf 16980091037) (lf 16980091037)) (node (lf 7852597349) (lf 9002758782482003574796) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 1044956074325377116) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3440925) (lf 1138823) (lf 1138823)) (node (lf 103914654638221) (lf 819738700165857304) (lf 103914654638221) (lf 103914654638221)) (node (lf 17248559293) (lf 105015306240036) (lf 17248559293) (lf 17248559293)) (node (lf 15638257831) (lf 103363488743436) (lf 15638257831) (lf 15638257831))) (node (node (lf 10268844169) (lf 3391821) (lf 10268844169) (lf 10268844169)) (node (lf 10847144912192639614982) (lf 105565330604086) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14564270217) (lf 12819251250) (lf 14564270217) (lf 14564270217)) (node (lf 202318730371176) (lf 9003001981259928535060) (lf 202318730371176) (lf 202318730371176))) (node (node (lf 9731956877) (lf 3506559) (lf 9731956877) (lf 9731956877)) (node (lf 12282388627) (lf 14362001484) (lf 12282388627) (lf 12282388627)) (node (lf 8929206034056095482002) (lf 118761349439570) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554777) (lf 7305712387385840779306) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 84626873552489231146975240) (lf 13087801408) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136902151184537) (lf 1099000913752653832) (lf 136902151184537) (lf 136902151184537)) (node (lf 51133398294557) (lf 101164197019656) (lf 51133398294557) (lf 51133398294557)) (node (lf 115457138689183988937637950) (lf 108864805060676) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2483134469) (lf 3260711) (lf 2483134469) (lf 2483134469)) (node (lf 221207) (lf 113259898847256) (lf 221207) (lf 221207)) (node (lf 97926681079912863791333380) (lf 127556167467044) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196222757368004680) (lf 1098997065730392076) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 11476885643) (lf 3391835) (lf 11476885643) (lf 11476885643)) (node (lf 127555698213000) (lf 9150449853951027707962) (lf 127555698213000) (lf 127555698213000)) (node (lf 120410416439435) (lf 12819300408) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577880275) (lf 945863679390810148) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570453523) (lf 1080971122617221136) (lf 5570453523) (lf 5570453523)) (node (lf 134153036562610) (lf 16107044948) (lf 134153036562610) (lf 134153036562610)) (node (lf 12618104422856248573974) (lf 1769663) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9445854496202495295672) (lf 127554758180906) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 119307817394313) (lf 963883583041880142) (lf 119307817394313) (lf 119307817394313)) (node (lf 138001260109995) (lf 909832137485139980) (lf 138001260109995) (lf 138001260109995)) (node (lf 778331) (lf 9002956938666584981512) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 9003056050843736145988) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4764917767) (lf 3424567) (lf 4764917767) (lf 4764917767)) (node (lf 1826971) (lf 9298023790048298139676) (lf 1826971) (lf 1826971)) (node (lf 98531217821735768159698950) (lf 1044926379995160614) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 7231925398996240449556) (lf 1925227) (lf 1925227))) (node (node (lf 702640716170477700) (lf 3342697) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4093943821) (lf 12885524544) (lf 4093943821) (lf 4093943821)) (node (lf 43435743043599) (lf 118760409915460) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028083) (lf 120960775323684) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182981044251920580612) (lf 10940022812) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135801968320663) (lf 127556167467103) (lf 135801968320663) (lf 135801968320663)) (node (lf 136903762043081) (lf 16375513183) (lf 136903762043081) (lf 136903762043081)) (node (lf 2072701) (lf 8560172056890246201400) (lf 2072701) (lf 2072701))) (node (node (lf 10537361555) (lf 1135026965952036954) (lf 10537361555) (lf 10537361555)) (node (lf 8389140541) (lf 122605478903828) (lf 8389140541) (lf 8389140541)) (node (lf 1876131) (lf 118756651335692) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 120959835799626) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9739988966106397196292) (lf 3547567) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12953329817) (lf 105564793733166) (lf 12953329817) (lf 12953329817)) (node (lf 13490512069) (lf 11409285162) (lf 13490512069) (lf 13490512069)) (node (lf 7449731119) (lf 108861583835156) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222795) (lf 3449251) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 963880277192114248) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16107815056) (lf 990900782491205702) (lf 16107815056) (lf 16107815056)) (node (lf 16577880247) (lf 9002893904764476096550) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838921751) (lf 927848737836482614) (lf 5838921751) (lf 5838921751)) (node (lf 1515703) (lf 1004410478170505224) (lf 1515703) (lf 1515703)) (node (lf 138003542139091) (lf 81372987424776) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104664395965) (lf 7748515319844572790844) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51131384569877) (lf 105562780467216) (lf 51131384569877) (lf 51131384569877)) (node (lf 516155) (lf 945860935041040404) (lf 516155) (lf 516155)) (node (lf 7852564517) (lf 7231889365801174908940) (lf 7852564517) (lf 7852564517)) (node (lf 3408145) (lf 1099005866923688040) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204363) (lf 3359007) (lf 1204363) (lf 1204363)) (node (lf 121506572181645) (lf 102264782405656) (lf 121506572181645) (lf 121506572181645)) (node (lf 565315) (lf 107764957872164) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 8560172032700990390284) (lf 16577781927) (lf 16577781927))) (node (node (lf 7379382255801213173892) (lf 3408207) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15503646887) (lf 9150485880549023481910) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 882806688410271800) (lf 1663051) (lf 1663051)) (node (lf 17248952553) (lf 11140382756) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731940489) (lf 878297594512916496) (lf 9731940489) (lf 9731940489)) (node (lf 8929061901273685835922) (lf 16912449612) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135158341) (lf 1044950575089516626) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303956283609) (lf 8560136020396645777450) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 84122774184073) (lf 13423370312) (lf 84122774184073) (lf 84122774184073)) (node (lf 32439015923739) (lf 122604942032908) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718556749) (lf 7305793433487435923464) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105567) (lf 8117513256112264724548) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630814725) (lf 3391789) (lf 4630814725) (lf 4630814725)) (node (lf 778263) (lf 136349643374616) (lf 778263) (lf 778263)) (node (lf 125357748953282) (lf 778276) (lf 125357748953282) (lf 125357748953282)) (node (lf 136904835915977) (lf 134149814779916) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1155085) (lf 3539291) (lf 1155085) (lf 1155085)) (node (lf 58827831894059) (lf 12482871354) (lf 58827831894059) (lf 58827831894059)) (node (lf 1053955576127045770) (lf 882810542942093372) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16309182643) (lf 13153894436) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161191059) (lf 10200834072) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 131955757547606) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 134155385634932) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615675) (lf 972886383109128242) (lf 8389615675) (lf 8389615675))) (node (node (lf 7969714099905612644488) (lf 1080977173353726030) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9224227824150620029098) (lf 118756651819020) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827031) (lf 120955406614536) (lf 1827031) (lf 1827031)) (node (lf 8658034753) (lf 115462009143366) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11208302727) (lf 3309881) (lf 11208302727) (lf 11208302727)) (node (lf 1826959) (lf 109961632350236) (lf 1826959) (lf 1826959)) (node (lf 127008023109831) (lf 1099000915765919782) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943819) (lf 8117396136133673811988) (lf 16040943819) (lf 16040943819))) (node (node (lf 85771370446980) (lf 3441009) (lf 85771370446980) (lf 85771370446980)) (node (lf 1433647) (lf 113262583201856) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 1044942872669577284) (lf 16040714443) (lf 16040714443)) (node (lf 16980582645) (lf 14764703780) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268876947) (lf 878301994572759086) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651826838) (lf 666607518017028104) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136354006221000) (lf 6567671468958578475016) (lf 136354006221000) (lf 136354006221000)) (node (lf 14020102025499227619420) (lf 8560181064089500958776) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12550627475) (lf 16912769148) (lf 12550627475) (lf 12550627475)) (node (lf 106115557187741) (lf 801722103908155412) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892515) (lf 6272640659568023879692) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 990910679370924114) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205143287027277830) (lf 3293509) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 303139) (lf 113261375242286) (lf 303139) (lf 303139)) (node (lf 15638012103) (lf 882803389875388466) (lf 15638012103) (lf 15638012103)) (node (lf 16175194287) (lf 9002920916466635718676) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892968591) (lf 3219847) (lf 13892968591) (lf 13892968591)) (node (lf 1581201) (lf 117661166649416) (lf 1581201) (lf 1581201)) (node (lf 50033618231379) (lf 14966898758) (lf 50033618231379) (lf 50033618231379)) (node (lf 9150697582724241866934) (lf 972892979373686822) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429659287) (lf 1135014320695902262) (lf 14429659287) (lf 14429659287)) (node (lf 106115288719513) (lf 1004418174752014344) (lf 106115288719513) (lf 106115288719513)) (node (lf 138003407855819) (lf 990866690986508296) (lf 138003407855819) (lf 138003407855819)) (node (lf 1139548161054572732) (lf 972886383780216892) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 85837127663781805736280076) (lf 113259361976336) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564859) (lf 122610043224084) (lf 1564859) (lf 1564859)) (node (lf 16443547845) (lf 7305712370893166362636) (lf 16443547845) (lf 16443547845)) (node (lf 3522833) (lf 134155183489116) (lf 3522833) (lf 3522833)))))))
set_option maxRecDepth 524288 in
private def p30665 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x143e216850e878b0ffc1e243bf87fe0efa1dec3ff07790a8614282a0859b0a1c16650158166405228bc42d0a2d1446216851088d310a423445558b7e15522a9c5bf0aa515462df855086b310041ac435d88020d7218fc289063d0b3e14382ce88d710a423544678852119a231c42908c511962148464897f10ac25f44c18856130228ac42d0a2915362df854c8a9f16fc2a7441b87fa106a2c7c5bd0b1d162e2de858a8b1316f42c4458d8b7a1632885c42922153bc61c28ef0a1cf10b487350cd850e433282bc5bf20ad41962009064a0570124815511b8096224a406c8f71019208641082449c9b39347855119807a10e245ac8c31169215e47b8856a22f018c13051158da2444e21c887f11dd394e0978a549c97392c72951118d3e23ba887c61f0c2e1cba886c05f00d61272885c06b0c4211aa779c2890e961d1418f40fb81f603dc0144439883e10e2778c4010de605f41ae4e4f9c9e148c28f8e689c9f3a042958f9c8a2710b42894e4d9de614ac7274e4b9c9639342958ef09c97148c28f8e4aa213099c1e581cd03f93e7e2918f9ea20f14ac2918fa0a20b07940788260903b21dc40e510383aa1d0c27f8570a203026487fc275037943f63a583be9c87390c75b8e410a3a3aea222c045088943ee2df855ea1f319ec33c85ea9e0710040be835891eb23dc47a4ef79d2e3ecc2908fe6956f1e6c3d1877894ab107c01e81571b6610e2289c6bf0a25293655b8a5507922932729ce531e06148477b50f7982634ac2908ce88a27052428950f58856199c2f55047808e411a1e0c3ff078143ce1238251037943c6127825d037943be871826f04a208a2876c13f0a2943ae2df8562a1d30c7c01482c103c60f0a873c5bd0b7e143a872c61f0c361ed2188c2830621438e13781bc956f0f3c1ea8ab6a1c310b409f8512a1bf1d2c1e04e43a1be390c28c8e46a1bf149c2908ed0a10b1f1484250dd8f8e106a86dc42d0a25436630480530c6e01f486bc8d50fdb23043f650d584ea0712869c3fd04ee0fac20d43c387fe0f0a868c3ff0e960f0a867c1db0455433633380bb0599432e2f88636a1931a1c34185eaa18f1274271846a93f327e40638a589f2b431c7d484731f29431e23a84711f85431671c8e29098a3882861c4750be210e2860c7a30f321cd285fc4c9098e3ec26e0c24704a206fa43fc8c110fd201e123825103891a7e46088068d331a7c34c87b49b672204404c869101136966d98dc10a3e369285ec4cb1ad542ee85d85290a3a36da85dcdb30a46370285cc7c70ef942de33983fb01d20b9285ac7b90e7a16643b286932167240c48288dca16319cc34950af8f76102a856d0950f861ed2855c4290b8216fc235484f91fa213a0e3cebf0bee3ee20e1c1c30492071a854c1490a2d0d261fc8348a14f00cc21b8079214b1f9c43d50a3806610da850c0b10979427e0ee81d9097942762df90210052075c130509b90d621164888844902b241440a509984ee425e0bf81c4a12b1d1c3a285ea81c3197c34540dd81ba003c0705093816212fa848c2390219423e3a485a70ef942360e78572a11702c42605089808e40ec014508787fe1d4c842c6790f69110e2de83ff0eaa1ed2117c04b088508b61168247045d420e295812f02b10a2e2f9828aa103183c02c8454a0ff01ec83ec82b0fcf23fc3f3507b80a6063403e5079824a036a83bc27f10520a2a39bc74b0f691cce39b879b0e6522c613f828a901722c4488880aa0eb1f4c43c50738baa173c2408466a0e30104833506f84de0702836c0d7040a0844130506b875e0982834c2170236035a833c11d01b5419637e818906b9417e056905e9117222c47e8878a0c7222c47e8828a0c3008c0078444a0bf005c00780ab023e027c82ec1ab033e098282dc5f5007a14ac21d44478bce174c22350598a4604c40ac50578dfa06242a85055884a1a9c0988508a0a720b4402c8d91009414638a871d0f69413e0248442a09b05cc373819d0e22412e40788c311f141263a4858aa08f02bc06b50458e321c9c3da50438856199c05d84bea083109c2448442a07f109c2478444a07b02bc17482caa07704ec09c8260a07340e4018802b08823b6a81cc03300623afa819c54b0dfd20ce81988328f03170434484e88eff1dfc3cc8780907705f41bc81bc8fc71f8c41d50379072221e46088868883109c220488391fa222a3e9c7d3110540d6441903391fa233a446c885111911062448440915705fc13047db8fb622aa818c60908a5234631b87d78fae2342429c7db10a522163eb8884a05f109c2204851884e111241ac83511fe2142814c427088d40960198031005a00ac8128dd320523762816c8ff106940ae2fe9029884e122c2214893884e17fc22347df8fbe224a813c7bd0e19206642088e3103140966e985fd1bb1408e47e88328ff7238c3fd50218306061c014501f830a0604014501d82f605e4014501b8e9207742c5501981d2043a120c24104721cfc1d38765202f21844888900881b0fd42065015850a0bcc163501384920944115501184de05f40e2500f9ec6131c7ac500d8f421e7c104821504c136ae23784751b55402e3d0879903b60f02804c06300ce0982803c38102fa070a802c049088d35668028d59005a00c46e34d59a00a35bc01b8d58a00b00bc01a803b1ab5400e71a84cb1fe1) (ReplayFast.packedGroup 6 0x47f67e98e35098e3eaa8fdc4e909e5400e8018fa6a3f312348da51f783b60f8c11251f58f761cf42cc9176a3e70ffc0ed8260a3e3076c1e151ef84e647b61c390dca3d70a6417b51c982ee47228f4c3c922870aec8a151e78caa0ada8f2c3a7081a218c43651e3a37610da41ec67307920aec16d883d1082211443882e5046644928cbc3e7232d47860ed90dea3bf2114435840ea3bb03248c2519991924662848c2650ffa206c8484823904604328edc04101ad47660288296a3af01d40ce51d58cca0b328e9c73d0ec94746021809e830306041ac51cf8312154a8e6c17f0aa544b615d912ca39710b42158588a16f0aec85b91c1074d47263758348a2db07942c648a1a2da22828e3c81f114947160f08260a38720740ff51c190c6211a8a2c1cd0e7e45140ff51bf903a1d8a8dec1d107491fce3f98880a37718dc8dcc7d710f546de0219085005146d6022902ea367187423451b183ba09828d7c1e70781208616582c70cce20820fdc15103f546b620681ff2357206c43951a981d604328d3d1630871469633891a381d61ffa8d0c0d52139467e0eb81d9005146760b8819ca3371acc87048238ff6208a44fc8b7113d466646d8692a32f076c86851958f361e8c3be51938f760f5c8b95191913a136237ac6f50f69463e250918d8cee136235cc6b90f69462e33b82e4a31318dc8c3c7d71055461607486730ffd460e0e683cb03fd44e61ec9138a30303a4086517f857242da8bec1cd0e7e0e9a8bdc5ff10a122ae2df88aaa2f31eec8bbc40d0eca23b4436517590d215c28b9c26d0196452a8b8c16302ba00a28b7c2bb074d232e465916d916614da8b5c075021d45263399148a2c3031c8b05169809240ba8a4c7c12291459e40687f8a2cb22c48b1c8311101458607482bb021a42dc8afc8450fe9457612c81bca2b71d0c2508572a2b303bc26d515784ca031c07486730f721ffa8aac7550b1d454e0be835ca2a303ac26d84730d29453e074914aa29b011c06c514b881a44840865149a24e451e87486929043079c2c64815902a20828a2c765103b2074486514383aa1d0c1d35141849609640df513f82fa0d7a89ec2b905c944ee16583c4a12342440ff51398f76103289bc53f002e11a289ac1dd0b1944ce3108468a263073c2ce873d0ae544be434890aa1871cfc48886730576236c422886121860b92896c73f0eca0904480912b908a0b92894c1e70eaa1632408c15103f91a5e40888be8d231a5c3c38690a24f099c892c7c10819448e3b2878d0d2544863fe8872a22b103416e884110e144164708694a2071d242c650e990ea239a86cc0cf05b9430e11c83a6a16319dc17350af8fb621f2853c73d0ae1428e8598764a11b09640e2508580b6017413050838fba2092836c24511991ffe08686930ffe239a834c5f5222940f622c8552a06303ac0874919851243a248bc04720d9245623990d89227107c85349118f7242c2482c5bd2209240e2db910291ff00cc86148fd8e8e421247bc3f5215d23ce20f90a291c716dc84648c3884240c2145c27f051523060209068917b00f48414877850e40f2186c2830619103e1fa840e85cb0fec17244b3884612ca22ac26d2031113e210844e87f3108422a434b87f20d2a14bc281052d0a4e1408292852b0a0414a429185020a42173c3fb05cd0b861fd82e0895f108c25743a387ee0e8a171c3fb05c50c4e1418312861f0a0c187440b87ea102a204c3f50811101e1fa8406886f107c21b443b883e10ea283c4250a0d1146210845088a7108422944578842115a281c4250a05142e212850a8a0b109428245738b6e15ca26cc5bb09b1207e43b881e90eb21dc43a486790ee219a426c8771099204643b88108fff21dc3ff42459186091240dc8c31035226e461889a9147230c4514869918622f23fec8c30ff9203e461880e801721a4005483190d220c23f9c8690fe51fbe43487ee8fbb23043ee48ad918222b2470c8e311c1212647188489083238c42048b391ee22ca476c905120522de48288b6912f241444b4863920a218a41fc905107d232648888c88fc324443f0489d92222272430c91110c1236646c88ec90bb236442e488f91e6223a3f8c8f30fe1216e47f885a904f23f441347d191fa1f42453c8fd114d1e5e48a8796921f24643cb48cd922e1e5a465c9130f2d232648787968b9b232c2e648c791921732462c8c70b99209e46285cc904b23342e64245904a0912411c8230489207e41382448fc3207c122400b8fc2002a3eec7dd00151f663ec800a8fab1f5400547d18fa2002a88fc04b20510e861fb83a0874b0fdc1d243a787ee0e9a2b8c5b70ae114ce2dc85328a6b16e429a45378b7214da26dc5bb09b512b621184ac8963108c25844ab884612aa284c4250a1143f61ff90fc888b109c22250498b7a412286ec3fd21b940162139004a1eb0a1c87a50df87fe437a876c42d21d9434e1c490d2a13f10ac84f50a188564282854c6bf2151422e215908aa0b7107c82d507380c241ca849c42b212542062109080888f0124223422f884e08ba827c427209d40fe2fe903ea037169c80d511d8096110217bc40305ed13a62e084e8858f0a1c16342cb850e0b2a164c2870591161e2de8586887f109c21f44c38856130a25ec42b097912ee21584ba86b710041ad435f88020d7a1b0c40106c1)) (q (ReplayFast.packedGroup 6 0xa2c414882f105a20ac811887f11b21f5c5ae8ca316de014423a8297259e0a52680c2690f7a4612651c047146a182c3128ca30872432c94381b302d6087c95a4b6f96fa2e545b7851f0da12d765dc8bd116ba2ea2651c46f0c4a340469e8707250e489c6514d3da0ce348e28f8d229a03340469e922780c24aaa833c6d11aa92d7628f88e38e0e1b4234bcce1249a0ffc200869717ee2e64471851f18221ad418f8011003e0c94678906716b933c651a8625051a01bc15b48e3807e107c4718b5d19db33c447f48e387fe100402088e318221ad418f801f20cd238e9268bf70d4e010401f828b105e20b443f88d908721b44236846f0e0e2fbc5fd8be3023e01840dd809e8d2f338401f841f146a182c926828107fe10041458829105e20b434f887f11b2489c295905b11fe10e4236846f253e1a5c5be8ced1a2a010408f8061013e06340dd8157194e04ac383831f0d4a1b4234bc8a702621a9c82c8157104e141c28486d10da6098c0b984a50e7a166c47187070d2e067294fc8a7146a0a045dc8b59176204c43538061104e141c284852d094a119426e8bb6a44f00fc145882f10fe1a7c20f924d07fe100494f8bb917a204c429086b511fe10e40ab831f16b211b40c680110032489a94fc03f146a0a2c926929f257a34a4008801f064a329c8338b7d00a211d495052d583d64b5294fc82f0d3e0ffc20081310a4205640f5929f063e4b56008801f024a0362969c11f17294b460929230a59f20ac3eb882f0fda01ec03e863701d209a40b883690dd204341a488570ff14b362b684b0a59711cc95152c980f6435c31a44af814612ba963c6090c694b1602f92a8a2c71acc86d4c7d99760cac63e4c599162458c21b4a3598b20a9c51a4ad195220da456852c38bc20b3a960c7210ca94afe09892bd87fe1004926831f0d6a34a295dc21f01b14ae60198439214a01ea95bc033110221ec3f787d700fa0da486552b59aaa14946a1529987fe1004201928185924a041634c378fda4a8a51aca352532307e61b85f30be2307a61bccdd0bf230da94cd29918b14ace1688c72a5630cf4957833698cf0b4463352af87fe1004956c13d063d4aae08f92a9808606cc24b809ea097412c0cd52a78d1a18d2952c5750a1d394e2958e52a46700fc91988b0a547014c03e4b6f972a1c1c5b752a18076064c90b5187a30e18ca919c82b0fae48ca8d3d1a711614a7e35a8d54a5334a646a6529d815e0b3a94cd299054a2e3a94cd28b19f630f4018860908e6014c94c87d307f214b4145882f10561fb43eb807d0c6e063438085631a6d4a66018882905154a461ff84031a63199c05d82ce99e32204617c831051528d662c928b0802100c51a85cf0bda17442e985fd0bfe0a8402780170032017c5c792991aaa0ffc200831f192e33c461784891a6130be354828308da0ffc20182cf185e4a4463a4c2f905230bc94dc03105154a46304842125214a6662c8a35080610042e782a1001a40ba948c7d3104e230c32e84d3097e342a636d1870c692e060068850946b28d462c926d054a2e0251acc6d18b21e8420087af07fa01bc936843f09164a4488f8bfb05461cd46558193144a285c1b38a34a52f28d456dcadb15494a560089028a527176425f4adb86ca0da456d529184b6093488f81be98db31b462c51898be64624145523f910a1f52678c48919e1321e097923e98db4a2c1ff8401080640a421f800d001e0044015804b008a012415085d90bb6180c1678489177a33c46368bd305a62f6a636cc6d084202846438b80a51f22b44174c8788da321c617c489185d321e02983ff08020c7c13f928d0fa61f441fc8131025e14b486d8c86a51b1f94065807a8fbb1f74417528b8802100c944c62100d60a82943ccab1a7a1c1c69852858076064c91f52838c9a1cb2940c5d9002e0a8293fc09f24fb005c06c527b824a0c128b2c03f0bf2459421d5279906222c293bd1ab03f949d63808568a4e71a8427952718bfa447a227c609089d49be2ba908aa4db122421f526b8a7249a60308468a4cf02a432e84b0a4cb14e42b05263891a1112930c22307fe0ff492fc77707e149762ba85a8a49307ac924525b8bfe401292cc7fd021d495e245843ea4ab15d42d552538d661b92928c48f249f17f421f524d87fe1004925c1490d7e0c7a924c75707e140fe025903ea48f100c1fe92458d420c12487c84d121d490e1ff8403248144460ab91110da1488e91188b0a48302bc163523f82ae414c145523d88e6182402983f8a47717fc2225239807648de0ab9235a0a622c2919c46f0c12432a918c40307fa0c12917c53921c148b629c84832457185423452298bfe12442225227824e027a911c6d111b220b2249c4932445489635486d0a44717f422252218d6643b290fc3f70e7e232290ec7c1229709b48a546b98d7a1ae290dc73f0ec94636077918ca43300c42fb921780fa485683e88b0a427079c3aa858a81e303c40798028811b07640eb808d010600a20e5d121081d031606281cb03fd0e9639f83a4a42305cc3738534a41f0c1c361833aa41b17e421c514587a64512905d01f00520c5c1ae52098ce21a4a844c0af050e4222903c36902e21ba41a55205a19a0a1c2c780b703c20b342f18028a40706242aa52018dce1c328ffc1d704493f5e86290bf1fad050e0a3814304c1) (ReplayFast.packedGroup 6 0xafc13185a503fe29d234bca35068229ca2e5d139073f1f8443542bd825e17e401f85210a4e14ac5dc8bc3177a2f4435982bd065e2ea215eca35068222c44149023109e220c188830d0b9617241498297057a013c028805916b22ec4242853908ca143c269856b0aea12cc5db42b587fe0ff41cf82b517ba149c2958c8f0d2e326a15ac39f056a149c60542b5873e205c5c38bdb1a8614ac290812f102e17e401f841f146a0a0411188b1105249846a98d2906720ad45ca80510fa202a492a8d1097b7301c600926118222fec28f8bf70bf200fc51a88b117c620a42e386030c1e220c5f784830a72118c23484d3003214442b5857517e602a42594b87970e2f6c6008c6184462a325f1c5f9007e107c51a82810d52147c4588bf71052209c32b865d24de2fca5edca350c1617e401f852518220cbc5f18341116220a4811884f05260a5c00282bb06192e1e2fc803f025e149c29588b1105220bc811869f151a07ac11181531a9234b40c6832f146a182c6588cf106822e1c14b8041009e016467b811d090a027a5b4c26723592a3609280dc902f490c1ff83fd17b6149c2958c7118f61a5e111925e873f490c2fc803f083e0e7c6308bdb025e205c64388b1031a20bc34f887f02b210e447f81eb08da1a5c5b44817a48631846398817151a318a5b5c3ff07fa20bc416869f11b2056492486d2951b490c1588c72902f04bc2fc803f116220bc34f82b302ae064c5b4439f873e2a3440b8c9308060ff4350927a902f17e401f841f116220bc43f843911fe11b42378b6b1912320c020811f00c2027c0dd8338873f2a342fc803f083e302c097839f190e22c40c68829105e20b4427869f10fe23640ac8439087623fc0f5826308da205c35486d30da20c4c2d287b72289205e5ca92d316dd0e7e5468c0b078e0d1c6a98a8d102d07fe188831306820e7c0ff91ab11ed205e51a8a7306820ac465d43478bf200fc51a88b10d5204bc414882f105a213c34f887f11b20c4418988bd02ae10ec36986d106820d1c1cf82630b4a1edc0ff871111ea205a5bec5f916f92a3651a8c9714e60d041978cb694e70ffc2008403151a0aec5394c9da46a056263ec1370d5a1422633ccc3179630f4168924318e92e2e23a807c91f721d447d4b578e1a23ec43a840e814b1efc20740558502029402a800a969b17442f086e48fc71f8c4404a9985262a562e483108d2f047c5b746518022007c83c40a7814e30f22b9c47f0ca90fce0f59058814f029c2fc8ce0814f49341ff84010d2e19441f9803f0ae62a645dc8b99026214840538bd10d6a0c9418f8ba900220064458882f0d3e21fc0ab8439031a064c236809f16b1029e1f986510d2e15cc54c8b99249a2ee42908131169a00fc35388b1014e20bc416869f11b22a5254cd24d18162a6468f8c670a4204c45ab803f1162029c417869f10fe055c0ac8439031a064c0f5846d16de2e2a633d24d1a3e1484098803f07fe10046a986b5064a0c7c6598011003222c4417869f10fe055c21c818d032611b404f8b8a96fb22044188b73807e22c254cd24d16e6148468a849515312dce01f924d05622dcc458882f0d3e21fc21c846d01ba07ac82c815b194e06340c98b7d17d301045e2c09f175b005c06d4b73807e2dcc458882f0d3e05640f580dc96df010493f4b538022007c06c4a91863e23e600f801101b515ce3288573024a2e622b9ca350ae6040c1f9803f0d2e4934458882f105a1a7c3f688d9152223e45a98b6f0a4204745be4b6f946a00fc08188b1105e1fb4548869f16dd2dce09592be96df00fc08e924d07fe10045be8b9502621ad40ac92d5063d2d4e926852b023a2df409886a7152b055c368840107fa0da41b58a9491f328d401f8103116220bc3f68a91178a0acc5ac457387e600fc3288697249a04945a68bb917322ea4053832517a10fce3288697249a33745a98bad19a22fa401d924716e62dbc053c8b10d4e148c0988425146a0a041f98829105e20b4453869f11b2141c284905902ae1b4436986e702e61cf42ce81cf04c61edc388904d11f2014443482450fa2029c2b94b6f820600ec5d68b6f14692dce081803b146a339c1928c9d16df22c441787ed152204745b94a9180a2064c03b46518d2e4abc2f083270ca22eb465f8a9118cd194601f865116bb49e44784651807e4abc2e986a50bb60cac9268651178a2ee45e8851f0da222c4380882f10fe461421c46518ca20acc6a64a9187fe100c94e465186464abc2e986a50bb604f4195924d0ca22a446918a35152231f4028803f116220bc3f680471aa634a428c8d49043e05ac0c6807700fa040c2368a998d4213ea548c03f116220bc43f84390da211b46a990670c9e049427d46518e0200fc2008323255e174c2ed832b249a28d41fe88b1105220bc81187ed10fe2dbc3069227230a10e45ae8c7d00a201ec03e826906d20dac1488a9101d2194454c87bd0ffd489e51a828d056d46162368d3ca0cf11b48334b6f807e22c4417887f0fda20a48118323255e174c2ed8b6f08da1c04833ca35051a0adc69ec6a10ca92dbe09e832b249a28d421c8b5d16de31f4651c05100f931f65be851f17292dbe0238a35031a0da40b58297043e01445c3851916f92d76191924d060e31f428f8ca68d2f49341838a350c16338401f869706564abc09e86a50646))) (q (q (ReplayFast.packedGroup 6 0x496c12782570b7a446c5fb48b980b2183c22948678b82122409284f48fb31f6c3ec43138b7e0c4a40fc5bf0b7a144487380190bb642aa355c4f5060613ca189c4890ac1015635488090bea107c45e812f0da61b4413181cf0d560c4c188859d0ae20f4c0b888b9117e215c433881f240e01548be4ca78f4e1e7c2de85a90b56088c3bd4c9ba1e21c9424490fa992f012c8204c93898e10ea5cccb991101323e11085aa8a6316f42e080bb0cce130a26bc5bd0b551356298852f09ae13548364c8987de1dea643c5bd0b8212f425d800f0ba240a25f7c5bf0b7a2fba641c4cb087531ee1ae835f063231ce14f85ea98e303bc8c54c638f4e1e7c110911b0ef530ee0b285aa8fe3087c06e47e98fe21fa2617d10510e1304623a847319b233d4603c46508c600342e78850980316fc2de8bf297f71acc8734bf7844a16aa5f9c13f0a212fbe21690a8976b09a48d14ba1976a442c5d04be380c211925eec6e702e61efc1b5840f10de203445988f5033a14dc239871097a31d540f383c2977b1eec39e91768d571aac39f8312976f01ac8994bb187ca437a5d4c7c90e691cde3e28736974f0e041af48efa37218d2456c14321b5215602c8294900b028c26492cc90070b4c6c648018c2a119a2e6c8ad10a90ad627e8591056910f63a48586856b161c2b684c9161d055e33384c080170124022804b0bfe10f42fe800b001a003c01581570a4638fc006800f0056055c2918ee5001a003c01581570a4617442f681310056003c16b82d31f263ce4166839b07523d2c35682b50625055e0ab8e98894b15a412087c90f69055e0ab8d76831f06e40d4826082af17442f685cf1b9e055c0c7444d8b5207742d943f38b5216cc1a5c1dd0b1d09062b486f10ac1063e7248e7d253612fc41484d30fa607b426e8e7682af10940518e9d1c921a9c13f929b1052213c0c785c70cba39540ab8e59026e0c4c3e8839b00a20b3c1748e5082af3a74724929b10561f5c41688d90a363a5474786a71d3a303c605824102ae2f0c3198e770d1a119c234854109ca16a427d85b304e246c20abc7071cc20c840ab42419d3a1d5c36687010e0e39841c68568831f4a6c41488830a363a5413f86a70146109441386091cee119c26984b30ad6063c0abc2d71cc9002e015800f001a2e9c0058d7702ae373a0f7c60b00a20a520abc5d10bda173c2128e9d1c921a9c13f81571cee11cc0298aed251a18243e9882703da128c26984bf1cf9055e353846708d2134c296828b03de20a473e88a702ae13020f7c0a30d4e0a2c414882d1106229c46c82410a0613242b581ee84831a9c256856b0ada07be74a85a90eae1b4a0c7c5a907de16aa0abc56b0a05002e2e885ed0b9e00ac007800d176e055c6c08d6b001630bc457400b84fe1a9c09884250a0e1424296856b08d213046d68daf0c12028c2b68dbb001636fc2268aed094a173440283f30b55055e35381310bda173c4008803031e22c4414882f105a229c34f88d90a0e142482c81570da61b44296856b03d607d40c687570e0215942d88ff0831f17b40c741ed8c1211cc0298452831f1a9c0988425187e30ec7528bbd06220c4c5d488ef0da61b443db873f0e021c0c5d888af101241640ab81f303de07b40fa818f0eca241c4858857048a090402a870706952ea635381310d3e22b40ab850717523b6a5dec6a710aa213c45688e90da21c045d848038b9e17b440186a702622f4447488ef114e1a7c283905902ae14b40f98bbd032611a42398ea706423aba5e8c5cf0bda200c35381310da21c043838bb1115e202482c815703e606345e8832117b715a47b64bd18ad23ac25dec0cf15d92ec635381310a0e14b42af8eda90071a9c09888b1105220bc41688a70d3e2364283905902ae1b4429680cf031a1c042348aed0aca11cc7e248018d4e04c45d881571002200c40288a70fce20b4283828b0a5a11a49658dd4976338d40c686a702622ec445388e924ea1b425dbc5ed00562edc5de8d6c978718242398636977b04c46ee92851c2222c4417869f02ae063471b8bb9871e15a25dbc1310bda3b946e292851eea2edc7a58ee506420b5c7c94bb7826200ac3568c87116206344148ff9114e2ec6283852d0ac12ea6296818d0ac12e9e74c90011fea17442f685cf00563b8c6e18e3d174e1a9c098802b001e003428385090a5a15ac23484c11f963f6c02980a300152e9e93c88ae801709fc3538131084a1f44005880111d222bc0ab86d10a0e06345ca4ba3915e2e664048156972b14b43808564970f1e8c3cd8b6b8dc61dea5acc6fd24052a6600b84be94eb00dc0188d6294e742bc21d42b5856a22c241ad02d1055205e35986978aea43b21a3c5f916e50afe3df840b11f61c320ffc1ff19c10af62fb86a911620c4415ac84f10510a4e15a8829116217142e18311106a0a4a15ad023109e2a620ffcc67187a029c51a803f0bf20ad45d38b99025e07fc5d182bd17520d0445888292046213c18885c90d4a1ab414b8bb9009e014402c8b5917622ef41ff8403090a14e423490db0bb2007c16742bd857a14ac15f42bd857a0afe1978bd0857b029c5d3812f0bf200fc3548b6b116107fe09785f9007e107c1e38a350502100c1fe82bd0d2e2ea41978bd10d520d1c3058c87116220a4417882d109e209c34f887f11b20c4c0ac843b0da6) (ReplayFast.packedGroup 6 0x33945fd803b0be616fc290846f1a322dfc15a88b10e4a20bc2b187ed20f510861548bfb084a17cc02b85bf08a6148468c92330e021082229c425007617cc0a78cd9116212a43808452895320ac3eb85f309b2170431b863308da1a3466e44538b7e10862b1809d0abd0aa6212803b029e053402b84d90b7e16f42e08453189633a42918cd5085a42a428890e70256007c35285e10986333c2108b7705520ce2229c425007617cc0a7814d00ae13642df85bd0b8214ac87b8d3f0a22439c095801f0d4a17842618d1324661c042b1855f084202745cb44218be609fc2108053116220a43e987d1104e12a40f64425829e1094611852b188910962128bfb18590ad6654814d16fe43c415a4425829e148461142b5a1d6064c3808914829f015c21285d321ce17fc15a8ca723f2053a212d26300ae16fc2de9005029e4a54288414f829a053c5bf8523172e326c5c2414f829a3564643814f185a148c6228c9b1865053e0298473084217cc0a792152545053e2f9827f09b206340a788b1105220ac3e887d70c6e1c048758d0701462f0215ac2b51a96148c68e42b58a52147469541758f3e16fc3d690f10fb5015e02b85bf0b820ad202bc057181e05d4600889082eb189402b80090eba19643ef80310be609fc26c842502ea317c3538453189a145c41390768a2f195c2b7887719d5114e2df85c108a505d62128057181e145c88d81748a2f015c28b86590fbe00c46764797824a411a0bac5bf0b8205d228bc62500121d7460785bf0b7a170460088910a2e442c3cb8ccb0a32232c67c47978c4a00243ae8c0f180222442e085bf0a2e442c88d8c5f0a36329c67c45178c4a303c6008891189a145c62f851f19e2312c23c81348a2f18946078c01112200243ae80470b7a145c62585191196315228bcc4d0bfe214423c8cf080af16fc2e08cf10a2e1e5c44885230a42147462f87e92216312c23c85ff00ad1fa6665828319f11e5e2df85bd0a22439c00c85db215633fa28bc51719e219643ef92850fd20a8c3cb4517826204bc28b88910d7e22d23f4cc4d085219643ef80310be622c441587d7105a2364417887f0b7e4a1491b8797031a1fa423685670e021c9462f8b350da11fa626c85bf087218dc625870108f2159a32cc6590fd12d3e63688b08a2f16fc2de812b0262145c44846598902196259ac5bf0b7a1a9c3548891215222d243bc65d10ee31aa587c03b11612c2629186d091a3148464948b58b7e170445a48cd829a326a314c5c3234e170c2e486292445232e10f85aa916b32148858c46912316fc2e08c4f221633ba412c5bf029a43c42b148058b7e15823f4c2a518991f7e2df85c116f6442c5b347db8e5e158a3cbc5bf0b8232948858c488ebb16fc2e08ba08eb3408c3f24705807e469a381c0510c6e20cc14a46cb815e0b2a32dc72509a919662df85c117c5181e3f788888c0b00c402892168adf16f42e080b1098514c609284f689af087c26b40098012310226cc5bf0b82182c30484d880130024298856e8b6b0c1415182f68adf0b4c63c453388ea23ca26cccff08a7442c62e40098012303c2298cc705ae3102253c475256d114e2de8c8e8847049c27a42b5982a442c61342838b7a2fdc3bb85a880af2e0423240099aa232c40048c0517ea0ad46098c0517da015c6098c0517da149426485bd161d015e26c85250bde00e4641887d11b221e43e98423169e16fc2da85bd0ada15bc5fc842d21522f8414186a9244a1c0c38288270cb2129c46688b50c0a14cc29a846f00ae114a302c5bf0b822c9226cc5bf0b82182c3048bd922162fc215acbff099216fc2de85c1056a2fe42b6848909b22fc458a8b0908962bba26cc5bf0b82301a15ac5bf0b7a439c28885d30022410209ac79f0b7e1eb487d8cbb0ac100266a38cb1001204d46008cbf1a7e1e9c68c851b056913560da90ea826b32fc68340099802349c6a38cb119ce04d400441f1a38e136209ac4cb0a322c42004cc011aa216fc6678ce919aa17bc353851b0c0a1c043838ca1036a159c24b81f1001204d461140098ada108c40288910fbe1f6c41280090a1107c62df85c10c1618240bacc4b2216332a09ac5b516a219646a887030e0a196c3cb88e10b8e00dc236851b0d4e17bc5bb813511521f5c3498634826b19642da865b119a22d4236856d0992028c2de85c10a0614240028175026a14dc0f884d5164d07c60f881070fd20342302cce91802335428d86a71aa217bc5a885b5166a308c13f86050b8e1b4446888ea8c0b146c2b686a70bde108c40288910fbe23643ed88250d96140c28486050c0e18243ac875d02ea232a59acce91802335428d856d1aa2028c3cf87ad08da2cd43978d03199611cc5bb82a918960a0402c8323190233dc01b8c229a07300466a80a30b7e170488584651896013c030828116ee00b467b8323190133de2118c7d026e1f62673cce719b12cd62de8b3499cf32c46a38d510be200e46738c83110220c41458c3299e316fc2e08c53221633d2673c5251a7d317e2df85c118be442c6814cdd824e13e265fc79f0f5a122418990fb197706d43974cb19962446c6a38d0f0f4e339465d8cbe99a316f42cb8b18997f2fec6934cbb8a320ad2659c2e90541326e9148c9b062532c65fa8c0517f62fe42b684c90b7a2c6263ec56d18f91fa63f4807a97ef)) (q (ReplayFast.packedGroup 6 0x372e72280371b954c563db8aea88171f042055313807e00ec73445e58bbe179434553118f7e102a987c13f02d54c362638e6ea6171efc57348fb8f7e23ea984c0f300d94c1e03392e69df3014c0288ef8a4172fdc9054d999f123de423a8d98a51b17ec94653058c32118a97bc5cf25ed006e00d8017001a0a7480f806ca60701ac6025301945e0dac5824785a4c21e1297fc7bf25e94bf63058ef8a5f7289c1318a52a18f431c30c849ca5f31b1c7d952f78ba21a2a97ac7bb16954bce2f490daa5e316942ce8b18a56f177495b52e78f661e943d8879d25cd4bbe05680ab04c141ae3d987b125ae481c83552ed80ca119a975c66105954ba605b8260a5cf439415052e58a4223fa967d01d259e00a2971c31517624b86128835ca35b21848d652df801a005c06f4d6788ea359a96ec04701be4b6e00f816aa5b31efc96ac36b25a9344600b84668e1f344438752d78cc20b2296ac3d502a2168411b52d3819e38d2689c3e3063a344a967c15f037947261bc91c8a59b176c2f0868a846f098c11b840a91ef054413583d90b4623dc11bc86f10e6203440d8236a59705c4374904a9017202c90851af863a46ba94ac1db252933461df8cd107814afe0f182ca903b168c40e52bd88fa155295bc5e30d154a563d283e323e24a5411252b583b60f8c18a83c0a53f0a14144835aa52b19843654237846e066a644c7a50f3a3222946c6110ca92cd63428b34a50f0c741e052858f6e1b1c386527f802a008c06f527986ee0a6493c4d1d8c5e347293ec04702d549ee0bf80970732156c86a527986320d6a93ac79d0f560e3c36c872ea4c310b4214854ca4bf0a2421686bf0bd5493610680dea4930c641ae4d1d86ce3472389c6eb02ee1e943d588b310ae1c4a8e4c31922a507563a181d50ae11e1681085528e2714d48e484fd060e1b02387c7130f0a1c3a91bc00d054148d60678658a46707741135225879a1cfc911c6c70ec5485e0808260a42b0f9c3bd520781660b2a901d0db0b1d47be64e889f194d473e2c782510aa922860778177114120763b1881d03f9228622586eb1141471e09884a8a29f1edc363914ea38b167c8e1c43109a146e60a882009adb0e3c6b651b18b4e44d28d6c783074d412e825870ca34f0ea4164436183120d828d1c053247a181e303807a9143228426d518f84e22e828c2c3770679460e21885a11c393e561288360989705c462547d58fce1f526d5cf951b5545f690a8076a2ef18248c4515b807e10ea695c0531a564b1a8a8c6e906d21c428a7c59f0ed1451622c868aa01f403c70751398c1e115a899c1e703be1452882c03f006e388287bc855106b20d445850f183120d7a873cf371e4a11bc79350d3806200dc6b550c39c7a35ac2398e24a157370c7da84711f9542a61f3877c90ab183c42a50a59fb638f42638fb4916f22dc436507b839e470c8e950779b763eac2388fc484070ea419c4201840208c41014b6b8f4a1e745b54237846e07f2836cee31b0211d475f50679ee2365c23a8f589bab02b46ea504d808a027a820cebf1bb6131c765501b80ba1552758c1e707893abe7658ebf098a3b7a752d0a5010136e60288d149067182c0f788330c6923ee20588fb0e2136ae6dc8dab1b453966034854108d13846006927c9bab082c06b4cf9801e33e26b6c79d0f561b84324872e9aa700bc6bd4d4b88e63b1a6a4c22301b934b623984751f2d34ae86b807a9a531c1c7fc4d1f85320d7a68ec6e90e2134560198d14890f121c03088009a2b01ec85288f29a27076c1e04d1191ea237a683c87f0a65340e17a868a99ff02bc06d4cf9802e027a67bcfb91fba131c71f4cf1878647c40f180de8eb300cc23a805103de1d6403d4cef8082036a676c4df212533ae030846691df23bc21b47e38fc610da673c12f0add337600b82ca99a302dc1654ccf85ea0b22663c1d7029522b65fd88ac91c717bc4714629807e18a2468c03d11a132fe2f8923299770f448614cb184da453a649c0391925145e2f885168e6f0ffc39b4c838072320a653c0ef231d32760ea915a993709b48c04c5d8bf231725fbc18517ed325e1ea9126991f16846684ba782fa2e9a53ac03f14e932161f491ee98f3099c89c48ff883e23fa636c7c721a531ae2de901a98bb00fc21b45338be214ca62ac5750981313e2f88b72989b1bf48e746138c22184c3da4c4b8dd20d22624c01f0022048c10c80d8988f07742c54c158bba175432a4c1380d21192603c2510492089a602c61908cd2fe6032826097ef0a741af4bf584e203cc1304be1825e12a25ecc323064208a25d0c5c101ea09825cbc26b03352e0614284290c4242525bdca8701d228125b3c6670176169c2604b518ce203ac43988710ffa228c4709151021d2cd634085ea919b1ee434948cb8d6a1b9245ac0b90afa130243bc0af05991fa63ce87a50ef11f7e2de91c48fb709cc20d475d8722070232cc267230518de1b38365147d15be35483108a2f11bc88c414f829e34ea261c5c1024a13e2212c1312471053e0a7842519c912a601d8c9c88a708748234425919a17fc64b8c0e88430ea4163414f80ae11bc2f88421029e00f421c8881106222c4620442188de17c42df8c0f188200fc4589233105e1c043f68563031a06cc9518b92856b02bc17482c68553496c653414f855210940a780570842) (q (ReplayFast.packedGroup 6 0x1e7432c92b7019a09d404b838d09e603843be8779066606f40e1931f0bcb125415b40e185f60c0c32c92b7019a025c09292f705fe16ac38992d701c207f65298ab515ae29dc15d932881c30c0c17d92b70bca025c1c684f304ea4b5c07084890b561644335933d03fa05f44828267149a3052482ca6d14862914525836705763c6a0fec591012e0e3408c827506061ecc3d887ab037a0984482814d02ce07242be920b218a099c60a81fd23564492862ca6114da29141b3900e81c343142f292f7256e07140e1817b02ce447c863912f0c22038260acb1b019e3052862c559212d1c4e3d2879d07ca4cb43bd46598f4a1e7432c8275012e0e34389877d0ef20ccc2768b568e2713b43894c15968e2b1c3df81cd16d123ee13388fa8e270bec38992d70cb20e3404b827501ea049426f84e3238243142168c14a29325a44ed914912b130563d285ab182a163c2af8806a38302f40f285aaa18b0e343d285ab16ae057c0b38c150abe201c0e2858f25e6407260ac7b3115615e48e74b57837a070c0bf855e8e271a041f28b5716d64bac01187128cb30c0c17f80cd085610a421385d524fe049c2768c15218a3f5c32c8ad6a18b13b42148c15084e10ac216899f268a36aa5abc7a50f3a0f945e885ab0ef92ab65268ac6951f29ac526c7c116ae1a4a32cc569087e36ac99840cd824e033211bc3692595033618182fb05fe19642368a4d078e0f941f791c10eee0cbc19980cd14a62b5c57085a11031033633587ab155a21c447080cd22122a3c53540cd8f562ab4439881b019a08dc86292351b7e3dbc74a8193141d47061f783e5078e0bec17f87a50f3a1de42c891c110334bec55a8a5315ae29dc5138ae1039a033c15d81fb10320b6a8e0c2ff05f60c0c23687ab155a21c447080cd25aa19ac88450c594962b0c96c8a1e846f29845198b1102a208da526c65906060bec17f87a50f3a19ac3bd8a4d04e2423c94a92d709da43148e08ae5156a2b7c56b8a7709420aec79451c1a3822d0c5958ac9163a12841e48f84a383470488488db11ce218443a924904d60dac9a551c196822b1c5429325238247a294ad29506564782526c7a50f3a1dec5b5877d06060bec17f85ab265a29340928ad714a6033c70b8f21879e2ad2526c2fb06061e943ce877b16d61df42d5932d0cb211b417f8a4d01992d5e4738875224a325c99d4a719c2e3c841698eb2949b049499382fb06061e943ce877b16d61df42d5932d25ae1b0c3358a4d06ee4cfa526ca4d16ae2a8a526d35926ae4cfa066c66b0f5629c4526886b10da21c4422883f11c203329accb57154e4b6450c532d8db61ecc3d287b10f3a1eac5e8932d03ce2ec414392eb0cc20c9459a80170d164b9c30982b6a6af0ddc5ab8a44a5ab1efc58d8b37147a4b545355353879e2aca9a7c1430a211966092830305f6196498184f2a6634d3c5825303a6060f941f792d714be2bc49989329819e37e2981c6850d021e943ce877b16d61b6c4ce85ea8cb30c0c3d2879d0cb21df43bc86e30db64a341978569087e0adc6d58285166a4c0a32cc3030cb213ca992ca85158e2ca4969c2bb18e11966092830305fe37cc32c856914a64b4c56b4df387de2dac992856909c610fc6d54659824a0c0c17d82ff0cd61eac32c862505624c941e383e5155a4b5c438932911c21efc34a8df28cb30bfc17d8303024a164433587ab26a610fc8178b6b001e0f1c1f292eb155a21c447093290f7e19641bb8df326ab18bc34a53538ad2138c6d5535184d625029a7cafb14be2bc496c8a2e955b4c9c53887bf081918de31b8aad06d628629a6ce830a3e39aa6dcc5f91b714d2e3e0840e942f0d9c1b58a16a68b4d142b15349963610c459b534795560d9451e5345a39e16aa9a1c13d02d54d063ce87ab071e20f2711c4711c45347614282b68e270f9468e934105122cd21d0c66b11be236c389884510c20b8c1a083a0a6830f9418e8d1ca67f1efc6f9869311ce21d4207840d06d60f545074df3963629ac51e8a85158e033c1b582bb1be54cf61ea933b8792292a99cc79d0f5620f636f872e819b2a1c5a38a6d15921f0434782bb107a0b8c16c80cd266f182c8c453358dbe1cc2999c7c10d1e4a7e874912496af1efc38086e90c6e2d5a924ca13147647a450f4c7b86ee4a7c63d4c7386ee4a7c0c490f1249231ca998ca7905762aea68ed0fd257e437a11bc7bf1a3a0dac11b532f85a63b5a996c37725c529c69938a7106c62ab49718a4d224a2d1a994c87111c22d1c884c7c10d2529c6203840f0f8229c268ec81b143e4424507465990e6206c43788f50cb24ca40678d1d26572afc15d8a7a9a3b21b441f886f11ea1efc1ea82db019e2bc45518d1d16352a3e59b85a1163519663df93290cb22a3c55d8d1d158d4ca63df8a4514be34745354a7187aa29c2993c26b04ce283a2b8c73d039e16742b853258f4a1e74946877a955b18dc55651458c324512897c25104b202f480e50c58cbe137c25d50bf8b4a27f27ebd0c51fae42fc2658f9a993b1eec1e68c9d225e486a991c059052d20462d18810a62b1efc98a530781d603a453f51178f661ec4983911705414c860a48514a5db4bb42aa531f82fa4c1a98ec16521c54b8618a92e1078123ee374836711f544e602c9138a637010404f531988c201b28e7c7a50f56473a98bc46f258d) (ReplayFast.packedGroup 6 0x1f241c18734a79f1bcc1ae53cda33e08929e5c09d03854f267928ebf05a63882243c4dd090d4f1e08e931a9fc33a3c7d585211fc14f16135826d13cd228633b88a0a78702c48385149815e41c25aec5f716ba45229e0c0af043a04948a645098262148c353850892071654481482381d2208a9dfc3e121bd4ef6378854ca7430e2c9d053bb88061a1c3da53ad8c2a118a0f2c1e5275906fe0bf826f037d24364868760a77311e49d953b78e9a17ac25a858ca50b23d494253b583ce1d541e04397872e09dc20d490d921a21d420653479a4a1484671503d8de2155c81e51bfa68e2b9a2ebc5d70bd21b92408c5a3237e20429d9c5ff087d4ec62fd86e4a75f0e1c8eb53ad83c200a29d5c391038545fe422917e810302042f553a987d60e1c20d53a784b215529d2c2530b1d4e8e3a4858ea2ab079c8aa53a187d6106a3a6c74d0ea217aa857c5f5215d4e7e009802502d54b6e00792daa73b0c0c06e539b8a4a34ba9ccc039095a222c21b526b890a49aa054c5bb0b6e02a432e84b2a72f292c6455395803205aa23dc47b205d4e4e02181b3013d418e83184b2a72302c402380daa71f02c406d44ad8b7616dc25650af8a3e10e4857938d8b6e16e43538502889f16ec2dc844e895b028c256538ba15e4e262db85b9026214129c3c13f00514356029845086231ab4188408381064352253c60b00a221e4253902323b10b9e07782e6a70b100437987b482af02ec0ab537f80d64dfa9c1c3ef0efd4e06378872ea013004c01080da847b40241504109847a04229bfc62108cd47561d891d4a6fb3a5473784c51cf94dee35d86b70f693ade28d8eb6a6f3147c7685017a02e0e9a9bbc6b10d5e1ed29bac26d26e70f5c206537182c205a407d50b184da0f242064caf81de42c2655ccaf195609829b7c6ef0dda17aa9b6c40f047a21bc4068646a6d71f2c1c591d6839709b40e55369870a44fa9b3c64d1751072e0e5810ea42305cc37387bf081e21bc40688b311ea2e5c90885230e19475e1f487da8c8f09a48eb463f8c7e191a9b2c4b709d14d8e15987328c8f191c84a47918f861de234ac7910d29020601084c080ff02fc0ff40018102000403f536187c647c29afc463260a4d7630e87b4a6b7184c32a4dc19b82089a9acc74323c93fae28c85251fd54d5e14282f6a6ab433417b51538546454a387c62f0e1e4d12808c38120214d26136840ca68b1ef49aa534185764bda173c677231a451c173490f8b760fec33b890f05cd4cfe47a87f8a67b072c086533b83b60f8c114533182fa06f2996c03b1162414c0a9532985660ac40de51e78a3a3e822efc2850bbe175c8f353278bb6195274dce9b1f6d4c9633891e882b719c40ad521d81d64872990c73f23c94c2e35a831ea60709941ed80c720f5012e025902ea5f7198c25d438987d20e243ed5153854a06f2322c38122a518f6322863d212947961e482bb0f8219cc97d82e5046608e48f252fb908e2114431886b074e08c489252f798e246348a3c8a3109510960a78d5082b71f048a3840882ab17e429084248007056c0018154a4f3149c2908e2c9e7704c40978f3a8c2318449604d038cc2340a8d5c5f9235547863de930aa3931bdc93c4c4b86d2312a8d7c755235d456633b9158999f198466751b18dee4722689c74f1a2543c63a491b09c1b1bf48784ced8cbe33b2705c3e723c107c62dd81f09c133834705846f1c11406e030901a980b138c60252f38cbe12ea83fcee320fe38f296cc06118094b5687685a7261d4b2e2cd8b3298b317e401f8c589d373fac2908e9aa56f17d401e852b22261b52731ce632695340e30d8d02a52b0b5c6fc527b8be611cc0298ea4a4933ab470782d31e35482e7988e3505a63b6a40cd33d103147a67319124a1d31b7c2b44d698a4a10ea6b2cd6508de35a25eec26b17b9398e87491089b6f149428c8db69cbb407487f4e5b9cb6398c28f8e5c94ab04c42908a54a3830cf49a18336869b0cf41a6833aa0d3147c83451ad8be640028d5c5f11dc5420e2f985f91f693dae01990689eb73d6c29585211ed53d6e7ad85231ea135e602c82810152420a6b8d1ab1ae235cc28f8d78a35746ac29585211b6d46ae6d485231b41452635386d2a18f079c5d850c58ad2157c0bf8554a0ff0b4c79b48039ad6200c6c04f5380a23a9217ac2f525d53c8672281931d513a96018907f116137de73481931ea537ce75f8f2505a23df2644d01d038923ce47980331d4930be1688f8a982b3eac5d3cff90a3e3f82556c05300a23bf2547c03d0a5641a2526c6a70d99292e35f9320948b00ec6b84905866a1ddc19c48199e42294a389c3cb13150e86371860083fb4c9c97d40e186d628ca066c12701c2322436f82fb060607f406692b709da37cc4cf41fd87de09c41c6816521e6049411240e186060bec17f87a50f3a1eac07086df1ada4d043bd8625054e194c1f292d70e2649ec5d3812509e607f43ce87a50ef60f1c21f83e525ae19ac8a493030742099c32c8aad16362a149a480cf10270aec6fb43a1a29219ac4ab8a6b14ce290c5228a4b151e2cd43e082bb04620e8434a47138f3a1e9436f87790ef60f941e387130b222062389c79d0f4a1b7c3bc85910ef60f941e3866b264e2ab454781cd0cb22c6c5429235019e0aec40991ad16d119663e08c2f224d038618182fb0f4a))))) (q (q (q (ReplayFast.packedGroup 6 0x10b45ac89ad24fe167c4ee86c70f6e179c2ea81fb0dca16cca4189a70abe158c0be8389132e48944e6890711ea48041b1809d2639269e4d3821f1d210e263cc8388a02f26b493f859f13ba1b1c2f385d503f61b947ff81fb0b510fde1fb8958846308c480b496b92d650ec4b249d78b22472c4eb43cb8796103293fc1fb13c126a64d485a50b4227224d4c9b30b4626a25b4cf851efa13147c743f783f607ac2d9927f28fd07ee9d481fb07ee51342c893a303920c0c17f9451132e0f2c5b480cf13594ea61fb842d18d625620fdc3f7085a31ac0fd89588fab1f5403e41fb935a0fdca2685912746094c1cd948b27525144a1f81faa7530fdc9d182472912265c3e393a883f724d406481faa9172774a4587bf28be5142a45cc6d132e52261e583f7289a16449d181c91d0224d2a43c56528c126fe0118427002a10ac4df51ef84d64d2a73dc427085610b47cc8fcf0a4239ea409c5430dfd0fde4e983f7138a4c0c4b480230736178c16789ad0b26109c00a91ef137a13bc2758935133e10c406d80cb10251d0e33886731262510c48f43f793b651441fb89dd13a616dc3a1945528d646624b5c6710cee25aaa2dd44328b5521670e8e2d0a3e38eaa41c42b085a163c2268586a90340d45e1497592ea01d4491547f884e10ac7eb89aca8df10a42159472937f41e47eb497b92d625ec4df88a113452326215842d1192487c39e946ea8fb511449a881512b151ee49a9469135a464c4f054798f9a475aa2ac429085a1b9c3749454939716e42db89caa8d303ac0749468936f10a4216897716b226daa3bc7bb13c11c4e3898958a8eb10a421584f309f651ce07a84e8a7e70e649f954718f76072aa37c9d328db45544c5546b8ce219cca34c9bd288625a24b1c0eb01d2258a3b1c6c30ec5519e2778935019226b293bd277269150ee33989be9d03031c5b44e7984ae1ed2539c03f0bf229ca4e1c427085a270ca1d851d0a4e3e72715ce2b1c3531f641883469387109c215842d1cd239e47408e8b0ada14644e14a73898a29cc63e54658de60d6a7c4c1db07793dfe7bf846f1f11518e098932c8a1716e42db850a9387270ca2691cb289227224d3c4270856269c7d652bb8046005495d53e98ffa326a9e8c31506b60d643d193e89fab1bcc9e84e378a3e1c124d3ce37098e3f524b1c9632886269a99ac7c326694c8e3079322a8c3008c2f1943724164c0c1654e91884e10b4727ce4f1f5a3a442908fe2a06305940e144558f461dea087c26d08aa043c071943e88ab11548188964a8bf0c044cb545d85fe265aa2dc0230bc651661659196a74710ac21693a2a8af1f143bd544b8c9e1cba896c3d122591d962c88764a88b512c4f0530385f6511240ac9db13c2274c3dc930283f709944de898b128a27142dd80eb07ee0734a2b881503f5515e214842d02e205cca2ac97916b22732a29c247083551464ee87bd13b5513e13983ed21b95136215842d0879512e4ac859d13a551264ac85a31389511e0bf854ea4c3155c3789260a88b0bf427b94438d1210a421580ff09d15106128824904513a4e7f285211d2550fe214842b0cfa13a27efcfdf1f4e147c7f9543d9f1e50e6a1c8edea877109c2168fdf1f4e1484745543985a23cca8e5c1dd2395275e2cf859313ad50de0928023002a036a3c0c0ff0f0150d6137816504514f3e18a93cea8670bf4165543187064f3a0ebc1d702c208a2a17c6bb0a1d50b68b4804b044d50ae13983e90451080e101833ca85309bc8f9523384de48caa13c5a314c1509638f87ce8ebb05fc2ad875ca8471ed42bf9402a8431b84399541f8c3a1bf4934521b879a486a685c4c71a154b6630e86f124d1485e33e92d8a3574bbc90b46c18f321b02767c6e10c01391675c8ecf0a423912841c7ab0f3a1cd236ed08323563afa36bc6d70dba17aa76eced90e0e3b72694cd291fe95076747852b1ff138ae715851f1c6d506e16582c7283319941e051138c3a1bc423546d3a2261b4aa0bc8cb066950562fa85f11ee542ce2f8860b11dd1c162fc8704801740bc005843e8aa305fc378855b0aa11a3e3af90b30d1d0d8637e8360a82709dc998540b828615d49a793f50a7a1784a0554118c420a8c83282a0a81f1c5c2af540d83da40dc0f7540b916a0982a04c6630af61302a03c4dd26fd501605d86670595500e9bd8514a80302d427084bca7ff174469e53fd8bb6174c32a53fb8afa08242d54c37986e20ba9fcc7d303d94fde35993f58aea14529f9c55d27954da63799368a7e3448408551dd84ca477283dc59d20f50e5e3e58396a33b0d948ce53ef816241e292bc5fd24ad4fb62ff846d087d320e2928c828deb16fc37a53eb8d720c7a9c3c0cf16d14446353813122211c462a5846a87570eac18f411180864e1a085c10b0466044234ac7bd10de21c447a88e10d2a1c429f4c25107814f9e41f8846a7cb11f427452878e9e4a1a85cc74b21714f8e3dc921aa57317c423a92b8a5d30b1c05992e8a2c31b7c3994f5b84ca458272dcf5b1cb53cae5258b58892312448da4ed19c5a3cac1698ed0a7c30a947064311826e0c429efc6410c9217aa9eec7a30aa91fce6ed82d11bf103463f980d0a7b70a249ecc5d7066d2b061eb83c915814f5e5259221066d4f562f885f5200142d61e390b4a7a717642e88654a6af0a1c9ab53d18c9e) (ReplayFast.packedGroup 6 0x43c1818934821f040c0b9846d083a164421a89ad09f605cc037838905fa043c3fb8897138a032c8e14435883a040c0b9846d004e0d8c27d84f5287e094c12582592746251461d81bc883b0054081802301b651fa1fbc3f7083910cea21830487ef040c3468389080a05cc23683f70609107649a868d02e611b406694748713517c4cb82ff06c60dbe0fd89970f964c0c215842d0cba455421a85d528f905ce4cf81fb02e6009c4a241738aba5182013c02702e651840c68429085a177217ac7c9289505ce0b98027804e25e41b2945c82e707ec32981fb0de6009c27682f506c6179ca2e81730e5e1e64a41898b13c226f44e289ad13a6107464e4173804e13c40fd83630de6179ca2e82f504d605cc4ed836f28ee10a4216898b28d627344f089c5135a16e41e6841d27c63e044808f870a5e487a1b7d45d03f613c427683c70652519414c896b23d1009e0138433092e51820b9d26103f5009e1b1802726060bd41c4899706021972013c1fb0866194c236818d06c61c040138023084e0054214842b067e1bcc0b989970f96475c1b7816b01ae217c42e887f105a234c36e8d591162410421b8eb51d7a2f0c6bd465d931624d44b489db1eb632ec4ac944f13c105ce21981fb28c2194c2ab82f506c609ac4c589c502e624d44ac87130bce07340a8947713c2512493b4173939a09ac1fa81fb085610b42dc8173126a51a42f3947713c20f3439f934910e621b4434824511da240c0e489d30b1e472c3cc85910ec61cba2f3c7c3107910ce98184328bbb2d642b045cb90b620aa219c429085a10cc5ac818d0ac2518227fc7cb0f920c12219c02305ea178c167801d002a063404f85e7004e109c2ee8429063e0a8421985cb124e24ac48f82bb09fe19741a08ee908e23baa32ec42708523c5c2388f148b970bd41c48997086607ec00e85dd0542009c2f3831f002a063404f80230cba25849b580751292035c2e5465d85ea0e244cb843303f600742ee82a1004e179c18f80230bc60b3c00a818d013e197403a898326d6254406b82bb018e37c41a08dde8cbb07ec3e580230bc60b3c1b184ff23ae008c00a80d7057625342e5c0c71aba0d046af44ff9b120d046c14433803a008c2f182cf002a063404f897112ea257c15d8d8c87130d944bc42f588660d944bc836308660bd4216842b22aa274c0fd86f325c60c54a328299279e09440b6842d085645542148b59139609ac4f08389039e25621c4c0230bc60e220e7c3f5039e172a17ac43304d60d941b181fb05ea510c32e80eb09fe25da32ec43306ca09ac17a865d05f6248a32ec43306ca09ac17a836303f613fe18a829928c90bd61b181fb12f21bcc27f92e305e913fe07181fb0046178c214842b01d203ac4b293cf062a205217ac97901c60d8c17a84ff287e0c0c48f80ef126113fe4bc80e306c607ec01185e3085210ac32e891f126e1d0c9e7831509fe205612884e90f4a44ea32ec9790cba25ac4b484ff8f7607ec11c842d0856455407789b9136e4f3c18a825128ca26d4146859509fe429c45d88bf109221d4171840d05720f1c1de465d83f61bcc216842b22aa51bc33587a5135a274c4ed90b525c10bd60fd802312da24ec07793cf062a2704128946528de1e9417a83c488670d8c4cb843503f61f2c2ea84330cba10b42159155288a254c20d8279126a0c0440a495d8de60d7a32ec3dd132d17561ef87da88670d8c21a81fb085a10ac8aa818d0e02009c2138015085205ac21985ad138625640a88e831cd639d428f8ef70e423a4c65f8e46886b07ec4cb87cb2606008c2f1874b07c2106c12382cb078510ce4ac859713a50fdea2184f887130f8c16583bc83f726b44e283f7086627140fd89dd0bce1754215842d086a1b944ae85a922aa264c3638388886b10cc4e2843512ba1974213842b1f351976215842d1fa2109c215851f0a4239fc32e8cf692bb109c215842d1f323f3c28f8fd8886b10cc4e28023002a10ac21a8e7b06663b247c182d720f2389a21ac433084e10ac7cd8433085610b47e889c5086610ac2908e7d0eee10cc2158f851d960b5c32e8e288867271421983f78b220fdca26841c886707ec215842d28da10cc4ae84eb288610d44e281fb0046178c4c5899f086226a44d394590b55269e275899f09de008c2138015134e256406c9467230526a64e289dd0bce175421386e50b524be44f049a783b60f9ca1a4435886610d44aec9d3094226f221ad43f04b213ac214842d0ad2153ca43443383f626fc219895d0b5510ce215843321e2109ca1b91fd138a269c27b84f30206049c2368495084e10a4215842d137a274c2508f9b1f763f447ed8daf086a13fc8d149a783f6516c4c5495d885610b4a364433937e27144ee85e70baa109c215842d0dca10cc3638cf71f723fb42908e9d0cbb049495d4433937e07ec215842d132645542d4441d9352167c4eb895c87ef164c4e9439b839e166c1ea938683f707ec4e2438988563f720fdc9ad24fe179c2ea81fb0dca0e6c4ee8027003a008c2f1841d084e1774214842b085a1b1c2cf8389063e4c0c16782a107ee277493f89ad0b3e0e24219899703f616a42d994830f324eba219d4550f6e48944bc890706ce4a121fbcfd91fce3ecc7e48f471e6a3c343568137086610d4307865d1af10e2680b838923960fda1c4d0170852)) (q (ReplayFast.packedGroup 6 0x4b3a469c0151669023600a808c81e3005407848c9802a45c2462c015211122fe00a90c8917700548db48ad802a43e244bc0151231221e00a90ac90bf005484e485b802a4252429c015203d212600a901c907b00548104029802a00a22f5c0150bd51ffe77682d31bd91f7612a8e788ec709b420746758f7619d23a1c51914e51c4603594108c23131c9cc45e38bf618421b0c2ed06c1175e30e8710875705141d5439f8bea320a1bfc37f28250dbe2f98b0e810705ec04140fb802a0b7c1cb80fa80ab16dc02a43618cc241aa187c47323450a3e35988ac8463168496540738c36445a012c28704620094092836f05a20b546ed4025804a0f241478994804b0a24143802521fa01cc2eb898e80e70a24143802521fa01cc1cf893c851f0c042f140738bc60a24143802521fa01cc3df8301130101ce1478289050e009487e89250bc601cc187896e851f0a3c1448287004a43f41b1836b289e2602187c289050e009487e828506c2261c13487c5051e0c3c4c09211130901ce1448287004a43f449282690bc60da4180898100e6103a314c0cb0ffd178e012828f190a0c222ebc02505121b7c1c78336873f0a3c1448628871726040e6894e86fb19cc8f4428f851e0a24143802521fa0e5c15d898886130e5c16f8304851f0a24143802521fa26244ab828f024a0a1c1e78a70851f008400980d7051e0c244ab436f850e4a54751430985120a1414383cf1dce3c4c6fa80c712520df449083410bc50a3e009802101ae0a24143802521fa1d8c538427d819e24b2012c025050e08c653881252011074e18189ae83931cfc3dd921b046245e2012c02507160a2414383d707b61d0c7c4894e804b0e2c1448287133200941e483d513223e244ad402587162664012836306ee0e341c7897d128e279413587bf262201ce0e8886e804b0a24143839703920aec4c883bd03b601cc49c8025050a004c19a833727b605ac04b88070e420ada0e4c38b13320a2414282871dce3c4c78c834112fa20dc78189e506d6251a039c28900e625f441b837727b101ce1cb838b050e26640e4899107920aec6328ea105123c4c1428ee704da03a448d83fb04fa0d0414783450612101c78c8873055e0ac41c682451b163c7c4a381d300e61f7494d41c987162664136839701d2040c1fd828900420a14143801306de0ef42eb81db13aa07244be80d712b616dc1ea80c71bc237ec1a08345073e101a41bc289050a0e0ca324815a6a226522ebc289050a0a1c1df83bd0f463e521c5c38705120cdc1c585d686fb0a24142837d06b60d643cd878b8492106a3c1c46b0939197613b90dc872f259c17d865c87174dac144838b072e4e7c19a465d92ce19743b4c2fd09ed1d9e1bb83588ecb1eec9ba476387920f544a5476184da4d2a3a1c99907a22602386c26d264919d61e693488cbb03fc34493568c5305941c683348bc70e1c7a645dd8f721d821b7c1e706dd15be144828707ca43f22a8c68305ed128e3b487830ecd0c3e1ba91d685031e8c3cd83dd28a60f020f8c3df17a107463748171101a215c47a819b18961c340a6920e832b0a5c2e4830e83231aa4238860f0bea00cc20f805105020d049918839106e40b444387ed10fe214c46288b9254601ec21b856f061e19d425180eb032a06440e881f08a5f14e45db44ef87820ef421ac6650d9510ce38b871f0f6910b6955811f20be017402d89168857507c89f44298a4e14847b244278dde188a1fbc26704ca27da1b7c289050e1d541e241fb8b1e16243a485b2804f005412c80f901fa071408881c0802b009c1fb8427002a1a341b7402783f6267c1fb80150f8210143468027126a09b49a58b51086626f20fdd46103f615744a280150f8210141fb868d004e09ac9a5887111c20c14a2192091379109e1c781fa87ef07ec1c78027084e10ac0928434804717d421c401d88e63d3a00ac0150aa2267a00ac5e3002a271c21889b0802b07ec1c7801d0606009c0118427002a10ac06d900f125d007600e87430bc607ec1c783f7004e008c21380150856040c06d900f12c60c04a388996803b178c0fd8551003a1b7c4d289c9086226ca00ec551133e18a43a181fb071e177400e896d13c625fc3e484ef2702270445089d0803b10a40fd838f0e8618a42a885dd08561f0c99c9381003a273c4bd84e928de092c9d08304803b009c21381fb071e1d0c2f183f728c20074216865d06064aa472d89c489df009c2138023002a10ac277852e8c53178c3a181fb071e009c380842d0c523d9c3b194151ee61d94526476383f61b7c3b14765804e23c44188b731d5518a631485e30aa211bc17e89a28c53178c3a181fb071e009c3808429085a3d7c7ae85f10ec61b7c7b086a70d9a23ac3eb86330852009c2168f5d0a3e18a4753476385fa278a2f1d3030046178c1658427286e4f223a1c1fb0c9e276a2a8c1fb071e276c27885508e271f2494145dd83f60e0c2ee465d804e109c2148d911b2611bc3508d948bbb276c1818551804e008c2138015085614be06d8435a01e26b220ecd9308de36521fbc02708520e2623884751ebd043e1cb8277064e454a013c38907ea009c0fd842d021e51dc20e83f713c20f5c4a289db0aa251ac4e688cd0b72236c46e8125119223b4a3f878b0ec9107618183f78712043ca3d41738596482a087c3f713b6) (ReplayFast.packedGroup 6 0xa0c0a742578b7e11b42b08966829f13c46a38bfb00ae04d42de814f0bf216ac0f58c0f032625ac996414f826a015c1b18cd917da126c0c98424826b30cc5b2805706c60974127814f026a05340c981bd06261c0461184f91aa2255c3908c27188a11c44a78a8e826b053c3808b6517ae201409a8d5112ae1c8481f8c27188a308c4a7851f08e23daa0a7c7ad029e35444ab825717ae300424a90c484af015c1b18824829f015c1b1825d0b7e093c09a81bd0ac504d6312814d001224e45cf40579882097c0a78b9300ae04d41558d50826b1e9c01887010e56354426c84752311015e5c9803104be053c02b82571aa2303c26c865b036a43ac4b8813484af1cac24784d517d9015e02b814d09e2351c12782570b7a16a42d583ef0449015e5c9814f04be129c6a884d909e2351c15485bf00ae24e44af8c0f12de15842b1897188da1c048c4496f984611d42788d470b7e16f42b185a90e021c943ab92b7188924e627884d71a8d015e6a8805704be053c2e0818d036a257c60784f9253620bc3f6807d00ee11b408184f489f3308c2f8847514aa30b45fd8bef188a25b460d44a7892a129a155c5f900ae11d475281031271097e0a7825f12ce2e1461985c1055613e449c8d510d4213da49cc5f90b82136494d882b0fae4a9c27b44f98b82336449c848b1aa213dc94d85f30d1a20ac3eb92c68557097c5c28c3302060aac66c8939091649ec6a842ab84be040c4b38b85186616fc2e0842f0bf23d4c629910b0556127212fc967170a30cc27c825f1aa113e62e084d900ae4a6c2f98ea51056040c3eb86350d1a13e24b3cb850b7e17042368967182235424b3c46d04bd20166168c0117ad130e62f8ce90bf21812253c6a10985097e2e09272829f097c12e824f04ae259c0a681bd029e11b4253414f849e09744b3814d037a097c12b814f094f2014655414f849e09744b3814d037a097c2df82570b7a32ac2448ca1029e126c65e90eb0e02129a0a7c14d1aa2053c0ba4967983a2dc4018825f04ba16fc127825717ce32ac4b7855f0ac611b40c68973194225c465e842512ae329495187e710560d1a212cd51084a259c94d497397ce13c46a3903f055200245d54971980232a42368e3692df2f9c6008ca900621c044b7872112ae40fc65e8ca519421a9c238906892df00c42788d471aa2002426c8bab23120aa423a8ca092db17d472946a58f3e16fc3d686a50e61259632185ea8d4b194c2b044a7951e1a94353850f1951053e127825d037a053c26c8bfb0b7e00f42f884a716fe2e1429085610ac611b44b244a7807a093c12e81bd09b216fc02b8475094e158c38090cb11aa1fb443f807d11fe064c2908ca8894f097c12e824f04ae32ac68c84a725c925ae0988d26891f16fc395848f0abd25a627882831a8d259e83e896292cb1c048dd843892c700c4651496186824c8a4afc95f007a00cc5b0495f97da00bc5bb491d84be097412782571239255e2df85c109064eb24a7c6a70d52253c616495396fa456a4a7cbef1835252e82d803d173124766558b8503262ffa433c03b2311126e12e824f0e4243ac87d849b0379212e39087a7892a43ea278c4f10f4e212a432c365154513c627885bd0a6314c458c47a78b221e9c3cf83ef0ef914c658f8595162113c643284f10b8214c448e44f18b7a170427884bb10ce343a02bc05100a6015a433c5c10b7a13c425d84c519ca24744338d3a927333d423b8cd8924b00345d647b18d4e1aa466a8bef190113c63d887a710ca19a448e84f11a1e131467244f18092174482784f119fd24765e784c91a1d21962de85c12142321c67284cb179d212e2de884b14ca29842c98a68909716f4647823116211e2e817843f001a173c233476781d6462a1bac7ab0f3a1a14340856f0e610a061ba828125c20d743cc878a8da73b9471f82d31e7115be37086d90bd5141ea40923c868b064c888430982621484283427d8bf200fc28f86d280270e5c1a28025061224e41f7856f124a0aec010801301ae0a1c6fc8345061224e401283ef04fa24721a2c953068a00941f7895687170aec074884b10e6252a1a2c9530ade2624063802512a60fac2b783ef0042004c06b8345072e03a40e693e910c90d164af839701d20fec1448285050e0e2c4a78981018e0aec4328ba51be2377c122834502da1d9c4b9495f84da09944a749538612277a4a5c2e50f0e42c2432c397057600941e3884b10ca24ce172878d22dd0c2649983090602265401283c7072e1eec4af8cb086130c241cb82df004a402418283dd12a50c26012896112960fa4184494b804a0c241ee894a92c3455c1cb494b872e32ec4a5495f819626aa4adc4110609256604f82b692a70e5c14389af131a032c15d8df892a301a45fc494d819242424a4c55d26cd251e063914a928b248c113493d821a1e1c8c887f4927709bc8798224926f03f4014493581a6035442449318f72474a31dc7ab0f3a1cba31cc63b0b8618e230cc61926b924be81b88548daf0a9c17b4015802a1b5a088c015022124b600a93de81030054040492b802a4eda3a6c0150e99079600a81e4925300549e64927802a4682491c015233d18fe00a863e8c7b005431e4921802a4dba48fc01526e1246e00a8c889233005472e4903802a44ba480c01518f523c600a8c728037005400d48eb802a))) (q (q (ReplayFast.packedGroup 6 0x1e8c613408d8226046c020808d01a62cd24edc9db0d7130ce4c28cf8985b443c39786f30541249e0698926876319941d84c278cd22d42611c7551d6129ce10b8a7281bf170406f49dd802e277260ec53f0acd306e10585c10f5a003406d43b187620b22608c5bf21b5303e1e283f098030fbc06e4bff8b9e08f25fdc39513952fe6004846897eb09c41134bf18ede1d2497d8fd697df0a0c11e4a938ede2a4a5f6d2990496481c2ec823c97cf0dec2b7872e837f15640df4baf975e359423a8e2297af36ec7d584751fe92f3e379837b0bcd2f063e184f092a717e44a94baf9c32387c2398d62975b2eb475d85291d812eb6293852b1dc1278e4f18ffe9757149c4044ba5901214ac77b4b9f8e9e17aa37ac6f50df217aa5ccc9f106ce27da5c9c569270215825c2c45d0c45275e54b89d715d1141e383850696ff4a943344b7d8ea617aa068c0a301a126de4db8dba96ef3a6473784751aed2dce2df8b718286436a549c775049d253e4a78a9296cb4c3473e4a9386d22a4a5b0c52b0a523e9a5aac61908cd2d4637d86f70bd52cd6424819c954b14fc8854a8f8bc20c7a539c8f901b6062c2e04a558cc6093a526c8930e6527a646c88e293cb50747d549e38a5614a47d849e19db23ae42378ec293bf35f476c84751d71277600f818a93b70ebc0ce471b8e361ca412749919c2a264470949d786d2289a4eac3db14512546034895093a702cc08049d184de08924e7d0ab1a5a369c2378dac9097212c7a649cd8f9215bc4e5c9210e5d272606780cb13d1271e0d181af033927167198d671c35270e0b080f09383188c42d49bf8bae150c24e49bd935a1e8c2f344ef815e13bc16349b9a08647f24dbc1931d1d26d6056924c936714f44d8484b90963e424d8c1fb0b5526be3f78000935b1b7c4d4c7c30ef508a6129824b0451269e3d187990e5d269610c820d0339268e2a1861f06ae062c2ae86fe933f129c22185a8855702bc155914c9333012467f42ab815e0aac10880670849265e2958704932709bc455499188ea35824c7c60911dd09f6490827c931b13a427b498b90624a6a477c5f111dd26262e782a0930f014430592c892a7149c4a94985834e06dc0ce49838b82036a4c0c64f0f9243047ea8283054125fe491819c824304f40144115824204540ce497d9bb617cc71e497b909241ba4bcc1e50b1525de066827c92eb05040c549738bee2c3a4b8cacf06ce2a724b7c7af0f421cc24b6c0b9016a13624b5cec71c4a0b4c79345838b061f724b4c3bb059916363a6858c859f0eec167496785ae38d24afc1e303be00a24abc5c90d8a18ca4a8c54b23652316023819f0356170446280d9040a0c4a4a7c36506d62a9226bc4d725bd24e6125915c923b10040be819c922f2f4452548fd896a1d449d284e886f30de498e4281862a0f7414048c58026170402388c901b122f607d82f691770ba4a02489188fa14ba031c06700c60672443c4750e09212e7328d9d1f0220943f3882b06de3aca412c05308e6064c017807c903f17d488c480b840a0672404c80910163a242928e669017146428d8e7090134d3474b4805816e067225fc4bf097a198c2c547b5824610923d8cf211af9130e37287b10d5e1ac426147b1a64e1b92004c00912a118660048618885b00242164433801210ca3d6c00923551e9e00494228f3f0024a014737801250a2366c0092089063e004818e8d73002497446a980124faa352c00928151a6600493ba8cb700249a7461380124d6a2e0c00925dd16fe004937a8b7b00249bb44f980124d7a11ec009047913c6004938489b3002482e44d780122fd226ac0090c25130e0048698894f002439b44a58012129224dc0090d71123e00491f2884b002446241438012050a211c00911750c4e00490848557002448b42a9801223f2141c00921c909f6004888684c30024828425d8012421a12bc0092075093e00487b4833b002413041758f6e488a0a7c26f180e070209ac00912a2119a02bcbb10dc9015630a926a801300242368134801305d402b8135029e126402a8d19001214841278c32801313c46a38bff0012135c5e04055826a015c0a784991aa2120467a8b5502ea01bc2df85bd09fa2fec6008bef1a7e2ffc646803d0a56145c12b86a910f2220443e8a8f109e202446c870700aa339c45e817104c62cf4405819c84af05d45fd8bef1a7e25b4646424f8e0a05d60ba80570b821234211417599b2053e02b8497026b015c2e0842280af2e4c09a846d04ae16fc2b0805706c613c46a3825d0b7a4c742d5413584ae053c02b836309e2351c2de85a90b5604d49288c6302e904d612b814f00ae04d4018836304fa0d1c41787ed049e0a0c0c692a309850a0e3cf87ad0551093e02b81350e0a16f42788d470b521d5c12b814f06c61e7c3d6824f0a560a0c0c682a9a1d61a943974283868e20bc3f685f90062181495188911802207c5f8427d8b7a13c46a385a90eae095c0a78057026a00c42df8ce90f6217dc458882f105a1fb446c86cd0e021c1c2b18d51031a255c9518cca84af015c1b1814f026a13c46a385bd0b5216ac69f896703d617dc12b891d17fe486412fc0052659095e3ab84f11a8e30046318d1919b2093e353827c829f34ec09a814f12d2053449c884b1aa200241558bae829f015c1b184f11a8e097412781bd04ae) (ReplayFast.packedGroup 6 0x3bae9da85a89d4f1bbc7534ee9830e3ba262fc0ab18bd3ba607e9318925f24bc45c4c7ba48631ec43b4d91a6022b3a516cafd145a0dac566401d9eae00746c840b5816a1302773c6a1056d1d8e3b19121193502f612c80bc9db33d6470784cb1edd3b5e8c08a129d97032c06789ea9d930bf4a0240e195ae038458e4a298f46188a510cf591ede13147b143d1944228a41e88a1a9abb357419e40d98b82036275ac337255a0cf2651c00d08d1304e02581c28b970dcc2e588b08a9315245b847cda6fe304a20dcca3093909de13b87cd08353ac64a884e89d571ddc2d94e7d850e39f2753c7a30dda2df220bc4170762093a751c24b21193a8630a8bf89d2f447c0e142c5858a0bda749c6890f0203fc9aa479f8f3e0672748c4d50bd5304e7068463182618741af4d0783de1d6441c80cb1a0d3a36a0291fc9d131a247444c2f985e3b6a744c0ff05ed03ee16180fa94430f5c1e48a209d07093c30c86fe9d0300349ca4e7f96a20d6a73ec13b0add26660928998827719843328260827349f496d813b027204548a64c8199023ab2629cf4d18a63ab273dc417082a0ec494092d7202a093c1ab89da8dab051418f46cf824a33fa2e2c6d50b8a1b3a73cc87111c21a4273ac2ed25d539c63788ba89cd71f2c3ed427984f21f2c20d4e69a696103c8f08b469cbb109c2b74e5b85ae38f2729c51d1eed23de47b8a32969f1efc8ef8c70938317cc3058b4e81f703ec2a847e98fd22702118c23114c9388e2fb900081032954040845b1c4537861288de09c8f086c107819c9c6f07942c74e33842e082c0ce4e31a6c20c7a08dc7ab02352e960148145828205124ebcb8510b520265d288090a52275a714c7af0f421cba713c8d309d12d965b28dce9c47295425d4c5598aa17849fa479f8b061e7a70fca550981386e3e1872e9c3300542d64d3b8f8e34ea52ac65f14a914462ba8510806f00fc01b4e158f1a45e2675c4dd252633aa709c315218d37ee1da92c3063d37267d48e8d0a563fda65ec039197900de01b803b1b9137e627984e91beb055c9da8d309be314647f146f786b61bdc3724dd79b9600d46eb4de1849208924d1c06713450aae94c82aa92af17bc4ab47b5806222c208bc1170f69251e1ea8946805f148c017442d892e10b2013c24b004d073e13381ce925300944944c0f8c3a40ca5f6c473181d0bce1798bec9263166449846d78d121b5a6efc3db21b123c637e88f091fb1a0447e437982fa0de26e3c03f24190ee635e83b88baf01a42eb4dc18aea1744260801f0ba614526cac0950116026c009802885070a3414148118f721a3a131c2631021073e2db81ce879b148c88841c9879a07226c9c3d51d0136361378dc090cf182c4334d8b9ace36262cf8a6e9b07359c5324d7d9f4e3eb42948e6896fb0c0c0098b7c87570ce41d5833c9abf1ad46af4bab95d62b5c2cf8ae093af14745d58fa48c6f18dc4eb486590ca28ca54ec365154d28be54e8a2f06ca2b3a4b7c27d002a25ba0a2c145033903c601280f09af31f243974d678b42169459d48f7963e298447b8b109acb2cec56183cd15c12df64568b7c8c7b18f4a2b4d639ad6131c6d74ba59dee2e947cf88088f3f050c3cf4c879a8e404a37ac6f5049d2ec63e283e50e96515c3be8325190e2ec26b0c7c50ef9357e359814a9abb0ce41f2831e9aa302e425e4d4781a603540144927830e249a4e1c02513860cf269fc74b28ad34ee3a4824e9a5b1e943be4d2b82c205a40144d278f7e102268cc16702be00a2647c923191d19ee1a292688cf319e433d856f0c750a0e51a82829a23082c08a4d0f8c322fe267ac57b0b5132867828fef1dae32847d349c382d2270a674c1e50b1102f612880bd10a529261e483d514910ee61dc8145063d339e3aa9202921f03bc4874ce5a30e0a2a66cc25702d519161f883150c89335658c8b110b2e2982665c5bd0dc932f601e8dc699571be43114b858df22e12654cf2f265e38c2646cc8d1b013296018917c93c7149c4f14a71843a29c2651c06902fe11aa52bca571d3d32366468d8c8fff1ffc74f4ca1807e42ca64ec3d72229303e2f980311a5529c61938c0e8fe729c43f982d505ae3a8a647c95f07e10d162e785db0dc900be0178344991b0b446ce4c899b4e371428f8db4990f079c2d54c2f985e3cc2641c3f10642308a640cf1b05a23d3252bceed05a23bba527c8490052095c0e04a478cca0b221e7c3cf149e291c1e88a5698f7199412749679f16259c76d4c5385ae383a56ec3b109e12b6e16389dd0d712b4e16585d110a12b467be8d9d08ea3e42560c56924152af66dd8ff51db649ec7e24ab985920b1c2e8906095670ec451183ff0c32288c1d7813481bf4c7406f4ab184ea314c87f4a4f87920f5c5274a3195822acc1e88adc879f0f541ed83cf1571288e16482c70bb2344250bca1715a60f445584a1787ae0f2455e4a15942e28c450a836714452a7e2de849b06752896378818a942f2b441b2836b153d253e94b894f142e28924a7c94f15b531ce1c68338929714ac4a54c65803e0b1a631c545049d2df633485ea849b093412d81bc8e9f17d42fc8ee48c2717ec3b68612878b0f143a78b7c98bf02c42744c5382ce23aa622c19302a931062628fd298771eac3ce8730984f1d3c3a9892c973f1d241f84b3587fe093c12e8b9e8237)) (q (ReplayFast.packedGroup 6 0xc0c08193ad2456137402780770fce20ac1a390411f9d1966225838d0ab61c040c68103056e2edc2d6d07f100625ac7af8fe31fee2f0a225c37303460bec17f8119071a09d418185df0abe112c15393fd1c1a059c2d692b11d6a06740f188eb0cb24c222d6c55f1c1a40fc9e49249078e294431285ac8cb3118427945ad86062ce42188fce8897157c1c683730fe614b417d818d02060c9c15b871120fe200c4b58f5f135e48f21b9c38d067a0e3413a8b570e0206f40bf817b02da093499882fb05fe06341e385ad0c4a48ac32486410e32356463982890a2625dc1f8831d075a1b3480b866b11a62bd418181032492200c4b5805300ee1fac42e837311422a0c32c844b14c516b613a8b57037a05fc0bd816d049a43cc9988feb056e31cc616823d0a261f0c2e783f1202e16b480a84d3087e20247b250178b66484a80acf5f15e901e67f1847300a649ec03c8edf1dca1f943f787d3110248f4296855f09124f242928438a0133f5c5884ffd8f5e1552792c2d11e493fde86b80009fcb08f415b4fd19fa22c0a6a8d405019a0f9427482c90bb2396257acacf15ea29e452f8b011fca2c1a2cdc803279211c44b5441b8836166c15b457d8afa35427e7ca6116362b5c7e78a7a9ecb4f2483f880312d63d9447f4fef9c7a3ed42658ffa97ff2ffc15b4f5fa0fe200c239896a8cab176c2e986551ebd3fae7508fe7976e0ada547c3a9151e469a7f2c0ef039d3f8e2f985ef1dc926be4d7888882b72b5c58d815b1615161e90990cd059a1d442c34aab89923f4a450cb29150a2aac4508b3e9fbf297c567839b16013ede7db8b1a9c47388c4584fd98f521dea69dc19d028a34ea7e8ca5f14f23f3c5674a8395c6299c5418fcf8ce619627e4cf191f1d3ede5a38ae7168229ac8f0839a9f4f4f147d3826913ed3ece12c814b126d3ebe16487f29f5b132c6ed4fa7a78a289a514c77b14522a627d2c0dd0432260a7d0c3d722f1166659d859916653e7e34484f69f3b02ac08046fb82ca16ca34cc6fb0d313d4628e8f50964b16e42dd8b249f370a0c15047b78f6e1d7a2cdc621093916562cd85949f3306b402381a102ca03626c5ca0313fa166450348f79b062eac6c588f69be3093c311874c9af324846bc4da99be236a27cad41706793e36098851d09512d1632987328b27164c2cf8b4497cf20dc5f344d789ae24926fdc7b9234934ee05b8dfa99d712046754cab8bee1ed2342c685195530061fe8d3a858b1eec9b940f781ee0b12179c25305e51b5e07f86d693b316447eb4121851204824d0c013060627620e9c1d300250da60098303134107461b481d0936709444d946138ee6184a5fdc7cb17f52f9e3798be6937f061c4df44c38bf6130a413c303180116562ca8a648cdf19b433788268b8b23642e2458d8b1a174c870406d88fe01b253fc67114fd3e1e9eb85549f0b0a6c17b4f839a3e09648f545e5892e17927bfc2a31d120c127bdce75049d152e2a5819c9ef323e406e9197063d3dde287880885330a641824f7389ee11643c04f6b853238327b3c497056d3d969fc88788f5f1e6c3d74f6189ee369623f84e89b4336846d24f5f85420ada7aed237056d3d6e1538e0c8837106c0e24e97891a3a5a760c48b056d3af6321829f056d3ade8a2854c8b374bc42cd4dbd9b7a13ea2c6cbf303ba16326dec477131936c67bf8f7895df084c103831295db3adc9ea8ec10bde3af23cfc53d0a761e7a209c4130f9d05ae023838d02d5166e58f859b168901960598065020129766de851f1b6129660b4883d0411275e4eb86f48b2f297452c8aed0b2e2bba52eca5d15f2166c52d4a5d8b26168452e4c638b7e318a6b7c033007a35ba7abc38d177108c67ab82308b1b43845f985db0b193d1e9f284f69e5f094c1258224926f03e449b4f0d828a1aa2655c45f19553b3645a8f0c9d7706d44e84209842a08240ce4c63a1da15dc6318eba9bbb3b346ee4ed58e9250ba34ac69523dd3ade9ea85f70be63eda4ebc7a513ad36de6db8ed51d6d3aee2df90e09b37366c7bd84751f1937c67f58df099ab33547ef4eb79d6e3b026f8cfa10a363eda6dbcee126f23aea6d4cffd1f5e147c7f24da19b6e368428d8da899ab33542928f2e99ab37c47d646bb9cf24d2a118c23119a90efe3cd8f46877b2f4452583bf077a1aec8994f5799aa164c2d08a688b1307742c4459594de16545344f4f9d1213da6c1cd8316213d1e3d187ab0de93b5629285191da9208e1fd88229e6303240854ecd898e3b323d7c7a30f561ebc37a4f2f8a363e7248bc91724953c9e33190929d3703740b4821113051eb610c820d0f593a1685e8da69cdb3a6c8838e850a3e39b24b4c0b712d13c863a6858e94a325c45824a4994924d4c5284ce797a246bc8218ce69e3f0b24a0282c70bc2007c9014ce783ce4ed418d8ce69e3727f40638a609e333c6457583db14a53c661eb83d514dd3c5ea138b1e96732b845538367167104d627281349e2b03a48c94a9990b61dea508c009033a04d407c80289417059449d49f9816620124eac1a3139317048a64465939227e220ec41d1422282a20ec3d513a900be38385ef005d0e2623184650bb22a6200ec01d07121072789c53b0f4d3c36270819c9e0b1db42194a7381ba036c00b8a7290cb219456b490d8f76243277bcaeb07922b2a508c3d71421) (q (ReplayFast.packedGroup 6 0xa5c1d8920482b70f1c081815b139e2bb47eb9043279225ac83f880304ea01647a992b9175a39220adc30302b51af60818abd0d6f01cc2b445e98bd219560818abc8c1f2c2c6388a7a8bd301cc2efc4890ad10c3e5438b4326b22b2214bc96b20fe0c3c401427592d641fc401927b1d3d096e5958c71150d093629e8b7082271c6c60e40df8c12183c78340998ef22adc3f4409789da1e0a046c60b052d020e2a2861d0d6e1bfa03bc1c5145101ce041809700ee01cc12d838d21c501ce03b81650caa01dc12680d301aa02640398025011a246204cc655012e070a039c24d00ee082c0398113130901ce03b824d0caa01cc04c80d301aa0c0c48c82890bbe1c8419c4099849a01dc04c865501be009410e85e90385037e32a809900ee093406a827501bd17a632a809900ee093406a82750bd2009406fc93501bd17a6039855d049a026432a807701a6035410e8919051217a41f793b118e519561588072888723240e0424d80ee059403982b104ea025c17d807706064ca449c81c321e620ec49d8bf502f205fc24a855f0e4e1c848fb83ef18e6093418f924b0d521af426f83f280e7025c092807702ca01ca20dce0b1dd503c611080f1041101ce20d93ab083601dc039865484bf097c6524073888609d417d807324da0adc279c5cf0b0901ce2218d1d04ea01cc181807721e62fd427981bd02f605e449c841b0ab61d3c3bb85a90db21b844698feb009a4d94014474f88863474039830300ee43cc5fa84f304ea06f40bd89390836156c31d89a70e9e0fbc2d483f3096e0134475474f8d4a2dc427485db1cb119561cc893a88870e6420dc07304ea0f161c68b56838b1e743d2877a80e701dc0b280730aba4eaa039c07702ca01ca041c16500ed01ce1c682fb05fe046409284ed04ea01dc18193cb21e620ec49d8bf50bca161403985cf0c3e2a4c3e78ccb0b52110c1264079a40e506435c407780f201dc69b4079824e049403b838d0386106c9388275212e201c03c847f1fd501e61c6807900ee1d3c0e1407980f201dc4b34079860609d41c68077083601e417f82fb0106070c19383c702ce18940e2817d212e201c75184f3050e246c32a83c520ee1f9a1e2c6410c9230ec274940509720f144b783f08fcf30543f34655a1c22fcc32a84b7187613a2143c287241501e620d838d00ee070c276865300f21d3e199896680f301dc17f827505f607140be9097100e01e419b85130fe650143a7407980ee070c17f827505f607140be8179212e201c751830311f6501403c874f83f608c42d58fd719aa1d3c7b7407997e601e42d687ce91f701dc905441b80ee0e3413a9097100e106c7f5841b071a01dc0e1816704ea0adc142891b01060bec0e2817d25ce3a8c18184f309d212dc11885ab1fe1106e1c6807704ea0bec0e18167038a05f440384ed083609d45ff90288fbb1864234446388c64c1430e80b68eeb00943008a988977358c6d342cf8eea104a05cc4df017212ec3ee40b7816e1f7433282ce91e714340fd48a18a260ce203bc09700ed212e7959064900b12248b44077824a01da0f3c1e721991fae3b8876b0fb91f9e5668a9b14b623ec57e474f95422c4c1b38ad4838f1d3c0e347b39746415238cc5271ca50eee15b828500d600a2126d331037a0ce40bc8f0d259a0c7a0f1d2751ada234a0d1c5ff045d01de0f1849500ee046413a8303049a1c642ad82fb280a068c3d983ff058e005c91591fa8347068c4e386b9016e0eec73a86cc8e330c0c9e982fb05920b2c1ff80b7138d09360f1849500ee0a1c08c838d04ea0c0c0de90f3049a2d5c0bf8ea10e42493c279804d123202ec3c084e904064b5a32ccf550852397a2d6c77522050ed65a682ca83c701dc17d940502320e3413a8303056e4a640f1855b0aba2edc27984e9263e201473a41e3871a046403b82ff05f60adc18182750b5a4a641da846d091213b423e85591a060a3c0f183450f9e161466581a3138e174495f86b883c71b7415b9299280a0a1c13a818d02061c640d189c70d72078c0f385ab1fae2ac402786588e330adca028275266243cc94081fb046216ac1f28e3910960b5c76f43b5a5322d5c2af81a3138e1ae44ed83b503c61c4473a8df88cb3196462c8ea51b4d19666c089131d7d16b613a92990b5a068c4e386b913b60ed419b45ada662080c9404585851a28d499890f3047912ee2c284c08897200c9e4847520fd0dce70693690abd0796404900880f32dc49668c1080ef01dc03c83330fe501e603c855900ee046413a838d049a0a3c880817921e64cc42ae849509da0bec0f28373068a3f921b9d0f304ea4cc436d90d1063e0cd20f2c17b21e6157424485e5009a0a1415089030bb20d1425d8777209101e61c6807705fe1fcc13a818d276601e41f8833307fe06f48798b571ab205fc7f587010e421b7483f8803122a25aa03cc3330dbe2d5a03bc38d023201dc2ae847d092a1224236818d02060dcc0b385e5050a0a3451a89c700f24fec2d581e5009e1b74924907f10064f242d6870711e63a946ee4079831a41fc40193c912d600cc03c4373871a0bec03b84ed04ea4404998817b02f2156424485e5009a31cc14282a11206144c2ec85db0976357480b831e80ef0dcc17d82ff0896196481f86250ab60c0c3f9880327920f1c03b859b1fa101de3129025031a) (ReplayFast.packedGroup 6 0x192c4b2451b8a3635ca70dc7b91c352c1658287bf159d3c5e78b8d829e534304841866898930ce4101924a828749bc2ba85e12802145462481429e4b11f4791c4dd0d553c1e18189249dd701049c74ea180a648fc91e4db38cfa12921a5d1cf069613a43d193a68d6f1adc37a4c6ba6362dbc02d805d134930b6129824b044d2f1679b82d11dc529c6885835a928b06141ac49378f9230b23d0c21f0efd1d0610f8a8c814f4b4451a828d014e0ac412ac2b31dcd029e181893704aa28d414680bf056e1d0495780a70ba6498a3a0c741066d095692187410f521e8412a83fd14e235243bc4937a4861a343a082af1a6e0cb4661911d19c230f41a392b31fc628d4305882b0fae18d423a8c8c8e83049492383311a6e28d41468f67146a0a340238d3706620adc0d9811d17891c8e67d8cbf1a990c2e6358ae483ef1d0418591bc82b307dc293803d02b236cc21d44f5a51a17ec35988ac834b09bc0398013012602240d28e47128905760ae816507c60e4419e415d89ea05940ae87230566070a27ac26f02ca05741cc81c321824d848fb807319790576039855d00263a840ae81db07fe271c0b1893709e93a861cc826f07fe076c2ae86ab1d42261407c907123ed3a862ae807309f63b9c2ae86ab00e613ec33e826f1d421f24377899f26753ade1828eb185d20ada750c2fd0b093a4683f896b08de4f2272fc25104aa276a2a5c54b049d2eb60a286d5175a0d442e04e539dde0b5c6f64ba585124a4405d8ba49c3719cc8964b51970e2d426fcc5eb117e03da4d4c7ab0f461e6c0068011135127764ee89f896131a9c58449198dbe24644de463d804a1b7c31e4df5851a38326eec6df071e386a6b6c92d134d275610f813993aa04e26b1c33d066e011c3f8821f00e64d0a6aec2591d36260c02091408f5b24943d680dc877f0efc2a64d3b849609640e04071800a01c499642c1803e003c16088bc8b8b416c2e2887c817b02f408d835e903f14ac40f4d2d8e222eda000c36f0326000268ec5fb2581000683e80009a2b11f49bf4d0f860a104415b4d0388ee45a2663c04303664c3a65ec04119fd27560d789d4995311f4a034ca58de6386a651c21d1519275603989d49913414c0014135842e04d47194c73a7e21d8261dc4dd093930767a384fa97ff1dfc104900d1fb12fbe01287c30c82192454c4bc19f4e04325d6c029053a0c7a5d1c15d198d103e9e2840e88ab1e6c22a4919804a2462595c7710ed616f47484af595ea2da258ac74b21512c4e21f902f0b9e328a57ec53f1a1d2bd67578f2528720b442628f2895ab16e42db8b14959b0c1455ec2ef056d2a863bc8aa115612ade48a843a849b09340ce4ab38546109a34ac62f0d292ac64d3877895431d1c3a2892c924f00944939012953709647584a838086070252dc2d31e4528a674083aa944b2b5c0678a52937f089c196822a93673a4c1824975856225d24d7c07309f526a62788a2492ef03a492c4975854e3b9a4b7cc2717cd24d65e087450e8e24b45e7469586d61a520e5c26900ea1efc1b5936d0395246e8ea8f7a923318fc4d44915806e32f2489cad704d628ca481c073060646fa47dcd0b179523de706894e8fd31fa480148eb8f3a34b2464d22b1fcd1fa67d584cb1c691f9e0a193f68f071c8424a84c2861f150418740df81be4bf47e1455388be154a3a7d30702191c3e3c084e904a6092c12c93dd17dd1b061298fb28d6f1a143a646618ad24af42b1465b9dde341c7be45498ad2259a20dc5410acd025e1c7809684eb1e6c36040978562025a0f2c6730e1d058633282ca812f0e1c04b8323065a049403983030546046417d812902c205a43f98df50cc2082420d82c925ae291c2e885e12052152496a86b708da0b3c576810303ca12ec556827483cb2bb40818b111912196c0f246b79eae259a2a4c7cf07e615241274661a026433c35c416185f6025c1968125064601cc330877f25b60582330c097065a0e1c1b180730b6623dc7e441618fe60b1c9da85aa81e309c4115816102d203c232dcaad1a29025e15880968bd313bc0ed92408b5b2b3c1ea8a5e861f01a40c541e59dea3afc7a98da682b708c4654409782320bec092812902b6025c0f242cf88fa259a0f2c0730fe60ddc19d8d3b00d225d42a08966812f0e3c0ad830f0252049417d811905fe17a423b847d0606482ca0289db012e094416785ad03ca151c32d45e988fa0c0c3e7920b012f11dc23e84ed06060ec44ed861900d2175c04b824f0a8e198475b430f871e056c094812505f6046417f85e906ee01cc1f783e5019a1d3c26e830f13b62ae456d8d510a8e393c8fe8b10861f01cc181907f2416159c29f8539152610f418786b71f6d0c3e7db87c1061e18bc7ef8af08e9f01cc5118ac08bd30bfc0ad8129024a0bec08c85e88d7b159c90545e986061f3c03985e909c62b041d889db12a2093a35bcae90c5e2b3a2f4c3030f9e2acc35b920a82b70e3c0ad41879bc21ae46f0848e82b7056c17d8377024a0cec09481190fe634ec6f0940512ce061c24485e90a7a26cc0f245e992ce01cc2b1427589763a9482041878d6e259a0adc12502520bec08c82a305fe0d8c1c785e91ab201cc08186bd09da12740ad8187019a2a4c2b1852d137e276c14b4187893a01346ac8073020616cc8fb8e470ac616a4296853d030e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29c4fc4c63814e357260dc0a718352cae0538b2a95fb029c57e43bf814e0efa621c0a71cf5246e053891a924f029c4934187814e061a078c0a701e11e0e05387828fbb029c3ee47e7814e1f9a387c0a70e1d30f60538f9880f3029c03c4113814e044a614c0a71f492b6e0538ada94e7029c5394c25814e37c23cfc0a70f3d036605380d894b3029c52c4c1f814e318a104c0a70411305e0538f0c9823029c78949d7814e275a605c0a71d992fe60538f04934b029c4d24983814e260a508c0a714212f9e0538e8297a7029c6084bcb814e39f209dc0a702752e860538e1e828b029c0a24b8f814e391a040c0a701012dc60538b7096e7029c7194a55814e295237ac0a70de9276e05389da96ab029c6654a9f814e2a7a527c0a7149d2a4e0538d10946b029c5494613814e184a515c0a717f1271e05389c6930b029c4c249d1814e2d5238dc0a70e3509f6053827c9303029c4c04063814e018a26bc0a709ad045605381148987029c2614009814e002230cc0a70c3110ce05384328f4f029c3d346cd814e1b320c7c0a7031d1ae605386b88d53029c35446a5814e1a922e0c0a70b8116fe05385be8b7b029c2de44f9814e13e211ec0a70479264e0538ba08fbf029c3ef48ab814e22aa26cc0a709b1129605384a48937029c24d4423814e108a189c0a706250aa605382a890bf029c42f4261814e098212bc0a704ad093e053824e833b029c0ce4949814e2dca126c0a7049923ee05382051a56084400446478a4e191a1c2c25925d90d36134916a821f05f49b48ef1021e264c7ea9369053e029c47d855b0de60e144c9894926d227441a687210f9201cc00991b10dc222b40be8be714aa28ac51a4b0984de454a51acbb7141928ae1259152941b13a435549d18de60e144c98ef106560bd24c9d36900e60a624bfc0a704de170438f48fb9de20ca43799369070a01cc17a8298881709ac8ce409b88162c6a04bc0a70136025a407c6db0dc617aa3f5c0a713f2293a3f1c0a704de25fa391c0a703860244527438989ba0e22147c0a70a720a3a38fc26f125119fe94490572215191e2928e9c8b9b137c3554565814e025a1dbc3b7148d11962328073141a033c51544039c7e3e4c16b8ee48803029c6b941bd810e06f2084c075101e1ff4084864687fb3b74754406d893201b2184c67f1f3d029e51a828d07fa0c2415b8fcf014d0ffe41688d9161102860508ea0861334dc1848f5687fb029c9278309814e122469b41ff810e024401440a7814e07fc6a640a7814e0abc47d8b8e814f32dc053830900e61fac670923107fe100c61e83fd1a1634c41698c7487fb00e43468a35216634dc23781b3181633ec8b2852b0a4e355403f8d42861333840ff80a7146a0a3415b840107fa1c8c4e8899319c2029c01c8a3503fe1c8c69b85f10e3e0ccc1948bd3182e0d042e68309184a11bc3f193228613338424283090ac9173638f8329182e0ccc5e98d37146a182c6708701130e11b42378c250ac20c26296853918520c4435685cd0611274667081ff014e00e451a860b051a0adc3918d370be23164145846d10561f5c2b487010c66049c3469230932738a44a747239a1630f469b8f25092e15a43808722930f17c48f148fb814e07fc60f8a3500a23384019806f0e3e0a346a6847511f6040c03d87ef11020adc196832f1d4a2f4c40f8c4291f733840ff8c1f0e3e353447d806f146a0a342018d0e91f728d423a80330d1a3edc06589868fd707fc91347a9824e0ada38fcc670e3e30f2053c0a71795054e09781528e3f0b5c66141ff987a491c0818975056607fc6708a3507fe100c5e582d3171e31d469882c7059223ec00b8db908da11c49e98d3719f61c8491691651a4635520ffc0bf014f029c0ff407fa77211f479286ab09c6139403f940f0abe15845db87eb0e3e1c947a38ee7133e49a40d989850bb2338420181ff1a160b24201932b18e901fe23e86ab09ca138c79293b90a72150429f845f0fd626c403f85690e421ea47238433004a1dac2d48ecf1e411ea63d490e907e501fe792853908fa1aac271853f0fd626c423084e5277201cc27d89930f524a2c1f9877713a23b9c198807f1d752746039939300fe27423f5c7eb08993f7e3d586ab09c643127ecc76b0ee20a0a26ac4d50e693f4629c91629f9f124469b4bc38e0e2f0a600ce4905a23952524cc01149113062f084c09f9313748494fc3887221ec3eb887d11b21b442e490ca9f6f11d485947b382621eca5b0cd7d16c2149c7f949b5936a04547d24fb3837637e20c3cf2f030d3dee80784bb03262d92466c8cd0f72428a755cc7127ce0b6a6e0d4050d72291c96b8a9b049d0e2e06593e90715227e1c787328efb088c75544db90b61df20eac4db113e075262acdc12052003c0088c549ecf0e3449c4f658b4e292a7aac69b09f537e624b8c6a804300846fc4e5f84a6397a4eac0a713a93d1e2ae89ae9e5717c498b4e9b814e3a6a462c0a71189045e0538116885b029c2164425814e1092410c16110412e8e0bc8ba292eb0acc4ba4a9b8f562a6a37cc3e12171154e37c8552922b10bc48a468381f24d9207bc68301ed035e02380d710170844053880a9d2f122474b4f139e26304278fca471e3d105e1fe84169393029c4e44a99804a2a6233cc7cd1899193e327838f0cf135ce4fc82ca92cb) (ReplayFast.packedGroup 6 0x137400e818324422d6455441838a22053401186c30f2608d411f878915462d6462690650afe160421989c706c62c748258a32803b137427084df0142195c288814d085a10bc011801d244215fc2c08683096a26ac0cc842303061bc41308785008608da211c9ab0a22008c8e684d90f5e17ec11bcc3b1b562bc20c1cb1d00461b0c11a8789030506660a680230d8608d43c48433138e2c740c1c2371465007626e84df0142195c288814d179a008c36182350f12153c341801d0aaa1e8c3788c47163a08dc51980731e350076050865713560534288854d067e10b421780230d8608d411f82430f120944124817f0306108c8248a330f0608dc58e85570e4a2bc400e819910ca0bfc4fe454f8142195c2db8b188a9b008c36185b7046a1e242a693bd0a9e511c3d182510b162d0c11b8a3a826f16e43568afe8143008c05084dd102e1a9c2168cfd1a4a326425588a9110a11442838b91054a316a050c023102e1a9c5e6842d0072107c2dd85b92086207435589bb1a72125c24a8cfd1a4a326463b8d4f172204dc050481d8046202e03f8d3887a70f4c40e46ad8b722c5c2188b308d4f0cac0114657885a2f342658d448aa70324501442d99c6008c9f6842c8a4b14749c4450b992613da216c42d19c512b649588d30bb2154c2748ffd0ad215fc21943bf877e4ef45a6442d895a142c2448c31091211dc2928889085a33ca292c4890916262c699450b8912008c2ff92631705113e227842d171912ae35681370a15121e24493b2887711bc1cfce230a2d06be03f80238b7616dc6ab81af00460e7c21d8b9b24ae47e45ce8bc716b64a6c41487d3114e07b45d98477205e10fc00685cf08d214245dd8539177d10ee0d7839f004644745df439f80462014011902b009247e481784770b7634cc5c18c31073e33ca216c5bb0b7243520ddc4770095008e67180231456355c2928d448047008c6338d5719c617d4019888b037630fc21693911a1a131421d8881106232aa216ca2b1a8906ee5158ce30046355c60681bb103e220c4538cfd271a222c2dd85b71a8a34e46928e290a72343426280a909562b5463b8657225221da0ddcd57105225cc61f402399c6319c5158d571116008c292851f1c3e4e6c5c48d1b2552331c02ac05d00b6202a011ca2b1a8a222c2168b911a72355c63380231a9e0ab462d80410bea015467e8507111220c45878c3e80ab319c0098a2b0b6e121c02a806119d22cca011c0411aae00f400980231a7233f424b8061013e06340d381bb036e170465c80290d4e04ac692894b164a3332216c88b181a2e442168d38999b13146864c698fae3caa633c1af024a2f3240fc47108a241d440f4c29816202bc6344a2b99c6222c69c89d514552fce2388b909457222c69c8bf3145611b43558b9108e211d467e8d4f09ca185472c8bff934a2a325f9ca2b08da010408f8bf318cd28ae5158041023e029c5f9c1a7185128ae6ab85b9145642bc5f98cfd08fa2bfc29c8d2497e7355c5158c0d0a56355c0118e7b15f528ae019803d16bd222e0d78bcc8a2316e458b45078b7616e489c41af8a0e06bc67184ad9a7230fc2dd926d24ae40bc248800b0ba6353c0088b911a4a436c94d853910524fe467e439f9be207b20d7cd391aae17d4283839f19fa14446928539164a3434256888b0a4a30348708d4517e6176c2b08579035e28aa592c53909ba2c92288c39f19fa355c2fa851f095a3c94686439f97fe353c1cf847119990e7e5ff8d4f0072355c2fa85070c2242bc6868d250a2235141cf88790fa61144666c2b3172114462db851097ff00e46ab85f50a0e16dc23780230c2242bc2928d0d1a4a3514288c5751601141e2838d390912338a283ce7d1a7238cc666846d1aae17d430880390b72125c6868cfd1722008c283852b0a4a32e46068d45065a04fc2ba8511280216a42d5853d17fd39f669c8e7b892a353a723c451172138ce23e8d38999b11b46ab8039215e3492649c5bb060613ac58580cb13fd31a663480a9199923a67ab8b92911714ac256c4c7095a222c64948e38bea3f0a353d38d0d4e229c47488e28d6f1bd435b857b0e9a15dc310870e9c5311f41c4c5390711008e23780231c4741d42274e1f8a4a14ac6014df988de113a3ecd38902621f626f8c98b111111462dd85b900a611c4228419586820652387cb590e1d31066208faa833301d41a69167033137461148d429b83350c8794db38a323a1a6d8c5851dcd35d63838ce49ae709b499e4d5d9b62278416890e69aab3ca42b74d4da086482a0b1c0730026058c0cf87e2888709bc039801304b2016c07c84429a8701cc0098091010e1f8a69bc0730026139403087e29a6339e43b24d23872a39aa541c17f04de1f8c54190969a230bec5404a9d953a28e2687c38f1379181e0f680530c0d342e7298dd08c47465431184da99f70bc4182428b8516388a343c3050d0e3e1228dd0bb1d3a146c6ba4ce1860a0ddc7c14c37a53600c461b4cd993f24752053c0a71bf1332e0538fb289ab029c26a49b5814e26d2661c0a71b81050e05381428dab029c36a46b7814e1ada65bc0a7231d152e053854a98eb029c6d94c6b814e33624eec0a713b930ce0538c32834b029c0d24bad814e2eb2633c0a718d525b6053896c95df029c5774139814e04e209ac0a702691eb605387ac93f3)) (q (ReplayFast.packedGroup 6 0x308424b8061051e4aac44a8beb10620dbc66f424d800a00740118b79049a2dd208fc137023d08fe290938b11fd047e08f8013047e12040208262855b02c4675428f803a047c009823f008230a4131c84923b634dc355424d8bfe090e23b904e847f1204030931a8477008c47f8879114e12ac1928bde846f17ec30a857280d301a400c8047040a0844508418380aa4742054c0a9229231ba091c18319ad001669c800508da048c00e8041023e04dc06d41238306338c5f98005800a34940c1812319c508d611a801c824700740918235823e07e624b8143a0e204de05580ad1865048e0a181f90046048c0a1823524a616dc24a899d0ad204dc58084f500e614ec3a484fb0d3a093a11ac0230e4207e6227888910620d1c61c414383f237e43e988cf003a047c24b814283f337e4444883103f2313c5b141f99bf22224418929b187d050e795868d09f5048e0a18df9111a048a0a1c0230bf6353a091c0230ba21acc00e8df911121f4c4188879187e371c0fc8d0d0162422c84981430b021384293824d181a048c108914c83f300740548c77015e4a6c8388b90828737e444488310046174400e8ced0286422c8498c350afe1604270843303e64a6c5c841f3892e26142b44183804617fc802801c800b0074011925b000a338a053c7210ad1001600e80050a4214640538bfd0e8234ba053c0050a32148427e80a7095622a444281f2814f11243ca823504861e24053803308e2114402988890fa61fbc43c88cf030614cc795862900f5060e00e818313aa008c1958c908307008c2db8c0917be300c24a87830bf61c8414486ab0ed61dc47ef8137160223f437a40a78476029c41487d31bf207e2053c23b0892007401181f30fa6233c11b85f108de18240c18c03023e125c3be84fb1996029c09b868d17ca09dc5ac89710c6108ee00e8b5f13aa2e2211bc023046e07e66068023056605461958c94800b16ec2db85b902a24e2425585050a0600142e48457111220c40fc423796be0cac5b641f9981a060e011832b068e30620a8c8a9110a114428381831bf205440f9cdf90a0e391c159801d1812315c08f92c4830722a44428451172210ec4548885115e20c40c18c390bf22c3a0c1c507055a316a0a8cb8318a20ab469940c38aea50043f340a18a722f8c272828e803b16dc00e842d01422c0411b85b7003a2cca050c5b70142007453485bb164e2f342768553163100760508bcd0b76060c585801d09da3c6a00ec023014205440fc807f018600745e685b30eee2ff40f98cc083f307e40c18151014216cc11d80cd1ea908ee2dd8b0b014214445e641f983062bc42dd8b0b0b722c5c0a880a1179a008c3ca87890aea15ec26f84dd16b22a8c0fc8b1d04762c6c27d862f268a01cc46f8a3311ea454211dc3031e3507e621993bc83072f3406780c3814210b42dd8a6114c6030c4f584ed047d030e5e6842d014229842dd8a6312aa16e45338151003a00e4217841f0206030c0fc84fb030611b422c8575181a349467e93470fb20e7c0298d4f09322e420fcc42d014216ec53184eb047d05462dd86571616195c5888bcd01423c6c2768073146629840fc801d00461b0c3c7823b0f12098c0a88b1f21d22ff211fca5f086229920fcc01d179a07cc0fc8c028143028400e80230d861e4c2db823504861e242dc823f045a301c1e3865716322c5c0ee9233196e089c51989fd04e62b5c20688730ffa0d34578903d163a038415f423f81420e7411f85a7085a04dc1e98b1108462bc221ec6a3049d108e00e842d085e008c60693470a1a34e47e8878319fa11bc6a743d3803a10b42178bcd0046131c6868c0d09ba15d467e934715f611bc6a787831a710e76050801d085a10bc01185b70b720f4c59e8b190306303426f815718ee16a48cb876b0ee21ddc5998ac5049e33149a3853b073a4e5a1e9c0a109d611b42c8842d179a008c36187950f1e169c1e9818316362c7c68688110be218421e9c5a7014213ac236859109ba15d400e842d085e008c36187950f1e1e246068cfd268e0e7c59b868f1675028600e842d085e16ec2db8b2701420f4c2ba8b23268e30321e9c6ab0b7616dc59381dd003a2f345fa850a814316ec2168bcd01422c2a00ec42d179a00740508023087a1acc8708423003a16ec58589ab09b244a41e9910321e2094c2a784e90a9a1514524454f8d661b8c469454d84a616ec58580230d6613a42a2922f0b061dcc66043d38846007426c9129157e2c440a680230d861e3c11d82350f122c7c1e984d9135616ec5858423003a44d43d2854f0a9a13a22a7c023087a1acc9178d3889b326ac2dd8b0b09b216cc2a68023087a1acc87085bb1616108c26c85b304422c7c2c8801d0412151c3c084e9065629ec33e93b51636386c55f454d81fa03e469544d9887a108c4d585bb1616008c359801d179a1dc43bb90f109b2307c288d4731e3513665b588d2887b108c00e814d004616ec2888b0b162210f426c876b0b1e094c69c807f239e13a226cc14d003a108c588843d0b762c2c28880230b66202c1a5443da2aa2afc01186c30f1e08ec11a8789087a162458f83d387a62982211c5b7003a060c58c423f8b6e2ccc2168b01046f10c458c419998fa22520c1c42d179a02862638d0c803b028432b85bb1616028432b85110d4e008c2db84df09c2) (ReplayFast.packedGroup 6 0xc0c11a847f0dba249405484eb08fa11b41878101023e35245b9820b0a1a151c1bd411f80d211dc23e84eb01521a6c351830f06020c0c49281010776117410c820d023e152a22ec30308da02fc61782b924821b2c21a8b150ba209742a28b55035e2a0422e8b111d5e1c147d8445d975612ac5918c9b22be1d9a1ddc303124a11ac2ec9433185d0c3e11a847d07761174187850d86ee0c0c47c8925071a062a1ddc0ad015e08d423b830308fe1b7449280a909d611f4236846b061e151c1bd8d49185d0dee12481eb17b251041978cd516224df475784a90e0a3cea187c0af01560c3a11ac4eb08fa1204773910b046a02ac057939d05fa19fc2a3830f96e630ba11ac30301ba13ac23b84811dce442c23f847d221a0c0c34d86a305fa19fc08085450a8e2dcc127811f886a30ba054c4eb08fa1204181804701523b9c06d830301ba442c10885c10a8e0bf433f40a988fa11dc05483310606084410e821f002623ec05780b10b82047c66a81b595ea2c4208fc5470b1902a61818c3d25b901a618180a900d211f427581b51c22444c08f41b580d213ac23e80a9042208141dd811f8e260cc49b34069860602a40c18069023e084410281b51dce2edc9bf8541046906d618181b511f23a6c1bd830e823f02a409c80698d421f2418180a900d21cb41988ba880d3004c377850d00d23842054c6a10606144428e811f0f923c1c2868525180a340c009838f1dce179c3978bb70c420c04297807f0dc2150459a838518f602a457a8a3116222bc473287191b35147635087c91e0e1474288cf0708fe11f427591130a21149652a8fc88a3b1434288c38f175114363d186f10fb9142e350889e8a1348ec399450780b613a2282ca790ec627ea281c24f0e9a2e820c1c8c503062dba27ac0311489136619c83e30d5112f601d8973105e1a7c41488a716ba14242ce90588957362c623849b93d642fc503449999f2010498d8dd511820c4a1c2c55509ca0e12238c3570339118635588fd0b55114647b8566889f17d46b4443b815e476a1a6c0e9069910b677486aa884704a44c943d38d320082112c3ef009d07ce17582c6809f1b8c02741d98d36093a027c6df0d6a0a240ec87c5115a08941e98f650ed60cac1928f2f1bc2513c211919703b61cdc18a8b6705fa07cc4ba824f056e187c7cd92890dfe0034027870f11261aac36e846d18a6253c25d904125422d920f9c1f312cd108e36f86b503b21f1411283d3064a0cac6f08f2f051222b43b5824f05fa0d5421d86a9003e0b1c3f943559a864c72112c1d9044a35841aa88f91de50d5611281d9065651048ca82a91201089635a828903b222b43e2876b04320c94127822506aa0c5c1a989a50b823b9c02d8041005108963e282fd12ea24947bc8f9b197a0ada0ecc2250ee20762112c22507a70cac11642258d6a0a2411291970df202bc838830505d20b0c2f58325056e190c27d4225a32a1ad41959441044a02bc67f82c700220ba418f832506bd089647591950d6a0c94a278ce11ef1076684783d30ed60c94127944f060a08940ec826f08461fcc36f8325289e0c141128b6705d210b421dc6fd0863158c4b3442d8d6a0c7c008801f00320b342ec86ff1ee64f4c4ac44238dbe0cac79786b50ed6093c1449197256a0b0c5b387af17ce2632112c6b5064a1dac1e9828911f224941128f79063e225c161804116563ac2112c28916a20d4c1aa80f7134a0bac07f84bd02350766192944f060a0f4c19582251e5e47dc8ff81d9182e47ac5b384fb1b2a3d8475843d38d6a1e741e98397060a0c943ed43d38606004c45643bb8012444a1cbc2df072e22fa176c2ed25ad0e7e87794411ba100160028822873b00148cc4245800a091215fc0050fc10ab6a0086a4844f09bc1138c0704a63702147c7c31541098e3a59214849b01748e8423f82fa1f8a11dc21d0f4108d6272819c835f35f45b086471d15066617e893682a32c1c4fd8a5f159e1eec0a3c9470472364a09acb0714be168c57d413198823fc2091c303015e24948388cb31dcd02a65b983f08047126c06e88f9071e1cbc4d386f31c6100761058134800b34e400e80050906008c2fd86150e4234f2002c00519f900760028cfd028e02a40118123026200746568c311a2e31145fe832b19160d1c94784aa803b04c40918147015201bc23e81af003a08d46a08d2102a206646844151815232d46228c0900461d0c0a84235803a06bc0988123015235146928519110d0666a0382b6803b06bc23e8131024602a400e85bb0b6e16e461c8c2b186a11d411f851917aa011c579899b15ee2be423084dd19d104c669c80a900de051c0cc4123828e02a40378123046a06bc66d813119a6066644882b68263048c11a8cdf015230842f98147193e04c45f58199027a31fc11d84aa8333048c11a8beb003a011c66f80a91842051c037929b1052220c61483ba8263064c098851d2471051e05480230332048c392823519be30840d7833119b62fac0a38cd30a4a08ee4c588ae828f06bc23e80230d6614e47e88b250a1e00640a39103068a11a211ac01d0046012423c917a833334e46a78023066206bc39280a90332349411f8c030a3208ea0ccc47d0a72157a054cb91049a08d46188199003a001467982ad01523412050c49701410936002801d0046048c12692291992))) (q (q (ReplayFast.packedGroup 6 0x84c0ce443184da03ac49e914a885b00fc6b74425807a00ec6a944139db2428451043f38bb24ffa1f8cc0721c50f4e6e78e4905a639521ddc6cd1a790d3e3948412828b0cf419d8145069e0c7a1d9ca93042e260a1d6c47922d20eb423c800b1da638bc1d982d31e590ece23c83ad24a21244817800f001610fc2e88fe91b6a3b4c94d882920460b2c16f82e903de3c021d6c4790a722c4a1c8c0bb0b0e055a1b8c565056d0d7e6da8d771b8a12f46df43518b422a0218bca7f23d10a1e04e880684bf0c1415385508453442c2a2867e841b0eb41f841d7a046213c54a91d8830b167c51c41638ab6436a079c1630e3d034e2408f22817b11bc85940858162012483c40818d42347203bc039006600fc6ad404fa0ca11ac30e8a70809b0fbc31e89bc8037006c1b186df009a269c1f789ac809b0134329801a809b0fbc00d86df06c6013c0268732809f006c36f8bee809b1b7c3e18b9280370fbc00d801304be0d8ca27804d00ee0c1414c91c901021b8c3b58771009e0f4c1438d2b120902061b1944f060a472414c801308aa07145fb8f8316ce0bac27d84f71b7a13a46d283a108b60084695833c80ef0d8c026825f003601dc02790650ac60cd410f896680ef1f1402682fd0b4e006c12f836304c6515c5238077066e0cf49eb8351010901de17e87c504c6515c523874508aa2fdc35085a700263b9c8fc833d1ac60e840b491d100ee020405e408588aa1984617404d86c6513c12f801b009a0c143e2919500264e0c02786e306b60a7c26d404da32a2fdc4758d1f1f06092412c9013084a510200dc3ef004a097c1b18185003641942b18967041a035406988530229006e1b1825f030a0fbc01280cd062e075c00d804d06a20214047c76b0ee2093a042d18513860822026c25f07de00941b18185062e075c1b18e0d0861006e1b1825f04e20fbc00d845506a60cac494808f056e495c026401b86060d8c0798bf708aa0d4c042801b046e0ada0ebc20d01aa034c6a3885309ad06161f7802504e2075c9c191950db64b8c0c2835f06ba0cac116822901aa2eb20c2c025030a321a143c29d1289097e1b1944f0c6d07360e682bb1265097684d876483f3031c4fe4123984e4302078cf351c760b4c77040998d560bfc15380f1024a137c158809881e31aac15883030bc60bfc0fc80f10cd6189409183c7067903c617f81f90606049415984df0562178c039810301e207f40f5924f038e410425d8b651ef6097a0fcc689024a137c340903f05620c0c2f182ff0f4a19ac3128073054e097401281f9038a03c40918a3119a20a1c18e892c850f1144629425d878e097411080cd0b6509763358fd7024507e603982ff03fa0c0c2f182b102520a9c19e856102d2205408c82b3038a07e40ce842d124507e603982ff03fa04942b087a5202614f42e683f281e307e435584df05620c0c2f181250f4a0714039833d24e23f5c2d983f30ac2113429e80f0846b14f42b041f98d56138c26f82b1024a0bfc08c81290cd601cc1e3823504ba2b3c0fc8a2684bb189499942358d56138c26f82b10606049408c812900e62c0c51e81f983f21a2415992511ef6166c11083611aa216ca0fcd24f1fad048e039830312262b5c9998b1a8133493c34486810f5601cc143837523fa259c9058f6d129e469c1ad406985fa36c2011c30300d21a8417e812303f22014011855d06020e641c886df04ba273c1dd402380460c0c0348123100a07e478382fd0d421f24009869b07721e8c04c84ab1d9e08d417ac3b30d5508d618180690246201404c82f5029a1a6c3e4802301ba1a8417e8f0703f20ee43d18a9f071e0cf476780130452510435582350ac2077425642f586e201a418180dd0246201434d87c90d420bf478381f907721e8c04c84ab086a0c0401182f51cca2bc402387f1271e2da217ac38f05ea285c600832b1f1102661b8830300261f2403486a10246201434d80dd0446026417e81f900460c0412e83bb87762c1a04ccbf9156218041518098877727ec53c8f15159d0dc63508123060607e40348311900a273a12ec9cf15e1008e1818069024620140fc87c90d4223e406e8f0705fa1c04346846d09d6155c7ce869b17a60ee47938435004608741118b7303160cfc1c182b706a209745888e4306e20c4431c8e988623233c46a884f10fe317473383111cad0dc61b8863911ae20c41b743719ff6149c8f3425d8dba4df47578a21161e20b4415885d0fae0dc431c845c80470c0c06e87c90d420bf41dc87a309563c9c1808013077609744cf8f89071e008c2b78ebd15ea219464044ab8d421f2436f82f515661dd21ddc7c90d420bf41dc8f270f46155c18188f917a60c0425585a90f5a1d441dd838303150eee18187c900260bd41dd8ebd0add12ae57a8a3116224cac6f9943d0a323c7222ec1931b850eee47c86a903163a6c19a43b989e21c6c7cd82b682470bf43508303071e24944c082b706061a841c78fd517521bbc091873300263bac6aa43b38b521d4435b856087230c0c4928733033207e4773437b809240ac4028a4c83d32dcc5a9827b033a17041d98b9f03d10c3e1c88d54846b510419a8a4b0aaa158408783b92869047e3df8d72820314fc3ee40a98606037435180a9060624942758fc90162427c29285d90bae11ac2a284bf05fa1eb2054c2fd08ee) (ReplayFast.packedGroup 6 0x3f3400c85f901ae3ffc1578f75161e20a44179023110621fc991833f06823d2c1e2851706a90f162178e9d0a423fb452586bf27ea31242b58fdd19ee499c79c40d79c7e149c265916480bb3fe40d9805d07fa100a02ec05b00ba005c08e80d686ab0acc8004349892e3fe2185ca9d24910b9e0929248853f01cc31b427587de4e7a124c3e327a20c5495a829f20161d4c4b742278b4a25320dfc2b11eb506d620a8304835b09d478b41a185f22a020bbc9210e6905d60f183d30a4e4f2208acc79116e44c2038c073035a06844e4406980d2027408a807300e2088c0ba407180d20274038923b00e6045456b81431dd604c20bac041028633fc617407180d20acc1c68073022a05d4574809d02861152034c1651ece05d41378165078a04540b2838d038601cc4028ad715c209bc41d8a97037e2b8c0bb846d02ea2ba437480bf13ee07ac0c68069060a125423e84f70dba1e0424f8227036a3d646d380711d7d089e6bb8e771c9230dc74c41b58a4e1484267853511662262038c071254101a61c6816515ae06fc0ba8ae904de20ec54b86e91dce13ac03482fd0d361a8c1468adf050629dc4a4873905ce243c250830b262905d608a8073037a008c27d412182ca089a08ac38d02ca089c08a83ef15d60e3457083c700e627dc0b2826f031a16440ba875d021e2b8c54b86eb02ee0484421885912162b5c38080cb05ba128c36186c90a1a0ce418385cb069104860ba811507de2bac570807313ee1ff444d8ad7019604848e2855d159d05d608a859107de2bac1f18ab50e7e2b841e38ae902ea241c4858909116623d43fe889b108204541f7931515c22bac363838d078e01cc4fb818d15ae032c16e8121238a2b3c2ac8ae30dce1c2c04e931d02da14dc61b8d6a824301cc4fb80cb071a05940e1806f021504560b28de11e5e0d52057ce851b7d00261518387022a0874102800905fa30bc19184ee8013049410e820504220c147a78047271e02bc09082eb1cea00244c64115871e04540b28562822b08740128047022a20f40588541036a1e0410f82490ed106d6023821f043a04541248025107a02bc29e80b1100a0cc41578f57070e11b4182924505461a340da8db71b4236a401889c114ad045610281151d3515ce304860b1df5155635a86d483c7078c76f44559a523db21c1c38308a90d561c683548887110c75141bd82ca4fca0bdc17b0379154e0198fb68a9f17bc5e144d58dde135228cc0730a3114463d1851089ff0ba46214249849213fa00fc00f003d02ae1f380aa806b245401a4229954a08a20f9c0b303e513d601f84f48a9b091c72f43bb892a0eea2a5c217183514ce2178ab683c30784479407980f20672089c7ab022514962028e688a3b14ac2e245198496318a288c79b15f9140e3e18ab089ff096449340b994aa02e223dc79f1291114e18a835887fb2bbc740437ba4d20b365db8ee68543032c06789ec847f148c3d941e98b3e074e70a91e883770bfc27d40db8e960f9c4d640ab9c160c0c1128d3e808b0b340228301015603847b640ab808a0b342ef404585fa1a340e98303008a012440280dd01b62494055823f22d202749e58ec11312447a022c1bb03d2012c166804505fa1244817843f0abe3b9c49c800d0022173c1508b590d361a8c3558c1109d107a624481bb831a0bf40dd846d013a4f2c1438ee7223e13ac2e781e90d42446c16682fd163a0ff488f85d30ba2173c77380451a9a0dec8708c4d05423374905437b83f626c41188dbb1f823fcc029921883d309bc808823c837747e4609404586060bf4180804503764a241d6869b0d4611dc9bf8bb71a5a13940c486fd2766012c1278315067a2ae40f4920a83770a941d681bb03850116773804508f50b361bd9257059a1224399911b0a1a11dc23687011db63fd48bb8fc4863f200c924819307a50b3692784530922114c9d9880500960eb421f902f0ba2174c007801115e20ce418f8315059a3d7a18fc339063e080c7af4453a49e4ecc39944278822320a1bacd6b1b020b5c6ce401f803e02bc45e435d81d2326c8a5830f8fea1e1c8954055808210ec2298055024109d66b38d891b05078e71c82d31e65067e3d1832706b9027e26f8502805b01dc53a8d7b005a374a015c1270026143404f849703664e4c15981e3095600ac3318c7509f500ae159850d013e125c09393930026078c88e8ecf00c24b1421382af036600ac2b78bfb1af217ac4e589b31a260c749878274813f0abc9b182b3054a027c15790c10a1a0cac37086d90666049c0098375084e17ac0cf825301f2138407f83c1058e19a20cfc6e1024e004c36c809f055e0dd421385eb0a1a0ccc27486670fe5027e28682af024e004c1ba802b00c21374272848125b2027c39a81ab033e1fac1878f8509fd09360cf824c8a1b356448a8035092200de6e5803b1bad00d601b8dd3006a39020e6c84510c20732283c011001a0e341bb818a89cf093c8608bcb0e610c4e00b800d118204746ea831289b71b7c5f78d0e89af410c0ab84e70fbd12fe8218667181504860129047015e08141088121005213bc175825687ff0ffc4b9427780e609dc27d44bd9f2212b672d8ee28957018428344798e0e238a235cfd90689116e1248259202631aa22ac653194911461fb8a52885302a424e42138cb210a47a84207840e)) (q (ReplayFast.packedGroup 6 0x3be416f82b305623db4014846d0916059c0dd9023052a21542e18ec3254239ca0ddc7e51052065c3d88eb9006601f20b3c0d50d420a9c11b80811df20b7c1588f6d0052122c1958167204620a476d8197868e3eaa0b3c29110aa0d0479f40f78ce624ba014c16701020ac47b680d501ee04ec01482a7066a06ec50a8a2d1c1a144c0cb8fe08377035435080f701020acc11b9077032f40ac4b3416781020ac47b680d50d4217ec1f980f7004a04ec01482b3046e0a9c0d1832b1cfe41dc50a40f781aa1a840b3819709161a8404080f709ee04944dc920a81ef03542fd8329027603dc01486a1046e0a9c15884ed002618dc1ad83591cfe1eac12c84e90cce097a0cbc02901aa04ec07080f682cf184c261413b82ce0bfc00980d50d4208dc04085fb057e0984143813b05fe00a40cb87f311f224940c58e9a832f06ec1768196850f0ccc130c16705fe004c06a86a1046e17ec04082bf02ce03542fd82b11f2a06ec09d82f905fe00a43508081036a2b6c1f480dd241506ee0b382f901aa17ec1ee86e50bc21ac435a8cd0832f0be417f86a109ee059c06a823701660ed20b3c2f905fe004c06a86a1046e0ac42fd816707c24374123824b09ee4efc86886b5280a389a0b3c08105f20fac183413b82760fac158813b289e0bfc06e808112cd04ee2fd80d5054e0ac40cb40d58d42194c27d86410276035419981228277194c38a871d0562020404c84e6824704943f940d581aa190415982b1024a2f2c18f40d58ca606ec329802901aa28f44a083c7056202043128a2702760bec04c8a1304c21ce409191e5143d04ee51e8a270f82279c73c934881ef0ac40408f6c81ab00a451e82b10c4a03dc36f8e6b1482289c06a8d3113cd035632080250ade04ec01482b11cd6289c36f8a4105f6284c99087f3143e03546138cf081ef00a451e862501ee0bfc17d8a2703fa284c36f8673083a4cca07bc029141e28f431289e701ee1b7c52040f781ee34c451340f785f2455c509406d824a403a014c6a1135e01b41858081056200a4159909923360a1c32182f900e6004c2fd94051e42059407b82311fe103de0b283330cba16c2036c30b0102194c15882870bf601b40b283a7066616cca1e406d98da00a61d286db0616059c0af808105620acc751807300262594153924501ee21240368028874b0c2c19982b10bf60c2c3298081050e05941d283a78b221b9492986b10b1616521d2c30b0ca60e947c786fb06150e961588081050e05942fd86e5250e0f3a185c2b101024f2a183cc2f2482259a15fd253077d095606e89668427300473241a184263982053c4251c81020624a808100e6029a040c2b1092a13ec24a80810c2e09520cbc8cb0ded03ce8ca82a881b7105406d804d07de0e3c48c40db83422b845008b3b01b608e48c98b1081b706845708a0101b62b0c59d867510da23b443588610e7e359420a8b37074a0c1c07981970bba1b0c19d8009066d065e5008ae1166e02fc90e8b230e7e19d44358861074e0ae41d2830710da23b410e83ab0bba2a04361868901fe0f12079c0db15862cec39f81a11aca2b84500867510d621841d382b9074a0c1c079886f101a105459b842f029a0afc0cb832d07562a043868b231d120a6418541979472404ca188a9d032e0e3c70342bf95861cfc13682be885f2b84500873f04da0afc39f8ae1140219d44358861074e0ae41d2830710da23b459b8c2d07561774540870d0d862c8c34483c58b6a0ce2079c0f308290afe2c88fa0832f063413683f5154e2a740b882bf020a065a06dc1a114022b8459b80db078a299206dc1a115c2036c59d83d7085e063406d8b3b07c628040d08ae104da2cdc892886d11da0e3c588893116661d5495a8a9d1e9910be51c815d082b299459b81a115c228041e2c0d9162106860d083c514ca280459b83fd22ae2cea1fec3eb09b50f1659b87cb072a0be42ea944f15022b0c65d8b3a875742dc50043558c92508208ac1150ae215b45de434980c21f720dec7470e8a35b2026c4fb0dbe142c3e186df0d4223a41cc804c81e706f427d40bb82ca3632049c089012603ca059c0b3017613a20bbc7cb02ed0cfe27d8f5508790ab60db89f903fd053e08e843a825705940a740d9992e21c4470886d107e21cc44d87fd07aa031c90e87c1073644248b990d91e621a4433680e5110e4a6c83184cc81af004c0d381b70122021c35c895f13a62612069c66512d1017e8b188a080bb501497584aa80b73b941aa8ff90692071c7dc805d00b606340d981b71d3a2c3c0aa882f1fda21fc02f82b3200211bc7e6926b0a72176c5f184e516e1017e7dc803f038e10dc3828cf713c615d4156405b80ba3ee47fc805b0692049c9c98e9d1c7e00fc0e382b3054a4004788836f105220bc3e9902310fe017c7e6846f10aa10dc45c84c705a64bda02fcff90692034c7ee88d124ca3fb202ec05b06924f1c1a4805b0082071c7fc818d00e606cc0d381b7002604dc74e802902564cb40f580d880b70acc80082af00be3c4406b805d1d3a01847e68ff906920dbc41487d300b620147dc846f078a32fa02dc0d700ba017c78880611f9a016c7fc818d130a20147ba8e9d038e3ee4587815510523fb48119323067e0d047a586bf0755035e06b83551f710f165ca908086ab12447fc40d780ba3a7402f8f1100c2) (q (ReplayFast.packedGroup 6 0x482a036c06d024a0bfc0938103053e4922081c565065e1fca036c099019a01b407ac837126901b609280010d56134c04c80cd001e049c081806d07420ddc01682b70412501c5db8b810cd223c2036c073037e1af2000c001092a01b4092920a80db000432982ff00e601b41b182fb01c212542768025001e00a44dc92df2482045c10140d1801e04944ec406d8002125409380290aca3db2027ca8516522b9c638909b0a4900062768025001e01cc18182ff024a0bec06882a3018a013c15c904300da13b48218127001e11b404c802500e6040c14f80e11fae429425d904100022d942d592db1c260b1a027c0d1054603140948119024a0bfc03980f5053e0a7407080c5053e13b42368099019a003c09381030fe6200c9e4907f009e410408a8fad1dbd04562be84711469013e3f9800124f60f4c4b58327009d03d606882a305cd034617d812505fe003c09386dd056e0dc41b1838f065e1fcc276846d004a003c09381030572410c06884bb20823d4c72940d189da01cc18180d080db01b4068ca61146608ac56b860f2136325a062c099012e458204cc2ff004a01cc0fe83031e3203445a48a6b147a2b9c162887310da206c44d883f018a11b458d80cf0b4a0262062c02500e607f478c80d106062d245358ae70d560b144398869022a21b441f889b10360c0c2698b1b019e16946ef9179018a133c26883470e76418a068c0251e3201cc0fe80d109a603d45298aeb144a2b5c3dc907b0b4a048c34988cd11ca237439d881b113620fc47680c50402133c16e84a320c625ca091c67305f629da07ad1e906fa1e3417d8a7b1512290c2d28fa081a3009478c807303fa1aac23680d11e32294c5758adf144a289c56b87b90ce2169434988e511ba206c44d883f0131034617d8172813313446ef91b90e09009617d8025024e02640128271024e15941988125030e048a04cc32f0ac900e60928966804b0bec0688591038a0bfc039803900360c0c0128aeb15ce29dc07a891107c623744768ae1046618dc12480991f15092617f80d10b220c0c0e2802500e600e400d8aeb01ea049413883e303b647dc12487390eb60f04195840284930bfc18180730072006c57580f514ee2b9c48888dd11da04941f18ae104662a5c31b88db108a19cc1fd87b9001e0e743af83430d860b8c15c82d5077a02647154233932a092495a8ae90e721b1c3db402585fe01cc01c801b04d60dac1b28275078e08cc01283d716960924557427585fe01cc01c801b04ea0df40e98a8884eb01cc00d83031342240c5428b47169209243dd9179158e1e3489640d1838a049417f80730072006c138830301a209d417d80f504d608cc142837d166d0a1601c81c500e6006c138812501a2344413ac12505fe0bec18180f506ca08cc135800f060609d45428b49158e0b1415d873f10d621b44868861107e45bc1d182d90266441415e427586fa2a240f48a7a84670f5c77b40f581ea2b9a0e2c12505fe01cc01c801b04e208cc2c880d1038908ce039803900360bfc1818a3d1482289c0e282fb07ae284c0e98673122208cc46688db0e72211489e9360838b01cc1818a3d1482289c50f82fb2642284a068c3e3219d00e617382fb0072049462983e307620b242ec85d105da0eec7b6403983d6003c0938103024a0beca02900f1eb23dc470790671ec600e42f880d1086d026608c812504e2025c86791f7091e02642d484ed0aae339a04bc1c504ea033404b81c50e361ea213ac7a31bb9071636f87c30e56033436680730c8219240de8a99051209d419c4097812e1cac36f8285019a06f43664097979e0a143e180cd0dbe049c0398129052a025c17d8ddd037a443c0e283b9047a1bb451442958f861b7c09380730aca2e4a143c8e710ea449c56741c587de26f204dd00f2086492204cc16904a205b40a681290232049417f800f00e615842a081890d56071422d89bf078e026476c809a84f30ce41018c65151d098e4ee891a84831b7c28142359976287a0b9c37d062d03d65758a7719762ad2007c00f08ee122492b81270ca9003e007812727661592007c0f505f60494817843f001e17440b940f580e603d42b042099ebe25ac401860720fd03d617d80f5024e495c10440f5a7660eb435580f524ae01cc832818916b2052435f85690a2a18ec2748581084508ae56c8a7d161a2c841358b4e841310fc81785cf1eb9081e2a1819c833749241d790cc813701cc1818a331226066c406886f01362b5a04cc12504e205941b1856104820264115901303ba3e1a04cc099023204940938165040e08d41044099813251cc025811904e2095c0b2856904821c9c3d3839105fe28bc09281270b3508261b1804b005a040c0b283330ac215a429689a70c76311ca398157052d07160b28221041215a42b0854104f216a436f87c3038a098c09190cd28e509e610481650ac215041108025046a0d2c25b8a58823b059400d4055823a0152130c21d0271097e3508428846f065c8e841bb88e630da0cbc1ab008606c40d98073002625b42708a4e82cf1a8c3e7413b872a00a409d8495168904ee350827909f50356333855080f7088c10f83348053020476d802908da0204159848b0d42035415382371b7600c477c8197105e1fb403d81030276491415980811b7602041538f0901aa1a8415382370102) (ReplayFast.packedGroup 6 0xd401583030026010c3508091249202cc8fc884900ba13848078a6115e207e4704405d89d2067492481e702ad010e015804303663db2021c0350056492402e837b0bb201841288259008501864fc943280bb1aac0158303002605fc22f81c1055a46d493584d7201e078458885ab034100d60158091006a0184355802b0606004c49184e5008726147b64035805609bc0b286ab1eda069c924867d006a08b479784bf09d100d633e80b3006a03fc8fb82c6806b06740cd84e880570c0c0158183004e2b04181802b049a009c17e82a5060233e416385691eda114c31b402b804e0c0c15283010d4233e43468043093200ac08c86371c1a01742b386dd006a482ca1985d924d22784458882b1f8a3fd46348faa80bb0c0c18082fd004e010c015863709320a9467c904d0ad22514210920a8087009c2a4830317d100ae5ed80278d4200568fc86ab00ba009c00a81a7036e00ac2d58043096a302a021c3030f923d5400a805d004e00ac2d585b30e9210cc12784f101ea06cc35584e904a618040fd8c491d4d00ae02e8015036e009c3e486ab060601340ae844d130a138407f802b0e5e18046618ea680571aac181805d002a009c026844d130a13942d48f55002610cc3a882a51cb90056013805d0f920c0c7aa86ab17521ccc37992d9002a34ec274809f02ba09bc60b80c317460c0c02680130b521a0c0ff40158e6639c40b2919b0029009e02e83031eaa1aac009802717524b640158087032e13a407c8d188057009c5d492d906061f247aa86ab00ba34ec27480230256430426a873300260bf40488087280a043c009897902b5009e013805d00460c0c7aa81b3034e156c0db8b1105fa05d44fc82cb02c220842f084331eed009e02e818d0f92008c1818f550d561c0401381b3034e156c0db802b09c22614021847b01721e8c38b8aed0ef2048476581ad1b9a387471d8e2d007a0f32021c6ab09c213743528c0b08c20134226402b80461c0434690a50056410404b86030c1618241bd82a51df9009e02e83031eaa1aac0098ba925b2010c05980bd03321e0427482cb0886009c2304199a19a057404f40bd80463b247eb4043a1821f2426a87331ce2017401183031eaa1aac02180bd0fd1043e08784b50add043e5d487330d5e39c428740bd97524b6418187c91eaa1aac02e8d3b09d2430426a8733021e004c04f815d04de305c0618ba31d9e273425c81fe813f16ac2ba8015a1821f2426a87330606004c2d588fd002a16ca021c01302ca010c8cd809f09563f5c3348e371c31027e043823680bb008c02e920b00460bf4180805d1faa3a344328f6c80bb1f2401186ab060600ac36e82fd054a33e47aa87010d1a027c02e92a903324f243ff907f017a182c07a8633134e235403f887f02ea14ca0ccc2c702c210cc10140bd8d1a4f244b580bd0ffd0176346805d00c24f244b587ff017a41fa04fc303054a33e43e4802306063d540098ecf17261aac38b843321d2158417a8685013e3f5a0c3c33307a5060617e817384f20cf202ac055208e002415b407180e24b720a8c2e92501032606491a88253099c1e541258002049408c8304824f0f8c9e8412582320bec27d41198232048e17e8a788233048c5828a511b2205f408c868d06d20d8c0748acf04da251c092806f010e024480c87fb10e210341e38a5f02ca25fc2af897a824b048c58280e906c63644528817d159e251c98e8a5e82470c0c4fd41199b2204641b18a510246049418181170dfa1a8c34d824f024e1f3409441278d361bf4351824f0606045c7b581270253212c3a481ad02a1049e0c6846503121bf426e83ad0a72139409390f303f626c42cb8fd71b9a387493c8b10824f093c4e3819f016e1fca092c11906c629448038c4d20ae19e427184dd00961a8c60f8fd715e1048e1b18a510606045c06e411986c64f8452841179c1a06240b28b08822b05941f84103832607d42948c8912e503d6242824f0a7e0d22068cd3b150503367ce8f2e818b004c06e931b0a322a0a04cc2fd2511025e2f98ce480e71c44885406d8bee0ffa027c5f7235900e61cc804f0ca600e2027c0390aba1ccc2ff8e968073013c01c8733034617fc22281c28073013c2fe822f0071013e92b8073092211049d9800d09f6066415b40398386124c28440258f3614ec5e9400f9c1a144c0c090da80030004181800f1606003c000802505fe16b45678a5f050e0bec53c86732211003e007809700da0ae4000802500e60bfc0fe803905f6049c039830301ea19cc7318ae9144e478431781e5268a1b0c46f88db0aca23d44228f6d22a20b8c2b38df5152d00e6007809700da0ae4012807305fe07f404c80cd06062b9c5358b47147a14948f08bdd10e62cfc40d82fb280a013ca398b1b01a248d4091839b158e14e48aa8b40801f025c17f811505f603140368039219a025c000802505fe0b2492083f300e607f4007881901ea0df408b90a501c103d65438a770d2a284a062c097000201cc17f8d908073025c00080730ad202641f28038812f01b408c838f0132136c1e380c50c82025c99a86ed0c9243d431280cd01ea0bfc0818ad70247003c09291fc8207009403981fd020504661c78099012e3db208ac303022a2b9a08bcd910c5e2ba208ac07306062d1c1b58a3c8207240c94f869080db049404c806d012e))))) (q (q (q (ReplayFast.packedGroup 6 0x27c2070c00113cd037e0008a0881bb00044f540d7800227da068c00109ed03360008a06818b000450140138002004a061c047238102f686988b0817305c40e740a18b26166204fc0011d6d025e350803c812300545814027804e0b32033d39d00ce1f1418180130d420bf401180910546025c27587ad013e028440285630a860aa434d83a113ad0286033821f0606249417e8223012e13ac06687ad006e1a8410c80ab0852496c2238144813f0e3404840978122019c17e8223071a02ac181804d060d024601b80670046087c10c830301222d5c00d804d1ed9024601b80671dce0c0c47c80ab0f8a0bf49208223043e086427587ad012200642c2931f0d523f6419d409180363202033c8271ac21d24079908b0e961dfc3e288eb0606004c35082fd253a03741128067055e0a8c19880910bfe090c31140918d421a3436e8df3191a295ca1e8af50aa63e4474c8159025e3d22033c303104e03740798d610e960bf494e80350122320200cc17d006a4c7200ac015012e006200ac01906060bf400a8b0701562aec4fd8a7907162bc200ac2fd002a00642028b0502320c0c52f89fb018e141200cc301159d00561808acf060600540918af113f63c5458340158dbe0e3c35087330f922e4c39780230d1a0da4376863b134e4e0417e86ab002a3b9c1dc8bb7001a006407e806709d240bc0b1931d280a180404f8d7908c2078a04fc5910d42090409a409786060bf457889fb1e2a29e2026c04d0ad102461b1801b023a43ba046ce0b07ce08943bf408980520ada043c2d71c4101e603c83150d7101b63e189cb051e06f49c085bf16fd018667a843280bb05941cf4057a2522084523916c807b000427d4037855e00d601a82a528f20c0c009802b006e383402b86370ab200f202bc02b0087125c7b6403d82ca022406840378056027401a85631eda006c0158035054a51e42758637024e0384181806f05fa0c1c1e38037007a28145bd9193169500f67d39315081a0dac4398a1312ee279a01bcadf14ee27dc55a82bb01963aaa01ac2a50e02009c236864d09d6008c24b8481091a1ccc4b38035066600da01ac68d2416037c7fa89b9130e025c75c402b805600f40d986a10086017401a81b720fe069c181801305fa1ae402b8202807b1a8401a8ff480770c0c3558a9b067d00d601e803b004e01b401a802b0602021c17e806102e60c0c009824d035627e42008b39022217441178c14807b010c905803b80da016c021802b036646d404693c907a600d401d8707008601b401591b5011a1a84576818d0d1a00f429583cd0122416c28e887d10f623643eb89570da102464718e911da60e24820408d805606cc03682fd00c205ca036c6a1002a01b40464057876215340d381b7055a0d8420086b91abe10cc2e883a900ad0236046804324150236350805d005602440438301008600d41818013004e046404f92170d4603d43b68c8f130a046404f92170d4613942de90730dc901b602e82fd06660ca401583030026153403681a7036e0ab420086b902961744046406d8d42017417e83b1060200d408c8061066600ec91d8b3913c2391490b8083087900ee02e804300560c0c009803b00da0ca419983d31d1e069c0db836119b227e4219809105fa50cc06b82c713b61744360808d87ca494a036c03b00c2010c036818107a501b6021802b0606004c0d9824d0356057c0ff89f9241500ee030805d00860a94350803500560534050803b20fe060419480b91fe900ee15280a105a600ec0a68061006a1a342f9808d00b61c1c6ba806d0c163c046248eec811b00d41b7882b0fae20b442e882f0d3e20a442790230be60a9435080a100c201741e3802b031a1a3419480bd0c1618cc384808d01723d1205ecf09017348a405c40a180c2010c15286a1006a00ac0c6868d12fa2c3c41587d7017a37ac3ff80c31bd206dc9148de31e5605546f280a11bcd030e0a68def18921c1c0368de6817b1a84021897d006a00ec02e83c700561a34061860b1aea02f41948e3e817b063458788292046213c417869f105a217441587d70d1a182c3198709011a053419c8e03245202f2061c6a1008638f205ecb0f10561f5c416885d105e1a7c414884f20460634346860b0c661c240468e031bfa06dc79581551bfe0284700408d807604bc0a9834105260234186836d01da0734435812881731b7401d818d06062c3c417882b0d3e1f5c05e8f4901723c3a05ec18d0d1a02f47848ef5036e3cac0aa8efd01423c0205ec03b031a0c0c34689c101723d1479e81b708de05547a080a11e8502e60a98341018e27c204fd20b24523a42030c2a5005605f489f842b0f56114c03081f3219a2832030c2a50056010c1b9920a80bb010c3f9802b0606004c17e805d034e06dc15689f90d72077c18d941a80bb259c021d1690086010415286a100560c0c009805d227e3c0c9c7811b0c020ca402e8043054a00ac3508301006a05f44ae811908560dcc6ae405d8606037402e831306061aac33e818300461a8c1f788f909b20c0c6778143018a19ec62f405d80860c0c0c18335067a1ad402e87a323e22a4202ec0230606060c19e8335008600ac181822504de01040098345122e30bc0d381370abe406c1c2885e808701041818cfe806b0c0c01a81431ed900d60158035036e3db201ac6ab0cfa) (ReplayFast.packedGroup 6 0x3cc53d815f1935000e01282af00061a840128dc30d1a02440798075071a28ca001c6a10d1a024400880031e46273a001c6a12766012c74c86a1006a38f47719001004a3fd40018ffb18aa002c7f4400392e620bc34f81f50a52000c0c68bb8806b1a844028ff480231a847fa86a11fb6370c3468091006a273c7e588052766014c7718e3d009e02f4051902f0d5649b4414800b0022134c2e987d311063fa428a90db0ad614b425985c708ad00d63508fdb004a0eb47da90a5098a3fec01186ab09ca2ffc1c6841a804b1a8434680d3022e3b9c01a8091004a04ac7b88dc31c7a019c4028fb5139e00cc035862108d214bc72c853f03523fa46548fdb098a3fec4d2807f13aa16bc8008e990ad6064c11f40258d423fd435081171b86034c01a868d01223dc405f810302aa00d4350843f205e002c2e980111fd21454012857702d9040e05f8fef1ff64ecc0258ee32002040c74c4155a14a3c944e74035806a1224095403582aa034c054803482ab13ac06986a1214a410c0a1c6a120fd034e0698117822e005424b812b8d423fd208bc46d0055034e095846d0d561a8418082fd0256011408b89cf146611b47738045013201ac310846909ca1bf40c4816d01a6050c0c0801d086a084c22e8c80828712f41d8907e81a7049c546819d01a6112a08bc12b022e04d63508045139d045e35082fd060204ac2368ee7008a0264035862108d234b408b86fd273a05b40a183a10269050e10684bc825701143508fb518b23b8a085c49d1b56024201ac6a11fea1a340858091151a00d4350831082171a845468035056e0bf42368ff5100a04ac0858dc282571a8c27581590ca23c9c9f7909302da3e6c02385e113460d4c0d1833482171b747da8ee31f963dc47ed8053098a4a847fd89d51d31018e03181c481eb3eec2648fc681e30e3402240bb82ca00140e1409382ca04ac61680930175025e36f80970026227a06dc6df113d025e2368096804f032c0af40138026009c01e403981ea3f9a013c6df071e06f43e1801503821a8401584a5270200e401389ce8137042c0ad815e8027136c2ae83eb07de0f940938013071e036c32986df070615742ab846d00ce13ac17e849709122c4456d809b0da600b49e4847920fd004e078838f0286136c1f785ab0ca6377437786df0c760f942ab847d091203441d0815511fa12d400985790f023c7a078c4db07d615741f7812707ca155c36f864d09d62f3c24b848901e21e441c78ddd05fa0e8477386ef0dda08f456d857d16f903c65e7806709b60fac1f781270dbe1f0c3d1876f0e923b54131823101e1050e36f87c30ef2050c28141af834e080a0d2cd3b035d024e0d2809283c702ac5d840c984ca0322050c0a10a6106ae29181aa83b311fc791416b801205aa0e7c16521dd00963d5802480b7016c6e241b38a360d7a0d8c4d9067904261348108835f05ec0e741a5836206920d5c5f7238d06a612c8384834706ac54641138f46044a0bfd405076200ea0b6c6a303b103c676880f11b6e521428f8a5a814f052c05381e682c71b5c0f2412f9276006a096c119018a450c09140fd825e067202bd40500ad020619981c301020adc2ae80fd0ab600e45db89ce81f33fd476d8e8f10ce3c22053c26d01b9023621684f5014d01362908eff11723ef2002ca8d07de0234002834f009a00140fe8411151a088c10b847d01a207340cb80ff09d211ec1c8408d809a00140fe82b1055e1044546808d093a03440cb80ff08b21b3c2838b72811b001420880490d9e065c068404d807a0016026800500460ac41578a8d011a005435589cf041613945b9818f0835023600282b1065e1804026869b00461a8c17e80670d1a0a8c0ac82af151a088c004821708da02a427581ab03c611ec0d488090ac62c442a1816301421b747fd8e950ae618d421288d510fe10e47d8404d800a0ac41578a8d0446002412f80150d5636ac26e832f035e04c45884005951a082c1118217285a0ddc024838d02fe14b42088a8d044620140c183e309d602a423683b302da0bf4033868d05460ac4157800903d60f1c05f8363200a17b40028ff11756101c43987fd0e9e03cc2cf80cc800b060c1b18a81000a2eac2038b2310e621ac07787fd108a068c96980f8800b3fec74a81b30ae6001431a812d119e12a43e98d7f247a3b12000c001009901b6000808c8027004c036420380021a1a02ac00100a90806000825482ef004c0bb40db8002036a0dec013037907fe009880e836b00040da41fd8002256a0fdc001173107e600082a083cf000422841e5800249120f1c0011f390786000822483bf000467d4065800201920e7c0130e4507360008308838b004c69541c18026193a0dfc01312c906de00082988367000450041ab8002152a0d3c0011599068e0008bc08343000460e419f800226ca0cdc001081d066600085b4832f00047bf418380023e9a0c0c0011d3505fe0008a7282eb000424d41738002362a0b1c0131849057e0008f1a82b700047654159800224920aac01304f9054e00082aa829b004c2b7414b80020fda0a2c0012789050e009863e826f004c48f41358026216a097c01310a504a60008304824f000413d4123800227d208dc0130bd5046600089ee822300044ff410f8002281207ec00113f503e600089f281e700044fe40ed8002)) (q (ReplayFast.packedGroup 6 0x127c3508301002632bc1468ee70022123424b8a8d23fa03ca027c00102220bf408c86a10602009c01d801318e20ae4969812300ce0f943f9401381ba0f54053884510d631e42068407019a1efc1b1810f0026458201dc02700020bf401d80ab0246044408c83c926824b4c24f884721e2218c096403b80b200dc01d804f10e6228c02b886b108a0bf408c92d307c6048a02cc0010221015e01d800100061a346ce805700b24564088405985fa0462027c00102220bf408c80cd006e013c013869b0d460c043dd82c508120d8c0a28165263a00640bc81fb03620204087404f8d1a000c6ce8057004e03bc8ac800b114a0ae442687f3195e0a3477383630812349c3dd804e80af2fb4759403b804e0f5c06640278602000456f830105fa29dc01387f5113a21141808ad70cee03bc96982e5195e329c8ac918d0572127c06b80010d5611b41808ad701960164001860b0d361a8c18086a10d1a2ad4572912917a245546118c61029225f496388cf0fa60fe42968bd2804f0c0456b806b019603248d48269144e01a4529400b8cee45648a382e48003000418080d70d4213ac00a801106020bf401d800b0002009c02480cb15d6015c55c82c9058e27145d785d9226e0aa202bc2fd00020c043508a7701d213ac00a803b001600440138aeb0196012415c80ab014e46043fa884505c20a34025c1e31dcd009e0338aea8003002c01d84eb002a0bf4013800100ae2a2453780cb01d2012c0118b4b0396047c520836306ce0064557404b800209b401d80570016032c17e8a8923021fe4406838b159613ac008802714de005434d86a300962d2c0ae8a4100ea102c1ba880315ba2aba025c00104da00ec02b800b01960bf454491810fea21140748301262a047c8b983630095015e000826d004e002c275801505fa019c04b80571486032c53680e923021efc08f87f522e60d8c422804a80af00042758015012e09b400582fd006e015c00d80cb00ee0f1c20388730ffa042476b407780ce1522000c027007613ac06680dd0022019c02b83ef0002259a02bc06705fa1a8c1c6816504de006450581151dce05ec3b78f9a809f019c01180de80970f1c275801505fa1a6c001801106ea1fcc4b38ee708ea0ae4a02828d05c2038c27483ad010e374a01cc363023a04ba013c1eb151a002c01380cf07aa012c2758011151a005435082fd0d361a8c180844b132227145d7854d076205b429f8511007206e4093404b89d61a84008803b019a005417e869b00960eb47af80b305961744936404ba416259c1f28ab8804f07ac546803b09d6005435082fd0602009c0258f1915120044027404b8d4207ac0138a8d09d6005417e809700961efc543801107aa013e1ae82b90093112c0248f5e80970f540f580270602052c00582fd081a32c443983512121002e01d84eb002a0bf4180800315ae012c53080a7001603cc53d8b1f0ff6031c1ea809710e232c458e8709080d012e18082fd09d6005401d804f00960e3400c8ee7251204d2027ca3315ae03cc58f809703962c7201dc4eb002a0bf4180803b15ae013c0c18a33058a21cc3fe80f3069a29ea027c03b01e20e3401d804b06022b5c3ab84eb002a1a847738135176e026437e80190c8a2a3453083d902be2642025c4eb002100ee275804f22d2013c01d84dd075a38d455580768077000c2758015007611cc00882fd0d423d7c8619405019603d42c8804a809f13ac00a8003007611d400886a1139e3eac79184e5009e015c71089d900ef032c0254057951a05640028b730a822322027c6a109d6005400889cf000601fc17e86a315a237cc043843502b204040b6403b89d6004400a86a105fa013c4e78da71e4613946d784bb098a36fc6308bff191a10d401d404f89d6004402780cb1ad620146dd404f89d600443ab82fd0602012c06b859102e605d41eb81dd00ae367440182172859012e18080d707ae13ac008804b1b7e367463088031ad60ae40ad81c9043608848fb81228097000c27580150602035c1eb82fd08ea012c7f88fab1f1631849058e3515720f8c0ad404b800613ac00a84730d420c0406b83d700221d5c17e86a3009e273c7e38f812766012c2d9926d00ee086c77384f31725013e2758015000611d4350801100fe00c426982fd09ca0eb47d88f7d18c2013c2d9817f171d01fe8368edb1b020eb46a54077860213ac1c6818306c600540f582fd000601ac3dd819b10de21b40708119101a215c41f88ed07ae0e3c1bb810f01da312c8a7862d03a205c41f18b9702462f8415d82d880d70c0406b404f8412112c024c3ad241500d623b848109d6410c546846d0d421a3417e83b10a9a01940b682290bae3b9c0ce812707320e04041858f136208c47eb8ca080572c7c079825d0c1d009603b842d02a60152008c2af0055000e3508025002200147c8800300921b3c5e240038d423ed400886a1151a0094004800500060bf474c8f9108da3b8c16889971e6e400419285e8802300941578003002200d423686a10dba00b47da804f18b23762027c6a11dc6000c236843711021fbc43c841f06022b5c1fa86a1004a12b425e82a309d6050c821836304fe3f6c7878dc3014636e40288963020e1f44082840702de21cc122832102663d22008c6a10022000a01ac00309d61a840a19043214a00462448ff48017) (ReplayFast.packedGroup 6 0x1d8473186bb1ae60f2481c886b0c5e18ac073807d0faa21843f281f70cdd01be03580e107a229040378a1b04da07a450e406f80ce01ac1e88a410f7a0384065873f127e250c0c18a271bf6464c1628d31193a47d48f4890d03d2039443986270c5e18ac382866d0d8a226c26688c7111e12ca035c06b190a2902035c06b00de01d617c8a1280df038465d8911143e236c8bf81f080d728ec03382f90e7a1ef450983fb0ce632ec1ce8a1f0dd20a0450c406780ce01ac1f78a4080d7019c03783c700d501be17c83ed07be290411a8a1280cf019c6918a3e80cf019c51f84db1481019e033806b8306289c034c18503a5019e1eb8a2680cb002410e833680c702ec049401d85e2007202ccfe903763efa008c0b50021015e11388e51216448a021c49708aa010c24b846d091a015c6e487051f51015e9899189266e0a2c2e482a5105a39344f48f0a80a74a8c93d826922ee07b491e92c701d61b9c813933f0219013e74c8ee3200206ac7f4404b8b7a1bfa024c2df0031011606080e51ae500f633880f68003000404f403b800206ba01cc001284900de00081b4806b00040ef402d800206da015c001034d009e00081a0804700040cf401d80021a2a00cc001025100560008a3c8027000401e40118002055c0cb92f303310036000801301a2138426e803d005200440068777002a04a474982f721be2d9c19282b7013a02540458127174900561c38777002a1dc43ed8200802b000400980d109c200f4008800d011e1b7c24b80150112063c20c82070ac50056000801301a2137401e80110eee04a474985e5064a437a009c0010eee091c06888b50022138406a800123da04a2008c0010ee21dac14181ff0022078406884b900260a8c4824013a7f6085403140118eee1dc43b58283001a16f40478b8721ea2a343f9400d8002137c068400b80020342001c1ad226a0282000c013004e000417e800d000602fc0338023151a00dc773828d00160f5c5448c9b0fea21146578b2c80174c1c97f914a80070054008846d0016004c01380030d421a343f9920b12d60f1c24b84890c12200c36e802d2792014c96388ef119e235c06587d31062230c218849f25364102006c015002211b4009802700020bf41b182af001a00649058489005a013a00cc01500320abc01b8a8d249100666468803000a365a00ac015006e053c0088497091a01bc15c801300020bf44dc803b013500560088013004e000417e86a3002a10d492086cb13322a34328815902da076c2f0825f001a0d8c77389a31f36068c1a984ee801b4c1c0064015857200442368027002609b400082fd003a12240168019006a101c1e38375002a032c022401985fa004c000930706c63b9c14682fd0572009c009826d000200e401d810d018e2984015801b015600640a840458016000c34682d71d8e263c75f403b8fea2114307403984da032c8c9810d0fea21141708a8900760f1c1ea8039148500ee13680cb021a1fdc41f82da803b0ae40058027002609b400082fd0d421a340858967078e4c1c01a8407081a0d8c3df8ee7008a0a34065801c806b4c1c439886b0ffa211408680cb0c1d007615c826d021a464c3fa884505c2096c8b08a88802b1a844be8013004e000c3468c530546342c41980e919360c3c6b9401180021aaa006c0bf00ce008c08f92f51ae5002e009800105fa1a6c35184490022003423e8d15002a3b9c00e82b900ca00d40c79307022605b421a83b106ea01d451b800b142500d6231853f016d0076006801108fa00543508049002200040068d151dce0d8c2248027002609b417e8067004600743fa87fb113a21c43b280a5165e4564545401d817e009c000801304da0bf43a7400d8022000401a937f1dce00346178005241500360088001006a4dfc77380150076009c17e86a30d420194006843500aa26640b684f913a218644a8854525be2ffc00e85e91b320c941eb88091675003600082fd002200d49bf8ee7002a1a8c350804b12ce0ec40b684f913a21514006801705961744196832f10a2277c72791651f55012ea0291fd0096274423381610b9e418201ac0110076004c013800105fa0c04001846d015211dc0168057280a019402c806b0bae01dc7eb8069171e00d203bc2b9005501ae00882fd0002015c02c9405057202a423b802d08da00ec0098027000605b41d8802b00d31a3406590411382342a02cc22900e60edc0b640578152482a027c7f3078e1a8436e8027002609b4001868d2492101c1518873009e1ffc3fe80cb193620ca008c481002100ee033803b241611dc00082fd0d46288c3a589d10097003400b8ad28077019c00082fd0d461a8402587a30076274400a8017138a112c4ef82c705ae0f946cc403b85fa000401d804b0452019c0168449002611b402782b9260e29ec0058b0a809f000c34693c921661ffa025c06705fa1a6c15484a70592482a01dc0670026000417e869b0d421a34065803b012211dc025816d0552129c5f88fae80971a8417e80010026009c1148ee706c6012c06580db260e047c564838b150d00ee033846d0f162712009c03b004e000417e83010d42044408c80dd01de004c63882b9009e033463c8873114601641578057071a0ddc21380e101da02e406240598002044417e811900760374013804f019a31e443988a3231a))) (q (q (ReplayFast.packedGroup 6 0x3492e401780261204152849708da00647d583470e0a316441487d30016073426987811d12005c0ab8e8f0fd215d4026403780be3f8201ac33d0f2e30ba017c1bf056d00b61c9846d04ed009619e930b0669000e24a803500320b7c0008497004a000c6ed8ee31d3e360468384891d7d000e2448025092e434c0008035056e000c00c82df08da1b740168039006e00bc7da8e3d18b2032c7a94039892e00d400c82df000600940168001056e11b46d3832f00b6265c1968d76805f00bc01bc0011dea0cb47288997065e3c42017c6dd006500b67c88d9d005e385a012c001006a125c001801905be201436e8037004a3e446ce8f7d1dde00b40f74037856e0014759403380320b7c41a81ee805b00cc41a40258002125c016400388fa125401c88050dba0f1c01a801905be000424b8003191a369c17580251b0236b487b8d868007125424b8039100a000401a82b7006e11b436e801905be00040018fb51dc63c3c7e5803f21ed000e36e8363078e00040018ef514ae3a7c77e803f00aa39444cb88b1105220bc41587d30fda1f5c029400380022ab400c82df000607bc41987bd10721fb401d8ec71d7e503401e80330eb22ed45c5403b83de408c41487b4807300dc1e3803500320b7c000849706ea25f468584ad03de408c41480bd1bb500de16b80011d3e125c1e380bf06ea00d400c82df0912125475f8d07095900d61c380010bc900be000865a805b001415b402b933230ba013c0871d7d007e0008088803b000415b40178082007c83c400380320b7c30587028003000c00b800105d2006427f83a900e64a2401b84e509c6276c1ab84168003000c00584e5003a138c01380012415005e0018001059e004a001c001003a002c269878100320a8c15382a50056000c1ee801d0f02005c01684e8802f00743c08003003239d400b828125cd00b6129824b04b201e4179402b900625ac924907f0fe600e40f680690da5000e00e8ccf03e613a2000c02f009600641778035000200740134001805e00ac0018029003a0004886804f00320a8c01682a505de12745468c6116e608740318651002a062c22c85470b123f844db8413162100060018029054a0a8c01d82e90002006c920403b854a0a8c0018029003a015c7948355029a05dc01d4057805e0a94151802b000600a4199804f00ae39845bb812480af0a940018029005e0a8c027802b003a015c4ef8c6102623eac4a98ff080af04947b6404f809600be151802f00360ad40178003054a2a3413980090426320400d8c8d0326005449c81cf06fe155403d402f80320ba40018029054a2af401a801d004e30ba015d25b00070a8c015833d001200641748003100a30ba001c2a300560cf4004801905d20a9c016801d000604e46174003867a002411d821f02ca320457a943d129e269c001402b854a0a9c151801d0096006401a802d00560a6c1748a8d03d608741118b73067205040d8879900ae201419c86690c02497c4048b1114423abc0d9804f110e00ba02bc1c300dd012e1f48a8c805f3e8c6d38fb51cde00bc7dc4045a0f22a34056942a803b002c02b82a511760074546806700ba134c01c84dd12d500e6014880320fe07b444487ef104a061a00ec0390cbe186c26f801c8073017415282a300ae00a401c83e9005500e601c81eb00ba0a941518057005222ec02580b120f2021410e8b73042e0184016803b00d61e8c3cc86631e4e2e842bf814d00da01dc0c6802d00ae00a436e82a5054632a403a8b391c860114a3180591b6901de36e863700eb39847568f6f1f1a3da2036c0851876004a035c029007601ac3b9806d034a01be00a89b71ed901b6219816680d700a42de824f00d61c5c409406b834a00544d48c0f093a26dc5ed406187d20172025c03900ba0a9415180571176048400a8333063d00e602e82a50546015c45d82230eee0884107821b063e0054818893911562474030846b0b520fa42bd80390095017615282a300ae00a445d8c8d0fe632040589079151a011c1098193185e005498e893900ba09bc87988ab02fa01ac0069409007200d401d84330097012c127406b8fe632049e18a8d0012006c646827304260cd40c9855506f2005202bc05711761b4c03382a720fe0a94401806b12d6153c46787d303da134c005406b89ba002a034d0350a9d019e151924880af02c49e1865120f22a34676806700ae011c002821704160fa400c802d054e2af40d8879926760ce492586d50b16130202bc0b120f2011c02b4067816241e40238c6100af0a8c19e40459d2a36cc7374009951a006c139800907d21f6c86e879905f249040239079043e02c4001943c80370f741c38a8d03b617543cc83c30036011c367401b951a0be40ed85d50f320f0c3658d2300362d3419e401b8f8e0f843a5877b151a07847054015946600540338a27008a038400d8a3f141e015c1fe8a4080af1ee42d283db00ad019e3e080e10036283c0a385a114710116070801b0f7a011450781470b420362022c7bd01c2006c5138a0f23ba01d200dc0e10196019c035806f0036060c5138a4107ae01a200dc7bd01c2006c036893f1286060c513804518e616442d387611cc61aec6b99039147228ec439878d0c5e08e407387d50a0245d2037c06b00ce1ef407080cb00de006c49f89430306289c50f804518e6) (ReplayFast.packedGroup 5 0x38d4458882f10fe3eac62e8001000600c40e388b11f5645945d384fd1052408c0118449105e21fc441884f08da3db47a28f091ff201440ca8341003a113c0eb91d9000e171c3068f231fa612bc25880ef03a9008e0018001001641dc62c8f591e7a3e5c4b08ef4804338fc6f68e211c0a2f2470781911c490076028834105210036001800c803307648fe401586660042007c003001d00460328a8c800b000c0058001003e0ce2001c00b0006006c6dd4003802a0014001838700160ac400d8bd70e0a00641988c15027e05ac8fe87e90d2e15d42f080108033001400582b10006006c5eb82a3068e20a48118019017e3fd401f85f91e1203e40f7802113810066002800b0562000c00d8bd70e0a279419782a3068e20a4811838700320b7c00e40219ea634043024015800a0d1c417887f002e3172002c0030016369c018838705620a8c36e8fb500663bd2001c00500060cc4000806500e1000e00080030676496c002c0051c6a000c16b8f8a800b000c0008487223a0cea001c0050006006c0058dba8007495c00d8ff500360cbc92b832d00163564145882920460a8c1c38f09009207ba000c00100060054402802a802b000c000925700160054191832505460e1c6ac801905160b7c4149023003b002c25e837503de394a00ac001001f495c00640038002495c190800c8003008c1588015004600a4009800312ce002c19e8653006a0024321864b2062005400e801300060cf409e80010016003c0108169004a0c7407d802e804b004c001846d002a3ad492585e1004a087c43b8cd516723202010c03512cd003e00a801d002611b4001833d00020c640078021004a030c0238211040a04dc07e4025804a30543824023801a1b74151801d05be0054005832506460ddc300808d116220a48118023004e1afc289891724960e5c161811b170a004a013ce4b1cda07bc6b840238036005c3828faa803b00741c38018803b007400a8023003200244b34025804e3df2011c00d054e0074195801500160064004813b038e008c0c6802d06ea181472940238bca15a200ec015067a002c00f4015864e0ca400a401788da004a00ac321002a004c2368003002d005600580150037000c009401793ca1c1200ac1c3002e37dc00a40178016368a006c01d0017002c04e8012801747e4006801308da125c00582f90012005c746920a802f31647d5400b8026022c152800d0032120400581cd01fe008c1608d95038a049c12b400d855e47e400980950566125c021846d054a120400b8fab068e1c1462c88290fa6002c269800d0ca201144da8c61003600dc0c48024801b47f474787e9009a)) (q (ReplayFast.packedGroup 3 0x1c1405784bb092a088492a8a5c800f000c00580051b2e00046c28d8f12c2367a002c0030016007c00280010022005c00780150012006400340178006003c0048001066e001c00284550e66328c71a8ca30fd208840fc4015801a00a40068009001e000c0008f6d1f560a9c7a28d351ff23f140c88f088013002400684830025002600b8005001e001c0018001001a0a9c0148aad066e071c752826101960082003c0050062000c0008007002a00341538029066e071c0328261278222c496f8009105220bc0b1902310fe008c7d5880108da317200ac0052236000c0008015066d001e018800f003600341538029038e) (q (ReplayFast.packedGroup 1 0x419b8ca306710016005800d24ae29d41538029038e22c441490230026001423f8006800b004c2368003000200340148339066e495c002800b18b2) (ReplayFast.packedGroup 0 0xd8edb0006002c00f80050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30665 : (runProg 6 (evenMask 217) (s30665,get4 s30665 0) p30665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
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
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h48 h54 h82 h84 h86 h88 h90 h102 h104 h106 h112 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3412,(R (R Z7852 u54 54) u118 118),(R u1 Z3 1)⟩,⟨Z696,(R (R (R Z4885 u48 48) u106 106) u112 112),Z696,Z696⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6154,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6965,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨(R Z167 u20 20),Z3641,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1851 104),Z6412,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2846 127),(R Z7158 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z349,Z3873,Z349,Z349⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5779 u48 48) u112 112),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2090,Z6598,Z2090,Z2090⟩,⟨Z3071,(R (R Z7386 u54 54) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z550 79),Z4470,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u84 Z1428 84),(R Z6010 u44 44),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2339,(R (R (R Z6762 u54 54) u82 82) u118 118),Z2339,Z2339⟩,⟨(R Z3229 u118 118),(R (R Z7703 u54 54) u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3462,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z716,Z5001,Z716,Z716⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6195 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),(R (R Z6999 u54 54) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3683,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z969,(R (R Z5618 u102 102) u106 106),Z969,Z969⟩,⟨Z1873,Z6456,Z1873,Z1873⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7191 u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u88 Z393 88),Z3998,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u90 Z1315 90),(R Z5814 u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2145,Z6663,Z2145,Z2145⟩,⟨Z3111,(R (R Z7442 u54 54) u118 118),Z3111,Z3111⟩⟩,⟨⟨Z594,Z4578,Z594,Z594⟩,⟨Z1468,Z6040,Z1468,Z1468⟩,⟨Z2366,Z6842,Z2366,Z2366⟩,⟨(R u127 Z3252 127),Z7756,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3531,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z738 15),(R (R Z5053 u48 48) u112 112),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R (R Z6228 u54 54) u82 82) u118 118),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u84 Z2682 84),(R Z7043 u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u22 Z250 22),Z3756,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1063,(R Z5679 u102 102),Z1063,Z1063⟩,⟨(R Z1922 u102 102),(R Z6515 u44 44),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2961,(R Z7256 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4106 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,(R (R Z5863 u48 48) u112 112),Z1343,Z1343⟩,⟨Z2224,Z6691,Z2224,Z2224⟩,⟨(R u63 Z3137 63),(R (R Z7603 u54 54) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z614,Z4648,Z614,Z614⟩,⟨Z1496,(R Z6084 u44 44),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6880,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3273 63),(R Z7787 u44 44),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u79 Z757 79),(R (R (R Z5161 u48 48) u102 102) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1809,Z6298,Z1809,Z1809⟩,⟨(R u113 Z2739 113),(R (R Z7116 u54 54) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3829,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1150 u24 24),(R (R (R Z5734 u48 48) u106 106) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 Z2007 104),(R (R Z6562 u54 54) u118 118),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u90 Z3006 90),(R Z7289 u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u90 Z491 90),Z4332,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1393,Z5960,Z1393,Z1393⟩,⟨(R (R Z2290 u106 106) u112 112),Z6720,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R Z3199 u54 54),Z7659,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4720 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1530,Z6120,Z1530,Z1530⟩,⟨(R u113 Z2534 113),Z6921,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,(R (R (R Z7835 u44 44) u54 54) u118 118),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3420,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z704,Z4903,Z704,Z704⟩,⟨(R Z1628 u24 24),Z6159,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2597 49),Z6972,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z176,Z3651,Z176,Z176⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5505 u48 48) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1855 104),(R Z6430 u44 44),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u127 Z2852 127),Z7162,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z375 u40 40),Z3877,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1247,(R Z5791 u102 102),Z1247,Z1247⟩,⟨Z2108,Z6619,Z2108,Z2108⟩,⟨Z3089,(R (R (R Z7390 u44 44) u54 54) u118 118),Z3089,Z3089⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4498 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1432 90),Z6015,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2343,Z6780,Z2343,Z2343⟩,⟨(R u63 Z3235 63),(R Z7724 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z720,Z5011,Z720,Z720⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6210 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2655,(R (R Z7014 u54 54) u118 118),Z2655,Z2655⟩⟩,⟨⟨(R u1 Z213 1),Z3699,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u84 Z1004 84),(R (R Z5643 u48 48) u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1887,Z6472,Z1887,Z1887⟩,⟨(R u49 Z2921 49),(R (R Z7233 u44 44) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4006,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u90 Z1321 90),(R (R Z5832 u48 48) u112 112),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2155,Z6670,Z2155,Z2155⟩,⟨Z3116,(R (R Z7466 u54 54) u118 118),Z3116,Z3116⟩⟩,⟨⟨Z601,(R (R Z4596 u102 102) u106 106),Z601,Z601⟩,⟨Z1478,Z6054,Z1478,Z1478⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6847,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3256 127),(R Z7760 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3540,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u79 Z743 79),(R Z5129 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,Z6248,Z1765,Z1765⟩,⟨(R u84 Z2688 84),(R (R (R Z7051 u54 54) u82 82) u118 118),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z262,Z3769,Z262,Z262⟩,⟨(R Z1071 u86 86),(R (R Z5703 u48 48) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1933,Z6535,Z1933,Z1933⟩,⟨Z2982,(R Z7268 u82 82),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z452 65),Z4132,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1364,(R (R Z5870 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2231,Z6698,Z2231,Z2231⟩,⟨(R u127 Z3153 127),(R (R Z7630 u54 54) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z618,(R Z4672 u106 106),Z618,Z618⟩,⟨(R u22 Z1502 22),(R (R Z6093 u54 54) u118 118),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2515 49),Z6891,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3295 127),Z7793,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u15 Z763 15),(R (R Z5183 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1815,Z6311,Z1815,Z1815⟩,⟨(R Z2750 u118 118),(R Z7132 u44 44),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3842,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 Z1156 88),(R (R Z5748 u48 48) u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2029,Z6568,Z2029,Z2029⟩,⟨(R u63 Z3025 63),Z7297,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4356 u48 48) u112 112),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1404,Z5970,Z1404,Z1404⟩,⟨(R (R Z2294 u106 106) u112 112),Z6728,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R Z3203 u54 54),(R (R Z7676 u54 54) u118 118),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z669,Z4758,Z669,Z669⟩,⟨(R u90 Z1538 90),Z6130,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2538 113),(R Z6927 u44 44),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3353,(R (R Z7840 u54 54) u118 118),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3439,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z708,Z4920,Z708,Z708⟩,⟨(R u88 Z1643 88),Z6166,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2621 113),Z6981,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3666,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z938 u20 20),Z5598,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1859,Z6435,Z1859,Z1859⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),(R Z7166 u44 44),(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3881,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1259 u26 26),(R (R (R (R Z5798 u48 48) u102 102) u106 106) u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2131 u106 106),Z6626,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3096 u44 44),(R (R Z7397 u54 54) u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z573,Z4510,Z573,Z573⟩,⟨(R u90 Z1436 90),(R (R Z6023 u54 54) u118 118),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2348,Z6819,Z2348,Z2348⟩,⟨(R u63 Z3241 63),(R (R Z7730 u54 54) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3496,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z726 15),Z5019,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1723,(R (R Z6215 u44 44) u82 82),Z1723,Z1723⟩,⟨Z2668,(R Z7027 u44 44),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z227 65),Z3716,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5653,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1896,Z6478,Z1896,Z1896⟩,⟨(R u113 Z2943 113),(R (R Z7243 u44 44) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4020,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1330 90),(R (R (R Z5839 u48 48) u106 106) u112 112),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2204,(R Z6678 u44 44),Z2204,Z2204⟩,⟨Z3120,(R (R (R Z7481 u44 44) u54 54) u118 118),Z3120,Z3120⟩⟩,⟨⟨Z605,(R Z4612 u102 102),Z605,Z605⟩,⟨Z1482,Z6066,Z1482,Z1482⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6869 u44 44),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3260 127),(R (R Z7764 u54 54) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3555,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z747 79),(R Z5139 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1787,(R Z6275 u44 44),Z1787,Z1787⟩,⟨(R u84 Z2692 84),(R (R Z7066 u54 54) u118 118),(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨Z269,Z3794,Z269,Z269⟩,⟨(R u22 Z1081 22),Z5715,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R (R Z1950 u40 40) u54 54),Z6546,(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨(R Z2989 u26 26),(R Z7279 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z472,Z4152,Z472,Z472⟩,⟨Z1381,Z5914,Z1381,Z1381⟩,⟨Z2238,(R (R Z6704 u54 54) u118 118),Z2238,Z2238⟩,⟨(R u127 Z3164 127),Z7646,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4692,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u22 Z1509 22),Z6098,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2526 113),(R Z6901 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,(R (R Z7806 u54 54) u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z146,Z3617,Z146,Z146⟩,⟨(R u79 Z786 79),Z5190,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1822,Z6334,Z1822,Z1822⟩,⟨(R u63 Z2814 63),Z7136,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3849,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u88 Z1162 88),(R (R (R Z5757 u48 48) u102 102) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 Z2075 104),(R Z6582 u44 44),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u127 Z3050 127),Z7356,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4424,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5984,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2318,Z6738,Z2318,Z2318⟩,⟨Z3215,(R (R Z7685 u54 54) u118 118),Z3215,Z3215⟩⟩,⟨⟨Z686,(R (R Z4834 u48 48) u112 112),Z686,Z686⟩,⟨(R Z1550 u86 86),Z6136,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2544 49),Z6933,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3375,(R (R (R Z7844 u44 44) u54 54) u118 118),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z712,(R (R Z4987 u48 48) u112 112),Z712,Z712⟩,⟨(R u88 Z1649 88),(R Z6183 u82 82),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2632 113),Z6992,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z185,Z3674,Z185,Z185⟩,⟨(R u84 Z948 84),Z5605,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 Z1863 104),(R (R Z6443 u54 54) u118 118),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u88 Z2892 88),(R (R Z7170 u54 54) u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3886,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u90 Z1265 90),(R (R (R Z5807 u48 48) u102 102) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2141,(R Z6656 u44 44),Z2141,Z2141⟩,⟨Z3105,Z7423,Z3105,Z3105⟩⟩,⟨⟨(R Z587 u44 44),Z4550,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u84 Z1440 84),Z6030,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2356,(R Z6834 u44 44),Z2356,Z2356⟩,⟨(R u127 Z3248 127),Z7744,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u15 Z732 15),(R (R (R Z5038 u48 48) u106 106) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1736,(R Z6223 u82 82),Z1736,Z1736⟩,⟨(R Z2672 u20 20),(R (R Z7032 u54 54) u118 118),(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u65 Z238 65),Z3737,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1023,Z5662,Z1023,Z1023⟩,⟨Z1913,(R (R Z6487 u54 54) u118 118),Z1913,Z1913⟩,⟨(R u113 Z2953 113),(R (R Z7252 u44 44) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4046,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R (R Z5848 u48 48) u106 106) u112 112),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2217,(R (R (R Z6683 u44 44) u54 54) u118 118),Z2217,Z2217⟩,⟨Z3124,(R (R Z7488 u54 54) u118 118),Z3124,Z3124⟩⟩,⟨⟨Z610,Z4632,Z610,Z610⟩,⟨Z1492,Z6078,Z1492,Z1492⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6875 u44 44),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),(R (R Z7768 u54 54) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3578,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u79 Z751 79),(R Z5148 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1796,(R (R Z6286 u54 54) u118 118),Z1796,Z1796⟩,⟨(R u49 Z2712 49),(R (R Z7105 u54 54) u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3823,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u54 54),(R Z5722 u102 102),(R (R (R u22 Z1098 22) u24 24) u54 54),(R (R (R u22 Z1098 22) u24 24) u54 54)⟩,⟨(R Z2001 u40 40),(R Z6552 u44 44),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u90 Z2995 90),(R (R Z7284 u44 44) u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4176 u48 48) u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1388,Z5954,Z1388,Z1388⟩,⟨Z2277,Z6713,Z2277,Z2277⟩,⟨Z3183,(R (R Z7650 u54 54) u118 118),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4710 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1516,Z6108,Z1516,Z1516⟩,⟨(R u113 Z2530 113),(R Z6914 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3323,Z7814,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z163,Z3632,Z163,Z163⟩,⟨(R u79 Z792 79),(R (R Z5469 u48 48) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1846,(R (R Z6344 u54 54) u118 118),Z1846,Z1846⟩,⟨(R u127 Z2834 127),(R Z7147 u44 44),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3863,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5769 u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R (R u104 Z2081 104) u112 112),Z6588,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u127 Z3061 127),(R Z7365 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4456 u48 48) u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1423 90),Z5995,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2328,Z6747,Z2328,Z2328⟩,⟨(R Z3224 u118 118),(R Z7692 u44 44),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z691,(R Z4859 u102 102),Z691,Z691⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6148,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2551 49),(R (R Z6944 u54 54) u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3394,(R (R (R Z7848 u44 44) u54 54) u118 118),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3413,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z697,(R (R Z4894 u48 48) u112 112),Z697,Z697⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6155,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,(R Z6966 u44 44),Z2594,Z2594⟩⟩,⟨⟨Z172,Z3642,Z172,Z172⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5495 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1852,Z6414,Z1852,Z1852⟩,⟨(R u127 Z2847 127),Z7159,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z353,Z3874,Z353,Z353⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5783 u48 48) u112 112),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2104,Z6600,Z2104,Z2104⟩,⟨Z3073,Z7387,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z551 79),Z4476,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u84 Z1429 84),(R Z6011 u44 44),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2340,Z6764,Z2340,Z2340⟩,⟨(R u63 Z3232 63),Z7708,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3464,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z717,Z5002,Z717,Z717⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6196 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2645,Z7006,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z201 1),Z3686,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R (R Z5621 u48 48) u102 102) u112 112),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1874,Z6458,Z1874,Z1874⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R (R Z7200 u54 54) u82 82) u118 118),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u104 Z394 104),Z4000,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u90 Z1317 90),(R (R (R Z5819 u48 48) u106 106) u112 112),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2146,(R (R Z6666 u54 54) u118 118),Z2146,Z2146⟩,⟨Z3112,Z7449,Z3112,Z3112⟩⟩,⟨⟨Z595,Z4580,Z595,Z595⟩,⟨Z1469,Z6042,Z1469,Z1469⟩,⟨Z2367,(R Z6843 u44 44),Z2367,Z2367⟩,⟨(R u127 Z3253 127),(R (R Z7757 u54 54) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3533,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u15 Z739 15),(R (R Z5098 u48 48) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1761 u102 102),(R Z6230 u82 82),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u84 Z2683 84),(R Z7047 u82 82),(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨Z251,Z3763,Z251,Z251⟩,⟨Z1064,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1064,Z1064⟩,⟨Z1923,(R (R Z6526 u54 54) u118 118),Z1923,Z1923⟩,⟨Z2965,(R (R Z7260 u44 44) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4107 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1350,(R (R Z5864 u48 48) u112 112),Z1350,Z1350⟩,⟨Z2225,(R (R Z6694 u54 54) u118 118),Z2225,Z2225⟩,⟨(R u63 Z3140 63),(R (R Z7621 u54 54) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z615,(R Z4656 u106 106),Z615,Z615⟩,⟨Z1497,Z6086,Z1497,Z1497⟩,⟨(R u49 Z2509 49),(R (R Z6881 u54 54) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),(R Z7788 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3591,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u15 Z759 15),(R (R Z5168 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1812,Z6302,Z1812,Z1812⟩,⟨(R u113 Z2743 113),Z7117,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z300,Z3830,Z300,Z300⟩,⟨(R Z1151 u24 24),(R (R Z5739 u48 48) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 Z2009 104),(R (R Z6563 u54 54) u118 118),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u90 Z3009 90),(R (R (R Z7290 u54 54) u82 82) u118 118),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z496,(R Z4336 u102 102),Z496,Z496⟩,⟨Z1394,(R Z5963 u82 82),Z1394,Z1394⟩,⟨(R (R Z2291 u106 106) u112 112),Z6721,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3200,(R (R Z7665 u54 54) u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z658 79),Z4728,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1532 90),Z6122,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2535 113),Z6922,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3328,(R Z7836 u44 44),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3432,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z705,Z4910,Z705,Z705⟩,⟨Z1629,(R (R Z6162 u54 54) u118 118),Z1629,Z1629⟩,⟨(R u49 Z2598 49),Z6973,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3661,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z888 u20 20) u26 26),Z5508,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u104 Z1856 104),(R Z6431 u44 44),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2855,(R Z7163 u44 44),Z2855,Z2855⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3878,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1254,(R (R (R Z5792 u48 48) u102 102) u112 112),Z1254,Z1254⟩,⟨Z2109,(R (R Z6622 u54 54) u118 118),Z2109,Z2109⟩,⟨(R Z3092 u44 44),(R Z7391 u44 44),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z562,(R (R Z4500 u48 48) u112 112),Z562,Z562⟩,⟨(R u90 Z1433 90),Z6018,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2344,Z6782,Z2344,Z2344⟩,⟨(R u63 Z3237 63),(R (R (R Z7725 u44 44) u54 54) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z35,Z3489,Z35,Z35⟩,⟨Z721,(R Z5012 u102 102),Z721,Z721⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6211 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2658,(R Z7022 u44 44),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z221 65),Z3703,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1005 84),(R (R Z5647 u48 48) u112 112),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1892,(R Z6474 u44 44),Z1892,Z1892⟩,⟨(R u49 Z2930 49),(R Z7235 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z406,Z4012,Z406,Z406⟩,⟨(R u90 Z1324 90),(R (R Z5833 u48 48) u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2156,Z6672,Z2156,Z2156⟩,⟨Z3117,Z7475,Z3117,Z3117⟩⟩,⟨⟨Z602,(R (R (R Z4606 u48 48) u102 102) u112 112),Z602,Z602⟩,⟨Z1479,Z6056,Z1479,Z1479⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z6851 u44 44),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3257 127),(R (R (R Z7761 u44 44) u54 54) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3542,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u79 Z744 79),(R (R Z5134 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1770,Z6256,Z1770,Z1770⟩,⟨(R u84 Z2689 84),Z7058,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R u22 Z263 22),Z3771,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1072 u86 86),(R (R Z5704 u48 48) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1942,Z6536,Z1942,Z1942⟩,⟨Z2986,(R (R (R Z7270 u54 54) u82 82) u118 118),Z2986,Z2986⟩⟩,⟨⟨Z455,Z4142,Z455,Z455⟩,⟨Z1366,(R (R Z5871 u48 48) u112 112),Z1366,Z1366⟩,⟨Z2235,Z6700,Z2235,Z2235⟩,⟨(R u127 Z3154 127),(R (R Z7632 u54 54) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4676,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1503,(R (R Z6094 u54 54) u118 118),Z1503,Z1503⟩,⟨(R u49 Z2518 49),(R Z6896 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3297 127),(R (R Z7794 u54 54) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u15 Z764 15),(R (R Z5187 u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1817,Z6316,Z1817,Z1817⟩,⟨Z2806,Z7133,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z309 15),Z3843,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 Z1158 88),(R (R Z5749 u48 48) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2062 104),Z6572,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u63 Z3037 63),Z7298,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z507 u106 106),Z4360,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1413,Z5978,Z1413,Z1413⟩,⟨Z2295,(R (R Z6729 u54 54) u118 118),Z2295,Z2295⟩,⟨Z3209,Z7677,Z3209,Z3209⟩⟩,⟨⟨Z671,(R (R Z4764 u48 48) u112 112),Z671,Z671⟩,⟨(R u90 Z1539 90),Z6131,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2540 113),Z6929,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3355,Z7841,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z709,(R (R Z4962 u48 48) u112 112),Z709,Z709⟩,⟨Z1645,Z6168,Z1645,Z1645⟩,⟨(R u113 Z2622 113),Z6982,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z182,Z3668,Z182,Z182⟩,⟨(R Z939 u20 20),(R Z5599 u102 102),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1860,Z6438,Z1860,Z1860⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),Z7167,(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩⟩,⟨⟨Z380,Z3883,Z380,Z380⟩,⟨(R Z1260 u26 26),(R (R Z5800 u102 102) u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2133 u106 106),Z6628,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3097 u44 44),Z7412,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z579,Z4512,Z579,Z579⟩,⟨(R u84 Z1437 84),(R (R Z6024 u54 54) u118 118),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2353,Z6820,Z2353,Z2353⟩,⟨(R u63 Z3242 63),(R (R Z7732 u54 54) u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z728 15),(R (R (R Z5025 u48 48) u102 102) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1729,(R (R Z6216 u44 44) u82 82),Z1729,Z1729⟩,⟨(R Z2669 u20 20),(R Z7028 u44 44),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u65 Z232 65),Z3719,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5654 u102 102),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1897,Z6482,Z1897,Z1897⟩,⟨(R u113 Z2946 113),(R (R (R Z7246 u54 54) u82 82) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4034 u48 48) u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1333 90),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2210 u44 44),(R Z6679 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3121,(R (R Z7484 u54 54) u118 118),Z3121,Z3121⟩⟩,⟨⟨Z606,(R Z4620 u102 102),Z606,Z606⟩,⟨Z1483,Z6067,Z1483,Z1483⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6870,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3261 127),Z7765,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3559,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u79 Z748 79),(R (R Z5144 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1788,(R Z6276 u44 44),Z1788,Z1788⟩,⟨(R u84 Z2693 84),Z7067,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨Z275,Z3797,Z275,Z275⟩,⟨(R u22 Z1082 22),Z5716,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1977,Z6547,Z1977,Z1977⟩,⟨(R Z2990 u26 26),(R (R (R Z7281 u54 54) u82 82) u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4164 u106 106),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1382,Z5915,Z1382,Z1382⟩,⟨Z2240,Z6706,Z2240,Z2240⟩,⟨(R u127 Z3165 127),(R Z7647 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4696 u48 48) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1510,(R Z6102 u82 82),Z1510,Z1510⟩,⟨(R u113 Z2527 113),(R Z6907 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,(R (R (R Z7810 u44 44) u54 54) u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z152,Z3618,Z152,Z152⟩,⟨(R u79 Z787 79),(R Z5436 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1828,Z6338,Z1828,Z1828⟩,⟨(R u63 Z2815 63),(R Z7140 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3854,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1167,(R Z5761 u106 106),Z1167,Z1167⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z6583 u44 44),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R u127 Z3051 127),(R Z7357 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4426,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5990,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2319,Z6742,Z2319,Z2319⟩,⟨Z3216,Z7686,Z3216,Z3216⟩⟩,⟨⟨Z688,(R Z4842 u106 106),Z688,Z688⟩,⟨Z1553,Z6138,Z1553,Z1553⟩,⟨(R u49 Z2545 49),Z6934,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3380,(R Z7845 u44 44),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z713,Z4991,Z713,Z713⟩,⟨Z1655,(R Z6184 u82 82),Z1655,Z1655⟩,⟨(R u113 Z2633 113),(R Z6996 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3677,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z950 84),(R Z5610 u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1864,Z6446,Z1864,Z1864⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7171,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z390,Z3971,Z390,Z390⟩,⟨(R u90 Z1267 90),(R (R (R Z5811 u48 48) u102 102) u112 112),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2142,Z6659,Z2142,Z2142⟩,⟨Z3107,(R (R Z7432 u54 54) u118 118),Z3107,Z3107⟩⟩,⟨⟨(R Z588 u44 44),(R Z4562 u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1447,Z6031,Z1447,Z1447⟩,⟨Z2357,Z6835,Z2357,Z2357⟩,⟨(R u127 Z3249 127),(R (R Z7746 u54 54) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u15 Z734 15),(R (R Z5047 u48 48) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1737,(R (R (R Z6225 u54 54) u82 82) u118 118),Z1737,Z1737⟩,⟨(R Z2673 u20 20),Z7033,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u65 Z239 65),Z3738,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1025 22),(R (R Z5668 u48 48) u112 112),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z1918 u102 102),Z6490,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2955 113),(R Z7253 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4048,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R (R Z5849 u48 48) u106 106) u112 112),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2218,(R (R (R Z6684 u44 44) u54 54) u118 118),Z2218,Z2218⟩,⟨(R u63 Z3126 63),Z7591,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z611,(R (R Z4633 u48 48) u112 112),Z611,Z611⟩,⟨Z1493,Z6079,Z1493,Z1493⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6876 u44 44) u54 54) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3268 63),(R (R Z7774 u54 54) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3582,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u79 Z752 79),(R Z5150 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1797,(R (R Z6287 u54 54) u118 118),Z1797,Z1797⟩,⟨(R u49 Z2717 49),Z7108,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3826,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u54 54),(R Z5723 u102 102),(R (R (R u22 Z1100 22) u24 24) u54 54),(R (R (R u22 Z1100 22) u24 24) u54 54)⟩,⟨(R Z2002 u40 40),Z6555,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u90 Z2998 90),(R (R (R (R Z7285 u44 44) u54 54) u82 82) u118 118),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z485 u26 26),Z4186,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1389,Z5955,Z1389,Z1389⟩,⟨Z2278,(R Z6714 u82 82),Z2278,Z2278⟩,⟨Z3184,Z7651,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4712 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u22 Z1520 22),Z6110,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2531 113),(R (R (R Z6915 u54 54) u82 82) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,(R (R Z7815 u54 54) u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3633,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z810 u112 112),(R (R (R Z5477 u48 48) u102 102) u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1848,Z6346,Z1848,Z1848⟩,⟨(R u127 Z2837 127),Z7148,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3864,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R (R Z5770 u48 48) u106 106) u112 112),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R Z6594 u54 54) u118 118),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R u127 Z3062 127),Z7366,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4460,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1424 90),Z5996,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2329,(R Z6754 u82 82),Z2329,Z2329⟩,⟨(R Z3225 u118 118),Z7693,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z693,(R (R Z4864 u48 48) u112 112),Z693,Z693⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6150 u44 44),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2569 113),Z6960,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3395,(R (R Z7849 u54 54) u118 118),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3417,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z702,(R (R Z4899 u48 48) u112 112),Z702,Z702⟩,⟨Z1606,Z6156,Z1606,Z1606⟩,⟨(R u49 Z2595 49),(R (R Z6969 u54 54) u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3644,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5503 u48 48) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1853,Z6416,Z1853,Z1853⟩,⟨(R u127 Z2849 127),Z7160,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z354,Z3875,Z354,Z354⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5784 u48 48) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2105,(R Z6611 u44 44),Z2105,Z2105⟩,⟨Z3082,(R Z7388 u44 44),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z555 79),(R Z4486 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1430,(R Z6012 u44 44),Z1430,Z1430⟩,⟨Z2341,Z6769,Z2341,Z2341⟩,⟨(R u63 Z3233 63),(R (R Z7710 u54 54) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z718,(R Z5003 u102 102),Z718,Z718⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6198 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,(R (R Z7007 u54 54) u118 118),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z206 1),Z3688,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5623 u102 102),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1879,Z6460,Z1879,Z1879⟩,⟨Z2912,(R (R (R Z7225 u54 54) u82 82) u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4002,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u90 Z1318 90),(R (R Z5824 u48 48) u112 112),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2153,(R (R Z6667 u54 54) u118 118),Z2153,Z2153⟩,⟨Z3113,(R (R Z7451 u54 54) u118 118),Z3113,Z3113⟩⟩,⟨⟨Z599,Z4588,Z599,Z599⟩,⟨Z1470,Z6043,Z1470,Z1470⟩,⟨Z2368,Z6844,Z2368,Z2368⟩,⟨(R u127 Z3254 127),Z7758,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3536,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u15 Z741 15),(R (R Z5123 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1762 u106 106),(R Z6232 u82 82),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2684,(R (R Z7048 u44 44) u82 82),Z2684,Z2684⟩⟩,⟨⟨Z256,Z3765,Z256,Z256⟩,⟨Z1065,(R (R Z5698 u48 48) u112 112),Z1065,Z1065⟩,⟨Z1929,(R (R Z6527 u54 54) u118 118),Z1929,Z1929⟩,⟨Z2966,(R Z7261 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4108 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1355,(R (R Z5865 u48 48) u112 112),Z1355,Z1355⟩,⟨Z2229,(R (R Z6695 u54 54) u118 118),Z2229,Z2229⟩,⟨(R u127 Z3151 127),(R (R (R Z7625 u44 44) u54 54) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z616,(R (R (R Z4660 u48 48) u106 106) u112 112),Z616,Z616⟩,⟨Z1499,Z6090,Z1499,Z1499⟩,⟨(R u49 Z2511 49),(R (R Z6883 u54 54) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3292 127),(R (R (R Z7789 u44 44) u54 54) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u15 Z760 15),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1813,Z6307,Z1813,Z1813⟩,⟨(R u113 Z2744 113),(R (R Z7126 u54 54) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3831,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1153 u24 24),(R (R Z5743 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2010 104),(R (R Z6564 u54 54) u118 118),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z3012 u106 106),(R (R (R Z7292 u54 54) u82 82) u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u90 Z497 90),Z4340,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1400,(R Z5964 u82 82),Z1400,Z1400⟩,⟨(R Z2292 u106 106),Z6722,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3201 u54 54),Z7674,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z659 79),Z4730,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1533 90),Z6123,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2536 113),Z6923,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3351,Z7837,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z706,Z4911,Z706,Z706⟩,⟨(R Z1630 u24 24),(R (R Z6163 u54 54) u118 118),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2607 49),Z6979,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z178,Z3663,Z178,Z178⟩,⟨Z917,(R Z5591 u106 106),Z917,Z917⟩,⟨(R u104 Z1857 104),(R Z6432 u44 44),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2859,(R Z7164 u44 44),Z2859,Z2859⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3879,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1256 u26 26),(R Z5793 u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2122,(R (R Z6623 u54 54) u118 118),Z2122,Z2122⟩,⟨(R Z3094 u44 44),Z7394,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z565,Z4502,Z565,Z565⟩,⟨(R u90 (R u84 Z1434 84) 90),Z6019,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨Z2345,(R (R Z6791 u54 54) u118 118),Z2345,Z2345⟩,⟨(R u63 Z3238 63),Z7727,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3493,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z722,(R Z5014 u106 106),Z722,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6212 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2661,Z7023,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z225 65),Z3704,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1006 84),(R (R Z5648 u48 48) u112 112),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1893,(R Z6475 u44 44),Z1893,Z1893⟩,⟨(R u49 Z2932 49),(R (R (R Z7236 u54 54) u82 82) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4014 u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1326 90),(R (R Z5834 u48 48) u112 112),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2189,(R Z6674 u44 44),Z2189,Z2189⟩,⟨Z3118,(R (R Z7477 u54 54) u118 118),Z3118,Z3118⟩⟩,⟨⟨Z603,(R (R (R Z4608 u48 48) u102 102) u112 112),Z603,Z603⟩,⟨Z1480,Z6062,Z1480,Z1480⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z6854 u54 54) u118 118),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3258 127),(R Z7762 u44 44),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3543,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u79 Z745 79),Z5136,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1774,Z6260,Z1774,Z1774⟩,⟨Z2690,Z7062,Z2690,Z2690⟩⟩,⟨⟨(R u22 Z264 22),Z3773,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R Z1074 u86 86),(R Z5710 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z1947 u40 40) u54 54),Z6539,(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨(R Z2987 u26 26),(R Z7271 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z459,Z4144,Z459,Z459⟩,⟨Z1369,Z5879,Z1369,Z1369⟩,⟨Z2236,(R (R Z6702 u54 54) u118 118),Z2236,Z2236⟩,⟨(R u127 Z3162 127),(R (R Z7641 u54 54) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4680 u48 48) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1504,(R (R Z6095 u54 54) u118 118),Z1504,Z1504⟩,⟨(R u49 Z2524 49),Z6897,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3299 127),(R (R Z7796 u54 54) u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z139,Z3615,Z139,Z139⟩,⟨(R u15 Z766 15),(R (R Z5188 u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1818,(R Z6330 u44 44),Z1818,Z1818⟩,⟨(R u63 Z2808 63),Z7134,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3847,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u88 Z1159 88),(R (R Z5754 u102 102) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2063 104),Z6578,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z3045 127),(R (R Z7305 u54 54) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z512,Z4368,Z512,Z512⟩,⟨(R (R Z1415 u20 20) u26 26),Z5979,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2300,Z6730,Z2300,Z2300⟩,⟨Z3210,(R (R (R Z7680 u44 44) u54 54) u118 118),Z3210,Z3210⟩⟩,⟨⟨Z676,Z4766,Z676,Z676⟩,⟨Z1542,Z6132,Z1542,Z1542⟩,⟨Z2541,(R (R Z6930 u54 54) u118 118),Z2541,Z2541⟩,⟨Z3357,(R (R Z7842 u54 54) u118 118),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z710,Z4981,Z710,Z710⟩,⟨(R u88 Z1646 88),(R Z6172 u82 82),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2623 113),Z6989,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3670,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z940 u20 20),(R Z5601 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1861 104),Z6439,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7168 u54 54) u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z382 88),Z3884,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u90 Z1262 90),(R Z5802 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2134 u106 106),(R Z6654 u44 44),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3099,Z7413,Z3099,Z3099⟩⟩,⟨⟨Z582,(R (R Z4538 u48 48) u112 112),Z582,Z582⟩,⟨(R u84 Z1438 84),Z6026,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2354,Z6826,Z2354,Z2354⟩,⟨(R u63 Z3244 63),(R Z7736 u44 44),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z730 15),(R Z5027 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1730,(R Z6219 u82 82),Z1730,Z1730⟩,⟨(R Z2670 u20 20),(R (R (R Z7029 u44 44) u54 54) u118 118),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u65 Z233 65),Z3722,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1016 84),(R (R Z5659 u48 48) u112 112),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1911,Z6483,Z1911,Z1911⟩,⟨(R u113 Z2947 113),(R Z7248 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4036 u48 48) u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5845 u106 106),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R Z2212 u44 44),(R (R (R Z6681 u44 44) u54 54) u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3122,Z7485,Z3122,Z3122⟩⟩,⟨⟨Z607,(R Z4624 u106 106),Z607,Z607⟩,⟨Z1490,Z6068,Z1490,Z1490⟩,⟨Z2401,(R (R Z6872 u54 54) u118 118),Z2401,Z2401⟩,⟨(R u127 Z3263 127),(R (R Z7766 u54 54) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3560,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u79 Z749 79),Z5146,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1789,Z6280,Z1789,Z1789⟩,⟨Z2694,(R (R Z7080 u54 54) u118 118),Z2694,Z2694⟩⟩,⟨⟨Z284,Z3799,Z284,Z284⟩,⟨(R u22 Z1084 22),(R (R Z5718 u102 102) u106 106),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1989,Z6548,Z1989,Z1989⟩,⟨(R Z2991 u26 26),(R Z7282 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4173 u48 48) u112 112),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1383,(R Z5934 u44 44),Z1383,Z1383⟩,⟨Z2241,(R (R Z6710 u54 54) u118 118),Z2241,Z2241⟩,⟨(R u127 Z3166 127),Z7648,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4706,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u22 Z1514 22),(R Z6103 u82 82),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2528 113),(R Z6908 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3319,(R Z7811 u44 44),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z159,Z3619,Z159,Z159⟩,⟨(R u79 Z789 79),(R Z5457 u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1834,(R (R Z6342 u54 54) u118 118),Z1834,Z1834⟩,⟨(R u63 Z2820 63),Z7141,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3860,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1168,(R (R Z5764 u48 48) u112 112),Z1168,Z1168⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R Z6584 u44 44),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R u127 Z3056 127),(R (R Z7360 u54 54) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4432,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u90 Z1421 90),Z5991,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2326,Z6744,Z2326,Z2326⟩,⟨Z3219,(R (R Z7687 u54 54) u118 118),Z3219,Z3219⟩⟩,⟨⟨Z689,(R (R Z4845 u48 48) u112 112),Z689,Z689⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6140,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),Z6935,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3392,(R (R (R Z7846 u44 44) u54 54) u118 118),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3458,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z714,(R Z4995 u106 106),Z714,Z714⟩,⟨Z1659,(R Z6188 u82 82),Z1659,Z1659⟩,⟨(R u113 Z2634 113),Z6997,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3680,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z951 84),(R (R Z5613 u48 48) u112 112),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1868,Z6454,Z1868,Z1868⟩,⟨(R u104 Z2902 104),(R (R Z7172 u54 54) u118 118),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u88 Z391 88),Z3978,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u90 Z1268 90),(R (R (R Z5812 u48 48) u102 102) u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2143,Z6660,Z2143,Z2143⟩,⟨Z3108,Z7438,Z3108,Z3108⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4574 u48 48) u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1452,(R Z6035 u82 82),Z1452,Z1452⟩,⟨Z2358,(R (R Z6837 u54 54) u118 118),Z2358,Z2358⟩,⟨(R u127 Z3250 127),(R Z7754 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3527,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u15 Z735 15),(R (R Z5051 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1754,(R (R (R Z6226 u54 54) u82 82) u118 118),Z1754,Z1754⟩,⟨Z2678,(R (R Z7034 u54 54) u118 118),Z2678,Z2678⟩⟩,⟨⟨Z244,Z3739,Z244,Z244⟩,⟨Z1037,Z5671,Z1037,Z1037⟩,⟨(R Z1919 u102 102),Z6492,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2956 113),(R Z7254 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4074,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R (R Z5853 u48 48) u112 112),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2219,(R Z6686 u44 44),Z2219,Z2219⟩,⟨(R u63 Z3127 63),(R (R Z7595 u54 54) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z612,(R (R Z4636 u48 48) u112 112),Z612,Z612⟩,⟨Z1494,(R Z6082 u44 44),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6877 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),(R Z7782 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3585,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u79 Z753 79),Z5152,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1799,(R (R Z6288 u54 54) u118 118),Z1799,Z1799⟩,⟨(R u49 Z2719 49),Z7112,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3827,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u54 54),(R Z5724 u102 102),(R (R (R u22 Z1102 22) u24 24) u54 54),(R (R (R u22 Z1102 22) u24 24) u54 54)⟩,⟨(R u104 Z2004 104),Z6558,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3002,(R (R Z7286 u44 44) u82 82),Z3002,Z3002⟩⟩,⟨⟨Z486,Z4188,Z486,Z486⟩,⟨Z1390,Z5958,Z1390,Z1390⟩,⟨Z2288,Z6715,Z2288,Z2288⟩,⟨Z3189,Z7654,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4716 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1527 90),Z6118,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2532 113),(R Z6916 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,(R (R Z7817 u54 54) u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3637,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z811,(R Z5478 u102 102),Z811,Z811⟩,⟨(R u104 Z1849 104),Z6402,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u127 Z2840 127),(R (R Z7150 u54 54) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3866,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5772 u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2083,(R (R Z6595 u54 54) u118 118),Z2083,Z2083⟩,⟨(R u127 Z3063 127),(R (R Z7368 u54 54) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4466,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u84 Z1425 84),Z6006,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2330,(R (R Z6759 u44 44) u82 82),Z2330,Z2330⟩,⟨(R Z3227 u118 118),(R (R Z7695 u54 54) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z694,(R (R (R Z4872 u48 48) u102 102) u112 112),Z694,Z694⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6151 u44 44),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2570 113),Z6961,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3397,Z7850,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3418,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z703,(R (R Z4900 u48 48) u112 112),Z703,Z703⟩,⟨(R Z1627 u24 24),Z6158,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2596 49),Z6971,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3649,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5504 u48 48) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1854,Z6426,Z1854,Z1854⟩,⟨(R u127 Z2850 127),(R (R Z7161 u54 54) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z364,Z3876,Z364,Z364⟩,⟨Z1235,(R (R Z5785 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2107,(R Z6612 u44 44),Z2107,Z2107⟩,⟨Z3086,(R Z7389 u44 44),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z556 79),Z4490,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 (R u84 Z1431 84) 90),Z6014,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨Z2342,(R (R Z6777 u54 54) u118 118),Z2342,Z2342⟩,⟨(R u63 Z3234 63),(R (R Z7721 u54 54) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3467,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z719,(R (R Z5008 u48 48) u112 112),Z719,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6200 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2652,Z7012,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z207 1),Z3697,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1885,Z6470,Z1885,Z1885⟩,⟨(R u49 Z2920 49),(R Z7229 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4004,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u90 Z1320 90),(R (R Z5828 u48 48) u112 112),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2154,(R (R Z6668 u54 54) u118 118),Z2154,Z2154⟩,⟨Z3114,(R (R Z7459 u54 54) u118 118),Z3114,Z3114⟩⟩,⟨⟨Z600,(R Z4592 u102 102),Z600,Z600⟩,⟨Z1471,Z6050,Z1471,Z1471⟩,⟨Z2384,(R (R Z6846 u54 54) u118 118),Z2384,Z2384⟩,⟨(R u127 Z3255 127),(R Z7759 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3538,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z742 79),Z5127,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6244,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2687,(R Z7049 u82 82),Z2687,Z2687⟩⟩,⟨⟨(R u22 Z261 22),Z3767,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1070 u86 86),(R (R Z5702 u48 48) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1931,(R (R Z6528 u54 54) u118 118),Z1931,Z1931⟩,⟨Z2977,(R (R (R Z7263 u54 54) u82 82) u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z450 65),Z4118,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1356,(R (R Z5869 u48 48) u112 112),Z1356,Z1356⟩,⟨Z2230,(R (R Z6696 u54 54) u118 118),Z2230,Z2230⟩,⟨(R u127 Z3152 127),Z7629,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z617,(R Z4664 u106 106),Z617,Z617⟩,⟨Z1500,Z6091,Z1500,Z1500⟩,⟨(R u49 Z2514 49),(R Z6884 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3294 127),(R (R Z7792 u54 54) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3596,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u15 Z761 15),(R (R Z5179 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1814,Z6310,Z1814,Z1814⟩,⟨(R u113 Z2745 113),Z7131,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3832,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1154 u24 24),(R (R Z5747 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2016,Z6566,Z2016,Z2016⟩,⟨(R u63 Z3024 63),Z7296,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4354 u48 48) u112 112),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1401,Z5968,Z1401,Z1401⟩,⟨(R Z2293 u112 112),(R Z6726 u44 44),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3202 u54 54),Z7675,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4747 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1536,Z6124,Z1536,Z1536⟩,⟨(R u113 Z2537 113),Z6926,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,Z7839,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3437,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z707,(R (R Z4917 u48 48) u112 112),Z707,Z707⟩,⟨(R Z1631 u24 24),(R (R Z6164 u54 54) u118 118),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2610 49),(R (R Z6980 u54 54) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3665,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z934,(R (R Z5594 u48 48) u112 112),Z934,Z934⟩,⟨Z1858,Z6434,Z1858,Z1858⟩,⟨(R (R Z2881 u24 24) u54 54),(R (R (R Z7165 u44 44) u54 54) u118 118),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3880,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1257 u26 26),(R (R Z5797 u102 102) u106 106),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2130 u106 106),(R (R Z6624 u54 54) u118 118),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3095 u44 44),(R (R Z7395 u54 54) u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z567,Z4506,Z567,Z567⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R Z6022 u54 54) u118 118),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2347,Z6808,Z2347,Z2347⟩,⟨(R u63 Z3239 63),(R (R Z7728 u54 54) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z723,(R (R Z5017 u48 48) u112 112),Z723,Z723⟩,⟨Z1712,(R (R Z6214 u44 44) u82 82),Z1712,Z1712⟩,⟨Z2664,(R (R Z7025 u54 54) u118 118),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z226 65),Z3706,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z5649 u48 48) u112 112),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1894,(R Z6476 u44 44),Z1894,Z1894⟩,⟨(R u113 Z2940 113),(R Z7239 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4016 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1327 90),Z5837,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2203,(R Z6675 u44 44),Z2203,Z2203⟩,⟨Z3119,(R Z7479 u44 44),Z3119,Z3119⟩⟩,⟨⟨Z604,(R Z4610 u102 102),Z604,Z604⟩,⟨Z1481,Z6064,Z1481,Z1481⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z6861 u54 54) u118 118),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3259 127),Z7763,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z88,Z3553,Z88,Z88⟩,⟨(R u79 Z746 79),Z5137,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1786,Z6272,Z1786,Z1786⟩,⟨(R u84 Z2691 84),(R Z7063 u44 44),(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u22 Z267 22),Z3793,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1075,(R (R Z5713 u48 48) u112 112),Z1075,Z1075⟩,⟨(R (R Z1948 u40 40) u54 54),Z6540,(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨(R Z2988 u26 26),(R (R Z7278 u44 44) u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z463,Z4146,Z463,Z463⟩,⟨Z1370,Z5882,Z1370,Z1370⟩,⟨Z2237,(R (R Z6703 u54 54) u118 118),Z2237,Z2237⟩,⟨(R u127 Z3163 127),Z7643,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4684,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u22 Z1508 22),(R (R Z6096 u54 54) u118 118),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2525 113),(R (R Z6899 u54 54) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3316 u112 112),Z7804,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨Z141,Z3616,Z141,Z141⟩,⟨(R u79 Z785 79),(R (R Z5189 u48 48) u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1821,(R Z6331 u44 44),Z1821,Z1821⟩,⟨(R u63 Z2811 63),(R (R Z7135 u54 54) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3848,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u88 Z1161 88),(R Z5756 u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2066 104),Z6580,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3049 127),(R (R Z7351 u54 54) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4422,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5982,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2303,(R Z6731 u82 82),Z2303,Z2303⟩,⟨Z3213,(R (R Z7683 u54 54) u118 118),Z3213,Z3213⟩⟩,⟨⟨Z682,(R (R Z4809 u48 48) u112 112),Z682,Z682⟩,⟨(R u90 Z1545 90),Z6134,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2543 49),Z6931,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3359,(R Z7843 u44 44),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3454,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z711,(R Z4982 u102 102),Z711,Z711⟩,⟨(R u88 Z1647 88),(R Z6182 u82 82),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2624 113),(R (R Z6990 u54 54) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3672,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z941 u20 20),(R (R Z5604 u48 48) u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z1862 104),(R (R Z6442 u54 54) u118 118),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),Z7169,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u104 Z383 104),Z3885,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u90 Z1264 90),(R (R (R Z5803 u48 48) u102 102) u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2135,(R Z6655 u44 44),Z2135,Z2135⟩,⟨Z3100,Z7414,Z3100,Z3100⟩⟩,⟨⟨Z586,(R (R Z4540 u48 48) u112 112),Z586,Z586⟩,⟨Z1439,Z6028,Z1439,Z1439⟩,⟨Z2355,(R (R Z6827 u54 54) u118 118),Z2355,Z2355⟩,⟨(R u63 Z3247 63),(R (R Z7739 u54 54) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3503,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u15 Z731 15),(R (R Z5032 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1735,(R Z6222 u82 82),Z1735,Z1735⟩,⟨(R Z2671 u20 20),(R Z7030 u44 44),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u65 Z237 65),Z3735,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z5661,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1912,(R (R Z6486 u54 54) u118 118),Z1912,Z1912⟩,⟨(R u113 Z2952 113),(R Z7251 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4040,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R (R (R Z5847 u48 48) u106 106) u112 112),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R Z2214 u44 44),(R (R (R Z6682 u44 44) u54 54) u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3123,(R (R Z7486 u54 54) u118 118),Z3123,Z3123⟩⟩,⟨⟨Z609,Z4628,Z609,Z609⟩,⟨Z1491,Z6070,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6873,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),Z7767,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3575,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u79 Z750 79),Z5147,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1791,Z6283,Z1791,Z1791⟩,⟨Z2700,Z7097,Z2700,Z2700⟩⟩,⟨⟨(R Z294 u86 86),Z3800,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u22 Z1093 22),(R (R (R Z5721 u48 48) u102 102) u112 112),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1990,(R Z6551 u44 44),Z1990,Z1990⟩,⟨Z2992,(R (R Z7283 u44 44) u82 82),Z2992,Z2992⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4174 u48 48) u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1387,Z5943,Z1387,Z1387⟩,⟨Z2276,(R (R Z6711 u54 54) u118 118),Z2276,Z2276⟩,⟨Z3177,Z7649,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z645 79),Z4708,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u22 Z1515 22),(R Z6104 u82 82),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2529 113),(R (R Z6912 u44 44) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,(R (R Z7813 u54 54) u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3620,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u79 Z790 79),(R (R Z5460 u48 48) u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 Z1845 104),(R (R Z6343 u54 54) u118 118),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2826 63),(R (R Z7143 u54 54) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3861,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1181,(R Z5768 u106 106),Z1181,Z1181⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z6586,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u127 Z3057 127),Z7361,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4440,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5992,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2327,(R (R Z6746 u54 54) u118 118),Z2327,Z2327⟩,⟨Z3222,Z7691,Z3222,Z3222⟩⟩,⟨⟨Z690,(R (R Z4855 u48 48) u112 112),Z690,Z690⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6146,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2550 49),Z6936,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3393,(R Z7847 u44 44),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3460,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z715,(R (R Z4998 u48 48) u112 112),Z715,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6194 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),Z6998,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z189,Z3682,Z189,Z189⟩,⟨(R u84 Z952 84),Z5615,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1871,Z6455,Z1871,Z1871⟩,⟨(R u88 Z2903 88),(R (R (R Z7186 u54 54) u82 82) u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u104 Z392 104),Z3992,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1287,(R (R (R Z5813 u48 48) u102 102) u112 112),Z1287,Z1287⟩,⟨Z2144,Z6662,Z2144,Z2144⟩,⟨Z3109,Z7441,Z3109,Z3109⟩⟩,⟨⟨Z593,(R (R Z4576 u48 48) u112 112),Z593,Z593⟩,⟨Z1464,(R Z6036 u82 82),Z1464,Z1464⟩,⟨Z2365,Z6839,Z2365,Z2365⟩,⟨(R u127 Z3251 127),Z7755,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3528,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u15 Z737 15),(R (R Z5052 u48 48) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R (R Z6227 u54 54) u82 82) u118 118),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2681,(R (R Z7036 u54 54) u118 118),Z2681,Z2681⟩⟩,⟨⟨Z247,Z3741,Z247,Z247⟩,⟨Z1038,(R (R (R Z5676 u48 48) u102 102) u112 112),Z1038,Z1038⟩,⟨(R Z1920 u102 102),Z6494,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2958 113),(R (R (R Z7255 u54 54) u82 82) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4105 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1341,(R (R Z5857 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2223,(R Z6688 u44 44),Z2223,Z2223⟩,⟨(R u63 Z3128 63),(R Z7600 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z613,Z4640,Z613,Z613⟩,⟨Z1495,(R Z6083 u44 44),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6879 u54 54) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3271 63),(R (R Z7785 u54 54) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3586,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u79 Z755 79),(R (R Z5153 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1808,Z6292,Z1808,Z1808⟩,⟨(R u113 Z2738 113),Z7114,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3828,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1129,(R (R Z5728 u48 48) u112 112),Z1129,Z1129⟩,⟨(R u104 Z2006 104),Z6559,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u90 Z3004 90),(R (R (R Z7288 u54 54) u82 82) u118 118),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u90 Z488 90),Z4320,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1392,Z5959,Z1392,Z1392⟩,⟨(R (R Z2289 u106 106) u112 112),Z6718,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R Z3198 u54 54),Z7657,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4718 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1529,Z6119,Z1529,Z1529⟩,⟨(R u113 Z2533 113),Z6917,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3326,(R Z7833 u44 44),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3639,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5484 u48 48) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z1850 104),Z6411,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2841 127),Z7151,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3868,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5775 u48 48) u112 112),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2084,(R (R Z6596 u54 54) u118 118),Z2084,Z2084⟩,⟨Z3068,(R Z7383 u44 44),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z545 79),Z4468,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1426,Z6008,Z1426,Z1426⟩,⟨Z2338,(R Z6760 u82 82),Z2338,Z2338⟩,⟨(R Z3228 u118 118),(R Z7700 u44 44),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z695,(R (R Z4879 u48 48) u112 112),Z695,Z695⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6152 u44 44),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2575 113),Z6962,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3399,(R (R Z7851 u54 54) u118 118),Z3399,Z3399⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30665 ok30665)

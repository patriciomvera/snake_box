import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s35136 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440955) (lf 801717702841729036) (lf 57349)) (node (lf 1466531) (lf 9297861653864642740240) (lf 882806686598234160) (lf 1466531)) (node (lf 1630403) (lf 11677532206) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 105015708942384) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9597722763) (lf 3178857) (lf 1098959680723877908) (lf 9597722763)) (node (lf 1417261) (lf 8855401004873196158992) (lf 990889781804892210) (lf 1417261)) (node (lf 15034097808) (lf 1117009263874179144) (lf 15034097808) (lf 15034097808)) (node (lf 7718199347) (lf 1098986074036666436) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403094675) (lf 1134996726765027356) (lf 846770192460890148) (lf 10403094675)) (node (lf 63225610002451) (lf 8043555127638289121320) (lf 8117513256112264724548) (lf 63225610002451)) (node (lf 12618104422856248573974) (lf 105015306240008) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599019) (lf 81371108376584) (lf 16980599019) (lf 16980599019))) (node (node (lf 85835946946058649289785356) (lf 102265520767034) (lf 134148204068900) (lf 85835946946058649289785356)) (node (lf 16711622825) (lf 6863008545114027376684) (lf 16711622825) (lf 16711622825)) (node (lf 778327) (lf 105013293449236) (lf 778327) (lf 778327)) (node (lf 1056865) (lf 945863679390810120) (lf 1056865) (lf 1056865)))) (node (node (node (lf 1335431) (lf 3162439) (lf 9002839847275296391180) (lf 1335431)) (node (lf 127005338427527) (lf 7895981161854204739600) (lf 1098981670956531760) (lf 127005338427527)) (node (lf 47834058006599) (lf 8855392014166615818286) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742763) (lf 1004403883919212594) (lf 7315742763) (lf 7315742763))) (node (node (lf 86321394720907) (lf 3277173) (lf 7305757411287486660628) (lf 86321394720907)) (node (lf 59926672416781) (lf 6862963500321660567580) (lf 882806689014251576) (lf 59926672416781)) (node (lf 102158438020455122562727954) (lf 16643981390) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389566549) (lf 122609103339594) (lf 8389566549) (lf 8389566549))) (node (node (lf 10537312389) (lf 1008898686447255592) (lf 7248150564) (lf 10537312389)) (node (lf 7852236851) (lf 8264961092519480180776) (lf 990900776652734534) (lf 7852236851)) (node (lf 2040021) (lf 860268902083624972) (lf 2040021) (lf 2040021)) (node (lf 68726792364093) (lf 134148203511816) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121508719730829) (lf 1597518) (lf 846767996659007526) (lf 121508719730829)) (node (lf 138001260109979) (lf 9150422824656682041388) (lf 138001260109979) (lf 138001260109979)) (node (lf 9445746397716005126304) (lf 107764957872164) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3178761) (lf 990906273405468680) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483200005) (lf 3227987) (lf 76973062553612) (lf 2483200005)) (node (lf 31339370061861) (lf 100065222246416) (lf 114356189265968) (lf 31339370061861)) (node (lf 57729796874309) (lf 116560447045686) (lf 57729796874309) (lf 57729796874309)) (node (lf 13429788193594314358828) (lf 1099000916571226162) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5301723147) (lf 3359103) (lf 891794097328144404) (lf 5301723147)) (node (lf 11142328842871013457934) (lf 8855274910680699322396) (lf 1098979471933669432) (lf 11142328842871013457934)) (node (lf 46734814781461) (lf 138553095848026) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 1099000919389798492) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642887) (lf 963864889196724268) (lf 101162317971492) (lf 14429642887)) (node (lf 11363716799950965997588) (lf 117659019165736) (lf 1098992666073170000) (lf 11363716799950965997588)) (node (lf 9224371956933029675162) (lf 1004418175020449804) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 103358119936008) (lf 1056891) (lf 1056891))) (node (node (lf 1319055) (lf 16913031292) (lf 93465736511530) (lf 1319055)) (node (lf 499741) (lf 138550008840236) (lf 499741) (lf 499741)) (node (lf 1990891) (lf 134155384815652) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 7231790286609372577804) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3244381) (lf 747678908983590932) (lf 11208417415)) (node (lf 1400875) (lf 119856431841296) (lf 828760195219259442) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 138550948364346) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856913489) (lf 1004423675799896124) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 82209907429036952849072136) (lf 963877532305375248) (lf 990873288862040084) (lf 82209907429036952849072136)) (node (lf 3288719377) (lf 1134992876326469660) (lf 9002947960054632546364) (lf 3288719377)) (node (lf 14832804037) (lf 8855446078252865290324) (lf 14832804037) (lf 14832804037)) (node (lf 13872496543863466164280) (lf 76973061799944) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550643867) (lf 1080971124630487086) (lf 108858631045156) (lf 12550643867)) (node (lf 9076653869361651925158) (lf 9150593959243499175976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890977949) (lf 1004403881905946644) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023663) (lf 891813885987192840) (lf 2023663) (lf 2023663))) (node (node (lf 6509830173) (lf 1008926176385433690) (lf 9002947950159027896362) (lf 6509830173)) (node (lf 1564859) (lf 8855419034664868462636) (lf 1564859) (lf 1564859)) (node (lf 7852564517) (lf 1098983323579875366) (lf 7852564517) (lf 7852564517)) (node (lf 3244331) (lf 936825693676011532) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 90119) (lf 3408193) (lf 936825693676109836) (lf 90119)) (node (lf 30239724216359) (lf 756683907067609104) (lf 945857082320945200) (lf 30239724216359)) (node (lf 11953940565910847266882) (lf 1135002771931070510) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 66528037642313) (lf 122608163455024) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476787339) (lf 3178861) (lf 7674647256766074994708) (lf 11476787339)) (node (lf 59926672416811) (lf 9150593946049359642640) (lf 7305757431078695960632) (lf 59926672416811)) (node (lf 131956429430928) (lf 1008926169741606984) (lf 131956429430928) (lf 131956429430928)) (node (lf 16443662515) (lf 1004418178912763974) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 783718705078321192) (lf 93465468026916) (lf 14161207443)) (node (lf 133603213598867) (lf 9297933724652820332584) (lf 9003002007648207601732) (lf 133603213598867)) (node (lf 16577650887) (lf 108864469516296) (lf 16577650887) (lf 16577650887)) (node (lf 16846315707) (lf 3221520392) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914386186389) (lf 589859) (lf 882796790993518630) (lf 103914386186389)) (node (lf 32439015923739) (lf 7822239236948668891180) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827031) (lf 105014500835364) (lf 1827031) (lf 1827031)) (node (lf 17249018097) (lf 1098986069003108360) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1597579) (lf 3162443) (lf 882782499758440460) (lf 1597579)) (node (lf 8486322021408760414342) (lf 9150359758868735950864) (lf 990899676335603760) (lf 8486322021408760414342)) (node (lf 98531217785703672605851654) (lf 9298122879135705120814) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943819) (lf 891817741525762098) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743109) (lf 3408249) (lf 846758100785922068) (lf 95117487743109)) (node (lf 59927477723149) (lf 8855211860285916020764) (lf 7748524324844804292664) (lf 59927477723149)) (node (lf 133605361377491) (lf 123159530176596) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664576213) (lf 1004423677142073424) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237015) (lf 1116999921246863400) (lf 882803388063301668) (lf 1237015)) (node (lf 4094107685) (lf 8855274917277769089064) (lf 1098987168515063878) (lf 4094107685)) (node (lf 51133398278219) (lf 1004393985764278284) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245757) (lf 91266444738568) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8117414157133615939724) (lf 14362001443) (lf 9002956955159259398182) (lf 8117414157133615939724)) (node (lf 9224227824150620029082) (lf 963864884029227052) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942183) (lf 111063492804644) (lf 942183) (lf 942183)) (node (lf 3178765) (lf 115455700910088) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3490133) (lf 801722100888141844) (lf 13221601413)) (node (lf 57728185999397) (lf 8855256889685120040976) (lf 115455700910128) (lf 57728185999397)) (node (lf 1663051) (lf 136351656640566) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 1004418177973239864) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745239183) (lf 3506559) (lf 909808495569223700) (lf 11745239183)) (node (lf 131403384971407) (lf 1080949679992668188) (lf 8117450201319434911804) (lf 131403384971407)) (node (lf 64327672045589) (lf 136355548954736) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 134155384815720) (lf 16712130743) (lf 16712130743))) (node (node (lf 1515671) (lf 1008900885470511148) (lf 936852081955274788) (lf 1515671)) (node (lf 65424633258023) (lf 136350717116456) (lf 1098993765584797778) (lf 65424633258023)) (node (lf 53332555817045) (lf 1099000914021089292) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007727) (lf 114354578391048) (lf 1007727) (lf 1007727))) (node (node (lf 1269903) (lf 123158389325902) (lf 828755796904312874) (lf 1269903)) (node (lf 8389107741) (lf 1116987273641574444) (lf 8389107741) (lf 8389107741)) (node (lf 1990819) (lf 1004400584578973734) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 8117234002149041668108) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40133315338247) (lf 3375457) (lf 765693307761541140) (lf 40133315338247)) (node (lf 90068884532266470469812234) (lf 138548129792016) (lf 846774593728774194) (lf 90068884532266470469812234)) (node (lf 53331750412361) (lf 14362001480) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129454063665) (lf 891820491177246788) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 936836693155233932) (lf 1080971122617221136) (lf 1098959680724336660) (lf 936836693155233932)) (node (lf 3288702993) (lf 9150593952646429409308) (lf 1098981670956924988) (lf 3288702993)) (node (lf 14295802005) (lf 9150593986731289870426) (lf 14295802005) (lf 14295802005)) (node (lf 136905775554745) (lf 765693303332175880) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12550627467) (lf 107214598160438) (lf 1098989367538040868) (lf 12550627467)) (node (lf 1515577) (lf 9298275998224501112872) (lf 1515577) (lf 1515577)) (node (lf 139103322218709) (lf 1004410478975811604) (lf 139103322218709) (lf 139103322218709)) (node (lf 1958079) (lf 101162317971464) (lf 1958079) (lf 1958079))) (node (node (lf 1319069) (lf 1080987068958376032) (lf 93465736970282) (lf 1319069)) (node (lf 3825606689) (lf 9298167914032467279916) (lf 3825606689) (lf 3825606689)) (node (lf 1892455) (lf 860285396771553322) (lf 1892455) (lf 1892455)) (node (lf 3408175) (lf 76973061996556) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 76973062094860) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 8855193839290336739344) (lf 882808885621522480) (lf 88859811120682653817520134)) (node (lf 11953940565910645915652) (lf 123156980039726) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108807751488355205487820872) (lf 122609103093808) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13624500363) (lf 3342701) (lf 7231952420594004721684) (lf 13624500363)) (node (lf 33538124898317) (lf 6420223628153316507676) (lf 8117414170323392626744) (lf 33538124898317)) (node (lf 63228026200147) (lf 1135030259721961544) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846315699) (lf 122608834904134) (lf 16846315699) (lf 16846315699))) (node (node (lf 7748434236364146507923) (lf 878304193193394216) (lf 103358119936036) (lf 7748434236364146507923)) (node (lf 1089973376418857106) (lf 7822203205952626606120) (lf 909835983628353606) (lf 1089973376418857106)) (node (lf 15101255893) (lf 122609640030216) (lf 15101255893) (lf 15101255893)) (node (lf 9298289549712696230074) (lf 107756703219720) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 88521223348365) (lf 117660831105096) (lf 1098969576328527910) (lf 88521223348365)) (node (lf 11585104750433446215706) (lf 9150404810258172526636) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 12986944728738600452128) (lf 12818186276) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162371) (lf 990900775847247880) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3293515) (lf 9002902897670079692812) (lf 1089541)) (node (lf 31338833174565) (lf 95667175669776) (lf 936857579513495600) (lf 31338833174565)) (node (lf 126457193447558) (lf 9150666020136072118318) (lf 126457193447558) (lf 126457193447558)) (node (lf 15772246187) (lf 1004418177570586674) (lf 15772246187) (lf 15772246187))) (node (node (lf 702640716170477700) (lf 3539321) (lf 7674728321559367811092) (lf 702640716170477700)) (node (lf 11611226252) (lf 95667980976156) (lf 8117504242315940200504) (lf 11611226252)) (node (lf 8929188018558074372242) (lf 119861129461846) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461525) (lf 115461539561554) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5838921751) (lf 878297596391964716) (lf 97863783039012) (lf 5838921751)) (node (lf 7852204069) (lf 963862685005971496) (lf 111057923014730) (lf 7852204069)) (node (lf 67626072694859) (lf 860285394758287372) (lf 67626072694859) (lf 67626072694859)) (node (lf 141304224522429) (lf 828755793682972680) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 270359) (lf 14631067738) (lf 828755793683021866) (lf 270359)) (node (lf 499771) (lf 1135001672419442732) (lf 499771) (lf 499771)) (node (lf 1925349) (lf 122609640030244) (lf 1925349) (lf 1925349)) (node (lf 3375377) (lf 7248609288) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1006706695) (lf 3473751) (lf 909808493555646484) (lf 1006706695)) (node (lf 57727649128457) (lf 9664266256) (lf 120953527566384) (lf 57727649128457)) (node (lf 12175256455500754599946) (lf 9150593966940080570422) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449731119) (lf 122607895412792) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 878297594512916496) (lf 8117504222524730900500) (lf 1187857)) (node (lf 1071961176664260750) (lf 116558702215196) (lf 7674737350748855124028) (lf 1071961176664260750)) (node (lf 14295916741) (lf 1008922871206674510) (lf 14295916741) (lf 14295916741)) (node (lf 9150697582724241866934) (lf 76968229961736) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1515681) (lf 1116999921515298860) (lf 891820483057057828) (lf 1515681)) (node (lf 101717107957927) (lf 1080956277062484008) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398294557) (lf 1004393986301149204) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105591) (lf 7248150536) (lf 2105591) (lf 2105591))) (node (node (lf 1564823) (lf 138551552344142) (lf 882798992432857130) (lf 1564823)) (node (lf 139100906021037) (lf 8265096202707324796972) (lf 139100906021037) (lf 139100906021037)) (node (lf 7315726437) (lf 1004410480183771174) (lf 7315726437) (lf 7315726437)) (node (lf 3227941) (lf 747674506507878412) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79791760605864921497911300) (lf 3490145) (lf 882786895388868628) (lf 79791760605864921497911300)) (node (lf 102815948431499) (lf 1008885487811280912) (lf 882803390479368242) (lf 102815948431499)) (node (lf 53331750412305) (lf 16643981384) (lf 53331750412305) (lf 53331750412305)) (node (lf 17181843694) (lf 936856487451033668) (lf 17181843694) (lf 17181843694))) (node (node (lf 114359947894924) (lf 878296495806578716) (lf 828753594659684388) (lf 114359947894924)) (node (lf 7583703081) (lf 6420241649148895789096) (lf 891820485338775620) (lf 7583703081)) (node (lf 134705007206549) (lf 105013292728328) (lf 134705007206549) (lf 134705007206549)) (node (lf 17249018041) (lf 846758097832804360) (lf 17249018041) (lf 17249018041))) (node (node (lf 1286173) (lf 1080963977066709046) (lf 1098992666072973348) (lf 1286173)) (node (lf 8120639543) (lf 95669054717996) (lf 8120639543) (lf 8120639543)) (node (lf 1008927827197329564) (lf 1004413777510744084) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658067569) (lf 936852081955274760) (lf 8658067569) (lf 8658067569))) (node (node (lf 1843361) (lf 1117024662070427760) (lf 846774590507466800) (lf 1843361)) (node (lf 1441222253529727008) (lf 7822239238048180518958) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 7047274535) (lf 1004413778987139114) (lf 7047274535) (lf 7047274535)) (node (lf 3424565) (lf 765688905688498188) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 7231952416195958210572) (lf 1335429)) (node (lf 100616656707719) (lf 774698305577123856) (lf 945859281344233520) (lf 100616656707719)) (node (lf 125357547602052) (lf 1008901980485697582) (lf 125357547602052) (lf 125357547602052)) (node (lf 108807751488355205487591464) (lf 14966128688) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 80999653353768227677749252) (lf 3457393) (lf 828743702276407316) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 8264898035527627112476) (lf 7305793459875714990136) (lf 26941055082509)) (node (lf 63228026183699) (lf 14362001486) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121131123) (lf 1099000917913403462) (lf 8121131123) (lf 8121131123))) (node (node (lf 10182981046450943836164) (lf 107213658636328) (lf 114354578391076) (lf 10182981046450943836164)) (node (lf 3825623061) (lf 819747495990444072) (lf 936857581124190278) (lf 3825623061)) (node (lf 1843415) (lf 12818677768) (lf 1843415) (lf 1843415)) (node (lf 70926889558109) (lf 115454224138248) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 121506840682637) (lf 131954482479176) (lf 7674674288259443916838) (lf 121506840682637)) (node (lf 103916399583387) (lf 7822257251347178405932) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305041) (lf 105015708942372) (lf 15101305041) (lf 15101305041)) (node (lf 3285391) (lf 111057654333448) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 3457359) (lf 8117513225325939146764) (lf 4630585349)) (node (lf 57727649128487) (lf 8264925050528321617936) (lf 1098987168514752560) (lf 57727649128487)) (node (lf 40136939708425) (lf 12214403126) (lf 40136939708425) (lf 40136939708425)) (node (lf 110016824881924623630630956) (lf 122607492726834) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 774704907479523460) (lf 3391869) (lf 882786898073387028) (lf 774704907479523460)) (node (lf 1433647) (lf 100066027552796) (lf 945857083797553208) (lf 1433647)) (node (lf 51132995625029) (lf 138552827412566) (lf 51132995625029) (lf 51132995625029)) (node (lf 1117027414004498644) (lf 1099000918718709842) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1761431) (lf 94562832375852) (lf 891813885987192868) (lf 1761431)) (node (lf 7852236821) (lf 1116985074618269736) (lf 945870277937086544) (lf 7852236821)) (node (lf 138003542139035) (lf 882810539720867852) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445872513900345000124) (lf 93465736462344) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 188431) (lf 16107724912) (lf 936842186350526506) (lf 188431)) (node (lf 4094124061) (lf 119858310889516) (lf 4094124061) (lf 4094124061)) (node (lf 1925351) (lf 14966128676) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 6272559594774731063308) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764917767) (lf 3391835) (lf 81370840072212) (lf 4764917767)) (node (lf 1384614) (lf 1134986279256653840) (lf 134148204101680) (lf 1384614)) (node (lf 119860392116362) (lf 116560715481146) (lf 119860392116362) (lf 119860392116362)) (node (lf 16040943791) (lf 891817742196850748) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361882121) (lf 10939924496) (lf 8117513229723985657876) (lf 44531361882121)) (node (lf 26941189365777) (lf 131951865233436) (lf 9002902924058358759484) (lf 26941189365777)) (node (lf 134705007206611) (lf 1135030259721961550) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528306077753) (lf 882782497342062600) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107144219) (lf 13087653934) (lf 107759119400996) (lf 6107144219)) (node (lf 135802102669479) (lf 9150539916047970631720) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057693) (lf 122605479002132) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056439) (lf 97863514603528) (lf 2056439) (lf 2056439))) (node (node (lf 8191210140627507527822) (lf 1080981569252753494) (lf 9002902914162754109482) (lf 8191210140627507527822)) (node (lf 138551150198956) (lf 8265105209906579554348) (lf 138551150198956) (lf 138551150198956)) (node (lf 7852630117) (lf 1004418176765280294) (lf 7852630117) (lf 7852630117)) (node (lf 3211559) (lf 828739301008506892) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1138699) (lf 3195235) (lf 945837291111579668) (lf 1138699)) (node (lf 8633913991695816810658) (lf 8855391997673941401616) (lf 9002920932959310135346) (lf 8633913991695816810658)) (node (lf 62127843385361) (lf 123151745400904) (lf 62127843385361) (lf 62127843385361)) (node (lf 17181843664) (lf 107764958167108) (lf 17181843664) (lf 17181843664))) (node (node (lf 5570224147) (lf 13087506460) (lf 91266713174052) (lf 5570224147)) (node (lf 3959873587) (lf 94569274638376) (lf 8117504248913009967172) (lf 3959873587)) (node (lf 65426781003847) (lf 122606686879752) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615675) (lf 936830091722391560) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537050976269) (lf 1135014320695902262) (lf 120953259130916) (lf 33537050976269)) (node (lf 8120639529) (lf 8264925065921484406828) (lf 8120639529) (lf 8120639529)) (node (lf 1135030266232471708) (lf 990896931314827284) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8658034785) (lf 1098981670956531720) (lf 8658034785) (lf 8658034785))) (node (node (lf 352291) (lf 85771570872336) (lf 97863514603568) (lf 352291)) (node (lf 581699) (lf 9150404811357684154414) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 122606955855914) (lf 16577781959) (lf 16577781959)) (node (lf 3506487) (lf 7674611223571009454092) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 90117) (lf 3522875) (lf 828739301008605196) (lf 90117)) (node (lf 3020234789) (lf 6346436645261274316816) (lf 891813885987192880) (lf 3020234789)) (node (lf 1663171) (lf 1008901980485648430) (lf 1663171) (lf 1663171)) (node (lf 62129454243913) (lf 122607894986800) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10403029131) (lf 3211625) (lf 6936777493816350752788) (lf 10403029131)) (node (lf 26941055131685) (lf 9298122862643030704144) (lf 1098976173398753330) (lf 26941055131685)) (node (lf 16107839632) (lf 1135023662652096584) (lf 16107839632) (lf 16107839632)) (node (lf 16577896691) (lf 1099000917779185732) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 1135014318951071772) (lf 882798990016725028) (lf 12013707411)) (node (lf 63225878437907) (lf 8264916056523206393896) (lf 945863680867319876) (lf 63225878437907)) (node (lf 14430134471) (lf 105015708942344) (lf 14430134471) (lf 14430134471)) (node (lf 16980599003) (lf 1098959680723648520) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280084) (lf 1008908582051905594) (lf 134148204101668) (lf 85837127663781805736280084)) (node (lf 136351858475176) (lf 819749695013699628) (lf 136351858475176) (lf 136351858475176)) (node (lf 778319) (lf 122605479493652) (lf 778319) (lf 778319)) (node (lf 17249050873) (lf 990899676335603720) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1597575) (lf 3211591) (lf 846753703007846412) (lf 1597575)) (node (lf 6715398561535624495238) (lf 8043555114444149587984) (lf 891820483057057840) (lf 6715398561535624495238)) (node (lf 47833655336967) (lf 8265105211006091182126) (lf 47833655336967) (lf 47833655336967)) (node (lf 7449960523) (lf 860290894866645042) (lf 7449960523) (lf 7449960523))) (node (node (lf 95117487743115) (lf 3309941) (lf 7453331363877431509012) (lf 95117487743115)) (node (lf 33538124849165) (lf 774704902646890524) (lf 882806689282687032) (lf 33538124849165)) (node (lf 102158438020456222074355730) (lf 16912449614) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434676557187077582389332) (lf 122609103372362) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14295474325) (lf 1008913530189774888) (lf 134148203610148) (lf 14295474325)) (node (lf 3422855189) (lf 9150404808059149271080) (lf 9003002008747719229510) (lf 3422855189)) (node (lf 2040033) (lf 1004384090159480844) (lf 2040033) (lf 2040033)) (node (lf 114852675792889672658288700) (lf 91262686642184) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6936696433977169445004) (lf 14227767331) (lf 9002857875967457067046) (lf 6936696433977169445004)) (node (lf 138001260044443) (lf 11543314476) (lf 138001260044443) (lf 138001260044443)) (node (lf 843877) (lf 122608700391460) (lf 843877) (lf 843877)) (node (lf 3211529) (lf 114356189265928) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3277139) (lf 1098955282677825548) (lf 4630683653)) (node (lf 26940786647049) (lf 819734302253563920) (lf 114356457701424) (lf 26940786647049)) (node (lf 44535120437257) (lf 117659958689846) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 1004406083345154104) (lf 1957999) (lf 1957999))) (node (node (lf 5301985295) (lf 3383707) (lf 9002902902068126203924) (lf 5301985295)) (node (lf 11142328842871013425166) (lf 9297996768450533867548) (lf 7305793462074738245692) (lf 11142328842871013425166)) (node (lf 64327135158293) (lf 131956428636256) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147447) (lf 12818677864) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429905047) (lf 963877534184423468) (lf 1098979471933243428) (lf 14429905047)) (node (lf 1499191) (lf 119858042454056) (lf 1098992666073202768) (lf 1499191)) (node (lf 9224371956933029609626) (lf 1004423672578670604) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056887) (lf 107756703318024) (lf 1056887) (lf 1056887))) (node (node (lf 1564833) (lf 116561319460942) (lf 6936777505910978658346) (lf 1564833)) (node (lf 1024061) (lf 963864884029276204) (lf 1024061) (lf 1024061)) (node (lf 1925315) (lf 1004396186532397094) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 7305577262904345001996) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355901063) (lf 3277149) (lf 765693303735009300) (lf 13355901063)) (node (lf 32438747504683) (lf 123154966773776) (lf 9002839868166017318962) (lf 32438747504683)) (node (lf 100949364644900102929432590) (lf 9298167921729048674362) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722695761) (lf 122608163815484) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114908697059469) (lf 1008895936393117712) (lf 990873289130475540) (lf 114908697059469)) (node (lf 7583703087) (lf 8265105201110486532124) (lf 9002956967253887303740) (lf 7583703087)) (node (lf 16443482325) (lf 9150666041026793046100) (lf 16443482325) (lf 16443482325)) (node (lf 13872528070710259417144) (lf 1098955282677071880) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14698127515) (lf 1116999921649516590) (lf 108858899480612) (lf 14698127515)) (node (lf 9076653869361651925142) (lf 9298167911833444024360) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766869) (lf 860290892853379092) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023647) (lf 936849882931986440) (lf 2023647) (lf 2023647))) (node (node (lf 270353) (lf 1080983770423492698) (lf 945849387484594218) (lf 270353)) (node (lf 1564855) (lf 9298140892434703007788) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 1099000915765919782) (lf 6778560549) (lf 6778560549)) (node (lf 3309867) (lf 945832893064970252) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155655) (lf 3440961) (lf 945832893065068556) (lf 155655)) (node (lf 56627600613383) (lf 92368640737296) (lf 101162049536048) (lf 56627600613383)) (node (lf 11953868501719538221060) (lf 11677581358) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 66528037642281) (lf 107764957872176) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624270987) (lf 3244397) (lf 801722104512135188) (lf 13624270987)) (node (lf 33538124898341) (lf 9298167898639304491024) (lf 7453331383668640809016) (lf 33538124898341)) (node (lf 1728595) (lf 1080983764853276744) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 990900782491205702) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013756563) (lf 878297596123529256) (lf 93465736462372) (lf 12013756563)) (node (lf 837769598262853778) (lf 783718698971414568) (lf 107759388131396) (lf 837769598262853778)) (node (lf 14430036119) (lf 122608834625544) (lf 14430036119) (lf 14430036119)) (node (lf 16846250203) (lf 97859890610184) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506572230805) (lf 1335368) (lf 936839987327270950) (lf 121506572230805)) (node (lf 67623924949035) (lf 7896026213243641315372) (lf 67623924949035) (lf 67623924949035)) (node (lf 1843297) (lf 122606686879780) (lf 1843297) (lf 1843297)) (node (lf 17249018081) (lf 909835981346619400) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1335443) (lf 3195211) (lf 882782500026875916) (lf 1335443)) (node (lf 8486322024707295297670) (lf 9297933711458680799248) (lf 107759119401008) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 8855446057362144362542) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 1004411580500721714) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293082253) (lf 3424633) (lf 846758101054357524) (lf 95118293082253)) (node (lf 103915460059277) (lf 9150359765465805717532) (lf 891813888269008952) (lf 103915460059277)) (node (lf 120410953375891) (lf 131955623329876) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028069) (lf 122609505992784) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3691175955) (lf 1134999476013858856) (lf 891810587452260388) (lf 3691175955)) (node (lf 4094107669) (lf 11274879016) (lf 9002947967751213940810) (lf 4094107669)) (node (lf 67626206978131) (lf 1004396184787566604) (lf 67626206978131) (lf 67626206978131)) (node (lf 139105067049149) (lf 91266713174024) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8117414155484147122316) (lf 14362632278) (lf 9003001991155533185062) (lf 8117414155484147122316)) (node (lf 9224227824150619963546) (lf 1008900880974020652) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942187) (lf 122609103093796) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 1098993765584617480) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 846758097832935444) (lf 13221666949)) (node (lf 57727112224777) (lf 9150404794865009737744) (lf 115455969345584) (lf 57727112224777)) (node (lf 58829979639883) (lf 138550679928886) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210991) (lf 1004423675531460664) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222795) (lf 3539327) (lf 909808495837659156) (lf 11745222795)) (node (lf 131403384938639) (lf 1116978477548503068) (lf 882808888037507132) (lf 131403384938639)) (node (lf 64327135043605) (lf 138554572243056) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 134153237332076) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416458901) (lf 1008913530458210348) (lf 103361072824356) (lf 12416458901)) (node (lf 11437512781245968695334) (lf 138549740404776) (lf 1098999263142936668) (lf 11437512781245968695334)) (node (lf 68725987057755) (lf 105013292859412) (lf 68725987057755) (lf 68725987057755)) (node (lf 974959) (lf 115454224236552) (lf 974959) (lf 974959))) (node (node (lf 1564827) (lf 131952334995534) (lf 846770195682263082) (lf 1564827)) (node (lf 4094009373) (lf 1135001672419491884) (lf 4094009373) (lf 4094009373)) (node (lf 1597603) (lf 860288695038050342) (lf 1597603) (lf 1597603)) (node (lf 3522847) (lf 666609717644263436) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40134926016521) (lf 3408225) (lf 801722100888240148) (lf 40134926016521)) (node (lf 102816082665643) (lf 954842291477528592) (lf 9002857882564526833714) (lf 102816082665643)) (node (lf 62127843434569) (lf 14630469704) (lf 62127843434569) (lf 62127843434569)) (node (lf 111225898279995991998988336) (lf 1004411581708681284) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 114358941237388) (lf 1116999919636250640) (lf 1098959680724369428) (lf 114358941237388)) (node (lf 7583703085) (lf 9298167905236374257692) (lf 7674737355146901635140) (lf 7583703085)) (node (lf 16443416725) (lf 9150666047623862812768) (lf 16443416725) (lf 16443416725)) (node (lf 16712130745) (lf 81367081844744) (lf 16712130745) (lf 16712130745))) (node (node (lf 14698111115) (lf 981884785264377910) (lf 990906273405468708) (lf 14698111115)) (node (lf 466999) (lf 6715398563727063498796) (lf 466999) (lf 466999)) (node (lf 139103322218653) (lf 891817739512496148) (lf 139103322218653) (lf 139103322218653)) (node (lf 1827007) (lf 1098979471933243400) (lf 1827007) (lf 1827007))) (node (node (lf 10805813393) (lf 1117015865977405536) (lf 1098971775352242218) (lf 10805813393)) (node (lf 8657510449) (lf 9150666019036560490540) (lf 8657510449) (lf 8657510449)) (node (lf 7449944167) (lf 1004403883382341674) (lf 7449944167) (lf 7449944167)) (node (lf 3506479) (lf 1098955282677268492) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1098955282677366796) (lf 1106053)) (node (lf 100617059377319) (lf 6420241635954756255760) (lf 891816085010481200) (lf 100617059377319)) (node (lf 125908377182341) (lf 131953073193006) (lf 125908377182341) (lf 125908377182341)) (node (lf 108807751488355205487820840) (lf 122609640030256) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1155085) (lf 3285391) (lf 7305739396888977145876) (lf 1155085)) (node (lf 59927477723179) (lf 756690504137375772) (lf 846777891995222072) (lf 59927477723179)) (node (lf 50033483997203) (lf 1117024657037197384) (lf 50033483997203) (lf 50033483997203)) (node (lf 16309182643) (lf 108864469827654) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220629) (lf 92369916067880) (lf 107756703318052) (lf 1220629)) (node (lf 8929061901273685835922) (lf 8043564134837543878696) (lf 9002920943954426413126) (lf 8929061901273685835922)) (node (lf 16711868629) (lf 122610311200776) (lf 16711868629) (lf 16711868629)) (node (lf 2072701) (lf 108856349065224) (lf 2072701) (lf 2072701))) (node (node (lf 103914654638229) (lf 119859854393416) (lf 6936777503711955402790) (lf 103914654638229)) (node (lf 103916399648939) (lf 9297978762848117375020) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450695200) (lf 14965669924) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3187075) (lf 108858631045128) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3342667) (lf 9002920912068589207564) (lf 872488965)) (node (lf 22542605918217) (lf 783705505234534416) (lf 945864778902454320) (lf 22542605918217)) (node (lf 1035945575395639430) (lf 9298239972726016966702) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1126030764498567338) (lf 990896933328093234) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 774698310208405636) (lf 3187075) (lf 7748515297854340235284) (lf 774698310208405636)) (node (lf 103365704237196) (lf 8855220867485170778140) (lf 936849884542795832) (lf 103365704237196)) (node (lf 8929206032956583854226) (lf 123159664394326) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298276040563618513108) (lf 122609640210514) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1237139) (lf 819749701120606252) (lf 1098976173398310948) (lf 1237139)) (node (lf 7852204053) (lf 981877083783888936) (lf 1098989367538286666) (lf 7852204053)) (node (lf 104576584825608357357961242) (lf 1004400582834143244) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664395965) (lf 882798990016725000) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 270351) (lf 14631329882) (lf 846770192460939306) (lf 270351)) (node (lf 4094124077) (lf 11543363628) (lf 4094124077) (lf 4094124077)) (node (lf 1990885) (lf 120959097602084) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 134148204068872) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1543577607) (lf 3490135) (lf 936830091722522644) (lf 1543577607)) (node (lf 57728185999369) (lf 954842291477479440) (lf 1098999263142838320) (lf 57728185999369)) (node (lf 12175328513094792527882) (lf 9298167919530025418806) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194347) (lf 1099000916973879352) (lf 16175194347) (lf 16175194347))) (node (node (lf 9346855575561) (lf 819744752043212816) (lf 936830093333495828) (lf 9346855575561)) (node (lf 1071961176664227982) (lf 117658213859356) (lf 8117459208518689669180) (lf 1071961176664227982)) (node (lf 16443416787) (lf 1080980466318344270) (lf 16443416787) (lf 16443416787)) (node (lf 2039929) (lf 765688905285599240) (lf 2039929) (lf 2039929))) (node (node (lf 101165808402580) (lf 1135001675037114412) (lf 936856480001851428) (lf 101165808402580)) (node (lf 101717107957911) (lf 7896161319033439420456) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 860280997248581652) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 134148203610120) (lf 2105583) (lf 2105583))) (node (node (lf 1826967) (lf 1008922877850550356) (lf 882798992701292586) (lf 1826967)) (node (lf 139100906021021) (lf 8855392013067104190508) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852597349) (lf 1004411579695415334) (lf 7852597349) (lf 7852597349)) (node (lf 3309861) (lf 765688905285795852) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205152082650513412) (lf 3514795) (lf 891794094777827348) (lf 9740205152082650513412)) (node (lf 129205167038635) (lf 1134986279256702992) (lf 9002893911361545863218) (lf 129205167038635)) (node (lf 62127843434513) (lf 16912449608) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175186128) (lf 945863686705791044) (lf 16175186128) (lf 16175186128))) (node (node (lf 1204243) (lf 819744752848519196) (lf 846767993437601828) (lf 1204243)) (node (lf 7583703057) (lf 6715389554328785485864) (lf 891820485607211076) (lf 7583703057)) (node (lf 134704470204565) (lf 122605478772744) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153058410315284664) (lf 882786895388639240) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129237069845) (lf 1080971125167358006) (lf 990907372917112868) (lf 51129237069845)) (node (lf 466985) (lf 783720898397323308) (lf 466985) (lf 466985)) (node (lf 9298167940976811344028) (lf 1004417076045676564) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658067553) (lf 990895278289027080) (lf 8658067553) (lf 8658067553))) (node (node (lf 15100813457) (lf 1135039060579942512) (lf 882803388063301680) (lf 15100813457)) (node (lf 1441222253529661472) (lf 7896026214343152943150) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 6912794663) (lf 1004418177033715754) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 6936741460621285212172) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 7674674273965792755724) (lf 1597573)) (node (lf 127004935774343) (lf 94567664025616) (lf 990895278289027120) (lf 127004935774343)) (node (lf 1026937276495052932) (lf 1080959575597367342) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751488355205353373736) (lf 14966161456) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9887580933094851559428) (lf 3482023) (lf 828743702544842772) (lf 9887580933094851559428)) (node (lf 59926672416805) (lf 8855193845887406506012) (lf 7674728341350577111096) (lf 59926672416805)) (node (lf 102158438020456222141603906) (lf 14630469710) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867093) (lf 1004417079669555274) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537312403) (lf 954870334661230632) (lf 115454224236580) (lf 10537312403)) (node (lf 7852204083) (lf 100066832859176) (lf 9002947965552190685254) (lf 7852204083)) (node (lf 2040023) (lf 14966161416) (lf 2040023) (lf 2040023)) (node (lf 68727329366109) (lf 120952453365768) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103914386137229) (lf 136352529055816) (lf 828753597881057318) (lf 103914386137229)) (node (lf 138001394393259) (lf 8043618180232095678508) (lf 138001394393259) (lf 138001394393259)) (node (lf 17248821469) (lf 122607894986788) (lf 17248821469) (lf 17248821469)) (node (lf 3293443) (lf 111057922768904) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3490127) (lf 945832894541742092) (lf 1409392645)) (node (lf 31338833174537) (lf 8855220860888101011472) (lf 1098989367538040880) (lf 31338833174537)) (node (lf 57729796874311) (lf 1008906378532159542) (lf 57729796874311) (lf 57729796874311)) (node (lf 13429734148749317144620) (lf 105015306715186) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1171471) (lf 3416479) (lf 9002893894868871446548) (lf 1171471)) (node (lf 26941189349415) (lf 8264961085922410414108) (lf 9003002001051137835064) (lf 26941189349415)) (node (lf 64327672045651) (lf 123159932829786) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135041812513980628) (lf 120959097700444) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12282159251) (lf 107213927022636) (lf 936849882931986468) (lf 12282159251)) (node (lf 7852040213) (lf 1134999473396187176) (lf 9002956978249003581520) (lf 7852040213)) (node (lf 138003407855819) (lf 891817738975625228) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606779068) (lf 1098971775351734280) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10551960966120767406094) (lf 16644595832) (lf 945849385739485226) (lf 10551960966120767406094)) (node (lf 8389107771) (lf 123156845821996) (lf 8389107771) (lf 8389107771)) (node (lf 1990887) (lf 12818677796) (lf 1990887) (lf 1990887)) (node (lf 3326229) (lf 666609713886167052) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4765048839) (lf 3490139) (lf 81371108507668) (lf 4765048839)) (node (lf 12349415590) (lf 9664315408) (lf 6936804531906789441586) (lf 12349415590)) (node (lf 128656485138570) (lf 123157785346106) (lf 128656485138570) (lf 128656485138570)) (node (lf 16040911023) (lf 1004411581171810364) (lf 16040911023) (lf 16040911023))) (node (node (lf 44533509398541) (lf 13087408144) (lf 945837292588253204) (lf 44533509398541)) (node (lf 3288719401) (lf 136349911810076) (lf 8117504244514963456060) (lf 3288719401)) (node (lf 121510330785941) (lf 8265123246295321624660) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872528070710259515496) (lf 891789696731021320) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 6107389979) (lf 107214061289518) (lf 107759387836452) (lf 6107389979)) (node (lf 100617327796375) (lf 9298113868637915480104) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718556701) (lf 860285395295158292) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056431) (lf 1098976173398310920) (lf 2056431) (lf 2056431))) (node (node (lf 1318945) (lf 1080981571400237142) (lf 909820590197129258) (lf 1318945)) (node (lf 138551150198940) (lf 8855401020266358947884) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315693637) (lf 1004423674323501094) (lf 7315693637) (lf 7315693637)) (node (lf 3326247) (lf 846753699786424332) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2885787659) (lf 3228003) (lf 990873288056373268) (lf 2885787659)) (node (lf 8633859947400709554314) (lf 9150539902853831098384) (lf 9002947954557074407474) (lf 8633859947400709554314)) (node (lf 62128917192721) (lf 963886874261880904) (lf 62128917192721) (lf 62128917192721)) (node (lf 1990771) (lf 122608700686404) (lf 1990771) (lf 1990771))) (node (node (lf 5570256915) (lf 981891931620196380) (lf 1098969576328445988) (lf 5570256915)) (node (lf 7717969971) (lf 774711500119310376) (lf 936856481612562500) (lf 7717969971)) (node (lf 47834326425623) (lf 105014769303560) (lf 47834326425623) (lf 47834326425623)) (node (lf 8255266907) (lf 945837291111350280) (lf 8255266907) (lf 8255266907))) (node (node (lf 51129237020685) (lf 107214866546746) (lf 120953527566372) (lf 51129237020685)) (node (lf 12416639145) (lf 8855220876281263800364) (lf 12416639145) (lf 12416639145)) (node (lf 1826911) (lf 1004423673115541524) (lf 1826911) (lf 1826911)) (node (lf 1056889) (lf 891820483057057800) (lf 1056889) (lf 1056889))) (node (node (lf 417827) (lf 702640711941718032) (lf 97863783039024) (lf 417827)) (node (lf 614467) (lf 9297978763947629002798) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 122606955888682) (lf 16577781927) (lf 16577781927)) (node (lf 3522871) (lf 765688909446594572) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 846753699786522636) (lf 155653)) (node (lf 88255274378863047984037892) (lf 6420223621556246741008) (lf 909828284765110320) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 1080959575597318190) (lf 1728707) (lf 1728707)) (node (lf 66527500754985) (lf 105015977410608) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11476770955) (lf 3309929) (lf 7231925398996240449556) (lf 11476770955)) (node (lf 33538393350187) (lf 8265123208911926280208) (lf 1098976173398786098) (lf 33538393350187)) (node (lf 131956429430928) (lf 1008923970718318664) (lf 131956429430928) (lf 131956429430928)) (node (lf 16846332147) (lf 1004413780866187334) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161191059) (lf 774711505823563816) (lf 891806189405683748) (lf 14161191059)) (node (lf 133603213631667) (lf 8855211866882985787432) (lf 9002956971651933814852) (lf 133603213631667)) (node (lf 16577650899) (lf 107764957872136) (lf 16577650899) (lf 16577650899)) (node (lf 16980598971) (lf 91262015537160) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736280076) (lf 1008913531397734458) (lf 828753594659766310) (lf 85837127663781805736280076)) (node (lf 1531963) (lf 100067101294636) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 1098983322371915796) (lf 1843423) (lf 1843423)) (node (lf 17249050865) (lf 107759119400968) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1204363) (lf 3293511) (lf 9002857861673805905932) (lf 1204363)) (node (lf 8486322024707362447522) (lf 8264916043329066860560) (lf 936856480001851440) (lf 8486322024707362447522)) (node (lf 47834057990151) (lf 8855401021365870575662) (lf 47834057990151) (lf 47834057990151)) (node (lf 8255266891) (lf 1004406082942500914) (lf 8255266891) (lf 8255266891))) (node (node (lf 95118293049483) (lf 3252619) (lf 7674692292762348781588) (lf 95118293049483)) (node (lf 59927477723173) (lf 94568469331996) (lf 9002893914660080746552) (lf 59927477723173)) (node (lf 120410953392339) (lf 117661971955796) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028083) (lf 1099000918181838922) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14295408773) (lf 1080956280485314600) (lf 828760191729549348) (lf 14295408773)) (node (lf 7852154917) (lf 102265856147496) (lf 108858899759174) (lf 7852154917)) (node (lf 136354475983060) (lf 105012755988492) (lf 136354475983060) (lf 136354475983060)) (node (lf 114852675792889672121417788) (lf 828753594659684360) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117288054694580748428) (lf 14228414548) (lf 9002902911963730853926) (lf 8117288054694580748428)) (node (lf 7010609527555859234970) (lf 94563235069996) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876645) (lf 108864469516324) (lf 876645) (lf 876645)) (node (lf 3293449) (lf 1098992666072973320) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3293523) (lf 1098955282677858316) (lf 4630814725)) (node (lf 57727649128485) (lf 7896026197850478526480) (lf 1098992666072973360) (lf 57727649128485)) (node (lf 57729259970569) (lf 123157516910646) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584211051) (lf 1004410481391730744) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731956875) (lf 3408255) (lf 7674755343157132083220) (lf 9731956875)) (node (lf 96218744414351) (lf 10469572636) (lf 7674728343549600366652) (lf 96218744414351)) (node (lf 64327672045637) (lf 136354475212896) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986667575) (lf 14966161512) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416376981) (lf 981879287706239020) (lf 882808885621522468) (lf 12416376981)) (node (lf 31339772796967) (lf 123156577386536) (lf 990907373722501202) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 122604942589964) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 108856349163528) (lf 1056879) (lf 1056879))) (node (node (lf 1826977) (lf 117660831105102) (lf 9002812842170206535722) (lf 1826977)) (node (lf 4094009373) (lf 1008900880974069804) (lf 4094009373) (lf 4094009373)) (node (lf 1925283) (lf 122606686961702) (lf 1925283) (lf 1925283)) (node (lf 3440927) (lf 7453151215494289850380) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3293533) (lf 6936741465019331723284) (lf 13356032135)) (node (lf 90068884532267570048622626) (lf 131951059927056) (lf 7674692309255023198258) (lf 90068884532267570048622626)) (node (lf 100949364644899552838074382) (lf 639048) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722695729) (lf 122608163848252) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114909770817677) (lf 1008913528579162128) (lf 9003001981259928535060) (lf 114909770817677)) (node (lf 62125695688721) (lf 9298122869240100470812) (lf 103361341620284) (lf 62125695688721)) (node (lf 14832803989) (lf 9150593984532266614870) (lf 14832803989) (lf 14832803989)) (node (lf 13872528070710125199416) (lf 81366276538376) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12550627475) (lf 12215148598) (lf 1098987168514752548) (lf 12550627475)) (node (lf 9076653869361651826838) (lf 9150666016837537234984) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733455517) (lf 1004406080929234964) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023615) (lf 945857082320945160) (lf 2023615) (lf 2023615))) (node (node (lf 6509830161) (lf 1135026965952036954) (lf 990885383489945642) (lf 6509830161)) (node (lf 1564847) (lf 8855446056262632734764) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 105014769352746) (lf 16443547845) (lf 16443547845)) (node (lf 3326251) (lf 990868890009763852) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 155659) (lf 3473729) (lf 990868890009862156) (lf 155659)) (node (lf 56628540203047) (lf 7822176171160722800656) (lf 101162317971504) (lf 56628540203047)) (node (lf 11953940559313576148996) (lf 116559910174766) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129453998121) (lf 122608700391472) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11476885643) (lf 3260781) (lf 801722104780570644) (lf 11476885643)) (node (lf 24741897609229) (lf 9150666003643397701648) (lf 7674692312553558081592) (lf 24741897609229)) (node (lf 50033618231379) (lf 1080987063388209224) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 1004423676470984774) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161240211) (lf 819747502097350696) (lf 97859890708516) (lf 14161240211)) (node (lf 1089973376620322978) (lf 95668786282536) (lf 1098986069003403332) (lf 1089973376620322978)) (node (lf 135804116164759) (lf 111063492804616) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846250171) (lf 101158828146696) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386186381) (lf 1597512) (lf 91266444820518) (lf 103914386186381)) (node (lf 11584825526706189451290) (lf 8264961094718503436332) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 53332555735073) (lf 105014769303588) (lf 53332555735073) (lf 53332555735073)) (node (lf 17248952545) (lf 936857579513495560) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597587) (lf 3244363) (lf 891789699013197836) (lf 1597587)) (node (lf 1384489) (lf 6715398548333900709904) (lf 107759387836464) (lf 1384489)) (node (lf 126458200121538) (lf 9150593962542034059310) (lf 126458200121538) (lf 126458200121538)) (node (lf 16846250187) (lf 909832140035276850) (lf 16846250187) (lf 16846250187))) (node (node (lf 95118293049477) (lf 3449251) (lf 9002857866071852417044) (lf 95118293049477)) (node (lf 103365704237196) (lf 9297933718055750565916) (lf 9002902921859335503928) (lf 103365704237196)) (node (lf 8929206034056162730178) (lf 136353669906516) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028053) (lf 122609506025552) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5838659603) (lf 1135014319756378152) (lf 936846584397053988) (lf 5838659603)) (node (lf 7852236857) (lf 92364211814440) (lf 8117513259410799607882) (lf 7852236857)) (node (lf 51133398278171) (lf 76972189679628) (lf 51133398278171) (lf 51133398278171)) (node (lf 141304224719069) (lf 1098969576328445960) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117414157133615890572) (lf 14362894422) (lf 1098969576328986662) (lf 8117414157133615890572)) (node (lf 9224227823600260169882) (lf 1080958476085690412) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 122609505796132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 120953259130888) (lf 3293453) (lf 3293453)))) (node (node (node (lf 107762072780933) (lf 3408215) (lf 882786895388770324) (lf 107762072780933)) (node (lf 31339370061833) (lf 9297978747454954586128) (lf 1098993765584617520) (lf 31339370061833)) (node (lf 50033081278475) (lf 8265096208204882935862) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449960527) (lf 105015709335608) (lf 7449960527) (lf 7449960527))) (node (node (lf 11745222791) (lf 774708755769425936) (lf 9002920916466635718676) (lf 11745222791)) (node (lf 855780147877691534) (lf 1134992876326420508) (lf 882808888305942588) (lf 855780147877691534)) (node (lf 12544308438262509879364) (lf 138555109113976) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577781943) (lf 134155384815724) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319061) (lf 1080958479508570156) (lf 103361341259812) (lf 1319061)) (node (lf 11437512781245968695318) (lf 954855485617061928) (lf 134148204101736) (lf 11437512781245968695318)) (node (lf 53332555816989) (lf 122605478903828) (lf 53332555816989) (lf 53332555816989)) (node (lf 14093889000144529899614) (lf 120952453464072) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1826971) (lf 131954482479182) (lf 9002857878166480322602) (lf 1826971)) (node (lf 8389107741) (lf 7896161321232462676012) (lf 8389107741) (lf 8389107741)) (node (lf 8929278100447367282850) (lf 1004403883113906214) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 666609717912698892) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740061023700435124228) (lf 3440993) (lf 828743699055116308) (lf 9740061023700435124228)) (node (lf 96218878664843) (lf 963849490866487312) (lf 7305793456577180106802) (lf 96218878664843)) (node (lf 44535523123217) (lf 15033172040) (lf 44535523123217) (lf 44535523123217)) (node (lf 111225898279995991730552880) (lf 909834889686761540) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 936836693155233932) (lf 878294296783290396) (lf 765703198936973348) (lf 936836693155233932)) (node (lf 62125695672337) (lf 9150666010240467468316) (lf 7748524331441874059332) (lf 62125695672337)) (node (lf 134705007206597) (lf 9298276037806919712880) (lf 134705007206597) (lf 134705007206597)) (node (lf 17249018101) (lf 801722100888010760) (lf 17249018101) (lf 17249018101))) (node (node (lf 14698373275) (lf 1008906383028650038) (lf 114356189265956) (lf 14698373275)) (node (lf 8120639543) (lf 6862972516317008347180) (lf 8120639543) (lf 8120639543)) (node (lf 139103053717661) (lf 1004411578487455764) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445859000902036996286) (lf 882808885621522440) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 15100813469) (lf 1135030264486920288) (lf 1098971775352274986) (lf 15100813469)) (node (lf 1441184869865881632) (lf 9298276000423524368428) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 7986815079) (lf 882810541734133802) (lf 7986815079) (lf 7986815079)) (node (lf 3244337) (lf 6789149493632830849036) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 9002812825677532119052) (lf 1138821)) (node (lf 96218610196615) (lf 6715389541134645952528) (lf 909830483788398640) (lf 96218610196615)) (node (lf 125358554259650) (lf 136351119769646) (lf 125358554259650) (lf 125358554259650)) (node (lf 108807456308923179341512744) (lf 122610311200816) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 24740152582155) (lf 3375473) (lf 7674674278363839266836) (lf 24740152582155)) (node (lf 59926403964941) (lf 92369446043676) (lf 846777892263657528) (lf 59926403964941)) (node (lf 63228026216531) (lf 1135043453861691464) (lf 63228026216531) (lf 63228026216531)) (node (lf 9224480056519836713138) (lf 122608834936902) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5704425491) (lf 11275624488) (lf 108856349163556) (lf 5704425491)) (node (lf 4094107699) (lf 8264925063722461151272) (lf 7748569368537659473990) (lf 4094107699)) (node (lf 1761493) (lf 12818645000) (lf 1761493) (lf 1761493)) (node (lf 68727732084829) (lf 111055640756232) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 121506840682645) (lf 123158389325896) (lf 9002812839971183280166) (lf 121506840682645)) (node (lf 103916399648923) (lf 837764093523214380) (lf 103916399648923) (lf 103916399648923)) (node (lf 106390194929471084095471648) (lf 105015306240036) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3195139) (lf 108858899480584) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3359055) (lf 936825695555420172) (lf 1409359877)) (node (lf 57727112241189) (lf 7822203192758487072784) (lf 108858631045168) (lf 57727112241189)) (node (lf 44535120453701) (lf 9298276001523035996206) (lf 44535120453701) (lf 44535120453701)) (node (lf 68727060930605) (lf 1004423675128807474) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 774704907479523466) (lf 3219847) (lf 8117450179329202356244) (lf 774704907479523466)) (node (lf 103365704237196) (lf 9150368772665060474908) (lf 9002947957855609290808) (lf 103365704237196)) (node (lf 8929206034056095482002) (lf 131955757547606) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863588) (lf 122609640243282) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1237127) (lf 837764099630121004) (lf 846777889042399268) (lf 1237127)) (node (lf 4093943829) (lf 1008898681950765096) (lf 1098989367538319434) (lf 4093943829)) (node (lf 138003542139091) (lf 1004403881369075724) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606975708) (lf 891806189405683720) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 221207) (lf 15033720928) (lf 882798990016774186) (lf 221207)) (node (lf 4094124061) (lf 116559775957036) (lf 4094124061) (lf 4094124061)) (node (lf 1876163) (lf 122610311200804) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 134148204101640) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617319431) (lf 3539287) (lf 945837291111481364) (lf 2617319431)) (node (lf 12349415590) (lf 1008885487811231760) (lf 7248609328) (lf 12349415590)) (node (lf 12175328519691862294538) (lf 12482838586) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194343) (lf 882810542942093372) (lf 16175194343) (lf 16175194343))) (node (node (lf 18143082815497) (lf 878301992559493136) (lf 936830093601931284) (lf 18143082815497)) (node (lf 8781505959233624260750) (lf 119857237147676) (lf 891816087292264508) (lf 8781505959233624260750)) (node (lf 14295916693) (lf 1008923970718318670) (lf 14295916693) (lf 14295916693)) (node (lf 66528440393833) (lf 76969035268104) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1269787) (lf 878301994572759086) (lf 945863679390810148) (lf 1269787)) (node (lf 135802102669491) (lf 8265096200508301541416) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057749) (lf 1004396185324437524) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105567) (lf 882803388063301640) (lf 2105567) (lf 2105567))) (node (node (lf 1564815) (lf 1080980471888609364) (lf 891806191687614506) (lf 1564815)) (node (lf 139100905906333) (lf 9150539918246993887276) (lf 139100905906333) (lf 139100905906333)) (node (lf 7047258181) (lf 1004413778718703654) (lf 7047258181) (lf 7047258181)) (node (lf 3326245) (lf 76969035464716) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205152083120300038) (lf 3539297) (lf 909808493555744788) (lf 9740205152083120300038)) (node (lf 102816082649227) (lf 8043735258429244735504) (lf 891810589734125618) (lf 102816082649227)) (node (lf 62128917192777) (lf 116553870327880) (lf 62128917192777) (lf 62128917192777)) (node (lf 140753663541456) (lf 1004418178778546244) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 3422724115) (lf 107212853280796) (lf 891803990382395428) (lf 3422724115)) (node (lf 91882494582086001678942224) (lf 6862963506918730334248) (lf 9002902928456405270596) (lf 91882494582086001678942224)) (node (lf 9003002017000365523092) (lf 12818087944) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056315) (lf 891794094777597960) (lf 2056315) (lf 2056315))) (node (node (lf 51129505521685) (lf 1116999922186387510) (lf 115455700910116) (lf 51129505521685)) (node (lf 991289) (lf 7822203208151649861676) (lf 991289) (lf 991289)) (node (lf 1135030266232520860) (lf 945860935041040404) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056893) (lf 103361072824328) (lf 1056893) (lf 1056893))) (node (node (lf 303139) (lf 1135043458626453624) (lf 936846584397054000) (lf 303139)) (node (lf 1441222253261226016) (lf 8264961095818015064110) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 16040911047) (lf 990896932791222314) (lf 16040911047) (lf 16040911047)) (node (lf 3408183) (lf 7231889365801174908940) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 828739304229896204) (lf 1138823)) (node (lf 100617059360903) (lf 774698305979777040) (lf 103361072824368) (lf 100617059360903)) (node (lf 1026937276495052932) (lf 1116988373153202222) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925227) (lf 134153237332016) (lf 1925227) (lf 1925227))) (node (node (lf 9887652990688889487364) (lf 3506545) (lf 9002839851673342902292) (lf 9887652990688889487364)) (node (lf 33538393350157) (lf 9150341751067296202780) (lf 7748515317645549535288) (lf 33538393350157)) (node (lf 102157552558725185994768402) (lf 15033172046) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389599349) (lf 1004418179181199434) (lf 8389599349) (lf 8389599349))) (node (node (lf 14295408787) (lf 963877533915988008) (lf 120952453464100) (lf 14295408787)) (node (lf 4094058533) (lf 7822239234749645635624) (lf 8117513257211776352326) (lf 4094058533)) (node (lf 16711950549) (lf 134153237331976) (lf 16711950549) (lf 16711950549)) (node (lf 68727329366077) (lf 6979616776) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506572181645) (lf 138551552344136) (lf 9002839861568947552294) (lf 121506572181645)) (node (lf 138001394393243) (lf 8264979109117012951084) (lf 138001394393243) (lf 138001394393243)) (node (lf 17248821457) (lf 105015977410596) (lf 17248821457) (lf 17248821457)) (node (lf 3318163) (lf 1098989367538040840) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3539279) (lf 9002956940865608237068) (lf 2483134469)) (node (lf 57728185999399) (lf 9150368766067990708240) (lf 945870276460675120) (lf 57728185999399)) (node (lf 44535120453641) (lf 1080963973643829302) (lf 44535120453641) (lf 44535120453641)) (node (lf 13429788193594314407980) (lf 122607492759602) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 3154255887) (lf 3441021) (lf 7453376399873705295892) (lf 3154255887)) (node (lf 61026184060971) (lf 102265050841116) (lf 101162318364728) (lf 61026184060971)) (node (lf 51132995624981) (lf 131956025983066) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982748884) (lf 122610311299164) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14429642899) (lf 11544059948) (lf 945857082320945188) (lf 14429642899)) (node (lf 11363716799950966112292) (lf 11274928168) (lf 990906274210873424) (lf 11363716799950966112292)) (node (lf 9224371956933029675210) (lf 1004411577950584844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1139548161054572732) (lf 97859890708488) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1319067) (lf 16912449571) (lf 990885382684278826) (lf 1319067)) (node (lf 68723570860061) (lf 131952938975276) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 14966161444) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 6567707499954620760076) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208351879) (lf 3539291) (lf 1098959680723779604) (lf 11208351879)) (node (lf 12349415590) (lf 116557896908816) (lf 7674674294856513683506) (lf 12349415590)) (node (lf 1053962173196812426) (lf 131953878499386) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1080995317913796782) (lf 1004413780195098684) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 44533509398537) (lf 89619861979152) (lf 945837292856688660) (lf 44533509398537)) (node (lf 26941189333009) (lf 138548935098396) (lf 936852083566051388) (lf 26941189333009)) (node (lf 134704470319301) (lf 8855419056655101018196) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955258445950943288) (lf 945832893064773640) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537361555) (lf 963877534318641198) (lf 1098986069003108388) (lf 10537361555)) (node (lf 135801968418983) (lf 8855419032465845207080) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839492374438441811996) (lf 1004400583371014164) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2056415) (lf 846777889042399240) (lf 2056415) (lf 2056415))) (node (node (lf 2214830097) (lf 1117010368419266646) (lf 9002920928561263624234) (lf 2214830097)) (node (lf 1135011022429847708) (lf 9150548925446248644652) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7315693605) (lf 122606687420454) (lf 7315693605) (lf 7315693605)) (node (lf 3162411) (lf 882782497342259212) (lf 3162411) (lf 3162411)))) (node (node (node (lf 5033271307) (lf 3309923) (lf 81370840170516) (lf 5033271307)) (node (lf 8633913990596238000266) (lf 9298113855443775946768) (lf 9002956961756329164850) (lf 8633913990596238000266)) (node (lf 132506252353681) (lf 1008922871206674504) (lf 132506252353681) (lf 132506252353681)) (node (lf 7852679251) (lf 107764958199876) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570453523) (lf 1008913529384468508) (lf 93461709930532) (lf 5570453523)) (node (lf 7718002739) (lf 7822194198753371848744) (lf 936856481880997956) (lf 7718002739)) (node (lf 12618104422856248672326) (lf 12818186248) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8255135803) (lf 990873288056143880) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569877) (lf 12483584058) (lf 1098999263142838308) (lf 51131384569877)) (node (lf 136901614297257) (lf 9150368781461153497132) (lf 136901614297257) (lf 136901614297257)) (node (lf 794719) (lf 105013293416468) (lf 794719) (lf 794719)) (node (lf 8657969249) (lf 909834881834975240) (lf 8657969249) (lf 8657969249))) (node (node (lf 1368227) (lf 7895909104260166680592) (lf 1098976173398310960) (lf 1368227)) (node (lf 680003) (lf 102266258800686) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 1098983323848310826) (lf 15503777959) (lf 15503777959)) (node (lf 3359035) (lf 765688909715030028) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 548869) (lf 3375425) (lf 882782497342357516) (lf 548869)) (node (lf 1368103) (lf 6862945479326081286160) (lf 936849882931986480) (lf 1368103)) (node (lf 1613893) (lf 1116988373153153070) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 103360468844592) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624254603) (lf 3342697) (lf 7305712375291212873748) (lf 13624254603)) (node (lf 26941055131661) (lf 8855446040869469945872) (lf 7231970454783723536440) (lf 26941055131661)) (node (lf 131956429430928) (lf 1080981565829988424) (lf 131956429430928) (lf 131956429430928)) (node (lf 16443662547) (lf 945864786217418822) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 878296496611885096) (lf 936842186350477348) (lf 12013723795)) (node (lf 133602945163411) (lf 9150359772062875484200) (lf 990899677141106756) (lf 133602945163411)) (node (lf 14430134423) (lf 122608700391432) (lf 14430134423) (lf 14430134423)) (node (lf 16846315739) (lf 93461307228168) (lf 16846315739) (lf 16846315739))) (node (node (lf 86322065875085) (lf 1080966176089964602) (lf 846767993437683750) (lf 86322065875085)) (node (lf 33539064487979) (lf 819749695416352812) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 1099000914557960212) (lf 1827035) (lf 1827035)) (node (lf 17249050849) (lf 107759387836424) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335435) (lf 3342663) (lf 7305793435686459179020) (lf 1335435)) (node (lf 8486285992611741450374) (lf 8855211853688846254096) (lf 945863679390810160) (lf 8486285992611741450374)) (node (lf 56630687883271) (lf 9150548926545760272430) (lf 56630687883271) (lf 56630687883271)) (node (lf 7181262891) (lf 882810542271004722) (lf 7181262891) (lf 7181262891))) (node (node (lf 86321394720901) (lf 3375481) (lf 8117414150532183326740) (lf 86321394720901)) (node (lf 59926403915789) (lf 8264916049926136627228) (lf 7674737348549831868472) (lf 59926403915789)) (node (lf 120410819158163) (lf 119860995244116) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905641320661) (lf 1004418179583852624) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 954848892909928580) (lf 1080971124227833896) (lf 846774590507466788) (lf 954848892909928580)) (node (lf 7852154901) (lf 8264979106917989695528) (lf 1098987168515031110) (lf 7852154901)) (node (lf 1794139) (lf 122604942032908) (lf 1794139) (lf 1794139)) (node (lf 139105067245789) (lf 846767993437601800) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8117414157133615939732) (lf 14228676692) (lf 9002920926362240368678) (lf 8117414157133615939732)) (node (lf 9224227824150620029098) (lf 954857684640268332) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876647) (lf 122608834625572) (lf 876647) (lf 876647)) (node (lf 3326217) (lf 990907372917112840) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3342675) (lf 81367081975828) (lf 10000375941)) (node (lf 31338833158153) (lf 8264961079325340647440) (lf 990907372917112880) (lf 31338833158153)) (node (lf 57729796874249) (lf 131953610063926) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584211047) (lf 1004411580903374904) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956871) (lf 3441023) (lf 8117477200926966628372) (lf 9731956871)) (node (lf 131403384971431) (lf 1008892084880998428) (lf 7748515319844572790844) (lf 131403384971431)) (node (lf 51132995510293) (lf 138553498501216) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 134153237332072) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237141) (lf 981891932693938220) (lf 891816085010481188) (lf 1237141)) (node (lf 30239992635415) (lf 131952670539816) (lf 9003002015344788996178) (lf 30239992635415)) (node (lf 1810525) (lf 122604942622732) (lf 1810525) (lf 1810525)) (node (lf 1007735) (lf 111055640854536) (lf 1007735) (lf 1007735))) (node (node (lf 1269911) (lf 123156241842254) (lf 7231952432688632627242) (lf 1269911)) (node (lf 8389107757) (lf 1080958476085739564) (lf 8389107757) (lf 8389107757)) (node (lf 1990851) (lf 860285396503117862) (lf 1990851) (lf 1990851)) (node (lf 3473695) (lf 7748299120674179547148) (lf 3473695) (lf 3473695)))) (node (node (node (lf 891803995751956615) (lf 3318163) (lf 765693307493105684) (lf 891803995751956615)) (node (lf 90068884478223274941366282) (lf 136349106503696) (lf 846774593460338738) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 14227767368) (lf 1712209) (lf 1712209)) (node (lf 62129722499121) (lf 1099000917242314812) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 87970662170764) (lf 1080953530431176720) (lf 81371109064724) (lf 87970662170764)) (node (lf 3288703017) (lf 8265123215508996046876) (lf 1098981670956892220) (lf 3288703017)) (node (lf 16443416773) (lf 9298167937122211463254) (lf 16443416773) (lf 16443416773)) (node (lf 16712130805) (lf 747678904554258440) (lf 16712130805) (lf 16712130805))) (node (node (lf 14698111123) (lf 13087719478) (lf 111057922768932) (lf 14698111123)) (node (lf 9076653868811560468630) (lf 9298239969427482083368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766813) (lf 882810540257738772) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958111) (lf 101162049536008) (lf 1958111) (lf 1958111))) (node (node (lf 794657) (lf 1080987066810892384) (lf 990885383758381098) (lf 794657)) (node (lf 4094107697) (lf 9150593961442522431532) (lf 4094107697) (lf 4094107697)) (node (lf 16376438980) (lf 122606955397162) (lf 16376438980) (lf 16376438980)) (node (lf 3359023) (lf 76972793561100) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 286739) (lf 3506497) (lf 76972793659404) (lf 286739)) (node (lf 88859811084653856798556166) (lf 8264898028930557345808) (lf 1098979471933243440) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 119858445107246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500509225) (lf 122608834625584) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624369291) (lf 3309933) (lf 9002812830075578630164) (lf 13624369291)) (node (lf 59926403964965) (lf 9298275985030361579536) (lf 7748479288848530505784) (lf 59926403964965)) (node (lf 63227757764691) (lf 1117015860944044104) (lf 63227757764691) (lf 63227757764691)) (node (lf 16846315731) (lf 108864469794886) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161436819) (lf 878301994170105896) (lf 101158828245028) (lf 14161436819)) (node (lf 1089971177395601554) (lf 783718699374067752) (lf 909835983359918150) (lf 1089971177395601554)) (node (lf 9076798001593970114710) (lf 122609103093768) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 103358119837704) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572230797) (lf 116561319460936) (lf 91266713255974) (lf 121506572230797)) (node (lf 11585104750433446281242) (lf 8855256905078282829868) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 12987084341976450695248) (lf 122606955348004) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1157563659344281824) (lf 945864778902454280) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 7158066364012550996100) (lf 3260747) (lf 891789699281633292) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 783705504831881232) (lf 1098986069003108400) (lf 26940786663461)) (node (lf 117661100425350) (lf 9298167915131978907694) (lf 117661100425350) (lf 117661100425350)) (node (lf 16846250155) (lf 1004413779524010034) (lf 16846250155) (lf 16846250155))) (node (node (lf 6346382602072256233604) (lf 3506553) (lf 7305793440084505690132) (lf 6346382602072256233604)) (node (lf 12617883818) (lf 6862972507520915324956) (lf 9002920936257845018680) (lf 12617883818)) (node (lf 8043744303020015894674) (lf 138552693194836) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641205973) (lf 1004423677276291154) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3691175943) (lf 783720904101576748) (lf 97863514603556) (lf 3691175943)) (node (lf 3825508373) (lf 954855485617012776) (lf 9003002010946742485066) (lf 3825508373)) (node (lf 67626206978123) (lf 122604942131212) (lf 67626206978123) (lf 67626206978123)) (node (lf 141304224719037) (lf 93461709930504) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 270363) (lf 14630469667) (lf 1098969576329019430) (lf 270363)) (node (lf 1548349) (lf 1116987273641525292) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 115461539381284) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 1098999263142838280) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3424599) (lf 891794094777729044) (lf 1105927)) (node (lf 57728186064937) (lf 102264245534736) (lf 120953259130928) (lf 57728186064937)) (node (lf 58829174300683) (lf 9150539923744552026166) (lf 58829174300683) (lf 58829174300683)) (node (lf 7449960495) (lf 122607895380024) (lf 7449960495) (lf 7449960495))) (node (node (lf 783705509597364358) (lf 878296495001272336) (lf 7748569341049868779540) (lf 783705509597364358)) (node (lf 1071961176664260774) (lf 10469621788) (lf 9002893916859104002108) (lf 1071961176664260774)) (node (lf 14832804051) (lf 981901273039798350) (lf 14832804051) (lf 14832804051)) (node (lf 16577650871) (lf 666609712007053320) (lf 16577650871) (lf 16577650871))) (node (node (lf 1515669) (lf 1116987276527599660) (lf 1098981670956531748) (lf 1515669)) (node (lf 11437512781245968597014) (lf 1008898681950814248) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 68725718605909) (lf 860278798225293332) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105595) (lf 6979715080) (lf 2105595) (lf 2105595))) (node (node (lf 1237135) (lf 136352529055822) (lf 7305793452179133595690) (lf 1237135)) (node (lf 103916399599773) (lf 8043735273822407524396) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876069) (lf 1004406082137194534) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 9002677717688710758412) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205138888510980100) (lf 3473761) (lf 846758097833033748) (lf 9740205138888510980100)) (node (lf 129204361732267) (lf 981863889644404752) (lf 7674728338052042227762) (lf 129204361732267)) (node (lf 62128917192783) (lf 16107044936) (lf 62128917192783) (lf 62128917192783)) (node (lf 140753663541456) (lf 1004413780731969604) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 114359947894926) (lf 774708756574732316) (lf 91262686642212) (lf 114359947894926)) (node (lf 3288670225) (lf 9298275991627431346204) (lf 8117459212916736180292) (lf 3288670225)) (node (lf 121510330671253) (lf 122604941836296) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712114361) (lf 828743699054886920) (lf 16712114361) (lf 16712114361))) (node (node (lf 8043618171440365453450) (lf 1008913531129298998) (lf 114356457701412) (lf 8043618171440365453450)) (node (lf 3825655849) (lf 783720897994670124) (lf 3825655849) (lf 3825655849)) (node (lf 1135030266232520916) (lf 909832138022010900) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8658067577) (lf 891816085010481160) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319057) (lf 1117024659922944112) (lf 828760191729549360) (lf 1319057)) (node (lf 1441222253529727024) (lf 100067235512366) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 7047274567) (lf 1004411579963850794) (lf 7047274567) (lf 7047274567)) (node (lf 3391797) (lf 9002758782482003574796) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 6936804511016068513804) (lf 1204357)) (node (lf 127005338443943) (lf 6862963493724590800912) (lf 936852081955274800) (lf 127005338443943)) (node (lf 116561454579844) (lf 138550143057966) (lf 116561454579844) (lf 116561454579844)) (node (lf 108807751456828358694338600) (lf 12818645040) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 24740957921293) (lf 3441009) (lf 8117396136133673811988) (lf 24740957921293)) (node (lf 33538393350181) (lf 7822176177757792567324) (lf 9002857885863061717048) (lf 33538393350181)) (node (lf 50033618214931) (lf 14227767374) (lf 50033618214931) (lf 50033618214931)) (node (lf 2007157) (lf 1098987173548294214) (lf 2007157) (lf 2007157))) (node (node (lf 5704491029) (lf 13087604776) (lf 111055640854564) (lf 5704491029)) (node (lf 3825623077) (lf 8855220874082240544808) (lf 8117504250012521594950) (lf 3825623077)) (node (lf 16711950551) (lf 14966128648) (lf 16711950551) (lf 16711950551)) (node (lf 68727732084797) (lf 114354578292744) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 103914654638221) (lf 131952334995528) (lf 6936804525309719674918) (lf 103914654638221)) (node (lf 138001394393267) (lf 102266124582956) (lf 138001394393267) (lf 138001394393267)) (node (lf 12987084341976450596896) (lf 122607492284452) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3219847) (lf 1098987168514752520) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3440975) (lf 9002947933666353479692) (lf 2483101701)) (node (lf 26940786663433) (lf 7895990169053459496976) (lf 108858899480624) (lf 26940786663433)) (node (lf 57729259987013) (lf 102266795671606) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429788193594314408036) (lf 105015306682418) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 774704907278172292) (lf 3375485) (lf 882786897804951572) (lf 774704907278172292)) (node (lf 12617883788) (lf 9297942725255005323292) (lf 8117513249515194957880) (lf 12617883788)) (node (lf 1744981) (lf 136353804124246) (lf 1744981) (lf 1744981)) (node (lf 1135043461982863572) (lf 1098993770618060882) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1499287) (lf 94568939323436) (lf 882806686598234148) (lf 1499287)) (node (lf 7852236837) (lf 1080956277062434856) (lf 8117513262709334491216) (lf 7852236837)) (node (lf 121510733439131) (lf 1004406080392364044) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606975676) (lf 93465468026888) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 221199) (lf 15033983072) (lf 891806189405732906) (lf 221199)) (node (lf 8389107771) (lf 117659287601196) (lf 8389107771) (lf 8389107771)) (node (lf 1876131) (lf 12818645028) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 666609713080860684) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764803079) (lf 3359067) (lf 990873288056274964) (lf 4764803079)) (node (lf 12349415590) (lf 1080943082922901520) (lf 134148204068912) (lf 12349415590)) (node (lf 128657491845314) (lf 1008908577555415098) (lf 128657491845314) (lf 128657491845314)) (node (lf 16175194287) (lf 1004410481660166204) (lf 16175194287) (lf 16175194287))) (node (node (lf 26939175837705) (lf 837759150552727568) (lf 9002947938064399990804) (lf 26939175837705)) (node (lf 3288719405) (lf 123155772080156) (lf 891816087560699964) (lf 3288719405)) (node (lf 121510330785989) (lf 1117015860944044110) (lf 121510330785989) (lf 121510330785989)) (node (lf 70926621122665) (lf 828739301008310280) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3959660571) (lf 11678277678) (lf 990899676335603748) (lf 3959660571)) (node (lf 101717107859607) (lf 8855392010868080934952) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555767837) (lf 105013292957716) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105535) (lf 891810587452260360) (lf 2105535) (lf 2105535))) (node (node (lf 1826959) (lf 1008923977362178134) (lf 891806191956049962) (lf 1826959)) (node (lf 103916332482716) (lf 9298113870836938735660) (lf 103916332482716) (lf 103916332482716)) (node (lf 7047258149) (lf 1004417077253636134) (lf 7047258149) (lf 7047258149)) (node (lf 3162407) (lf 801717702841630732) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205152083120300036) (lf 3162467) (lf 936830091722620948) (lf 9740205152083120300036)) (node (lf 6862972516324592599178) (lf 8265096187314162008080) (lf 9002902918560800620594) (lf 6862972516324592599178)) (node (lf 53331750363153) (lf 117653516173384) (lf 53331750363153) (lf 53331750363153)) (node (lf 140753663541456) (lf 1004423676336767044) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5570207763) (lf 10940022812) (lf 91266444738596) (lf 5570207763)) (node (lf 1466419) (lf 774711499716657192) (lf 909834883848290372) (lf 1466419)) (node (lf 1761367) (lf 14965571592) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 909808493555515400) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129505521677) (lf 1135007172595253302) (lf 1098993765584617508) (lf 51129505521677)) (node (lf 8120639529) (lf 7895990184446622285868) (lf 8120639529) (lf 8120639529)) (node (lf 1135028616763703452) (lf 1004418175557320724) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658034801) (lf 103361341259784) (lf 8658034801) (lf 8658034801))) (node (node (lf 319523) (lf 702640711539064848) (lf 990889780730806320) (lf 319523)) (node (lf 565315) (lf 8855256906177794457646) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 1004423674591936554) (lf 16040911015) (lf 16040911015)) (node (lf 3424567) (lf 7305676342096147333132) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 828739304498331660) (lf 1204359)) (node (lf 127005875364007) (lf 7822194185559232315408) (lf 103361341259824) (lf 127005875364007)) (node (lf 1630279) (lf 1135002771931119662) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 134155384815664) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887652997285959254020) (lf 3539313) (lf 7231970434992514236436) (lf 9887652997285959254020)) (node (lf 59927477755949) (lf 9297915703657241051164) (lf 8117450199120411656248) (lf 59927477755949)) (node (lf 102158438002440724053245970) (lf 16107044942) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121131093) (lf 1004423676739420234) (lf 8121131093) (lf 8121131093))) (node (node (lf 117108525670547) (lf 981891932425502760) (lf 6979715108) (lf 117108525670547)) (node (lf 4094058517) (lf 7896026211044618059816) (lf 945864780378947654) (lf 4094058517)) (node (lf 1843413) (lf 134155384815624) (lf 1843413) (lf 1843413)) (node (lf 68727329235005) (lf 7248052232) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121508719730837) (lf 1335374) (lf 846767996390572070) (lf 121508719730837)) (node (lf 102816351084699) (lf 8855274919476792344620) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101206689) (lf 122608163455012) (lf 15101206689) (lf 15101206689)) (node (lf 3350935) (lf 945870276460675080) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3162451) (lf 9003001976861882023948) (lf 4630618117)) (node (lf 57727112241161) (lf 9297942718657935556624) (lf 990906273405468720) (lf 57727112241161)) (node (lf 57729259986953) (lf 1116992771199664182) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788191944845590572) (lf 1098983324385181746) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5301739535) (lf 3539325) (lf 891794097059708948) (lf 5301739535)) (node (lf 61026049810471) (lf 8264979100320919928860) (lf 1098979471933636664) (lf 61026049810471)) (node (lf 64327135158341) (lf 136354072559706) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 122610311331932) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 954870334929666092) (lf 101162049536036) (lf 12282159239)) (node (lf 11363716799950966112276) (lf 116559507521576) (lf 9003002014245277368400) (lf 11363716799950966112276)) (node (lf 8191345281055680184474) (lf 1004417075508805644) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609204125884) (lf 101158828245000) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1319063) (lf 16912769148) (lf 93465468076074) (lf 1319063)) (node (lf 499757) (lf 136350985551916) (lf 499757) (lf 499757)) (node (lf 1892515) (lf 134153237332004) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 6936642381429482881036) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3178845) (lf 747678905225494548) (lf 13355835527)) (node (lf 1507497) (lf 117657408552976) (lf 828760194950823986) (lf 1507497)) (node (lf 44535523139655) (lf 136351925076026) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 1004418178241675324) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849072140) (lf 107212048023568) (lf 9002956945263654748180) (lf 82209907429036952849072140)) (node (lf 62125695688745) (lf 963856087936253980) (lf 936852083834486844) (lf 62125695688745)) (node (lf 134704470319253) (lf 9298140914424935563348) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872528070710259515448) (lf 76972793364488) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10537361547) (lf 1008913530592428078) (lf 909835981346619428) (lf 10537361547)) (node (lf 7010591510958326464662) (lf 8855446054063609479208) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218715) (lf 860288693830090772) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056383) (lf 882806686598234120) (lf 2056383) (lf 2056383))) (node (node (lf 270365) (lf 1135024766928781398) (lf 936842188229836842) (lf 270365)) (node (lf 138551150084252) (lf 9298122878036193493036) (lf 138551150084252) (lf 138551150084252)) (node (lf 7852564549) (lf 122606687453222) (lf 7852564549) (lf 7852564549)) (node (lf 3195179) (lf 891789696731217932) (lf 3195179) (lf 3195179)))) (node (node (node (lf 5033517067) (lf 3342691) (lf 81371108605972) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 8265105194513416765456) (lf 990889781536456754) (lf 8633913991695749628042)) (node (lf 16107962577) (lf 1080980466318344264) (lf 16107962577) (lf 16107962577)) (node (lf 7852679219) (lf 122608700719172) (lf 7852679219) (lf 7852679219))) (node (node (lf 10134659219) (lf 1080971123422527516) (lf 828755793682972708) (lf 10134659219)) (node (lf 63225878470707) (lf 7895981175048344272936) (lf 9002947964452679057476) (lf 63225878470707)) (node (lf 12618104422856248672278) (lf 14965669896) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599027) (lf 81370839941128) (lf 16980599027) (lf 16980599027))) (node (node (lf 51131384569869) (lf 13087752250) (lf 7248609316) (lf 51131384569869)) (node (lf 16711622839) (lf 9297942734051098345516) (lf 16711622839) (lf 16711622839)) (node (lf 778331) (lf 122605479460884) (lf 778331) (lf 778331)) (node (lf 1056881) (lf 936856480001851400) (lf 1056881) (lf 1056881))) (node (node (lf 1400995) (lf 8264843985735028801552) (lf 846777889042399280) (lf 1400995)) (node (lf 1614019) (lf 8855274920576303972398) (lf 1614019) (lf 1614019)) (node (lf 1108016365720617126) (lf 105015306240048) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391803) (lf 9002776796880513089548) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p35136 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x520e0ad86fd091a14caa40c1ef02a5512e38283a6a2af512c8aa904d097a455a2cbc57d0b2d51fe2c485850a4951f632a86530b9951ee1f1813706bd51e643688ab915a22aaa3bc57d03c2155c2c95475a1ca4c242609346a8e71d443ac873489631a4c258547182be02940d1546f8f0a1cdaa36cd871d72130474152e3a15a4b8c26092cea8d748bc84084c1249912c608784b0a8d31e149ee94570b99519e2be87810b264f941f954658b7a008c11443a987c20ea2a31c1bd038e054a3f2c8050fc951860e281d302a5517ea29945d83d2071c0d3545b820a12caa2cc5870b1212b2a2bc5fb0bee1db2a2ac26b074d514e0f48152a8a30a7c1548fd4a89f101408284b0a89b1c141d4544ba896415425c9056a897131c2609172a7bb1e149ee5449880a12c2a23c5ef00ae185ca22c073288722143d2c8670f49510609b8364a87f02f4161543d8b5a08443cf887e87570f841d5543b87c21c141d5543982c206a2a1bc631012209f2a1ac56b091150ce3b7869d0e4550c60f580ab01d90b4e1f282d29ffb50c47fe8ff30512408a7fed353050a3ff2a18cff1200a50be1499010973b0a745ce542d8baa185aa15c2cf2853196c32c85cc88170fdc205426983f201ec134541b852a506aa13c4450baa103aa12d39f0f51508e65e8ccb0a96330aa10c03f2839507e0fc807f04d150762ed8410a837176c31083f703f201ec01f82690fba104240ec8671039506639984e30d6d505e40f87bb900a1eea7d3cfa71f5e12fc7c15415a82a132425e8faaa82b3e9c2618fae8e2316e42dd8710a70f17f49c35413822e060aa08c64b05ca02f4160540f819203b2a06c77507e11cfe05580a50e7e0174017471d8bb21c7431f540ba73e1f329f8d3f10f061db2a04c4010b1210caa03c1f327dd501603f826681e32eec31a8cc681d703c40e080eaa807043c25a54018072103403787a38f46205a9ffc03908194ff61a89386a7f7021c22c53f98b1204f4017815d03b14fde40387e791861f9a9fac86b27e722ec3de53f18e021bfc2e653ef819203ba05cd119231608cc7a440b5816a005405c422783fa089a9f6c08708b54e1e0fe9386a7d71c0c2b3873aa7d3021c22e53e78afa079c9f1859527cb203c438c87310e14f8e0f383f4a7c3011c07f802ea7bf1bf40ad838e8e1b0f8438693dd8ca61db220cc04b08314f6e3568738a7b31a4c087830e835b1a0c2e686c70d7106ae0d581bd03594f5e11993d5840a4f4e03888b58f9e1e8e45a87a2a7a3195c33a53cf80ae01ca9e6c7050ed94f2e3c28734a793222c3e853c7849608129e2c71b0c7d4f0e01980d901394f06122828304094efe2da85af08614ef62d68889116621da9ddc61f0c754ee60578187032207629dbc39903b14ed620693b38c7e4ebe40c888b914a222a3eed3af0fb94ec6102860d0c7520a641493af916620529d6c65f09054eae41488b30f994ea6014801508314e9e2ef8043099610429d2c6910e1e0c423dcc8930f714e8e0e081bf05a61d841b253a18cae0b4a9bbc7030a8119e633c829b05323b8233cced105423c7a320c085015d18f620193768b4b19042d2863c8ce719cc3a98678a733187c31f53778c62024422d535b8e1a0e9a080c5a70c2903fe08080ff03b11f5e9d087d685a30f94168473f830e064405281d901fe4d6a39ec73d0e9e1cfa9adc1fd016200bc0c3819126b51f6e1009376800f001c00193988f3f1e7c3ed482590ce209244ac74d0cda23044618894904322cc41447938f2620829d0c8b31101106e1ff841aa73f22cc3ee482b904620aa421c13903b11e663cc8842a73b001c00088838bde10a23cbc7971105208e3cb8822a7370ffc2748416a733187c22953978f3a1f8a9cac82911662222418c63f0c761dc433647d9916a1f6220dc5e509e6106a166c3e505991e763ce8830a7270ffc20d539191661f5a9c7c3ff08311f8645287e0a71b041426a81268f6721bc0a0c89b0f6504f609e8141005d04ee09f813b005d4e2e09a8133005d4e2638181630a814e1e0328228a70b1ff446188b68d7b040c18746b78d7a16cc35b4b2386ea0dac1b98b22a7074e047f882a723814e0614d829905063ff29bfcfd522420a5487e537d83fa0b1413b537ba306448c1508feaa6f30a9c14d9012973b0a8414391ca97370efc1d88b9b173a15245cc537782061a24187526382c2057c93153758eae1d540c5819503b14dce0fe80230b7a08aa9b4c1c1039206a2102c1f504094d860fe85bb060a08aa892d12526c24da2946d28d26e60c54194912ca6e7499418b9148a6c34d848a7831724d54496892832d062a0ca4899536ba6d60cb41949122a6e326cc24689aca6df1d5c3a7816107514d8618d8331224d25869b0896105c223a29b6d111064a47c29b4d12526d1498e081802f0b8e0c42892d26306420cdc8925263a2860c74931536ba21e0cdc9075369a26a496c1929296a6cf4d9c333866324394d9e90f866925c94d8e9b1936518da11ec528536588ea11ac64e53639986299423b8c6ea51b497489d831d25194d8617182f311a14d7e4ac82e313714d7602e935b80c207629acc2e305e628f220ec04908394d5e0238126a6ab4d549ab8033006e3eda9abd3551dca00f47675355806a00ec0208ed0a6a70aa414f82931fe14d46149829f054a43f29a7c1e707e1) (ReplayFast.packedGroup 6 0x55ca8d553b82ba057c017551b877a546aa9cc35b061d1f1e0a087c6aa6f0584a1d411f82ba047c0d355358ea21d6439d5533813e18fca98c7af112154be41a8460aa5b1944230552b8d1a1db2a94c6510581549e3cb87ceaa4b1e743e45523807e027aa90c62f04fd547e381855f0e7554761e4877507e516562ac87730b29546e37c8390aa331e342d055178bca4e4aa8ac1e70f02165a421c5891085544e4508808aa23048408d802eaa1f20ec43f487d90fa54364278500aa17012420b5509859a0b4c32c827caa0f1f5440f47b38f66165aa82c1cf02a5540e28f86b8aa0304ec1b254ff8186118aa7ec1f10b4153ee3878544a9f302a4051802ea9ef1084a7ac6c502621402a79c1ef01cd53c609b8362a9df16cc18754ed85c202f4a7454eb808e02c2a74c3f329a2037a184c70902ca0c241d654e784d60b4245fc89f0cd51f063e088be9ff30a9c7fc54e582b61bf41c854a3a9461652a71c1ed0ad61682a70c1630a85537e9e4863ea9bb07a409181a4a9b705b43878542a9b3077ca6954d7a99a535640788710b2d534e3bf83f2a9a31ed440754cf81920b42a66c78107e5532e0bd907ca7eb4fd40c254c9819252daa63c78107e653169f28594a987226433654c18e06150aa5fc649297b1084231489f9022227aa5dc1590dee123429954b9819209aca5bc65705a152d645088c0a9471c94a4dc8a110d5521e11f911ea907203c4389490a8d31f943e5545580221f22a28c1bb10fd1ede06f866b0f6e227aa23c0bf01c1510625f9070a8573b942618f20a84f032c166541d8cae0b3aa02c80310e95006087869306214ffe009801f024d4f760fe94688e7f011c39f53db87ca526a9dcc04727714ed61fb93b4a7af1b04a4353c587c651029e0c3e528554e8e21f9446a4c70fdca0048cb806e4f5a2c9c7790b2523262ec93c4918f080493148c587c2528a461c57f290522ee01c942691731c049ee48b3854a5142456c3e528a922961fb941c91370fdc9ff48838c4e5012439c1c32745219e1fc888290b71e0c9ed48138bae4f02132c1f904c9099e0fc82668b2b15f42ca442b87f210aa108c1f70421083e0fb820e88a70fec229440d87ee1032204c3f7081110461fb8410893f0ff424f442987f210a224dc3fd0935128e1fe84a2893b0ff424e44618b0611823e2c8130f89204640988109007204c40147fb90261fea3dbc8130f6d06ee43981ba909321cc42447bf90e61efa41dc87310752016439885a8f6b21cc3da47d5900a1f523d7c8050f5d1e9e40287a68023219c008486590ce21923d6c8670f59211643388449133226c44c4839913620e23f8c8ad0fe1213e456884e914322ec45c4859917621623ffc8bb0ffd1fbe45d87ee90f7230c43d479b91861e6a42bc8c310ad212e461884a906b230c41a47fd91861ff23f9c8c30fe5224e44988a090c7224c4314861914a2182416c8a510591fb645287ec8f5722943d54877916621da3c8c8b30f2120fe459883e8e9b232c3a648c1918a1d3243fc8c90e9921f6463874c90f723043a645ad90f616b243cc8790b5921de43b85ac8f9721fc2d647c990fa16b20ddc7c903751f1e3e381ba8f8b1f2c0dd47c38f8a06ea3cdc7c3037500463cd80108f2b1e5400847918f2200423dec1e10afa165443588bb0f7a055c0c188b90df21c8c43488c30ffa0c9c1c745338afe14ca27ec58109f913fe2c084fe8a03160428044658b061192231c58308c511461fd845088ab0fec22a44a187fa1282a59c57d0b25163e2be858e8b2315f42c8549183ce5242a25c3e128954dde2c39376883b0ffc20e544d87c25132a2dc40528b54ff62fe93fca7c71e049f1541f8c4e507a9fdc40327f5500e3499402a7d3100c9f453a787ee4e9a9d2c20127494fb620193ec88330ffc20c53a187ca4e82a58c049271d4d6e1f0935aa713159c9c4539b80964e6a167c3e5059d0b561f282d484ef07fc13b427b83fe09ea13cc1ff04f15266201841c8a7b161c29e441787fe105a20ac3ff08291166201845888af100c22b46bd84021af21b0c3e306c10d961f1836486cf0f8c1b344ad880a12b21d6c3e107590e9e1f083a6874b0f841d2422983fa08a2112c1fd044908ae0fe822a84fb07fc13e537d81124df2185c20106150c3e100830e896b101425a44af880a12ba111c1fd0445143e2c4850e86bf0f8c1af436387c60d8a189c20106250c36100830c86230804188427f83fe09fa219c401086510c62008430885b1004216442f880210ba22dc40308b51176201845c8967101425945458b0e15122a0c5870a8114fe2c3853e8a87161c2a145a18b0a1682a49c401293151961bf9492a8b31014a2c543783fe50da2e5c5cb28c94f6610093d88837012c20d54af81de017411354ad83120762a55c043081d52a62dd86b490a721cc42947f7915a1fdaa53c05d03b1529632b8670a94709ac1d254a183de03baa4fc161034552762fd86f2a9371db416581d8a93301942fe8432a92f0334065802e881f0fdc20754958b7a008c113549387c61b2409b8362a92315f43c08592a91f41ec90d8179201912c620284b0a91b155ca33548b87ca03249d0530189864c02a44c4cb09864c0aa43c7790b02520c246885710b2230c45d8869109a164c0d884fea90b1de42ab947703c221d40c187c190261f02a33c1e728cd)) (q (ReplayFast.packedGroup 6 0x814191831d05020a9c6b58e592c0634ea433c8671b42588e01c96229a3b015c68e4e71807222d2433c5ef087e015c01b962d1cfa58e43e687d30f9e1e4c3d2879710ce01c430a80d10cbe11cc2418e70ac730f841028323063a0a046b38e5507ae0a9c0cd8d38ac6f015c75b56359d6e22ea45ac43f00ae22d2b19c3e107ca58c6318809104fd58be3328614ac5b0114b11c4452b93015c75dc89b1d6f207c3d380729d1722d41024d1d8f4a01ca161cd4f2c420b0c2e785e507ca0f8c2d78225045a08ac1f085b1003a16cc00f83131a3a004c20b8eb71d16369471483251d2d3ade6db8ec709d23ac619d8d7c9d170f841f2827f1d1636346fe83251bd13a2e7458dbf1b2a13a41938d4a9d1707e42f783f9006e3a2c71f8ecb09a218841478eb7040a1a04ae44e8b864a13a419d8d5a9a3b347467a83251a011066009938e85870b0c20c841509ce33c467a833b1a3930361708c0c9d0f005c9c94d6f94620b8c5324c398b72116a3fcc8530a010b0eb1785811a9e58841f081c303960f8c1f2841929624e3c20a8013002a005c26884e12c4608ac0d285b90b7611741898d6f1d0e3ac462a8c01187231ac5628c650d8a04c40ad86fd03be194406196290fd61fe443f82c307d6573a743c1c3039606947458e872c5a14a456a4eb1884210fc64d8eb10a523aeab17cd4f2c42070c0e584192962105427096230a2a147c0d28cb118d232cc569962d0a9a10fc75d562d9a7635ac0bd8e8a916b22d4039562b916a0812b14c583018606ea411c8230f29589e13b8de89c5b09e46f44d6f9ade36a41918e2cac4b00443e956238ebe072c26884e10a8158861f183e52c3f17f4032822aac3b16e400e822aac3700740585619809613bc20b5617855e02dab0ac07d0fa61eb404f561380fe189c22a561180fa027ab07c5e5082958363328638ac131794b04560b89da1052b04c4ed0839581e1f083e32c0b043c34983129b130f841f295f69a9f353c6c4560383360f5ab00c1d10386054aaffc5d12bfb199431d55fb8d120c326f0d531013d372e03d809e9b8f16642bc47ab8f561f426a7cde11b8e0c8c6a783171b9557e60ce9356abef021413b42ff85fe21daafac43f0bde015c21555f38a06513aaf8c68101fa127a6f0c3e107c60c34abb86891a9e0cec6f055edabda0e0aaf7c68728b557b63ab8765029e1bca6e5c14f1b9557ae1e1940cabd31be443d55e7876e04c436282f906d60d34a0687f3100d57963bf81e305e653a2a83d5070409578e0ff81fd059d54ae3c486708d231a44a9555e18d860be41b6834aa56b425495a833b2275577e2cc84808f3700bca4b879aabbb1794a5855db8f1a07cc23e85a0aba31aa43589428aa5b030ca96549b8ea21d8433848518a961bdc3b981e10b2a0f34a4d4839817e2144425883910d2118c3a295d08817015401c80730f46102aaecc16d0e1e1502abac7732ae9575e06280c7005d5346a6883f4abab0f44a1d46cd8d9a0d9aae9c7812ba155260f284712a9157460f284770b2d573e3628131069d20063fb8800ab9b45347bb8243243d572e3ff88c0ab931f543e555c7a46a10e491555c5a4aa3ec4121917eab87091c88f55c18a9632faa59d4b32b8244fc121920aab830944125910ea9673cfc7b382451e194f8604281ff27c14fd60f081590a9a4fd4a5955bfab7e0a9c150911eab7f403c14d8fe6ab7b56f4801829b1fb156f615382a1221d56ee80f8299228156e68bf925505324102078c0f1198556de3048b5eab6b18245b455b38286143aad8c6c10dbd56be0ae81a28213043408481d8ab5b0a848bd55ab835250e40af827cab53004c00e80b6ab4f0f840b081d8ab4b05841d555a38e9e19d2a9cd3612a715666ace9598aad304c4ab454e58766098ca7255a18722567c1f954cd84c60ecc37e815b299a0e44acfc7ff1011556eaad840c81db09ec044808501d956762338672aa6f0f4ca9b559b83ce5332346c1030d1a0c42accc46729c63314acbccc908ea31c2acac1612899292e1b58a4aab271a2435c541183c650443bf87e7100e0fd2ac8c1590aa2504aa9ec1612a79563e83d819b20191ede3be81e50f6d5636066821d05a5562e08e8125005d1f1e3e380de8f6707943d980e0aafb55f40b3830aab13015410855878246069aac2c2cd039e0d9aabed3d92afa0c32ac1c62f04f9560624185a08e4b1bdc392557f998a156456d557d8d221502abdc83910dd55e617c93deaaef040c1855575a966526ea4d87228ff70d343a6c7fb0e9955ce05f80bd183955c625a84f4a9471dcca51556fa92e0b4aab6c405080614faab5c2f923e155a6362834caa1b1a8408b90e4906f543441b483d8f8a20f2ab3c7c1030955963ff87e88c83011c3205563808e02ba3dec5590f791e6e13682d082531ff43cd838f02520bdc1b1453382b214caab0c213059e0b343b09560aa4b549422a5561839e0d92418c7a90f5a21dc4478647106217b443d555f8f5e207aaaec0110fc5556e30b95598f2e205aa8cc75f0e7507b60f69518aaaf072407754c783ce531aaaac5b10b821ae2aa9c84f10d9554642c886aaa9f0fccaa6c1852a971efc4075549817e037a3dbc649017e1edaa71c78729c5551e0f481a2aa8b1e149e855438eb6539aaa0d4f7109621a42cb553f8272143aa9ec26b28754fe605393f8aa37) (q (ReplayFast.packedGroup 6 0x9405b4d53845e0812690c7d90f9d33c61328d1519e2348418e8d629a43356c19a8e2299e3099468a8d2104ca35e46788d151aa5360618d86de9aa74e9c25b8e3b0bc60114208881f0faa36046a9828f2c6936061918de9051e4e326bcc2651a2a35e2678c2651a2a33c46bcce270646359a698c025016533c66ce82651a2a33c4690cd31064634826afc6ef283133c67348cf11ab6131c2658e331b7e38fa678ce691bea33c46af84c71af9357e1918d5e99e30c8c6788d5f9af20c946df8d8499e313146c28cf1062e357a678c5e3008a1bbc35b87131b0233c41478621088a4ed26fec1df2a9d37d69d38d53098e132c6fa8dbf1bf939a69d38e691aa64e9c1918de8a74f0aac6c44e699cd238ee6c083231c7539a62f18045051e4e9c73496349b7703f46dd56358bc601141618205046a35f29d3c28f06464e362f180450586104440f87d5040a08d471b4dbf87c2068439983da9b771a042504d9d84ca34546ce8e231ac70c8c6b14d9d84ca34546ce4db39a2a0c747134daf85ca083a6cec31d066a356a6cac6210c7d363637786b89aeb1bbc35b4d4b8ef61b7c692c3f50637204445842659a2a3654132831b1a960c7c6ce431b9a2a368418d814f1b312fc63bd83f484cb34546ca8da10636366469283e117e20f5c0cd82651a952fc66ca8d2505860f841f282ab1b1a364415d8daf17f909965f88d75111e0f841328d8907b236343898dbb0bb6188431f82891b2109963f182c305020aac6dd8d8d1b22188415d82651b5f0b0c1558d8d1b220aec1f183e505f22fba6bac043103a22946dd4bf197e236bc25b83e11aea36cc0d083db0e6636fc2658d4b020a4d5a5f8c4c1029e352a18dcd2507c22fc418d938d274e36bc2608d4b03360f6a9d3d38d06360f846ba83db034236ca9c6d38d1b290c6e6ca831b271b0c546ce431b9b2a4e346d78d751b661ccc18d8dbe9aeb131c6a580471ae94e3625f84b91b7e1ccc6d94d7583364e325f8cd951aea34946a582c3068a0f841f183e5062a0c6c6ce8dbf03360f6c1eb82ab1b1a364415d8bf106ea1ab45fc4d758632365268acd151aea36841f083e307ca0c2cabb830d004a352c33d85c10d1209fc6df8d8d1b7618849d383f7058607dc3e485f11b6d4e9e40e93a69d974e441074d759aea177c2ec8e7c9aeb0f841f196350bb657ec7654d1585ee35d42f185e11a2935d6b038d751afa0cecb1d8ec6ac8b188431d5643803a02cab20c017004a02c2b1fc411275e18eab1dc3e107c657eab1cc025061558d617b8d14ac0f0f841f195769aeb0f841f195772c72581c1f083e32c7635d4b1a84bf2c7d58d602283f7058608d46788055088a58d2b1fd5fb1b0958f62e0830cac7758e402282c30be20f841f183e506760c2c18680250cf61704344827f1bfa58ec4098e1cac770fdc16181f70f9a21dc3108ecaac730bdc1f083e32aee345419d8d66ac670a9c102562d8c422322b13c52908a9589622385ef00ae1854038847308514f269e4863aac4710fc9e756038bde198cb015621888e4f0c06c800900e1587604f855327314e762f7939cac0710ec30a54cd80e2510c30a539d887619a430a482b85ae5332003c45f000e20ac9ce55ed8bde18529d8c2e50c753b0e34394489d2f139c9c94e938e364e62747d3cf0f471e8c2074e698fa620742084e5989ca049a716c039081e1e8c0384e2989a651226d4c62728d2507a6d2c25300723ada3eec7dd0819347668e88849ad700e43d3881f0819353e02b803900e50bee1f083e307ca09e4b0e827685870b0c17d8d4f0bae17546d04d4f9cf2178c6db42fb85860bec6a74d0d85c22bc2309c7970c2534262e086b49a0301ecb124cfb8d0e041426f944885f70bec6b58cfb1a0236dc1928e369a0335ac34b962107c634046d28d9506360c9c6cc8d4b19ea588c11695ec9a0335acb1083e307ca0c940228e291c7610dc6808223045a3964102829b1bfd33ee6d083251c4d0bee17d8cfb1a1a58841f083e307ca342468a8d6b1b2a38ec0228da90b723404111822d1cb20814140828f1c59396611685ef0f9e1e5c30a86651bfd34066d485b9008a0f841f2801d04fe34046f4824b1ce20a3c1024da9808a0f841f183e5044a08ac116801d1a0239c41028281051e589a6b5c3e107c60f9469dc30d061616ec68cc01f045534261f083e31a1134561f083e31a2934361f083e31a1a345674095fb1c4d3436b1083e107c610dc684ce292bf63a5a67dc3e107c63b1cafd8e3685f70bec73c8cfb1a293416042827e99f7588474784391b6e01147618e1704860a6c10287d3103a226a181c1a1055d0c0603d809c85fb166424442fb86020c0c6828d1905f6343467d822d05f933eeb1980452c42342467d8437051e219e10287d3103a103217ec3e307ca088c112801d0b72116c68642fb808a0fdc43381fb0892187c17e82fb0f921f2c2d6881d0faa222c9d8840c90cf58842f78d0885fb1d7c1f0876907c60f9414088670b7218cc115801d04ed0bee1f083e305fa0bec61b486787c20f94140829b051e09e46f2430399ea0c061f083e307ca219c116824b044608946d08dbb009e00742dc85e90072111413f8d8d0602116c6d443018c420fdc0fd83e107c601fc206881510ee1e441818301186d219eb1083e110ce39a46d28e93008a1114206881f0faa) (ReplayFast.packedGroup 6 0x10cc27b87d1111620fc07b84a30a4e0c8c80a8d21066a40926ced6251b3a40da690c45d20a240cc2cc8d21206d0bd6140828f054a3ffc812827d072638ca036c013002a005c0188493097a130c680806d230645f49bd85b10b9e0bd422d91689b7f03640758a5085eb187c17a87af1122348431d91711313197c3f6c59908fd0bd603e809d27860344aef917080db004c00a80170062124c2618d010b62173c2d7806d05ea116c99a42f589860bd414c925885eb01f4261824b03ea03dc018801307fa08143e6879100ae10c4994406d8026005400b80310926130c680824b0b9e0a9c10287cd0fa61f4441f87a50f5a1fb444584c3097a16c42e785af08b60bd4036932f24a6035c04e42f581d619cc17a809d24764cac332844714ad0bd606b80d9248901b66ce89890b32027491d9313086613dc332809d24760bd415c806d02e2026403d91dd04fe09ec31cc3cf056d01b62bc85710e2601b42d586389a0303dc2d985cf07fa340204ec07d01391276378876c892716cc2e78dbf07fa124c24e48b582a220ce0a481d8892716cc2d885cf0b5e22d4249883320ce16c42e785af1fae092c15382050fa61e943d6845b1c7658848624e3b8976431c6ce8431217901b629384a3001601b26e3c56f02c615e26cec43f00ae01c44c4c0d12bbd20ce22d90ca8927124c875905b1066189c834882320b643ac19b8311072642aa419c8330f9a07d433e83fd10ee17bc21890c09067092c8218823864a4232249cd9d20ba12ec82b8493106620843d788890c3e01f44118d210c7e027c829871302e2371a411c2a1208d124e30f807d07fa115424684930862413c2f7843f00ae10ac4c488229b3b187c03e824b054e08143e687d30fa220843d6888b08aa4f0c04e809f0c7618fc293854f01a205c432f8713090615dc86848b58b5e3f347db8fcf049638ec21888b51f85348630f84238cc618ea034c5b10b9e16bc0188017002a004c1fe8d9d084634840348fcd1f6e3f3c0fa867d1c761f3422d8fc50c3e21dc2f784311f8538ee12585b30b9e0cdc19282051f7e3ef41478ecf1f7101a62d78069086238ec8605043840a0a8c14690ab20d23b3e1c9831080d316c42e785af1d9e410c034906788b64332034c24b054e08143e8888b0fa61eb43e6882103ea0ff403e861f00d2419c24c8454a087092c15382050fa2222c3e681f507fa19f422d90671c76410a833c61f10ee18ec3018c66a08719f412582a7040a1f4c3d687cd107e42f421984f7093e003482150518ade15c41e98310a087027406b90749faf116c8284ecf98ce10fc218904e9a430ff424ecf011dca3c0c767867d09391f960b896108f3f0c441c283931f963ba224ec1f50b66173c192833706623bb47788eef061e0c441a8838507263b9c77485f10c4251a47e544238b6616c42e785af0062005c00a801301ee127433e879f06763c7c76883391e1e108c42387e5064e3c2c188838507263f2c783442387fa127c25084f70a4e10cc22e8f131e2a17bc03e861f18ce268c21194548f3f16cc2e78d210f3e0cec1938fd69fdf17bc21f805708513f5e2d78c67087e10c48954fd1864e44c23cfc33b0f3e19f407b85b30b62173c2d7833929de0c4411f82531c760ff47e887e3108a127c25084f70a4e10cc22e8fd69fa33f441a894b28f3f16bc2e7833b0cfa03dc2d985b107fa0ce4199830f06221e7c423849f094213dc293843308ba38ec7ebc3852272451c8b1915f06a20e4c87a9105134617c414a8da88f3f0e141a187e50f3e38fc7e88351228244d47e5839321fd3f461c290f91f9643cc1c990ec9f97188414a82689c7710fc6334d218cfa0ff471d8d209cd30d441144e3f8be2562271dc33b06720ccc18783111fd23f6c7ec834306a20e4c7e88fd303ee17c411f80550c4250f2690c32706763f5a24ec5b30b9e00c400b849d1fd63b8c6908e3386464052690cfeb065e40843ca90448fb3111c33186148f2b092c19a830f062240941a1835107263fbc7ff85f100aa0a3c1088d210409127607b85b30062005c1fe849d23063ed40fa824b065e4b041919285066a0c3c18892e906860d441c991af23da17c402a807b04221f643ca449d8b66173c0188017093a3c846f4c2a706460cd47ad8f791c460c447968385072608d46f48f3a9c470cbc18783511ed501a603e8791013a01a4633449d8b6616c42e785af00261274633843f0862459224ec0f70062005c00981f5054e092c102832f0f9a0c8c19a849d00aa015c21892ad24ee46946fac351061d127641f93910062005c00a801307fa1e4403d807d1bea0c3c188834318ce10fc711843309ee127c24e85a90a4e084422e91a706a24aba711d1d907264b626fac01508b649e26cec5b30b9e00c400b83fd1b7e03dc6fa8d01a69a46048218fb3054e07d4018801706460cd41978d9d25064b9c95f8351062246b41c9823300aa47ac68082049beb00c400b8df5067645fa6fac5b31bea0cec7f34df581ee0ff419d8f1d064e0ce4199912f229644fc187831106a20e141c990f7221207dc02a8621052a01ecaae82689b7f439c87490591dfe3f2c1538325066e0cc46df908b215242641888351070a0e4c8309067046637a63108205281609a26dfc325061e422a6cec323061e4a0a6c2c6cf2b6535e62d885af0862358e00e845a9ab7)))) (q (q (ReplayFast.packedGroup 6 0x106c8afd46122731bbca3f50f9848e36e266ec46f19b938662718e189193005c257417982f20b7475947a9852a58b216ec5890b0e116422b80250b8212d20bcc58702f24fec6a24179a1ea37e403d81791afe3b1431080930b0a161c6dc85dd054e00f416e82b50f52232487c857121ff1c4c76281712a6543e676282a711921ea470cc5850b0e15ba464ce631d8a024c3ae8755038a073475e873b035223223d4ce631d8a0a9c3ae875502461ea42788ebd0e762326390817f15591ea673183371d910b7601e81791afe3b1415385dd21ea37e403d862105ba05c4091819f013e3af43d787ad11221f4c31f88c9040a1c4c76486b70dde393c1238d1685bb00f476282a70bba43d46fc807b0c420b743d487af0f5a4e7c44887d304ce18ec10282df1c3143d62c382f581220bd216ec03d02f235fc76282a706020b749cd8e7a85bb0ff42c2858705ba12dc25c84bf1d7a3b24876c7330ae50b7603d8621007a0a9c2ee9421102a207c9cf87d504ce081416e8e18a0a31a2418841799d8a044c0bc90511cf643b487a84e121cd43d676480930eba1d540e281cd1d7a069439a871b15b943b627390e6a0a300ec07b83fd098240c4a1041798b0a161c0b8817b02f23af473190511d92431e3998574a0a305ec75e8171098643b40bd8ebd02e216142c3857120a2431a876c5850b0e1c4c2ba50e78b0e116422b80150b624e4a865c8ab0dc5431e2708e7a9fd70bcc7f550c58b12161c77450c18b12161c216842f0b72007422e50bd87260f5a833c0452a0e1042828c58727f6115c31e84591a8a18742dc8df9003a3b14a0482951d220fe42ed93b32841410e0619528997316242c38cb10a9632e281bc14f206635fa818d417023131de63b90218ece1d543384c778b0a162465990310b1231dc2c29020a067132c2608ec91dee3aca818c5891969408623f8eaa9fff0f5439d4feb8efe19240f184731f9b3f341fa4fd78dfa572cabc4c7788de11d463b4fcf8efe0fba7e6d4c310193f0ea8987229f7300cc06b82992c5601da79dc42f085a004c2d7938e9e2b16242c38eec9def1a1ca2c4eef834615c2776c105095d3ba620294029c77067c2b94daf8c2a36bc0384d3d9a7a524c6944e298e1e05b41d54da98c3e176cb1f4d2183fa095a2c9c57d0aaa1a6c2c994790dbd211e3c293cc908b0dec1b247fbaab218523f1c1091c51082e128962e8023012c018801500d212dc690867d0022082c77280f709c23c6c0bd87fb1e2a117429387e309411fee0258ee509c23c6c0bd80f70cfa12dc0188fc30fc7211c3cfc7bb0231193e1a89361061d082e690833b0415016e02d820e841734840258f0b1a42012c10583311ddd082e00a804b0022193c3cf8d210bc219f403484b70062005c009820b040a1f3441f84a10a4e117477b85290fc5082e11688450b760c3c1a8820b1dcd1e7e69085e103ea004433e804b0062005c00a801307fa03f407b8eed0c9e1fec3e68205066e0cc47788eef1e0236a42dd85e90f3e0c443f083930b5a18847744da9845a211677f82351cd23b9a3fdc0150096004407b80fd1dda002c6908069002e4e7c9c88821107e0cdc1988ef11dde3c043cf85bb0ff6117477b861f1b511fee33e84b70096005c009848b0a4e126c27b84331dea1384aec830b06860d4477f8ee70bde08d4108464f85020a8c1468ef11c763ba2213c20f0422193c36187fa80233484034804b0062005c30e8845002203f407b8eed1dca3bdc21387cd104236a67e287e389c23bf2213c5e10b820cdc1988311061e3bc4777839306a23ba4773828d040a082e1178eea802301a469088450b82187433e84b7009600c400b801307fa3cec7728ef703ea178403e84270f9a3c2c19b833106220c3c7788eef070a0e4c1a88ee91dce0a3413482051b521f8c1058010884f16e430e83fd107e21dc3c8849f09ee109c7dc4f3b80d2348419d88450c3a19f478a8fc3108220b479d8fc580fa589a7e1c4b7094214a479d4f9d851a3ce2422c013002e00c402584b710893cee2708f1a908b2114785cf0b064a0c9c7724f0b9dda0cec78548458c6217042dc867d07fa0c4418783851e763b9478f8f0701ee0ccc0fc807b1f963c343f18351108a0044782849f00b613dc2198f129e7718c430e81f5067617841988f011dd23bbc7e583510fc23b9c2d685f11dfd34860258031002e004c7818f211f6a0a9c79d87cd1a413cee0258f0301ee3c8403484b71f6a0cd47bc8fc51f3a005c00a939f107e0c8c7ad8f3b08ba149c250867b1f853cee2e0863106223cec1c28fca9f8b3ed403e804b1e063c840348031002e004c1538fc5013e05ec2708fae9f8b0a9c3d687d31a4334847d94fc386220e141c98fcb1e753ee62198ef49dc7127c005842a9d9f4ef42114e238916151c7114e3b872609f2034c069082938ce381853c9c4714f46cec529194d34862eb820506460cbc11682351eb63dac79683511c4634062dd8228892709ec2dc822685eb18c422e406d8ba2580ca93820480d301240258031002e005400985cf0b66179420980690926130c680806d1f6a50ac6f48ee280db004c00a80170062124c2618d0100da0bd4822479587aa0ada17ac4c30b9e12f47f585b10b5e16cc17a8681202a0cbc3ca902085eb40fc12582f5040a1f343c987d30f4a1f3c3cb8d9d2062) (ReplayFast.packedGroup 6 0x30601f80030baa0fdc3cf858901a63ae406084c5088a22ec40f87a701aa4f3c74494930816376206ac2511c25034e01f84b91f8a20a420840c18f3e3442005c79f00163a7430f8eb4801716ac3018531001e00fc00185d50af612e42088815103e20fc3d785eb1d4a343c22280c10942003400580f901f631dc32681bb01aa05dc0698e2d049636aa0bbc83d08c1035601f817701aa026a0ddc09303ae071423380d901d22942060c445007e175425c8411102a1e4c2c480c11fde3a14a498dd5047e102a060c4450af61ecc326852d0df600fc2ea84b90822206c449881f0f5e205441f87930b56152c35186d50dae21ec43f88691076030423281bb09f61e72060c1b301821c642cb41bb907606ec2c684608f671614636479d8b56169c7714719807e1534238809a8e2b11c405f87b28bd714c4301800f000614a430f85871a361114635400f800639bc741800f0db2053c722449b8b1217c42f7812d9ba2524c735400f9d061e7c73a800300fa174c25d85290cfa0fec2bd882d09361284007812d19b63f14417879d11261f2435185eb0bda17bc38a871910f920b6420882d08aa336e30f8e7e934716246f194931d31180e298860300063b044d184e91cee174c25b8411102e1e5c66d86d9029e392a66ec5851c5a1854068865f0909336e0018e7719b626a42e986171a26094470a4cdb888a344a4d1c03f09d239da301c603007a36d2301ce9f00fa0fec76080031e2a3abc2e985890b0e4e6c73b8d13097e111444d8ca5194e268c3018814935f1d543b18cdc935316242f885ef1063376ca498e8c8a63000c66d915f0836345c66f85311ced180e24b87910c063a3402b8d128c07013c2c4842e8a6300fc00185d51dee3abc03e83fb0b12161c2988ca5194e325c4d18411092a125c22588150f2221dc02784251b7114c6711803f0006175477b8eaf00fa1d9c3aa85850b123afc3018531091a124465989a9106219c465a48318c3e0fec2c2857b0cbe198c3be86651d52163c242886910de034444c88310139180e30f85d507f616242c389af1962115424788210f3a205444487c9081a180c31d4e239b6a0a9c75f4cdf9a2e1d7474885d51c46398c66f4e4f8b0a161c2a88e4e9cc73bdc01f85d500fa16142c38d11088a103440f87af1cc639ec727809e99bf3bdc66f8eb49c4712e47114e919dee024c3ae8585038a07342c38e750a52388c65d85550aae330456a81a907aa39fc5dc82a71b4539ee03e8ef70a52154473a8e630baa00fc04f87af103e10342228d109cc736c414c8e129a2f3a8c77b8e9d1d3e39bc25c875d0eaa16142c38d17194e32a45da854b0a9a32bc7ff8ad09c9f155c65d4cdb89d635ec6b88cdb1b0537e61228d5899b701f425b80030ba2187c6fc8d7709ba35a401f8411102a207c40c88210f5e222c22a8e3919b537e630f80031f8a20844448df91c730a9c6a64df98c3e1744afe8d5899bf00fc2088815103e206441087af1116337a6dcc5e928123a326bfc6891a8b040c1884d17854e36aa66fc07d0c3e3f1422a8cdb054e36c266dc07d2c3933466e5955f1149333e2c393fa98ef161c64d47c3ac1216140e281cd0b0e106c77747998e6615ba26bc4e123b111363b387550b0a19c423f41798b12161c26b84af28b2007c2dd940880ff51e43714005909e1f0a001c1791d423b1430f8cdb1cf6113475e8c771d6614a425c800300fe3b2433e84a1001a001422a8829114901fe03f8db88007187c4208799105a206c22a8003114901fe6678d7f19b639ec2268ebd18ee3acc25c81791d4214a476285db0c3e011445288151032208441f888b08aa36ec03f8e391bf21a2408183110726398c39082a50c7d333e66d8e7b089a3af463b8eb3097205e475085291d8a187c02180f7114a205440f8821107e1eec7e284551b7604646a2807f1c7205c40be8df91cc60aac85e4c778b12161c20294031c721e7c6bf83231b711e7e26a8f14889b11343cf844d09c63b2419d8db88f3f13946bf444d8ece1d542c485870f3e3aac3378cdf199e113463b8eb3080a500c77b8f151c723b241938d7e98ef31dc24b8d171d8a336c73d85db02f23a8430f83fb0b1200e4221889b102a2084229845f1d22524c6ee81f700aa1e42226ccdf02f23a842c2844d235e334266fcec519b639ec2ed81791d42187c63b90372066393c6bf8f151d66123468b80390886226c87c8815103e20843d38455001201ca3cfc4671d8a336c73d8c770eba1d542c285870ade15c40b88cdf1a8a06740d08d7f0e6e010c8198ef7114a329c759881f092e1e7a66fc5870b0a15c42b785471d8a336c73d85db02f23a8430f807d007e43fc15482a11cc6067c6bf9033298e32a266dc1791d423b1430f8c770eba1d542c2858722d23b242ec91a51d66469c66f854719b612348ec8d4500fa15bc2b88ca91a2e1cdc01983af21fe0a84a3351d98eba1d542c285870ade15c40d08736a35f334c23a8c7499b7469c8d28eb322d23b243aa876319b6130c6bf8cdd829e1bcca3f4cdb8b0e329a667c587199e161466d87670eaa3aac3378cdc99bf469c8d28eb322d23b2476281791d421d743aa85871d7a1cd425d85290e36337a8d3d1a51d6645a476481791d423b143ae87550b0e138475e87350a521c6c66051a589a2161c2c484af28b216cc743516989ce)) (q (ReplayFast.packedGroup 6 0x187c3108d7121ea355227dc09b09f513be6a6800b1a46000c27784fb9ad2012474b44f3a7f635c2277c5d709b70114206881f0faa37e410284d98536356224cc5ad0f92222c40e86370d36102224bc5890b0e19f433f8d771dd23572248c5850b0e119627285708847199469742dd861e0eb2134cea30a523ad2007c4d31ded002e005800f1a99026626c8ef6801709a4007800b000643d46c784231b6a0b7404c8da285bb188414a807b0ba20fdc01f82dd1b821e7c6d884b92842506c40a881f10320e1441f87af111635fc04f863f1b2e154c6dd4423a1ea363c2328da3007e1744272849108461032248c621052a01ec01f8490884f1c6c3514423886e11148608d0a85bb0fdc26287a9275e5082134c00f1b79026627490e6801f002c0018423001e360c134809905ba3ad2134c5890be217bc2134099892e43d404c85d703ea161c134861d08ad125e87a8099007a1f342258d1a84d30ff49cf887704d21a0433e83851c7a35fc766449586a2088a212c0551195003e211862100f6002c87a8099001e00f400185d703ea024c158858705ba116422b8e13003a16e4a048e0f0bde0ff42c4858717722ecc5db8497084a1254a2a446589de439a211c00b21ea003c6f34099854e0a346fd400f800614c43e8888b0532175c00590f50ece1d542c28671001e35546c18621084601e623f8d72801f000c00780791e2a14c43e8888b0fa6207414c803d0bae161c87384570c3a57f475f8eb51cfe12e420840798a621f4444582990bae161c16e845908ae007430e85b9281257f425b87d3103a1f5401e85d703ea3ad474a841107fa17bc73f87cb09e619f4766400f8ece1d54338800309ca14c43e8888b0fa61eb414c803d0bae16142c384590ae215bc22b807902e21c4c30e809901a2036c242960d1d59002e00185850b0e002c00784fb007a136c14c85310fa61eb427284651d461f942b84465800607d42eb803d053214c4272849908ca26ba26dc00b001e13ec01e80030bae07d47088e1b054e16ac24cc61f00fa06ec24c84b709de13c426d45ab889633fa298c03d0bae0a64122820489f713ec0198cf68a5f11fc74d44fb9b7a003c00580030ece1d5433884fb0a5e12dc27784f11d4a387c7418665054236a2297c1bb1b5614c429786651b2514c630f85d10b0a384c15095fd111e1eb404e80d101b6121c753452f812616242c38d931b820a8420c82b717a62f6c2468be089f7002c00784fb0a5e36ac00185d10b0a161c30f85310f5e224431f871d2bfa1c4c71d8e088a6301f42c28587013e05c42b844918b0a161c40f88190f5e1242297c4fb001e002c2c2858705420aa4704819f0ae113ee00584e5001d136e1fd87cd0fa620742088e751d06126c33e8876893316142c387d30fa21eb4248c88b013e18fc0b887130ae5119620c84f10006343c3e9881d0ba21f0c7378451888a226a107c5f100aa08fc107444b8bae4f1a214c5d70409109e74a94931bbd10660cf85850b0e13c4876440b8d8621ea003c43b000d06ee26d8f1482f317c42f7812b9b16524c6d340fd83ce1e04a4183f480b3557c206400f9ae2003c226805881a716142c384ed0f321f0a02cc0031ae6117c21d8c64801f35c400580031ada003c02c8d6901a6360a07dc589083210ba069c589292635446798055047e00cc0bc8d7703ee01f41fd81770ba2187c06987cd2c663532069c791093221da02cc00b1ae2003c2c48d6d292635440fb83fb000605dc2ea803f0136034c206881d1b06187c3e4867b28b235dc248805881a7000c6b6809b007e17542c494931aa205dc25b8411102e1e5c0698cf300aa38b466e80d91ae5034e11c8d5880b335c402c8002813711146794059807e016471c8da880b319946ac400f9ada01f42a38093000616140e281cd0b0e003c0b881a3075e034c6b485d5007e016425b856d082232ec64d8cc1102a207c41087af08aa026c30f862508e20794a5140599ada07140e68093001e068c0698d69000633cc01f85d50b1235b4a498d5103ee01f41fd81770af608fc02a844500b210346c38815102e3bdc9c888210f221e5c6bb821108aa04ac07e86170c2a36943128777084d034e2c494931aa207dc03e83fb000605dc2c2858702f235dc270856f0e66360c6c385d10c3e19f4a92400f800601f4679803301a635a422285d5081a2054410800e81a716142c384e10ae101662e98055047e00cc03e8445081a205440f8817272220843d387970422083c22a845100e2185c30a86c30186192c31280d90dae543c231400b800614c40058d7b1ae2034c6c38d7b1ad213142e9803f08222054410807d012607140e681a500b2003e007845480b305dc26285d3007e104440d8893103e1ebc40a879300fa0fec2c4857b0b0e14a42978d77080a500c6ae81fb0cfe03ec36a86d710ee188c225887f10a606ec27e84ff086e016421441bb8b0a162466a854d15bd05de2c485f10bde3544a498d6c81f719fc35187130e3e154c6b2809f05020f7a07ccadb0a9a331206acacb0a9a323a069c5890b0e46946bb8529018235b46588c9b084231aa060c5891e75003e30f8d82801714c400584e9135d002e301853100061d743aa879f001e0fdc2ea803f0016030474e8ea5097219f4208881501a621dc39a8ea30e3626f2069c5890be217bc6ea94931d09) (q (ReplayFast.packedGroup 6 0x34ba247c42b1a4e035421b85d5001600ec069840f103e1e9c24744998856035421b85d5001e3504005803b01a6103c40f87d51b6214c4709444d88fe3a9a215c0d50856113402180d3001e126468884370baa103c40b8797103e1e9c40a8793000a015c128962519ba3a9a24cc00f1c25113604d879f093236c2215c42b089a026c0a784eb1b7a394418b83291c7a13ec732444d885613342268dbc899b035421b85d50086034c20796371a3511361228e1a885710ac0a7809b0086035421b85d501a6103c40f87bb01ee024c26683af02321d9c3aa8671008610dc2ea840f102e1e5c40f87a70a5a19946c984ef089914b600285850b0e18446468c8b0ef24fd2266c14f0136010c06a84370baa034c20788170f2e207c3d386ef089e035421b85d5022a00141a88383045a18549e7866519fd113e2278d97066a3892227c323063e367a215c42b089e09241278d92889f380c1228d9a88570354215844e891f4f3c67b444f886e17542278409103e1e9c6a78cf6889f10dc2ea8045081e207c3d387d5040a0a6c226d3cf19fd10ae25b80d30972026c023842b089a392c18b83291c6a1e74730444d808e10640ce871f09b510ae0238d9b1b6a10640ce8d9f024e0c540818d96822b045404d8d8b0856378c198814f1b9910ae0e98763029e37341b283170f85045606a80d3085637442ea8437022a103c40f87a71b1633e431193ce885711342158dd9089e139c6f1867d0ba613846ed80d507f200142c38dd7091e375487a8ccf1b8634a40fc84570c3a377c14a8ece891f161c22f85291935113e06980d5089a375c21d90e71baa117c63a442b8b12161c20294031b92113c269842a889f16242c384052806372477b842b864e378a08ac0451b15034e06a80d3022a10ac19a832f089e12dc77b84c709823abc72f8d5f1c91113e25b8ef70082175c73a8d071cae12f412593a31cee1b4ca0c442b822a034c215833b1d0510ae08a80d3022616242c384cb28da1014a0183231c81045606981151b46132c6e04115822a12dc77b8db0822b034c2608da281a7035408a84b70b6651642f2860323b2034a08ac4b701aa16242c385eb083a14b4069c1151a22130c0698d1e822b044c9aa84b721ce101c08a8db10986457c6e0411580ae10fc2a383f9000a07d42eb824b279e4e8c3d087a70da61e4c4438fef08561854360877706760cd419781150dbe1e444578849099a123c43b844f1d4a506472e45eb8bd612dc089915f0c07180c76084c31d5d180e26484bd1d7117ae25b85890b0e14b674384ae82ef20943e940d581aa04ae2c4812a81ab03544d1833b0662180c326412d806e175c105829b110e1f5422540d581aa002c04d863f09d6053c3d7864c81ab0354191817681ab19ec197864d0d121bbc2c483350a5a1814a4980d50bd616bc22286b909ce04b2302c6890bae19ec0028dc50dae377c10595270c0917ae296867b006e092c2eb8dd31c1e03541a88fb90b720c3431f85eb070a0e4c7428def10260a0ca05941e825b162409647af808e0ca418b852d02ee1e760cd871f8206049a38cc5e508391bee217801327251b5e2c28589088a14942738dd08c0b374c33d80370496175c225963305020a3c31f8dc3010a0e4c13e83110b72007ca0445ed86a20e0a296c5890e3d126e0cd956282f32d7c2348b50800b17c42f780050cf503563b381d71ba6396c1a8830f061a007c1c982d10455001636b86030bde17c406a89a30f3a126c22280390bda168c2d485850af6161c2658327081e205440f881b107e1eec3d3889302ee431437d80f7093e0464250817102b2001430286a30e26154c2ba89a882ef162438c40d58be217bc0bc84d30df6138c4d485a9096e1b5c0a7817701ee1e7424d84450072168c2078815107e1284296849f103e1e9c3dd86ef0bda16142bd811902e2001430280d482f317bc2f886d7029e05dc3ce849b088a00e42f685a30b5215ec77b86fb098203dc2078815103e20fc3dd87a7093e128408c8159000a092c0bc400580ee01cc0ee805300a2001428046d78bde17c40e985890ec619343d789a30dae026c0bc84eb062e1ecca4983650f871f6c6e4479d8bde17c42f486810f3a19343d789a309ce1ecc19781788f6717bc2f8800b013618fc0bc8317065238ac27d8e5a8f5f0cc40bc479d8c0617a434085ef0be21e744d184e70dde179435c86891c560c8c0bc479d867605e23ccc6ad07bd1c7e72d94931b9d1c760ce85708e3338aca498dc88df716246ec94931d111b5e08994608dab097c11446818b1210b233dc5891a16524c67c464d8b12391ca498dcc8c7f162469e4625a7221e82311c235049633e2301c14f013505e62c481788b57021413d4499893213ac0a78e49062e0ca47188e5f09f7040c279c19b26ad13be122824b19fd136e26d83170652389226dce43063a388226bc4b91b39126626f8f148137026c6c1449786a20c3204dc00b1a46161c27984db1b0e125c2d580031a9a175c0fa81770016348c1fd85ad1116126404d8d6909ae11346bd8d730e36198c31b44999a9a07d426d80030bae002c6918499089a35ca24cc5ab02ee361c24b83fb0b5a222c43c87970cc6184431b84990e3635a426b8d7a89b7002c691800309b6026c27d85e51ad1136e0018d4d0bae13bc2f284db1ad117ae2c393e88b57) (ReplayFast.packedGroup 6 0x3b369b1848722dd3b2602b8e2c9d8b0b8c5b84ebda282199489f4ea195f63a8457b4eb3806a3c421a7c8a711621fcc408834f03620fc2755c399011a5422753c39904f93a862108afe9d3710fc8b14e9787e23a56865880a9d2320441f84e8f85e22bca744c1cf27163a1e04282cc9d0b10842804e7f85c60bc45784e7b83ce111c7304e7183ce3982737c1cf01cd39ae21f844525e5399606494a09cc752449f28cde9cc31e04a6a8cde9cb7510c0384e578ad21cd271dc2e316dd0b763ad875304260b1c71d873503420f5c16e80b69c970bc45834d6b80ae35aa71fc2f314510b76012808305b938ee163875b0ece1d4c3b083d907be05840cb8e3b27b52f5e5eb869d17a938f601280ae9c7737341d64e3185c60bcc5094e2b834202d2706c2f31455370e17986a1143d35666ac8e0d1b8501fe03f85969c1b452c70683e7227d389610988449c1b452c14f8bbd1c1a452c14f82591af60ec45cb4e0d9c1a452a711c5b10b5e039c064865c9c370bcc50d4e0f8d861b8a706c29f1bdd35ae01c8d6a9c130bcc1788a029ad735ac0384e03a8f2165a6fdc161075137e65de8def85e22be26f3c0c90599377e1e18b7e9b8745fc6acc5b11ab2377c3328dc3053e0a2414e913522020214127827b058e095c5a34de38d3a33226efcd59229a0f9c8a04ddd960a2c1c3048af69b8b0b1c32e4d598b6237146ac8dc3053e0a2414e8ddd220135666e285b11ab2453414e828522163776042827b1bb70b1c12c4d599b8a35646bd82589bb302140594d7b8b6616c42d7875b1af60d44187801f02ca08ac16383aa9ab309648a685b30b623564885849722620e1c5cb4dd787622e7a5f6c6a10d3e2fb26e9c1bd0392039a6e8c7371b9f2f041dd8b969b9b041c1874dc59b9a19946e24dcd9b9a094478f4dcd9b9a2be2312c039088a0154107862500e137361df914c9b9307ac0d14dc5968e0b9c5de4dc38cca2ef2584c3c3161136ee01c881f0f4e01da6dcc10b061d1fee3fd840c9b5f0ae416381f922150a766d7829f053a3fa26d7cfdb054245326c9c5b10b5e364a6d2c1eb01cd367602a8815103e205c9c887a70f2e36ba172c2e50c29364e16382271b17007413d4d7b8eb60e9c1d482c71ae7023413d4d59858e09e26aac2df175935460ae81108e7f07f439f47e3801e1f8a3cdd5e30f35353e3ad95a29a83078ca744d3d8bb64ed23e5c1e30f9514c62a48530884f176421347d98ba21f622c9c76f0b25082e2e8820a907311b441c4d3780c254e2699d5bf2b711ede23987b69a5f078ca764d2b8ab654323dec3bb0f7934a601e9632899b1754266484787c2211a68dc03f0821345e17994109a2311aca5f4d0f8aa252ea4d7c295135d209609f88248c0b0f14302444b806e112a685c23f1c7d211609b884499ff1354af94cf987a254f2677c1df2a3916560f0859491770fdca10488387ee22ea0fcc1f91105337e3c0934e89bf137caf74cdd8b0e4e2208ac1151bb9336e16b82db1209335610081ff18ef0f645a8c3df02c20eb2228c5d508a12b7ea598241049e3c724decb3d08e22d124d7c07b0c42099a4d4d50904ed268e07f8126894b159425248cb8d860d32448c08501020b42252c4a5111f058c2a0487d8ec21d6c34a947c90f321e4223843b1f1d21e698f843d1f512126031842e9083071c0df81a4907b17d4218482f80be0762416c82d14c611b464e482d88ee11a452d4829905211dc23a8a649053298c23c8cc2904b08641b24813a9661f9612682532b851f2e17083ed27ee50fa3cfc1eb018e07623cec4c5099643823c9c7cb0f261e7c21f879c8f271f2c3c98f7f08763e123e5c7e50f3e1f2c3ce47e58f263dea3e5c79f088e4baa3cec79d25f51e7e221879e8f931f2421b843526811f26993844126351f0e3e18323067649ea3e1d0d7064a42223d9c7b3064a0c8c86147b3a10e0cec93b47af8f5e4a0c19d908a8f5f0c9419190e88f3f111421c93188f3b111c21e92f08f271e4c7d184371f191e4e22084351f251b5e34883108cf70be419f464d8cee096432a822a8c7f43448b5833b267d188e3c093e68c0b0baca6c4603817e11cc32484628bd7021413e45918ea61d6c39a4531918655442c8452d85d60bcc51244fb8ef256c2277c33b064e365a266c437295512662c48587091f1534658442b8b122b4a096c6891be9034e06991691cfe034c8b480d51b460014683843f025a38321fccb4d16aa11bc5ab40d381a60fe4215848f0016349c1948d36891f0cbc227c32b1b3d034e1fc842b089e123c06a85d50072034c005809b1a4e351c7388205062e0a3c6998d2b072635fa069c03901aa10dc2ea80d31d1d123e6778cf7065e002a227c3f90492126421580d5086e1754693800b0076034c07b840f103e1eec08c85850b0e05c486384cc87f3123c0a7809b01a6010c06a84370baa103c40f87bb093203dc377844f07f20464215941909de1336693817b1b69113e247814f01361bbc1fc822d022a17b4227448f9b360fe41228e0287f310ac06a84370baa123c02283f91a6a002c069840f103e1f542988e0287f3123c022842b01aa10dc2ea814f0136034c207881f0faa0fe467796331a350fe624780450baa035421b814f0136034c207881f0faa001440b87970c2a081440a849901ee07d421583f900ae38b43c882ed012a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f8697390f91cfe0b6c5bd4939888a10fc8a842dd9e2e454c222916c83b738ec5d640718b6e0b7493d807117c2076c49c82589e033aac0ec4e9388d239c249cc29b0506034411685cf040e08541638f2b107a47a449c803723ae01dc3d3888705d657b26edc0571cb657b25f0c5b705ba01c414c8283053649ec2d885af04b240dc49c85ab1c1a4c9249cc5af1e7247a421f8e0d23ad1f861cf81d88fbf11bc5d9469982160762038cbbd0b6e076c76280c900e22f82313c3c11cc501c616e927b00e2076a2d6c16d02ca12ca038c5b10b5e01c415c865c80e30964068822d16e216c49f685af1c1a081c2e782c70b5a1994313803700e208143e687d1273e222c34c91d523b610e48e885e50092105c8f584e11d26479234cc1f9261e10e497b85e527364ccc19d90c88c4f3cdc7cc81f9273e1f34102804500823e149cd8efe80e300dc10287cd0fa64e7c3d2807100ae47540fc930e8b5b16c49f681f50b9e3c0449c8ddb1e563e547d88f9b0c4e17bc0fc87df273e1f843cb87cd0b5a08140228f870bca185c34c8fb49e0316c49f685cf255e3e547d884371f0e17949cd8fb506763c02957c037040a1f349cf931103f24aba988d331087e4c426edc037040a1f343e9939f0f4a01c402b91d703f24c42513c037089610fc02b93d28be7289c1708b7a83b70b7493d85f30b6216bc32e81db1bb64e029a7c14306c9076e241934f144e2eb42d885af0cba49ec0ed825ea69f0bac70d4ecb9d961f3299ad1e923a610dc8eb532f85e62872992d0411dc210fc8174f2b9e720b1c7954dd79f624c2c21c93249b730f4c39d4867808a219a2f9cdb9210e0bac6dc405b8be6016a6dcd27b1b72289c1708b7b04be289c5d6848303b72f1c236838117d60dec5c785b303b609646bd8b9f061a375c17c92649b73120c93d825f24f60b746dc8258a63306842c84db99dc638c499785b30ed21d9c10982cb042a4c6441e87930292053c2f281d91b721f0a997c47908d6287298cc1e901694c4e1798a14a5e71a5c37252f182163f12975c1df079250325f0c0e717c203aa973d0f91cfe2c123d5c46f16050c0601e83010f560812957d1d7087e47a293dcdf905ba080c6fc91ed85d62d1a785cf0b1e060c8c7ad51dda34e3bfa8ecd3ab08a946be0208204a34f0c8c7ac51a5822e52128abd3df16013e3614b829b0532408a704cf7f1c122c141778a268f7b1dcc3de4e23886203341664d5980ca20f2419d42d2ab2102216ec83305ba356412f8f8d1efe2f847114f8d81d63dfc75e8255058e0a1a6acc83304be356275ec2eb1f193a2603082289b2707bc75e4d5985ba431c7bf90f9019235642da85b30ed21d9c0f780ef1b263aac42181d91d120124023847f0bce147c2cc87e322ae0bac6554fd3a2fe3c7c222915a850f3f4c143516585ae304a895cd5f0bce138420b504fa2ca413c193912a9f730bac7dc5169810e02ca7bfc2eb1efd459e8b782a11fc140de1759036a2bf18d463950ffa2ae319a87cc2eb21f1431e17590c690670b7441985b10b5e19742d782591c1a0bac1638eef18dd40de16b8c049fd305b41d64833a06e3fa416e8d59106643e617382d7162d432e032822690671da43b380c921963aac0f78832a1db3c1411c8f1ca197364c863c2e7166d05e60bc8b3686af01841ab503785d60b727f4cfe905b9364e2d78d931c1a3bbe8638eef0512442421f91049fd3120c81b4287a2160a1c7f44e8781963a1a3ebc5f1041e1f5c30a50c79e3e0a247834fd385420a247e950c19e163c8285ed16f0512441a81bc51d1f1a3dfc81b8fb8a10f0ba4532503784b20854163883d1dde0a248849107088e3c1a72bc75b0ea6395a2c9c6c30b253aae0e48eab059940ce7cb8fb3086e3e227f7c0630a1610ca7e2c39506213ee61748a569f270b5c6154f8d85d20b5c51d4f7f85d20b9c5084ef7a16e1e748744ebd88fe03ba5f0c1f308fd2aa63b7869d0dbd104e1c9836683b70dec5c78259040e0da43b4875b0ece0b2c10a82c70826076c0ef81e31552289ca79818d1065104e361877b075e16d41f8880b101e1fdc3df834b2bc20bdc5cf83ad02c205a40b6816507be2aa45f0802f2b222f4c20986b10bcd0b7616e8bbc9c97148c23f42dd9ab20b747254e8f86ea0dac5c84e4b84be3af47048e7f01921d9c3a9876106ea0dac7258e8f0de61aac0f7813707b2569c1ef4ecf872617aa766c83b115d37be0cd80b49ad7004c3d0435786ae08a2333c6ef0bcd147628e86671d9d14768bf866922dd0bf62cc873485bb356417e85af0a3a199478e8def04b238348b082dd087245646b58ec49b871384a854d6b8bca16cc6e142dd81a216cc1718b6f019235ac2f282dc9ad719942e78d6b22b1383603284309ad708b433282e316de085441e8d6b22c11e86041818d016d147617e917f0a3a09643d0915b0bca09642d985b10b5e19746e1c0c905bb53cc02482dc9b5f1fdcae747a18cd245bc78f825101a216c401c844505c62dbc10a883d22c6015c03887a108fe4e7c0f98daf1c464fb48b3451da2fe3c7c12885af15ee3bbc3048445085a10c4725915b0a26004c20b42fd9dee3b8c766917f0cd218248b78e3f05fa1bbc28e85912306370c7064f7b8a3210b277bc6670cca120c8b64eefa2fe3a6c78f4ee385e62862766d363090e3b34767c66522d9) (ReplayFast.packedGroup 6 0x155ca3b83c110d6398c9f983691d1e504ca788305174124c65b582db15e524be49885cd19b624ba498c93105b6241a463d51317750c1e0f487690ece1d8409b837b06c6514c41283070242231c953551386ea505c5da869f0ef2079ca7493b30b2e21b445586df0d862e12a62cb6b05c228523e0c6530a5a1d6c5e587c1298a553aa19c1e508e2165aa0bc52d282d4a5e1eb9296a82354945de540d8aaa5042313c3750c4d37e60ef83c9281a0c6c6fc4c0f8b76170432e48cf8caa194c2968071119e303c170892e981f1954329852d00e2233ca3e82e1126128ae5ba82e1143d1f066078a2a8307060c3e0943291e32a841d786530eb635cca8983c111e1544e3b4875b0ece1d84a3e93dd03fe0804a894aa187820ec4550436187b2373c94b413f86c60d8409f8226aa9f3a4c5d84d73860a0e9c6b983a8aa7b073c07755398eb61d841829513aa260d9a0bbc44b02ee57d2a1ec55b287954ce115825caa5304e429255258a5a3b12a8ec3b71ce1504e0ab83b92825544e0e383acaa1f1d6c3a9856d2a131aa439a53d383fa08041b0532f8c5616aa989d5e90df20ef445bc8b70e454a9eaeb81d8a2a700dc9e9844a8a5b195c2968bbc9c7f079c3c083710b2e1a544364df98ede1a6c36f47f988da20da296c7f90a4614b23fccbbf1bf214b45d187770ec22ecc7128519170a2edc36187f91c7d3b8e1d7873a8fbf04c4742469591561a5434b95b08a5b1f7ca89852c9c770dac71d4e3f8c12454a5efc73717bd1f7ea8980710cb61964a8786571dc6121c3ef8df90ec20bcc0f38f8510da21a442787fd106a38fc953851b2a114a9e997821306fa54741b09561085a288417b8689060a09842108d112636285c95381b7065a0e3271fcee30fbe079c7c2886d11561df46fc87611c7e18248a98e2526255476109837d269d2e4e3ad87531ce21b7c1d786970e2e1cdc5c94ee39dc6544e06486571b25543e17988ceaa1b080420286930b99542650e8a1529ee28824a5c94f12a217324a4c949129617326fcc6571bf153be0c780b69e573cac78546958d8a04c43ad8761109e1fdc34a5485a2c210e48ac542b88da02fc41b4adf8c12183c582474383fe07f46f3469589fe55a424582f70d291b9634386b88dc31b943a186e0919f233c46685cc849b2b7c12694b286ef0b5ca51407180e2195ca42837728560b5c339847d18214ed6361877b04b2081c1a786df0d2e4ed42c8548580e2195ca15942d85ae0ba4518542b86ee50ac038867308fa2eeaa01d403160528a651482e116f950ae50d80710cae4e229decb6f05c228625fecbfd144942f6a1690bca76b16bc2f3825f04b213841bd8417002608aa6efc47d0ce50bf63a9875b05f90dde6ef837700e2195c16b93b51d7a30529dac0710cae377c979c2d72855377e0388657276a0ddc57c8ebd177d2e060b181a486ef01c432b8b8106ee0b9c5b9c58b277a0b6c5b9437797020b9c038865717020ddc3bc875b0ea64ef430782db03ce39c42cb83af1bbe21b445592f30e6d2e06a4282d7170153b61b4825e9703162c9d9877917022be2a74c37b04bd53161d783c31b9e0f0455695a5298716ac13d808929e552fe06781d8a9770f0c738548580e2195ca428375209e52d660084691815528e1748a2ea90b1de4038865715e219cc2338b8184b2097c1bd8b80a90719cc2c584808ff322bc21081310ff151e634f869d16b551a62aa8bc0a8b328742348a18992b022413d4c83992a1a7c641542d853650b25b9cb7308d22de2a2acc1f181211a46175443818620de0988836a87b1c8c3e08182a5ef453c97b82830b564732a16d1df050645ba392d4b50e4950ae1738b0ca84303bc063864c906f10843628836a8370b9c16b8b0aa82f4ed457c54118786398aa05c5ab04f602240735409960e0b6c5be540385b62de29fbd3bd15ed4fd6122822f1e514ece5d193b317754f9e95992a7086e4a6a9e6c3c31d2538367068258954f0f2455347c98f924c3421d92f4a78f1d84706822b00c2143a9dec2db16dd1d3637b874ca76b0b6c5b853b388d22eca9c0cafb08d22bda11bc251046e090c87b4287a7020a1a72bc6b11cad4eae1d78e70a71b159ca70538985c22dc27ebc2e116e5303e1708b7e97fb0b845bc4bef9816305c5fe8bef181e160c3b786c31fad4cce24086729a1b009400f80ce9427343499982e705b6284a999cd0d14060b5c5024d0d85de0ba4686414382860d9a998c545099e15e2988c24320b14c3e2c589bca5ef409414c914ea5cf1ebc3d9843f1e154abe09884fe9d0f3a1ca8451eb890a1f0a860c47b08de28725b2c77916c93cae12882431e551ebe3d78f2b9e5647ac8c047c38f8645c4829832722593c2e78590c0a4f743a422090baa3d70c9c19d912e8e9b1b143a695ce906f20dc23151e58ab20f2473151db8ada1ce28a9c3711c1d1f7e3ef8bab08d62f128a8c7c925fd3e8e0648d929e2f3e8c12882451e2d43e60e38366a193150c29e816728913e8e8b682431f45413e1df8e709f631e04a628cde9f3710843608500915322844544f858efa165a2c7c77d0b1d3cae3d790589d7b0e0412f47b38f66413a73fc55f0a8535ee34f86de9703081c1b481e71ce2165c1d7886d1af61fdc4558e7f07622e0273fc6c306960c8436f4e3b878239c2718c1b908c517ce75e8e310be5)) (q (ReplayFast.packedGroup 6 0x335ca218c8e8d2b0ebc0aa83690126190c3bd869522562b8c1ed816d0e9a077c1f8880b101e1fdc3df818515ce339cae78c528d2b1dec1d781550c8651f451483db02da1d340ef83f11016203c3df81850d2a2b9e2a98cba8d2b339c34a8c52945328a4a3e4ae38d621642514c3d114511d365718ae715762bac2c0874c9837077c1e088c72a960602577c3c107862bba60cc1df07825534463493b826a052449d4bfda9e62fbe0638bca97b739c45ed8bee955f0f041d88aae95830f041d88ac0956f0f041e18ab697971da43ad87670ea62f2a515c7690eb61d9c3a98a2a97df39c46754be58c52116a5efd309269610dc9914bdda64210e49834bdb85c630b25ecc2e318052f2e12f825906f628aa49dc93b2a652f263ad875328de138c39d4bc7810602040ec4bc3a61e282a5d0c7690ece0b1c1648f00926f1da43b38937192a4eda5cec013002a033a5c9c10b072a0c2a5c8c05f08612df636084211c621402076c0ed16fa195c1838b8b85ce47b25bec0ed25e60c1a5bdc08329dd28ce315827a94433bbc141829b23d2475c21f8f3890ab039c0648be08cb702340ec40ed81da0c1c1759087060e0bac03880ed144253a412f836910aa196c0648519085a53cc12c94b1040e0b1c5198c3d19261b0c1df877b069e147c6bd8c7e94673bbc141829b266921560768a2104be0da418382d705d607bca748643206e30c45fb8a330ef61b0c23383bf1836146461287df906e1f7c0d98e9110a928ce3b4875b0ece1d4c0778259018e28aea2b822a944303b47d1830705d603b47c994e9060e0bac16b80ed18622fdc1b89037077e3a4c60d493b8bee0972184c5f704b103b618380710ec2195c32a865301da0c2449d83770a3210b4515837b026e4f4c1b182e905ae2e2c5198a370b9a1084344837514424ab2515c5190cae0ddc17482d716f61dec5168a33146e1b0c3ef884b114e56c4510c6570a3e1a7c51a47c98d824c4a184cddf01db195c18380ed12760b5c5be94a305d228cc1df83751d2503b6a74830901da195c32994c303de195418387690eb61d9c3a98259050e288411580e3026a07640c6818f0e7503b632b81ef0ca60c1c0768b931822195ca5a43098612097c1b483071726195c5be94a305d2413c2348a328613097c5c986570ca6530c038875b0ece190c1b4837b173a0c245d08467145656940b083af075a2e44a7980bb0f9239c460c8bf5180620dc6114ba1a94203ac0e480c7018a0eac1d683df19aa0c3c05385c7005d2e7632b836917260c1c5ce8467209e30425cec6530cae530c03883d9060e2e747fe93ed03de0dec5c9875b0c86528407681c928aa30541e3869d25ee1ad4343854517dd2e4e16b8306972307bc07182591a6e569a5c5c2e911a12df61748a3896f70ba41b88a2c96ef061c05b4b7386220d9a076c0ed21792aae1df8e928307077c08b8182954306f4aab4a3d8c524fb2515c3070ed21d6c3b3875304b2515c5104a2986161aa443e84cf0b21288614382592b5208aa184c02d00560c24a3e47c98ca619543ad87610392073c06387c90759253e0e483ac8dc31a5c370493b85ae0ba451e41838dee154c0ac8182926f18ac13c493185124402497d5bd2b75249e17582e7124d233e0ff81fd04025612422c20106cd0c1e1838ebd282d20961e095908f9320f4a86850e8e2f20ec407452d88d210844a78596860f14b432183070e2e2df45e4851517ba50245d794e91722147c1b08be68e2f0c1c28f8071060e1f2428a892f0a5a209432a842d0c8653a438b8b79171a2f145ec8bab018628a423388368e2f195421686430ef221140f388cf1452119c2cb8869106a1c5c1b88b8716d6030ca5e47178d821de4321857d03ce165c434887b10da22ac427875b0ea639c436f8b93075e1a5c38b94f70e6e2f2a467c93b126e2e0ca3e93b31c7d21163bc857d0eb61d4c3218bc317522e2c0f384690d860dc42cb8e7110da21a41d788ab10f61b7c34b871717bd20963e483070a2a1d84497852d0eb61d4c5fe93bd12a224c41bd8845104a53c4467837526c21a2473883af1ba1253eabd94fe926314b44a7893092a311dca2c4021804210c24a7c8cf1c7e5312498ca2105c22dda497c7c90a5a500c498894f12a224ba4a7c515060d24c65b99380925f14b44a786550ca601c44978e3f1261254618385150a5a01c41838655142610b49fb8a290caa194c2968071125e0dd44a84a2981d652c43c949518ca61d6c2338e71075e35cc6e7950f1541253e57f82db16ed1f2618395250a5a2dec5f28be1175a53a45c787c90a2a2f6a3e4c643178e0d860618469106d0c1e5df8361060e504423e87c92942073c0f880eb0a5a576c3a9876128420deca788153020657e2478d38914350d862968307277a28ac34f851906c20dd44a74361a8221f24183852d277a28ac34f851912a20dd43b094f1104a21140f8852d00e21d4c51485a1119e4d8434483610ad623c494b4a298ec253c441288450a5a166446793610d1216441b0495186d20dec4a7c77b298a1b0c36f88af10a6253c7eb82e10fbe2dda4a7ca1d0fbe2882463c1df07820fc23e4c307282214b46ef8a128f831f248a84307a822231c5f38bd50a5a01c43298655129628a4a0492a71556530c4a8894f060e3a3ca0687c12b3254dc73883b117414a9e3b0878103ce) (q (ReplayFast.packedGroup 6 0x3ffc41d8a54a10f292415b80eca09f061452580ed14923ffc9d582b69fff06146044e038ef2380c27d4ffd830a299a749c0ed14923a4a737c3db056d0c2652480ed056218ac184465d86f639ba184c3090cb93f161588c638ed21d9c315827f18c602240ec4ecd91963a5e0da838e9d270f4415b4e6fa9e2395e1588393056d35ce2b18734986b1a6c2aa957497f710845fd95b098670c6c5544a8f986a2a3a617c6430ec2143c20f86df17f73b34a7f4a8385c230ba524cc3314922fec541825e97f7292461980ed014a35ca5f9cbfb0d3a57ac40588ab17e535ce0f4825f055e3a5c0b08bd8950707a40c68e9694ab28e45388a5529fd29663bd8a4d14e62a0c3ef8a5897e70b843bd95b117e61b7a618c8e505c2257a5fac2e117e92a267378a88950315a472b8d7328f92926524818501da30c45408ce318670614749493b826e24ea540c185149230c47e282f314fe30cc28c8a811faf1a743b781e306ea57ac7e8c31b2b613f160c28a65030a0b8c5184fa3866a435a79cc2f31e713e4e4538aa898670b846194f3985c23082780ca7905c628d2777c375118d302e23882e118153a5e1bd865517b60962730c1e505c22adc7304e939ba22f2a71fc1e70b2d292652481852905383e0f38e0e9c770f0c7304e0f94023982524c25f1d2e0da41bd8a491d261b0c0f287791c1e38fc2cb886d11562aa436f86970d3e0bcc0f2875b0ea60b847308c2118660ebc8ed4e0f9c7e0bcc1708e3b156529260c28a490b1620a45464a499d2e06145328779149222bc43881e71f0929261bd8a4906d2383c3048a8c9d270bcc74946998d3200ba74bc1851d2d2f6e3b4876717b6529c1154ee388e2328274bd48314fd30d61708c349d23043c2594c298abe1cd260fcf6b08724a925fcc2e106d62fe2525c375149530264168a5097f72fec60f8c09285630a2613c6c306e23062524ce91149129f634e869f14f93076191926e980f0b8460a4a0187860f045004bf38d862fca3fcc2e12ae62fe46038c1d0ff2309a0dec1bd0b413a4e1708bf69d230b8c5164e3f88f638c61708c129af70bcc6bd4c2583be38fa546ca8d14ad2a066128a81146d30c66188e30984b0b846124c3185e630c2612c2f3184938c67188a8695030b8c5404e6f85c230b2618c2e118552a361718a2e94ff29fc9ac82e1186129fe9ac8a8c94ab29c452a842114fd38fe1e08c189c630b8c51c4e0d8032009c0584dd18026586a6c9d641062135ee1708c049ae71d6c3a995088d2b26dc34a89a099db10dc8484ce78ed21d9c3b0836703b23f1434cc7690ece041c34c4ce5a1c245e4191927e99c71d6c3a9856b1ffd3366b14880e99ab1dfc1f84c63811a2f62629c77b07e131466288add076e2af2628d1e5076a3182626d57f199930f696f866525b9308e7e8905a98371a241874c198ef63a5a5fec0c700cd082e2f7820a97df00dc9ea4bdb80c228aa5ecc62b04fd2f260f580ab01cd2b9e0df8e6e957716bc55d474d9ce21d32570c27107b51fbe3f788088fbf1b0c3ef4ac387620f041e18ac2959b06fca9e43cd8762318c1e68abe956b1dec60c4a2983fe0ac2413c375187d1d365ec8c8c8c9b31bc1718c00830b03b40f78bfd015619343b0874d145206123a6c37b026e53c40a9810326ad06160768bfd0c9a061405581ef12762b9c1b4874d104e1464566482781da2ff432680a9082e061457188270f26301c1718c92904f03b45fe80ab030a1d4c32681ef12762b9c0a7852515c62ad405187690eb61d9c071859917ca303c0ec90c91796007c033830f02de515c32e85b10c564d6c35c83d10f5e3c2c3d98827087e0b8c603482799c634ac676474d979224ec3b080ed17fa061428c8ae10a1e13dc3268bef03de02ac49d8ae727b2053c04980d1045a1da43ad87670ea6076408481551796013c41386b70d0e1ae425985371dc61d325e4cae30c9a149407681ef17fa02ac49d8ae7029e02a420b818501a208b414087690eb61d9c3a98bcb009e007c06380672942515c2cc865d181e16c435c9449061e1ebc78587b3087e454c87f4ae782a60974515801f26ad2b8e2fa842c95c317d45c88d92959b2ad41e08bda956b2ad41718aec9453119c5144abb8b621972514cbef01dd193628f81851796031c6c944a9869e2aa20c2c25f2b3a377c33981850a4a13dc0768bfd0146194c25482af04fe05240a7837b0caa07bc068822d0ed21d9c07181d904b22f2c706839f02ca05b49e3804f09661a1c41344a99bbe05240a7837b01da2ff40c280a30caa02ac04981ef01a208b43b487670a4a13dc32681d904b22f2c70693c7009e4f6425486b7104f1ebc78587b3145210fc41387a700e928a63d78f0b2bea1eca254c37b1796007c12c937303fa055429283af06d20f440b784a928fa1d347388cc48e9b0dec1b48e710ef64ed46268abb022e306a326c753018e038c3264185ab3a061234ac469131906160768bfd0ce6145428f8653014602a4055809303de1da43b3864301c6097c12c8bcb06d20dec0a481fd040e4dcc00f81d902aa1a541578bc904fe05b4514877b159a1d340ef8ae107920fc440787bf15ce0612570cce71922314c617944319b12b360f38e710b2e21d440895eb03ce0f0455b8ae1159a14b45724a2995de39c4514469586d2190c1d78e710d2a28a66288ce5185a) (ReplayFast.packedGroup 6 0x4b769b392168fd31dec0dbc1e7127506ce09b8366835f0b5c1d982630efe192c0d782c1036606dcad041af8fd21f9c3ff8807072206bca6952a7a08654b43f5c83b0fd5034e0698002917f1dfc45f83eea52f1e2433b527f80ae19942e882510bde10fca66526f8c3e0a6caff4a9195220b8c54d417f82f605fc8374c2ba996403a58acc2b162929369f38a4d254210d49554d37820e34da415c1e71055498e2a493d69feb0a1c7fa4dc58c5637128a8c5e322a115a63c385689cff1c0c73f51df8ca253fa694c5dd1a514706381938ca36f1b3c9a750cb8bfa432a7fcc3d32b2937a601e8de8987f3fe41bc8c3ea20735646c24c3f86de30fa820cb3f1cc2319a645cc8d19161534564503585e20b8c5864fdb83e6168207cc0f9197d292e7ed8a4a9feb4dfc8e09383051a40427f0cfe123be40d4146916e9fbb3f74153829522053f767fa828f1fb9278e4ed89e3091a27527edd3531fb53fce31484569b7745fc6dd90409fb746dc7ed828f1fe546de15391b69da7498c9b28469193d301676982f105b63012931d3651985218616d8c129033218440c47ab8f562c12843d349098243a27ffcfff210e41727ffc4bf099641524fecfff13fa51aa7cfcf9f210213148384f9f8992131c9174c2185b60bc4610487990f24ce498a843f1f3d477e7f091dea3db03240734f238bee0892615c2db05e230aa11bc2371e453fe659c8371163137162fb8dc49fc33f841478ff89fc33f8414a9106a3d32d241b88b1aa3b707bc07380c9281547069bf828f270546fe78395c4a36f0a5415491009e0f3d4412591209bf73c1c6fd519f8c462d12783c295054e3c1a3d5c7ab15f5466e5968b3508de2cda8c6ca99078a2c0a8b9caf7078a2a4a335c66b29a5459e76b844520313b7e9059201088a3cfa76dcedb086e3b7a8aac44508724c9a516ca2d18dd19ae44f866a9f57131425c8faaa0af45cc82b84c322f943b60ff82aea1b34e2ca404237846e4fd48764f0d96220b8c5ab4da9807236a2782c5d7269908f687b8f291e3a3c1411e8f0c9e53436412482311e51436686c8f66a1ef4554129823b048e43da8aad15321e208fc89f5153849608cc8cd51518bb617548bf512b8bae17742f1930aa1ff17dc11350e1a4b2132c83f50d9846a3c92312c23f0c49432602b9262a16b42d47798efb097e3c0a85ad0b5099613047d550b59f12130c7c05087898245da83ac6631ea13c8e83a8f4f1e463c2283ad075290e43ba83ac24b04664632827cf4f04923c227ffcfff28d540b683a907b20e2135c83c4fff8986132c9134d5b802e356a791c24b046a3c8a793cfff1eea3c3c11a8f269fff3ffc8a5823f21e53ffe119824b233d3ff68aa904d09864572797cf511e120a3c7974f9da4860a3c8dc4b1596be0b8c58a4f639ec63d24920844524493d8e7b18441088e3d0a7b1cf4f088648aa771cb9101dd3b867708f4f1e8a10dc7a14ee1ab8e10fc22292229da72c2c1718b369da354fc2924e93a566466411f8f629d234a6c7b18445256515a62b485a09cc3183c3068cc89c7742dc2218efe9c1f383c7ba8f6d08823dc2707ce0f088e11149624e0fa596110c96e4dfb9da60a3c7684dbb851a47a26c0cee11f3a3c7a631c2c7146530ce6dd889a8d33080434c4c2f854e537a605c6931d212fee0208ef297f3480490184391e7d2fd68b3829b206a0a648b34bf3a2320a9c8044bcb8cc631ba539ca8314e52a3e88f91bf051e4952545c287060d2a268da828f22252a1688a828f236d27ee54289fb245610d491a4a85a44a48c421b924095074d448e0828b224129ce8d9921f051e4442538c7fd29c929be43487e7208529b62a68ca694b3077c6134a55aa52054a526d3e7088210ec94c4a4ba046472c146914c94931da43b38a45821212ba521d0d9097e42d251fc77f07e928de2f18866945b11bc63249ff8d860d2a335c77f0cd527f6a20907893f710ec2209222927753549f147f9887240b23efc1e70cbb1e04a6b4301851a0c0231cc1bf039e03a21d5c26b02c20f3c1d544ff84d60f44157430981260ab20c2c595280a546a0c1c0ed061227fc52480ed0ec2197474981830a321fe40c2864305c2078c1ba8bf2830b1fe47498183061229240c280ed1496567428c864309fe18e43218a0114b21a743bd87df127629144fe86c3149924ee3bd8bfb2b6227dc49d88b08fbf1dec5168a370fbe28ba27fc77b14e629b4521869d0b021b0409895b1115e229c458885310f6204427f86f7118e122c53789fb0ac257623fcc1830a32190c3fc8ffc94730f549f5418383060c2407689ff9492194c158827f003a2f2a0c1ce93030524ee40888c6830703b4524893b13fe292407687610cba060c51c8a3f15062fd4361836d03c6291e61995ea947f060c6058183147203b452483750c72398251cc183030a2a3c5448ee317f252ea0c1c93b149203b40c189ff856e0ac41ed81e918c5060e0768a490ec2197452a818514963ff449d80ed147e2a2c51c8c09148e1b0c34e8a710ef630bc9ec8183079e27fc526cd81118d060e1e1875b075205840b6851513fe2a140c18a76947f06145258a3f075e30247384a3f830a24ec7fe8a4b14aa30240f3877b1c761d6c51f8a4d14e61b0c28a8a7d185e4f646fd8e0e94ab06145258ffd01da190c3bd904f210e0f3c4ff88c7101e)))) (q (q (ReplayFast.packedGroup 6 0x39ce3c294a49cdb04dc74448b3875e22cc14b829c916722cc89082a3202135e6183867082871b3c0a14b71a3fa0c8c840480196e24572137c26f27810eee1dd82f92af22004ab44c399af24e3c0098015187210c272ac325066e0cec8414e359c6a0c8c19a926a9c6b42b418e908e9c4f084c1694e158d924f52705c6c126b537de29086ba9bdb16c42e086ba944f092c5134d1b898a346a6e7c71307b536d617c925a82cf059c253853e9b6703fc0938147295936860f581a6901b1ddc405880d115622649de86e294ef29dc6d0847708ea29e26d0ca5308f631fa6b3c77502b2154c6fe4d43817e4d3a69cc747071d344e1939122827f09dc13c8025027d333e2ea84451c592ffe791867697ef16bc2dd86ba86db0eec1b6465b84ee022432d413f8b721704188813e8d431a84a0440d785b6035a41bc46b0c9220da430d03510c22d1a154c2a91fb12e7e6e783c7076631825c7c1ff1fea24f25bfc19f056d2dc67999273064642ea443c5db0baa177c9a642d583fe0b52433c3e50f1a195c3b6483186ea0f0c34e833e8fab1b241b143fba8fa19c217fcfdd23a6456c146902a82ff34547138e0b05fe05fc73e83e10ed21d5c1f183e51cf219c43328bff05f22fda17fcda11c160fec69c87d507ca0f84b188e6d1cfa187c17f828108ae199473c47d59c160b0c1178da088af17749e48d2887f736849d38db31ca90bfe3ea8e0b05c60f841f2845704f217041f18277004a0c4c7138e7d1b1234e415094371cda0fec30e82c303ee1da43ab8e790ce217c4aff85d1171e2e7c17f88888fab382c73e84571b1234e415083e516e1115e73e8e0b07c20f8c1f28ded02fe0a245b68b6b08ae55dc418445788ae39541f183e516d60f845b68d670faa20c617c8e268fab1d7c1f0875707c60f94b02963b1ce63a041ec83d709861cd42b68b7488af0f941f08b6d0ebe1d5c1d783b7070e2dfc713963b0e6d05fe16182bb1bd903ee328944281af0dbc104918481ab05fc7dd817d200901b65688caf0ab232a2003cdb50b0a4084036800328b2001c68980d50bae3e4c2c2844701f6109423d84731939001e7c980032042035c6678e9f28b2161475f800700db11fc7544007800e01b207dd459000a185444387d50896344a06bcd131a8600f4a2c81f50b12161c41880d71d82178407d8e9f21ea37dc03d8867040a1f343e9881d08ae39dc1fb946b081e1e4425b84bf01e612bc75744578b0e115c22c85b1275103ee06b8ec10bc2350c07d88678486385207dc07d07f620c401e945903ea08143e687911c6a002a06bcd4328b2385412180d701f63a34513800281f7090ca2c80fb1cee178ca35886681f7179407d48318b12015402b8830a8d7111400154599d7e0a6c70a4e3581ee03d471a4f938006091470a4e359c6a43147574ecd809202c2765cecb04090db61b682f90d861be47c987f30ffa3b32a2acd2527ca28fa42cc54f118514ce2a88532909b1e045a285230ef62d22357c85910991a9e35786a70b9932660f580ab03511c2e385945482d705ac64c54558b0615f464e4ce1aace1c8a53bcc7d19c211e453b478b8f161e1c35b4df986e237e2a20c16d0e1e0ea264cc167005d30260b694fa837b1e1c0de470b8a3230220dec55f037a39fa350c69f0d423332383c7070e161732604c5830b023262416c82d181150ae024808701614fd600f82190615115630f84549aa7178c6a94fb183ce3ec2604cc0918da11c4632535d87c61b243b651d185d24fd28e7c0c9274217f603285fc9a63005c69851298032009c0595085a6ba08aa799d12906760c948424f13a39e474421f8f3292733c4c49c9484a843053c97345fd8bfa10c2789cf1d1e2210dc78954178736560a894d04d064e44a2a08c6910619320e64186a10d3a3202a05c63d280a116a347c2ab01691a2e347868b0ed95026657869d1959501606582d0a807319c64b842119494e163b786f92a364e1439146858d0a1a0c3b64fd183c61dec7e883f4a7ef1c141d653f583c60f1c1f953e78f1a11f49e8493b8efe079c23a893aa7af195ca954f3983c63ce29eac37f27893ce6a6880e09c4b1b247124a3f85e628fa692c77d1e7113ee3bc83751a4a13ea9e3c7830e694ef63a5866c9e73079423d859680ef1e1433a4075834a024c678400180ee000403a4a05940a2c5c1708a109e033ce478052ad885a2b8c6bdc5f90ed92da6a3c8b68951b35ec5464c1f983e4ab29dbc439245d281617982e314094ed666e870319f61cd29c6d49315c60b4a9a4c4b9098a4d229c4c12102360f94a4b81d902be5442489cee112252da65ac86a116d10b560fe82d496632cc459d537f8b5e4e4a9a3c1e307e522762a7848d268d225e32487770c1219b444b889d109e4dfa9c1d4d101bd4e0609b8152a6ff20ec5be53658d0e12b25e9d225247e131c83b4a1f943e0bcc1748bd294333ee450c82f317594d861df83b11731287e53c82eb143d4d6e30486e2903320642ae5087a10e4c32010c5bf00414d661df83c317614d5e2dd8b909f3f3e7c9149253099641ea9a9c4c7244d4d461a88110a69f11ccaf24b3196622ce47eb8a08a67348a42228f4ca66b492491584c120f93a5674a83f4a64348a492384c120f54c3e0258416a61718b422b4e979016201c3fb87fd1d2e0d3297bc56d0e794bce3ad874f0ce1) (ReplayFast.packedGroup 6 0x102c4db807f11321bf42bf87851376100420289a724c626b46c2887512cd22662a489a690eb1b0c3bc949110d221ec321867090a71234957458f8d86259a205c9a10b0652d44dd807f080210144d389b7137253544d992630a9211bc37e89ad0b1e3614434840b12cd19b6a358403080a15146e3853c8c4f0ffc200840525a506c67c18f91086e3eb203fc1b100fe266c2b1c3ff08023b820d8c5c30b6a171c03f85bd0c4e252c0d8851f13d6266c42987811c7e21bc44c886d109e079c28a89dd0ac624a433682db13e239cc4b145638ac6258c29689ce8ac7532c2b1462780fe147c4f5899b10a61e0471f8875102221b442781e70a2a277414083bf07e60b9c16b80ed1252258c31382e911d5189e0648e270ac7273ca7b897480ff14544d6851f0d2a01fa234c46908ea273203fc07f0a3e26da03fc1b10ac6189c3bc8e3f10ea204443688ab03ce1b040d883750ee6382c03f83f50d2e183c45488ff11da1e14457ce7d0ce122a61ff84050246229e2b684f48c4f1de471f887510223bba2b1c5631326229c31388f4914f0ffc20281230ada13d434b877383ce0dd470145638ac623f2313c54d0c4d0d3e8d8910f051e48320d8c1b113ea0dd43bd851513be1b041ff84010a3e27b44ce81e713a239c471f8e0300fe0f0443683390642183c48187f72ad224b4091897906f633b484941b18362145428f834f114e26ec28a86c10d862644454877310ea20441e1837519bd22a62348968914f06c428a851f069e26ec45488af10e21a543b9c7731c7d214e23489ce869f27ac4eb89c50ede1604429834f114e22a61ba8aa890a719444e4434f8806101443d95e90dee26120d8c34f0a2a147c45488fb129227144eb899513922aa445788b110a620447cd81b12bd525261e186951ce123ee4f5899b279a273a454c5c7005a0da41ba896306e60dac49494c512e90d3e1e185c70b6a1ad428f802d07fe100c20288a9069e25242a384f513c2048c47d83df1812257e18891249293252416b895f22b6258a1a7c8a901da171c2da86b50a3e25bc4a482e705d20d3a4a4c5c70b6a170c2de894922b6252a4b7c0290b860ffc20184050a8e13d409188fb181209f4a56434f869e398c1ba836b125223ac4ba80c91c4d0d3e3ba89eb11ca248c4e28375019239dc7138aa9040e0d3c4b748a98b8e16d435a851f005a100c20288a918124f5418883db224a27842a39467136d27861ff8405029e13d2454c5c70b6a1ad41ff84051152151c4f2812309e922a6a3389eb13c227141ba869d29f622a455451d18ee647449f2943293a311a44e8452d8ca214b2336c60d08ea0bc4a69866ca97f0de48f253d58aca4f524e2c401080a1b0436194be92d3100420289691b0a2712a83d10f146e48024c2c9e118122612a7fc77f05c619b2a7dc6f70eea1c8aa77c1cd0ed925561b78954a9bf395428c9370a0cf178c83353c9806e17749e48204a9af24742108918a9ab19244d054d38c92273aa68c5db052a18ec9d7889aa99b1d6439b54cb8b8e00b41bd94c584265584a3d826b0621279647d89e5120539562af88fc9c6b395471a540986b208a22bec57d0b02160ca0489c8a9872444604891e92f7100c202897b1812264aa5fc96f1b0a275aa5ecd8512cd52d6a5a89eb0efa27c2a5ac7770ef227a24f2c9e513d952b620184052ada14f40e4875b05a127962a689e4a94f47dc9298325223923f620184051c6523ee47d85530ab2278247dc8fd0a9623eaa51c56127a9520e210883929ed5166a2c89a711f2520ca4383ff08021014a5392d39f4e528c96984bf08724c72a51c3ff0802528aa53c5c70b6a1aeaa51d32308724c22a43c785290b1cec3ad8670a90726dc9ea8549136551ae3ac8ed0a8b3269c47c8f8f934226347c794438a3226b27c7d3d513660ffc2008405091a10849768f8f088a4c7aa04c51913894f560b1956ca5a70ffc20093071f064b2621f92ee9ee70ffc20092c925a610e47b94d0fab3e4f7a45bc5af0b760fea42bc6f71a1e1dbc34d8857116d4ef6a85930f03493cce7998b44941f0ba450753a98f1a5292583c375160d4ae60f495a6a27b4ae48ba824f22794ae6122824125714e9e1778a5c970307a45c0536785de298a9adc55b15ad4d3e1db8c349cdf09ac737526bab3e4baa3f0c7e1168d41264148b2a8fab42ac8a6833b25d114ee29d83371c6914ee29d905d0642412229dc31f067244ca24ec76d0a76496a1adc1d906b60e8c24e87d48dc3337c731880b0a8e22ac37084f4a4b71a2c25951d385c22c2a895d12b1415456e1ba8e62a2a30f3ca4f512fa3ca2a4a799ca9523ca2d2a596c46f16590e6e317839b04fd249659f8b4b1a562a52400cf331001242649282e3121144ae1708b0ca1e32f1ca5f4fd98bc63f623f0c2f314150d6e1ad87e0a1072f9484150ad85e20bbc5324d098b623422841c63d059d40d634384b2a05744ac8a8915b0ba245627eec6a50d5617327ecc0452a0e103a7c9ca7905de2d5a61ed367187938c67188a64946b0b6c1778a349d83416418f912e84df17041374a3b85e20b6c51d4ebf85de0b6c5184a3b85de28ea757c04308193aa6062845a9d3f00fc746c5d50be21fea744d0f1047244fa740caf905de286a73ec657030539e615b8085055d39de06482d280d301a420b4d11817e3444692d57b1a49)) (q (ReplayFast.packedGroup 6 0x8c00d85bd045208da0dbc781036d0af61559416855b3d8421b8f66805b10e422292aa80370af403f86c906fe519470a8401080a361401485c7005a148c29083e7292a195c00d8995131e0c441c2940d0afe267472488468037006c03f8e1507ce525432b85210a461e24364837f28ca04dc10383e30052171c01683ff0802514ca30876d06224e941f98847072e15cc4f28c1f212e0ce47b9401b80fe1484016801b024e01fc1bf835b1c2a0f9ca4a86570a42148c3649465040e10042028d850052171c01683ff06220ab41f98c1f081612fc1f59200881700a44e989c3155624fa1f9c5c70b6a034c42386ba87d700a41ff840125323d7c89b824329ad0ab60b8802d079e09aca2c95f905590f9e03f837f04bd0af64cc807f06fe10042028d8507ce00a403f83ff0802101429089e305790f9e03f94650b8e00b4201840507cd0fa601484691ce10f9e604831086b700a41ff8401080a0af6954929d08723d920dac48d1c2500a60148563131904a60f383bf0cb900a6014898d057a15f41f583e906d201fc1f38403080a0bbc48c851b0a46148423680bf29ae2474491891b1072520c2cb890f10d21b2441a84630e961d2428084fd036a123409494c2805300a446d42bd857a148c03f42bd857a00a41f583e9131a01fc1ad936307e60bcc4e6851b1c4a19b21f9c98d26c601fc46f88e511d2146c7128f8511c2189c46a435b857a00a4205807e857b00a403f898d12c20d6c468851b0a46257461882bd2ba621a441a895b017e1084231864307e50d6e01483eb07d201fc4c682e10a36148c47088e50a5a237a014c3eb07d2263403f94ed0052146c291835b123a2464491852d12150d6ea768029292a01fc70a82db12a900a603f85230d2a0da4a76807f005214842e3802d0b6a0d6ca678de70ec21d4c18385cb0de6519418884ff0d750d6e1b494ed00fe146c0f780290a4203241f283eb07d20f9c4c6826106b6170c48e89191246246c48885970a6221b4434891f109e1ff42c394f7121e519409b82f703b205541c645c3a9da0da403f85c7005a08f42e5831128c90d6e2018405181209ac4a38907127e250c246913c805307bc06483e500fe00a42e185bd0502249c3c4948b2992195c10385cb1cda09f4364835b01a61bca336c97313d255044ed4627aaa653da2c7c7890de516066fd8d808ab711148ea440b8cae0fce2409296857b11dc4c641f38d3e0dd47e840db80723aea03fc2bd01b601fc2008403080a102c4bf88f9181215c40f981390a1e1d441f9440b8b02036c4bf8ff9057a01fc2e3802d0802101420543f38cda05642c080db12fe1c1415e89b700fe269c1f9873a83e707cc15ec51907fe100420282bd135a156c4d0898d08424bb498a8441263d0af64d082bd0ab701fc2ad89a6857b263415e842113590af62c0807f080210142cc931d134e19b42a882bc8b0321d44dd85810b1e26dc4e086270cdb036c201840512fe30244d9462790ea15542c785270b8e16d403f86b307fe10044c6856f17bd163e43a85c70b6a01fc35989bb07fe10044c6858f13821a6c3e0458f931a21d42e385b500fe1acc06d89bb07fe1004201840512fe2704604869b1366153c2cc8bde8ab7156c9b845818d3627022bfc991091a25ea2adc0db08061014604897e8817102c18745398e0a0f44a3745338d860dc436f440b9b0a14921f9c9bb075e46920f9c07f0a49036e4dd840b0ede1be42e385b500fe07cc3598401080a14e406d94a3134e26cc34d857f07e636144d686c1113a216440285990b3614cc43f89b90c8619da06dc0db11f114e603f89bb0816269c1de89b687e726ec205836d12cd0ef637c81e7269d0ed642986af10b1036e03f81f313760ed406d840b0df20ef44d989a707e6215ca21440b83e6270206dc1f301b61be44e043b59382156c4d340db8816100c20283b501b61afc3ac87610a7a151c2cc867503e626ec03f89c1134e26844dc876f0d36160ca6a9312876b100c202874f0b3614f206dc40b03e626ec03f84010806101429c956d0a8a151c3ad80db076a27044d389a10ede1a6c2c193850e46098445094cf12b219442c088c11b0a163a06dc54702ae171c2da807f03e61acc4dd83ff080210144e089a711b61dbc1de869b0e46077445e8ce1287a22ac089851913fa26b42cc80db0d824bfc98d898d086e1b6a29cc401080a071c28781cb0b0e189c2a385390eda190c2c0c1f3137601fc4e089a7135a1dbc34d85810f91189e2e385b500fe07cc35989c1134e26342ad8626881707cc03f8401080a19b21f9c9bb00fe26dc4e089a703c230d20f9c1f3080a337447c81f311fa151c72a89bb10ea26dc3bc81e128ee21ac9f9941283e7102c4d981f313420fcc03f89a70aa21004202898d0a3226b424684210b324c721f9c40b057b01fc4d388f90ad63e3a0f9c40b0f0e53f420594e3136626ec2a381f310ea26e447c954512b2077c1da94430ef6056c37e857f0d82230c42e88051022200c43f83f3057a0e4243ac07f134d07ce03f89a70816538c0f988f88a671ddc200840529aa21fc36086c3297a26b20f9c9bb0eee102c4d986fd076a07cc46d82f30a664d1a0f9c3b50cbe151c20589b302b61bf44dd81f310ea024c44c94d90a67203c40294df0a652266a07935e90eb0ed43bb865f1bfa501c9af440b9366) (q (ReplayFast.packedGroup 6 0x236e8a78327224d235e05080a71095235639986870b5a513206ec2450bae00dc02b80dd1cb64e72250c0f70941186e0418b768c331d843a986f28b47186c2d186188beb17d46bd48d386ea291a00dc01b1fb922de00d88b691a3006cab7426f803609ba353c01b0d4d1c1e00d870687f7006c1fd416b803605aa467c01b27f1233600d953a9187006c9c448bd8036540234cc01b0d3122c600d8a8090fb006c43e48a9803657423cdc01b0f35227600d95d69133006ca88487f8036562a43ac01b27c121ae00d942890cf006ca7c485d803651f242cc01b27b9215e00d93c08e7f006c39f485380364fc20d6c01b035904ee00d813a9097006c9c5413d803604f2017c01b005d173600d85cc8c2f202c40387f70ffa185a412c82526f520e631e84591fe65012412c29905364112408cd13221920169bb83da9007072ca77438783c60e1a33ac3c90ce9118e1bc84628fc7192ca7f436f86de242229dc3af0a751f863bb8e0a8f931c0c6b947b783ce5152391c0451aa5100e2018f288b8b2e842e246f98bbe346a36dc4e72c1d19ae0f18a3e8cbb1614433463799b600aa15ec085057917de00d82b90056525a2e4c5d71bd1171631589368b6f0dd461245838d0e1f8a201c24722a50ffe2fb8bda8767077c412438b9f3a4462184c5db0c6d0afe01581ff07160afc18481ff055e24f2184c2630612440215fc20103fe0afca25897c87170ec410081ff057e512c87683bf12690e26a178ff0870f0b841fa437183fa08da1b7c2db00550b5e3c3951e857f0afc01581ff05ae29ca184d1cb053629ca16ac3b106d636d215fc20103fe43b44a982bf0df20f241d2816111dd0afe15f836f070217242db86b505aa0c221b7cd21057d0c2601581fd03fe0c2216ac2d5005608040fe81ff26da0c9488082bb21e50c2691091a30576473216ac02b040207f40ff91c323e20aec8c942bf83fe0abc015891505b60b542e482010b6e17140fe85bf03fe254c49a86f90eea461c70391112366082415f823112660fbc0a18807128257a43608e1512950b56184892b05aa25dc10081ff074a0584480802b04120b6c0fe83c1230d0c261e18308868f00fc6e5430980560c241a3820921da2412184c20103fe0e940b082d507fe00ac499896b121a23cc16d83091acd0d1e0fe83ff040207fc1d386f5074a05848c990f3055e0d1a1a4c51f0aed0d1e0158cdb120a2514477836f0aa60c9420142d5840207f40ff83a7074a1d6487c402b92ae07f40ff8de700550a4e82d8319226100ae149895700561f24242429392ae0d1c14987430e460b5423887c911cd0a4e1a38957052608040fe81ff0e86578ca0e82cd0ec2190c3ad88e70392233c1d688d703fe079c1a488cd05d60ecc8dc9119051e19aa1a4c8d306920dac738434983fe0ebc1574293868e07944ab829306920bcc32e8957068e0a4c1a482f3040207fc8fa838723710d261c281ff05aa1f241a483af055e1b6a1a4d5e30ec2233c4b88e7106e227bc28d899729062762149c957068e0a4c10081fd03fe578ca0e82cd0eb6253c4c342d583fa07fca0e89ca85270794179865d03fe0ebc16a898105260abc49a429383fe0d243db8293054a441a1a4c1ff05220a8c88343478056255c4e387c913ce19242c1820103fa07fc3a195e3059a238c39187610eb602ec0e488cf075a25b44c1820103fa07fc179877f03c647d48dc918b07120e2c1a3834928a11f260fe81ff28391f169fb83d68f8302fc79c472380561f0439188e28f8300ac23d8473138d1de6896913b0632414a391c46f11b91be61db89348db725341d9898685ab08040ff83a5074e07243ad82d486070d9c1c1402b92ae07f40ff87432bc65074166802b0db60c0c36fca29171d1b6e0e087532b010ed65108ee08057255c0fe80272106255c3a195e303fa07fca0e82cd03821d4cac089570e86578c0fe81ff059a02ec3b088cf0a3e07243ad85470055077636283b4805708040ff83ad133e23dc4be88d912ca160c0ab81dd005614644d5402b840207fc1d6897d134a172401584f7026251243e2854510ba230c4d8430383fe0c0c89446c783fe44a47fa46bf88ee1fa2357c93122991a569f9880907d919de7068a288ceb154ca7d466d8b9216dc29195028c4f024c51446179a720d321ffc16d07fd17fe3bd8f388b97325c2378caa8b7b006c07594a1018e53e2231c2f10c1616f2210c421106a212c231874b1d09171e00d90d88b87140ca4945bd83ce11bc324807e8b6b1b9c376876c8aff32445638553191115f626384c1256d158e1e981a68a5b17c42eb82350c2d14062f185d5223d1016021840489fb491483b833b223111a636385fe8817010c07b8405a062103a201c7751f860fba200c3c315b9035606a948e87ff08040ff870f07590fce51d8a0487d7151429f87030af10fa65aa8a9723ca2d6a1f3cf9305e60bc4506435ba15a1f8203fc77f1f9900a60148f6d087e4b2a014c439086e3dd200dc01b07d6263200dc07f0a46006a011c43f2531006e00d865f08fd006e011807f07ce1e2400d838104ba52949b9402380460f9c014807f0806101428d85230a420e044f489d506b650344f189f318120fa48e08ac080470f9c00d807f004616f41f9822b070209721f9c99927ae01fa1f5c3ff08021e4a1f3c3e7122d0d86328836087cf) (ReplayFast.packedGroup 6 0x561c211400f801e09a41ea84230a42075a1c8c6c506d60be474b83f084d3075c2a3875d0eaa12642a684ee83af0ebc2c2858703ae03e40ad89010ece1d542c383751ce2119c337890683af0ebc0ad800f03ae161c1ea8cb90796079c360837511a639c4651846708e250c4534415b801e151c2c2846f18b614bc1c883d5084614ac0ad8269198914ae2c281cd03c6298c05594dc872314bc2c2846f18b60ec41c885871976151c0e281cd0352397c9fd852a84d314bc2c28587197611bc62d83910b1232cc0078547039a0f542118cc72bce31142a7854b0a5209a49fd94dc8a9716143b381d705a230443b18e131be60b8c16d82bb19862d141be80d30b1d09a62a3800f0b0a14bc1ea84230a9e331c1c88587197609a42a5871b1d49153e0e682ab29b9152e7088585136a1dac3b3875d03ae1d541688df10c66304415d86a711ba3752297c58508de316c2a3875d0eaa12642778ad703be056c2a68cc482b70ec42c4858519661b041ba877b18a6056c403446f8b0a0e442c38cbb001e073423784ef15ae0f44aea83c121ea397c295c5291cb911be2c2852b18220e442c38cbb001e151c0e281cd079e32640d48a6327f60b842378e128a57003c3ae81cd075609acaea84ee87231614862852f18b61624659800f03ae14ac1d8854b198a1b043bd815b100e231c1f88ad703c62f24531415b8b0a161c65d815b0dfa32740eb857b0ffa21ec1c886490ca2098466194b71821152e862852b0b0a14bc62d85470eba1d542c485870a96331c2a7873910b64d922a7c585001e43142978c5b0a56152c66385470eba1d541ea84990a9b1ab439a454b8b0a161c65d858919660eeca328c448a5f003c3ae81cd07520f441e784ee8a57074c2c2876306d20d8c1b58c4488df14a4708407980f23532215ca690a962982007d021001d0f2eae08ccc83c3161441684811b5906065a5854b168501e60a78d9a801f161c007807902e2240424c8181120e10ac2a68cbd0c9207842c38521197e3e144368869109e20d45be8c6a8303044c2c28bbb079616142c38cbb02b2330c5dd860503be203c3df800b030106d61928d9a80f3003c03c81b50246108e2c28587025304a465d8cc70a9e32a20dac079001e048c2a381b50eba1d5439d83af08462ed465585cb0a5d108e2c38549197a326c5dc82eb08de1f7a0dac585198616145dd82eb0b0e32ec2c48cb302463c540da8ca8825304a42aa8549198104a6657854b194d01e62c2858712022b5c5528ad9120e161456b82eb0251003e2a381c5039a161c00781a51202108c48380790eba13bc3aa85470e6a10ac27784990d2e1ab43b98ada80f3151c0e681c5001e069421185871202241c03c858502f611fc69f442380f2151c0e681c5001e06942c28ad702f6330c6a38423000513be2c2858709b311346638cbb0aa62b5a226c52b15ba152c56a40798a8e07340e2800f034a24042c2858700f2003c6918585177638e46c1400f8b0a11346c18d4d001e13645dd400f889a1d743aa854709de1cd42c393fb1ae2163465e8529001e35da03cc90700f116363ae87550a8e1cd46a686971b0616242c384d9176e2ecc5dc846f0a921dcc5da86ad177d13be2268d830b0a161ca1180f1122218d4651846f00f11136226800f218a13ba297c2eb0fbd14ae2a68559198111362c393fb0a8e1d743aa85850b1215ec38c844d122a3a8c29787350e761ab41d78dab0b1a32cc5dd8c9d1976330c662828f0a561ddc32486c1064637c44608e2f0ffe0e4c9ef8c5a8b1b24542c393fb0eba1d542a387191d4614bc39d87351b560ebc35686970b1223ac2c6959706ea245c273829b0dc213ec3318cb491d7161c9fd85891c220a6c4758773176d14be2c393fb0b0a03c4a1189110c6a328c237852e922b1c6422685850b0e14a465e8cbb19362ee42378915198218d423f8eac922b16142c38cbb0b1232c42a3875d0eaa1cd434b86ad0ee632fa226c5470eba1d5475a844d0e6a1a5c3568db10b0a0cbc48a8bbb122f16245db8bb3177a2efc0f3846f1c0511362c2858701e2508c4888635194611bc22649119772152c5e047198b0e24444858eb50e323ad42a3875d0eaa1cd475c871b099232ba38cc587121636c448b84c70e3239d248bcbb5122b0a6c70949118b0e4fec74e84bd176a32ac1758e10921f3ae419d8db0921714a425e8ca6921313bc6c38d4d064a3572277c4ef1c820c8c6e0490788de2b642a68cbc8933161c24c89039206155c536490395aa152456849018b0a161c64d8c9d0a9a2b3a47fc2e3155d23f6009964291f7174c2eb8dc08933161456b85851c9e32a2215c499085523e620b841500264efa47bc0bf0ca20b8416048f58abe3f6a479c86b11a123be36292ae91db0edc731482398460cec41148eb977e0bac66448e981ee130424f48e7a7b2302246cc7751a5d20be10081fd06f651ea36fc4330f251b1e907910f064a47ba33bc3711229006600c88d9133e11b44c546279b2a4e54b094027a10241ac19290468033189c01380190cee02bc36f46278d8e236415f83d5137e00ac15f83af0eea189c69746c78d8e24f203ac1cb038601d2031c063105d239604b88e385d235023a2c8cd034918c6048863104f5158e0b0856281bf037c3a2952f0f61238622e862d0e75237e0f494630345237610380d328ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6d4115487b88ca02ca43ac315016d21b63c2867090b7233404c4811820600ba3b8c7711021216619783332245214e1979118908f448c9bc92588ed71dac50d481797ea2fcc92147e59fca56b488e47078e0e14f23dfc61f27611e7e197833322e11e461588399056d1dae3c8876b17491e464a8846d17891dc619d8b708edb2a1491b4767925e1d9a3b5c47117550d865818af315ee2bec57f836115e11d9eade920c8ec7041c04c475d807a02723aac2a70c3e115a39fc61f23b10e2e85e838a8e7328bc16d8a088e4b0cec852471d86420c3a362c6c50e3a40bc14691d68e3b0a3c1538ff68e3318b422e45438e0e150a386c3a304fd05a60b4802e8df70cd419b90808def0ecc1ef46e18dc20cbc18b90888dc34254191925c8daf0ca418b91f08d8b3f7c8b1829522091a8e23b81b681d32274074400f83d6032400780e68d2b0704a82469187c604dc04c43a796a20e9a345c1eb06291a167bc80d925c11a060f780c9013119f671a88db209505e60bc867d165a2cd233ec47508d62d3a330c06100ba026232dc10f0d2637d231ac67d11d118462ef94aa8c0b09442f88d9c8beb0ff40c3809889e313c4afc45cb8406447a2dac36b19bd16362c685b521be131485945b5897212ec85d458d948643922c4c08d0131161e5d1915f18dd1616891925704963d4a2a0c45b08b218b42a0457b81ca0932163c2c717b115ce92a854fa45a11147a84063a01e401c2228ed48007000c031454d800617d22a5c0030b6914ae001941089f3000c878449d80061272272c00324b5138600192b889b7000c6d944cd800622d2250c0030cb5127e0018a448923000c36b446f8006230a232c003178d117e001868a889f000c342442380064ab220cc0032109103e001935c87fb000c4d143cb80061e7a1d9c003108d0c860018690862b000cad3424d800621d2084c003021107de00193da83eb000c9dc41e1800622e20ecc00310b106d600194568257000c39f41158006214a07fc0030e19030600180fe8137000c3b640998006076204ac3690fca0934827407983be0f0434a83b2801f000c05380a1109602ac0f483e50192076495c88cd042a3a1a005c00300c610c2003c7cf0f2e57b2002c5bb0d71000e005814f062a01e41d7800f000e11bc06080951b82353426180990da6000c47d809b1b5a00146d184e100d10016002800f000e133421b88170f2e2624308409b800a03dc26183cb087604546d184cd102a206c40b883f11261e5c250849f0d46184427c809a822b003c00384e121ce31d422f8daa81371dc437b800f0af61984331872481330c5423780951a9a370426180c1083e026400780070b0a1d8c76884e10a56368c67b85df00ae10e4207881f0f4e01bc06881e0812b025419d809a812b030420f8099062a003c00385850ec6361c020809509c2000c47d8ed10da6106412593a2812b0c546c3804108de03dc0fa80c1083e0ff404c8079001e001c190946d0bc610642328057081e20543c881151fb238b414080d1012a38ac6a44115862a06d2060c099062a1624095844f29260454001809b083208cc00288fb06760104060832128da220c2228d9d1c3d04ae18a846f07fa003c00385891b820f2c6d3812b1a9a130c0018cf711f607dc40a88831b461a0427085af0df507de00281f710ee108c6de444f862a35b419d8e9888330c5468f833b19e50c8618a8e83067635a218ac4db00f1034e1538a3680f301e4007800709c601e489c800a80f301e46e08e67066a034a0dac2431c3d034e0698d8680f301e40da41bb806e01541198072836b367c19d849081a7053c0054079866e0ce403c4099801e001c2458099037611ba005c31501a6394c0da8e21001e001c6cd833b1ac2002c0818d3509ca57e20e9c02504f9034e18a81b51c42003c00381d30b121d8c344800301a6081c1b287db061a0c3c00f844f1b361ccc1c982351bd60c842d785e5086639147288e47051e10dc51b43218d12003c00384e30d7506d60da831f063a0c846e0800f000e16142c3809b001613c438e8d26836b0c540da83270832390c733800f000e138c89c4419836a106418a83271ca6136e00780070e66386220cc1b502260bdc0078419000d06d617b8315001e001c24881b51ac210666af8908836b003c0038419062a053c0da8e5280f30c5403c44919aca0c540a78e4288cb347c74184391d310c5600780070b0a161c18a84db092237041968d9f033e1192248c31509b60cc41948e67001e001c0cf8490862b034c1b481d30ec6081c1b2831506d2113c007800709b61ccc04c85850b0e138c2b9809b02e2068419783191a4e36c46cb803b0d121aec18685e51b7a0e4c6d18d8f098214be14a8cd089b7136c6e083331a99136e19783311b0d0c561b4876303a6081c1b28755062a1bcc007800709ca51fa18ac369001e001c3ed841909b6365c18a8d9e8a5714ac021803919e514ae6b480351a0d13be1478d94889f113c2778d6106523592277c32f066a390a227cd9b089e353224cc29b04864f22237c5870b122424774890f1aed0f2e33e867f079636c2211c61f0c4236ac87a8d8e879743146cb42698c12183454e41d78a420e0a0e6c5d5008610420e2c1e70d82234a0adc5550a922f8a007c15b0eba003c3aa85470e75056e007815b0a8e07140e68587089a) (ReplayFast.packedGroup 6 0xa0403095a901da0f5a1bec6710f0a0f7a076c605049a0184140825904be1bdc1ac837d07be03b41d946f7845628ac2fd86f6926b10642d794b09263000c219492f889e1ae42d786d084471984111491b893611940b74605849a1812488c1eb0349236e51085ab009216c49c748b5836a10623fccd19061d19e63618df8899f1cac48d429d85f6070414e449b81ca038c04c42d385f6374c6d281eb053b32542dc8418849b0b4c14e892f29920934169941d05a624421cbc759072e0d8a14cc2990827236c76d84450ff10f76001842e85cf15e42ba84cf18110b4e49794a505a61e34999429b9a660a6c33c42d385a624bca52878500c20a040648da507bd0b4e49794a50f0a1d441f2806105020f7416981370d021a3c0f4869107b20b1420942d38502018449794a50f0a0f74042878d0ce6119c32b829d075e0b9c24d893105a608dc34a88b5141d24c61408061010a24bca52878507ba0b9c14e8930916b0da473842e7a94a1e143c68789053a0ae40158061239e245445a8049121e30fc1738933967644bc59a493186ee4e1c487824c925f0a745c54915857200ac0c680a711690a868a0891521350a6e14c843f264a0a6c7ef429985320a846998e9b0cf1236e8139029087e3b6214ec29d294a236c3c6892d8ce65324240492b898e1632494c58d099651d2493c5c104f9248e222843f25da4bd425d92ee91b70a74739828100c20964162825f07ca236c1ec491f88be13d230cc01b0c312476084944892371cc404d43dd873206341ee49199232131c26492a492334a7c26592ba922f131484b4901920242dc77f8439217d24064808445086e3bd2480cef3087e42ba189c27d0b820c4a316c62d01350a76480829c922b0c8c93049118bfa2882487c9390536156a480c90104be0a041c080ec92030184a67825f01920ae401583e50502003c46d83d684eb0ae401582c504ea2402484c8011e1611143d749078da2026a475c09b075a0c8436848e987320f5a46dc39909991bae37586f10135233e12887fa916b0f9442586809103070c0ea80ee8fab022406746af8eae1da4338413d827a21222adcdd71cd63e1c21b8f948a5b00e42ea8dda85d73c4c175855b1e690bae21b84391e6d05360a3814d013100a6014890925850ba68b3901c853f374c6e4429d85d20baa14bc6192a550a262fd9408850b1e14338807101da2174352861883eb1e0c39b40618502018414e828503ea0a2414b829f06ee14b214bc28100c20a7414281f506ee3f4c144c1f505d22942126c2e7120d07d614e806105120a0406481f505a601c4a58824d052e0a7c296c8eb22890a5e126829d05020a2406481f505a601c4a5880611fa5093614481f52916096486341f5853a07d414480c9050a021403083e5057e0a0412687d5053e1aba126c28105120f9414e81f501920a1414b824d0a5a473c068806111023c3c8a69147006a49fc8a5488185020a241f2829d03ea03241428297049a14b48e7865f01a2018414f8f1f22c600d444042298452233409d8098910345fc1288ddb0b9e52c48154297853a07d414480c9050a021403083e505020a5c44086af9e1e039415f914b11d610fc8a2914700921aba440c297053a07d414480c9050a021403083e5057e0a0414f87d59e3e03948bf8fd3087e01248b186af816e524c03288ce852f018414b914d229619946374297853a0a241428281218e1abc05382968d5f021415f800f016d07d60fa86af0ce609647bf41f58ce607d403087d51f7107d614281f505111f563ea829f11d2452a3eacf1f22de111c8bf4763839207040d342dd85ba1d8c788844722b11d8e22084431e391abe73282888c4b06640c78098850b018414286ae849b0394126452d80c2416c14f904a85d70bac53242ed8f3e414a14ec06105390b6621f8dda852f0bac1e28ac8850729f4533406185360a5c14c902305120ae414092e500c2468414180c905a601c407686d305b24e44440852d11b622d216cc20f1eed0a0e14b829b25ca0a0c8e5829920460a0416c837711b64b3216cc29b052e01848d0828925ca0a0c8e5829920460ae41408377259a3ddc16c82ed0c490186030829b052e0a0c8e582890532408c14082c507ca07d40728763049b011c1264763a1561f541978323252a49a41a88689061a0c3c1cf8762849b15ec30d866083eb0b14a50406185360a5c140829920460a0c8e58289058a0f9405a8d31121e02140fa819100c20932487d0ab0faa0cbc1919295025a49a2484d2d5088a3dba483c2e914111c9639292e09203212c27048dd808a175c68e95ec91730124059460585d645921bbc0491bb10a261df88dd053a0a048a68289220216ac2d8914b0ba23c3c1bb80d12962451401c845111d649fc30291470bfa43ca1bbc8dd053a0a048a68289220216ac2d8837711d622e247dc22b08320584ad44285850a0a7c885450b8a1610ba3fdc5d50ff523ae8a584451e1d23a68a484471e1d0b6602a85f104a200e42ea82d891bb0a5c14d92e51f1a23747bb82810506472c2d585b129624b3422280370bae573406890372836197c12c85fd1bb64b5a46ecf8d05360a0c14b828123964b942d585b129624b341bb88db888a3dda461c37b2c3d1f5e1ab8227062a56a216cc7d70c2a0b6472d48c186a2587a45cd4b1228922d6a5892cc9127)) (q (ReplayFast.packedGroup 6 0x11f42fe813d07020dec254878503de0b0c5d192f31af2224c45a8ee11ba657743d044a98af62f9c5c68be90ef61b0c1e184a89307081c1618aa10cc11dc612c813c8af752ec5e0413d827a000457c443582261dc2201ce6d03de198434082268733100c744910e84eb081c16181ef154210d209ec96506d208dc10382c303fa07bc000899d026e0d644c194c927ce032410e868129e652844c98399027a15ec233824d009252943c28275134724e448083350051260e11b899d06a20da41168001219619cc233847d130650840a786db12723b8448089a1848a090c8d3498397562dbc16d81b684eb25e45d88983076e029c13a8b94933f06dc5d5499d845a0e0c4b28237045a0dfca95899b8cae3c8a22cc379177d023e047845881af2e2406b8b748f43004c3308b7b0f421cf24ccc661044d265605080a7005d1c96392914892eb25d45e8499381ce026405388cc8d170f7c34583d88a6b14d42b74983930625e24c8cb8d04122de24c7c3c11545263623381b693171c14a3749898eb61cea4c3caa717d1261621d8f9693072ec41e48aa293030f0c1e08aac848f26044c1914b048e3dd24c1c24904a63c3a4c0d293226a092c7ae497f8996130c96343ef8ef60fba3e2c7df177508ee3e283de84630b0c4bf823b046233d24bfc2c31a0608cc6cc463982a6235c31c497d8fbe2eaa4bdd5d909620a620dac2c3036925de424897692f339c45d54977a1961b342164975a8d22ed24b9c16b0a7d25c61f1813b005e0264085836692df0c3c63b496d8fbe32a24b5c8431261240e4818cbb1952154456b4969952a259e2ab8b3e92cb0254a594963846e25867708b2a90fb010c7db46998d3200bc084887c92bb0f8404c4001800219ca4adc51b15c5256602383fc928f3a444a3844708864a824a3cf5f08823d9a3ebc0450be21f5a409c28f054e3fea3ebc2350ff51ece27386b68d6716bc2dd86b28b4701847ce44358d0252ba1abc061128d0bfe21a82fe84f318bc13c42d9a546406414a91c6854b18bc04d42a38546407a05bc2a5054e405a000c0b708fa0b643c480010b4653244ac86710caa038c07283e308ce0184140895114e62a0c547895b0eda10fc4aa8237102607f43eb90ff06ae0f5c00e87b292ab1f7c59a4885836e2cd22d1c2d90f120a044aa8085294a28cc338400185b21e2436980b700c20a0432f80d112b2039435794a50ce219549978f2312a22a3c539823712b61db421f85a3110a1e94000495b907a35ac005495992aa3fd24abc5e5271d255616c8789050219c432991da92a73f9c14a9108929f29bca8a493f8fbe2d12285c0030a1602621e5c5fd085a212436643a7a98e31b21bed21d1e82111490842d985b22544a64806114e60f2c07180e5016e0a041d38691026e1e840c6801307ae0df487f953919cd0e9e0308a7305020e0c1d3834f21ee47a216cc6af29360f2c07180e5016e0184140865f01a204f416c869107320efc4a74399873224fc2f542d987062c8c887920d1e7e480c90594b30bba0b624a3c947245925460308f2e827b02140ff80e301ca473c09e827b002616e4218494fa22248747a0824b12a121d6888921d04963d021e5c0b70502070c6e98ae711663fd40ff88750b7216c42e0862b07f60df4a4d87851b4a0f2c1ec80c9044e0e4c1b38237070647a43b348759fea0a048ed452d82fe33f42228e16827b0214afb813d10e903b6837833b244102de12c894f01da0afc068865f045a0184140867314e6038c07285fd010a318c33889510a5a52c402485b1016e16ac2f58215062a4dbc083802e8a5b01847708953223e3c2488a852d2225254e0308ee1054a48b47a8925511ba48da4a8d111243a3d0490985d705b300dc16c494f81da22ca4a5d11f222a10dc889428b80c237941458d9087130184525838905460a4487e438980c20e22459c0611166444480282a7243d25166478c3b14b22b1a07dcc451966304407d8c9c81db07bc4a280ed0502097c12c837b0ce6532407183a7a5e6252c3a9878506fa0f6418a8d37074d252e10382c3112635ac45a494998d63004636882b18a915fe226857e928f0184544434f80c20d3a4a2c0ed1fe9250e2ea85d1245923ee021904681db07fc14080ed0cae003c1be40ed850207bc0768d890b5657dc2dc839911f60dec4a0c41904b123eeafb83930b5616e46c481ef29360974a7888fa81db07bc1408ae70b8a03b41be41c598d231cc63881c518d924fe0f083d88f3f06dc63642ed85da1e7c19890d6927b023475349378a2a1b4448fc44f123d243e0a7825491b7023413e47b383d6063405383cb04511bde9e28b228c6f020c0a6461b8f6620047858ec90f66200421c8f0a8c0b126c169c0470c350a6e2d5838a85331c3c7f4424d88ca02da030c061049a50b2143c45f289101c60a8814f0349018603880611b4a09341408287192a16e45c880ed0536506a076c28104b2097c1bd82d280c3093430280710142029c030818d0ce61abc24d8299050218dca0d80ed027a236a14cc25903fa212a076c24d050218dca0d813d121d01c6302824d00c20a04076837d00e2194c37b8a8b04f6005400e938f107a0a64a0d46f785020184302837d049a4cbcad4883d1442506a0e1c1c303aa039a076c06105021bdc1eb8605050201841be8653049a0a1c6c580ec8def) (q (ReplayFast.packedGroup 6 0x53c40a78467015652e429d83691ce250844904001827a076415594c901f604dc339846701ca11f4000865f293653c41b383690bfa12a40a794212bba3b8449c89011342263a09dc36327a604ea0eccdd301f60f8c573868101ca11f4a4d92f329e20d9c20185fd0b5e16ec0ec86b501d618762338369029e4b9c254415586ea0dcc5a440e581f60f8c09e820102aa19cc30e80a90146038c072813b06fe520429085f48c3b05543c48201116e11f407d83e31ba6100c70a45398562395c13f4395956e0b6c31141558ce603ec09b83e3027a0e54339846701f604dc100847d07c604f429c8093015602a4051849b02aa042c0b79401062216ec2e085b327da1c1c2a3861d06d20d44a45823704fe0abc1d78e7116c22ad454c461d9cb2520229cd49b01f604dc23e83e3027a000432f85390c3a16e42d885c11ba653cc2018b9116e608dc00b938f165624e420984570ab50e5672b849b072a0e7c157453983de0ac4a7991ed0a711a9e25e892b26091a4e00e82268ccf091495945ad8d2616b4a004537a7a622f223ed4e901f507161b5882681ff00a40e240fb81fe03ec12f40ff88fa2c8c23e80ff0f0a03eca5286710ca619547918619047a14da2abc3d104fd11f607f878501f619cca5286710d5e119c791847d0aae038c072813d0152028c42585c7018217d4433851515c62ff223ec13d0ce6119c15b83af03d603fc3c294a50ce23c8c07d823c87fb042c04c43cd98a20f3204ec09d2a624eea0f5ce71168903fe42880ff027a02ac23e416582ca126a07fc667057e07ac428813d0152028c05583e101f61e24339949b116e039407186f301fe1a9c1fe85c68ccf03ec33989650cce0ebc591899d1689199e0f5885101f604f44b2867301c60394a4d83e10f121bcc33880ff0caa199c29b890c8ccf21440f5867301c604f407287890ce21954a4d80fb01fe1bcc23383af07c224347388666921b02a405186a709b6171a428c13d056e07ac09e83cf293603ac23380fb12ca0ac431e847d0f121bcc173869729b62a545a28b4b10a22d0a2dbc2bf1139155e15f93ab0ccd14de1b5890c83d703ec09e800101a207ac29b80ab07b62c8c4b287c9158644d49498f5d0bae289c9449387232e39ec212453781d6119c0f580fb027a0adc4b283af0a6d14e6062827e8a6f2c8c73887c888fb03ec4b2829f96463cca0f5c13d0f1219c4a52865303d602ac68283db055d07ae3c48671294a04f415b83db03d6155a07dcddf01f5059e36085b681f704f407d878508fa02ac0b383e107a214e4382873b0292138c2b8816d093619ca0b3c13d01f60a7c23e80ab0f0a059c33986af29364bcc33894a5070239f429b491b87820ec455f453781c613340a480e504b217f4449801f123614dc36d8ee118d911f607d829f0f0a19c4a5281ef13250a7e07d878502ce19cca52847c844b077c6138c190d822c7a07dcddf02ce04f407d80ab134e08941c089b10ce6038c35784cd029e02a405182af04b217f44d986572972085414f879b2bba042c97349b3936226ccaee94b10b6209fc1cf92e69367268c4d849ad936624024d3c0fb044a04f412c85fd055608b433980e30d5e02ac0b380010cbe053c1c084cd07b60e544d8898f2bba4b9a4c7d02b0ab624e41758901235e1f44445964488fb0e0c23389a6844b11f407d813d0156059c1c182bf0f1222dca5289ab168a0894793447d81f619cc07192f30d5e04f40558167099a11f41c147c996422d8c5b0836d164d11f6377851b0dd631b41ed8ae3072a508214fc3cd005231b207dc0fb08fa03aa07dc167027a07bc0a794f323da03ac6e980c508ce26b414f82b30c7a263c4da8c6d01f60e0428a86b70f91263e4c782e72a4126d65a28ad718220b6c06a49b1992230ec6478ac70d86077c46949ad935a26c41ed813d1ba6070c0f791ed02ce0ac41c9838104b217f420c85af0b761ad4a108c6c936326b409e83cf027a53cc0628dd3038607bc8f682b104fe16e44a049ad81d6119c0f791ed02ce269c1c147c98af21f2466349a78a36269a4d5c3c307822baa4d3c0fb18d924866488ac724d62b1ca8d8c568edf1dbc34e86dc8f9332a46958ad68ccf07f411b892082cf0da43338167070219cc2338785294a19c40c181b68a6f16443e485371da1059e4d68667134e19cc0718467029e0e0409e80ab06d20abc35784cd02ce26741cf853b0d2e1adc28a8aef07860f043b98ae482cf26b433389a70ce604f40a782af08ce0e041b48259027a18f405582bf136208544338167135526ce19a8938936334142e08d09061a14ec73849ad934e0adc09e49ab9586398a4d3c3af06d22696339899d88ce39c24c9cdd312d30ffc12c41678a8e11340b3855492b72b6c66687bd18bd24a6046827e8d3351d449493010b1915562c585548ccf0e0c33b867308ce1e240f78369027a22dc33886af294a089411b8149029e1bbc290895b17fa26744b4899301c6028c054950b0cce1a624cec13d015645442ab4993827a0adc1d78fb0931f4cc42ba4557827a2b9c7e2455580da15542ab8adc8ee3090c8bc44a98f3e2cac16d8c00827b12a412f813c852f34843c286af293622dc14b81e1003515ee42e809a895300041b48771040e19cc233847d027a0e041bd84a90f0a52942bd47a1931e25e22bdc00106d21dc4103867308ce) (ReplayFast.packedGroup 6 0x97461f825d07322caa1e3d49b27890f161e28986812f298c04b8ad6878b0f1c1e28aea8aab15549ad8cc68ff716643fd4ad5a9361bda568c6af02992afe51e8670956f07a4a318a9d03492ad6044814c9567163459f4aaf83e24e02556c00301322aae044802e95532efc50d8bb703e62ed2553cc6714a231c40f98c68953b02b40528a979096514a2c4c0890b112a467f087c48923005c71e42ad82061242016c42d085e16e46b14023804600b415641dd94d229745278a4114be077453048f180c223c224ec5050939239605e88e4919f11144674a8f80024cca1d9c61907652a2e394854a8c33000400c86530caa1862544c3bf161126eea20856e911f197c94992871eba1114447491f836e2c0a48cca95012e282a48bc62927d1144e289891f2ae1024604889ba8e733cfc801873923610ba648c9091122e4272152cd89054a17aa011d2a100463d7a16cc2e905b22a2414a92bd088a3da2544d1c9088a3cc23fdc0010cbe251c3fd4a83a75e10323fdca8314162a243fd80d91ebe3a7c79247fb9dae406401c87fb1fd92a267b380d920391fee2f8901d0ff64062542d2bf233a08fc7b54a839d264acc94d91991d3e406a540d5a51c524c2a539d43b1c52023a447d2931eba4a1c8cb80391d19129e253888e8c2b2bf45ad8b55141a47445a642a381fa2d52106c3b1164903ee1cc80010cbe03ec5858b1924023cfc8c2920b041a0a8c01c8055288a18524b3c6a90d621732311ca9716aa259c31140fb81f629ca16fc2df2401117e22f84ac9343195c4d04a73a3a62822537c657117929b61b98375167129669438a372269292e3068bea80233b540088f4a948f06d44cc450d8a1a2472522c19d01690d962fe83649487041c18742d595e60b5457a4a3f86d62c7251dd17312a9235e0cd82bf11ad28d62428816945f00042404a21a6d617e65108a2f24410d968db842d109217e41b2454d813615343684a0f803a05bc330406f807201ba151c5d50bb64af205bc0b7141e0a8c8a042a9873e05ba05bca0f016e0aa2519c5e52c1528be1989110945b041c1884a21a6d647fa507d017226a0a9c94a457989c615e2502c3b10786318210fc6c910d6087a4facc7307922b124f9d5b716c127c69328323214927be19b8fa293db3ffc7fe49eb82d6023a10fc21f022919f61e18cae8a7714ec33e440187821002423c9812295071e0e3884680570184015494d80022f841838e76920b065c0c680988d4f16bca5443fda0ee0ce4922424f849e411a16fcfd9221d00ae015890505be2532083c10707f91a6670493a11425163634c858d09921a9a4f4caf7175e182c5d649e7a13244fc191925e843f087c23449e59cde0ac24f1c061048a3f624f0d071097241e24efc3c90fbd257660d86890217042c083895d0619187642c861c934f269c7308b470c122d224eec62908b9276619a89d893b73fd41c988b293b30c8c8f8499da2223f6490846f38f061bca3cecef70f3a26724ebc6890d752756887906d064647ba316cc0f089d18a6314862c93a7188487e49d196aa2d5c23d8a0c90b321648238331210126de76989b6849f0ce48914241849e09048b6485390a641da4e7c9fd0962009a21ac435223d03b60769110939b1aac08a46678cce44ea4e5d0770676491221ad07d0676495a013c435004d271602289c48f3b3bdc3ce84c7269526ee84189ba93930c1ca6742db85b60bc454849ad808a26b24e3cc211e1921f601f887c938b00f40208fc09387058449449c1a0ee132492249bf977a43045dd49bb85ea5104b1849b9a89227f24dbca2d18d926d659582f118dd26ce900906d098248221b7c74306dd26c60308b6f1aaa2bda134c26915da183c54d49ad807e3f524d3cb2b18e2182c63749a1ab1a1e6a16dca9105b62aca4ced30d09924c1a4c9c7110369263e8fa9245064e41da4c0c981066a0c748454981a4ce0c8c854492ba0fa447c19191f892430184740491583f24e5cb0947bd8f7a2e5a423c1bf0345209641288468edb01843b648e5878a2392486c13716e5102e260840a88df07a423748f580c22a3a46ac3bf130123460508914853b0b1414e44ef8bba13ba299c77b0a65037622380dc917b578c46848b780c235e2137c5b104dd225e23588968a5f00fc297485780c229ca428c74310ad1a061f28680904f1e1c47a472380c21c8a3a1c743003106d610381b48b930cec2e447398c42534222bc2a708ad1c1e2b393b489f7079c27d461da0da443c19d920e860f0184183420984121f2a254cbc3168911f657c8bbb14362ecc238844d85de06da201cebf22550f36889922d054e401a1cac061208e41fc1538fba85db41c4889832323e503fe51a80fe83b348bc889833b20e104f617692b481ff28341708b1081f70bbc39c40019bbe0002072c9fd18cd000607d80e528ca04f407f87850002076407d83e3026e19cc24d80e529364bcca52867106ce0784a37873b1ab2138c1578ed111aa24a207fc67301f604dc072949b06ce17f4a78814f06d24bcc00081d908ce04f4055847d055e18f420186b72bba138c28a84d301fe14f41e68395135a31b21cac44d135a0e5449943cd827a076407d80e5293653c41b480ab29720f32201c67301f604dc072949b06ce17f4a78847d0c3a04f40ec867300020abc13080fb026e0394a4d83670bfa)))) (q (q (ReplayFast.packedGroup 6 0x188a470ca6305c23042333c4bd253905b6387816d036a2382124cfd91839090612482410ccd092692091190492481a3b8c7711f5915662ac8a68950306d41154a73a232485c19a9076813f01ec5d0809e885710ac53144bfa48e12fc9294a59848a094477247d5858a1f52421cef12152092c82547fb90861fea467c24714b10f3603083cc886f10dc46749978c7a2a022b2c63d14e5129e2b284a6853b072414e426f8e8609ba49bc62b183d20461008810925f0064000899691d71d4449b48e187c223aa114c1fd045123763a8892e84eb39b413a48cf849623722fac0470be921de04388e08c8f00e446746458c8a191c43b48958eee2252447c88f0b66513a611cfc9207e130c81c4c219c362ef25efcbdf2321307e1648c9498330dec9c0412b840e0b0c0954bf5836e33aa5f9c48526c604f23ebc7d71f4d019e10d806697d7041c185417789ee05da5f3c43f262d1a163429024961f0cec7844a7994d20bcc6654a6b961e132425d90ce9383270491f446b94f211ac5354be39dd641f421f907297bf417c19d90ee97b72c3c99b84c321a12f26923907b0986494a587d0d7267612f499f488f9dda058c58741779e92446491881772481221e6fa85bb1cd1174e447888722ba174c8ac4bc794a20bcc63748338baa20ca5e2cbc520ee48f42609224978b4894833911897870f841854b37966e2f925d2d07d24ae0c9c8fc4ba1a84a507a231cc6d18de31c4595846318c92e5691c93b71ea505961f0816497231e1c7ed4b8f90a2587a5c6c33b12012e2e21b8f5696fb3e2c7cc84371ef92a7696792d908723de24f7c9ef08872a7422084431f652dee9c680cd085d2dde85890d3088a3be25bad339249d214642885fd0b5e388a588cb1122392dce271814f08f9239e473830c96e3485c9228337223127c64f88335063a42225b3c23706a22d8e795802696af092c88c4b558bee0b325a8c251048a3c6a5a7c85121952d3662d836d198d15465628c670aa231aa5a1c21d07052d062cc858c96771c1458c4b39a44e48bc25d9228966f18f4a134a0994120bbc1788a56965b4c84590c4bd26a52c7e01c80431dc9282650482f3166d2c761a88d3a863f0c7c4ec910c963718b435c48c391860962513cfd925de289c7c14b1984b20dec44949118fda2442588cfd924512c3ea278eed0b76150a585c503096121462fe885126ae0b32584c21304b115fe2bf89b287fb0ff490b4b07839207040d14aed840e0b0a56acf17223249041258f4895a317dc1684abfa23a493c1258f4c92ef2274a7943a187c610b44bb8423109210bc2dd805f07410d4e1a983550742200c04c4ab79f6608cc8d64aad849608d47964a9d9f12111c9864a89863e414a542ca09166e11ec59a4a83a1623f6482949efa6824bfc2228fa493674be47ec916a93271b0c6a541b383660e0a324c64b0c922c3a45fc64b117d263623e8337066a49ea0cac195031602624c3c5f11d950e8604c83a11459223e44385e10bae4c3243dc993044d2136ada8b6690874d2498184bb26191fee9a59307097e4d123ebcfab1f0212ec7c447c9995e0edc62c46f783d21bda39cc1630a7d1c960db8b548def06aca1c8d448d1b3c848c0823f21f5042e085830e88fb1c944f791710672414a22cc459160d06460c8887a833306640c784f8878f2a0c31d4391953a237a05bc0b705b3148c54742a3a10e522486d84bf216d0a7e819915525ea10fc9864285885e008a05bc25d15aa02da07dd2f328dd02de05b82a301f61e5411e825d01f60a14091865f053d0a8e07d82850236000400c8121016e0294017819b030e067409181e9290e1abc0018023078d0a7e35b8b69254a4afc8ce8f6b228611143eb4285873202dc07d800100322a7446f83d5075e2adc2a381e92702454412e8e630ff61f2205bc2d901f60a7c15183910242046c0008019050a07a405b818907a6197c5688e01028e17dc2508edf241a1ce490040b7853e1e14a4280fb053e0a8c1c8800100320a142b5823d04b602dc339898d16050e463c2819d03365212151c29f01f607a4a3186952c02210c15181a50ad615b429242a381f607a49c08987000203ecb0081e928c61a544219381053e1e1411e825b05460ebc1e98abf238221345a08a0b16862c9458d81e30dfa0e42151c0fb053e1e1412d823d00020064b0081e928c61a54421828528be4fac2a3856b0ada0a8c24f89b285b3097456a429f84ba2b5407d868d0242046c14f81e9000200640118147111e1bdc0c483d907c22ab400182d9085e146412d847c911f03ec3468123023613cc37bc25d047a2a24447469986ea0dac627468d81f607a49c089870d2a0a7c000825b0d323b7a14fcae501f60a7c09183c78d6e1a8454292c1254a4afc8ce8f6b0ba200e402a8eba853f000407d81e928c6580434a8843047a096c59840fb853e03ec1e3825d16122bb428c81f10a3e2c2c37b83d1164651ec9e2868d27012c2e011842f10924ffc0a94aed81f609745178aec961303ec12e8b0915db251c3c9836516450f1e1e3898715d92c2600095de95db000400c829f050a3b7c07d4ae586ea31c207dc0fb04ba29b24c3c25d16451bdea9a86f681f7097414f8785293652949e280fa853f09741e38b23130e0f1c12e800107323b7c011829f0a3210bc5718013003e22f42014987878e) (ReplayFast.packedGroup 6 0x89c0028855106d0c068158300907b10bcb0784150b5e16c41138c95046e3fd44f8482f83de039c06481c301d620bc64a89370b721704317825f06f624d428c859d120d20be49a825f03de039c28c837b105d20de7cf8564905f02ec0008ff5170a2e8c5de8bb3106e2eda152c2a510050e8e396872710050a961d182a48cf32e9c5c18baf154619e45d8482395262cbc03c8b328f47320c2c392e88ef3208c9429183064643aa1fcc3f90e491dce08482868e9b07f4032802e86732ff419c468b96be523454d458191ba026a1b1c363061d15966338c971956329444b8cac82d34a7c2be90968183051c0ff80c1029a05a42504545840e0b0c9c0946308310c061808af6873f46dc70a8524850f24746078286800b16bc002439d87be0f5c1ce873486270234083839f06251016046839f124e28b213bc5d3121227a2124d55508b903e6083877881e702ac0d089050d161d5c3af873480df03e45a880a1014e048c124858116a2024c07c812319e2147c05580a703de14540b884b7000201bc15f894501de2a8444e8da107ba26dc079856d09c61e4c2e98587080901be0008277029216045a8809301f2048c678851f015607bc28a84b701a20634468849b07ba1e4c4db89b10a0248c49128f4900ae01ba13bc0f90a8a147c091800104ee2a846d089b709c611f213bc0f90a8a0afc00788c302920da42c08b510246147c05580a10002119c07184e104ee215c4d18b6f175a2eac17181b68a8b03e41bd814906d216045a88093024633c428f80ab03de145400083af031a2344482849b07ba26dc12c8793053a0e2c5d5874d0fbd118e4a48ba2867321144b84159a42201bc7a040f981f214840ac83e30b0207bc00085150a3e2fd455083dd08c50b9e4308ee084331e840308219110908960008ee10f260c1c5f080e309360b4447489a28433123c495415981f204dc0f78b5107c611941bd9481105e21fc10c825481f32d4417380a90146056415f80010a3e03e42e3811d08fe16f207cc1d7044a00042c082e7029e0da4290851f0a2a056414084b703de0344116894511024fbc55083dd136e20f44fa87a3289a1c142b293d90a8a2a0c5b98773067205f407c8ac6907b4b147b892df25a2176c76447a39582246c47f81b68c9b3d048c3805524223d04667921c844b08940eb457f8eae546228ed07d088a3baa112c581029e14540ac822487ff20f477042e782b20afc1738125023a22740f780ef05ce053c290851f0a2a0ffc1b8c14f04bd0b9e290851f0a2a0b9c1b89481159a0ffe000846712ca2c8c57c806115310dc60eb82e784be160428f851502b20da4112822d096e00040688259292626dc3d080610a020efc9088f411d92484a112c2592926268a0acc5210a3e056428a83af00020b9c4b2822485cf056412f42df869e0b7a112c179044909262c080012902171c2df8d2106de0dc47f7891282b3053c0ac406f80de00e43d1416d800203440b6864d223905b67ec8a27260d05660eb838103de14542c08b510126290c67882ab096e147c4a294a115420f7400089b715424fbc116828104b21e4c20c83ff150616e42fd8ea902b20f6c3c782e702da15fa0acc9b705020ebc1e884cf29822c744d9824902b214746454a43948607540f78b510a2a07241ee80e30b02000428f836903ae26dc12c8793053a0e2c3d04a4383de251407749e9900230cc78540f18fbe03c23bcca4306c7303c38e435f86be0d8c2fd94ae8dc31b843bc43019272104c18082ea930337744f48adf1495211e4c08ec1108d315e12c81fd12ed31560e18dd307b9118e23f879308c500ae015891296a3147c49ac00108fe03aa366c21d0d9a2d42409c02b0c390aa61f18691020e0aa2112cb23044916060f789350b02147c5fa8acc900b5764402458189d2054a0e2c8130b0210fc3624159838a1f7c0ac4c5189c231440d381cb145931460c6869106192d462168bfc926b053c49a477196a21dc2154c08d0551313e2d9938e926b2514075804911022a840f793ef01de13440a48935045a08dc0fe822326a2227249ac9450a3e139c49a8001188726dc23e493586d200041d78935187726dc0f5493586f607bc075888115424fbc49a8258891f06dc24749458a3e2fd20accc3b128a3214646813102b114e672b963d0a7127c66ee8ea113e130fe5b08b5f07de2036304880c844b39c41124c0380024fbc5f048558002215254cca99036e463259ad34122da0cec8694225844a2cd25fac00108fd123e601848f17e9300e307860b19192a6651d8e71044b2d8454c8b5f0c1208924f9c1b713e5254e0ef807e902736ec4a988131b752ba67d98eff06763c72544c75f0e6d27c699390bf06764582463c9f1225a2a248a44773a5b6434419a916a82b3231c6748ae9185a335c7e781590ee5231e3bd860919122b1c6018c7902b2231c3b9c1df19b1123e3068c8e81f3123c3b980f8986b45ec8718323250103e62c580f8891f123c5694c318a66310a612d25923f60c9c83f427384e60aba4c8c9911605101697e840521a9140628091130bae48aa145c28b1c09307e18e906a961f3bac5878f52983b0c1c2f983e501352f0e34d8fd093b341bc4ec91108e3b2f0c38e4191816a011c0c84529a476494c294924c898b131425c924c943b02f40618a1c974339c45e84623846e)) (q (ReplayFast.packedGroup 6 0x123c4f940f980de05b4a858093029203e43408001021a053c0f78cf10ba6126c0848c4304ef14641ee8793180a000406889a70b9509a625583ea821305b40a480f903de053c049806f2a1633c424d8681000204341b481090a320f743c98c0504d2320c2c28b2a84d30004602806f03de2e4441387870e56208c5238236821305b407c8149093601bca858681000204340a789b702124904869934125f6132c4e3421b980a271c16d8117120105b60f7893501ce03ac2ce80010fda03140e1814901f21a04086814f02ce01bc15b82b10736291c39a82371656000410d904102da34ac426421b8f5e0e4c1ed4109875e0da4086806f000204247388b1482db09a45498acb0c162b22084d041091e2214345893b187d03e60e481ef03960424083810d02ce03e40f793ef000211fc10081ef23da219c0a4851916f617b45fe40f9821204340b38dd31542028c05481cb039205240f7800108fe14642ce80f907420d441aa83388213059c08681c91ba60bac0b694070b3214643a1806f2a1602a40518149029e2dec2e981cb039207bc1c186cd005e04245b1828682db000408681c91ba60bac28c806f2a16053c0f78aa10b3a16640b6858d20821eba0b6c1cb03921dca088ce7118f9043675e825f021a0c0428c821b01d601bca85837b029e0324063811100de12c411680d104b208ac0028276822304340e781d503de0724180851907ba059c10d80eb00de542c1bd814f0192031c116828104b21e4c0fe822b0b7a16e42dd800502223aa424b88e70aa205b42cd8b3b0aed05b62c6816c8603043406480c7043600044db806f06f6053c18093d904b208ac00287c28603043406480c7118601bc0ea8ed10ea21d6458c421b821a032406380c503aa059c0718bf50b3a0adc158839b163104360b394f30152028c03781ef021a0e04690825d0b8e2bb44ac410d82ce01bca7994a12a1602a4049822d050207bc000825f04b2053c0a4837b03fa33c4815849b05d614642ce85992926086c433816b13d6041c08682870d6e1c4c18083570aa231bc61a866519c90d5e8168357164215921abc50f16210c0614082d30556268a143c0d10739086ea49822d00de07bc00080d1003e086c10a828701f20e7435b862d0d721b4455d809b0e061c1450742eb97ea5282169d02b1202156c49c82eb235e1f4444584ee854b385411e8360849b41bc90c84c1242108ee030861c84332bf45818aff15ea2c040f3853082cf07bc1808167043203bc4408acd049a08960f78aa127de2204291851b00de00041b4814f07020dfc3778c03044608dc267841d07f10866112821912ca2be410c8965044a01bc180950b08ce059c291851b03de018451d852d1dc22dec11d8fef12620b4c0a9423b8b7216ac1ab8951088a23d2112c25f043301bc180950b01c6119c0b385230a36024c1b4814f02920e041bf86ef19e2133411d82190f424e1c112423b80c208ec1018027077e2e4c888423b939e1c920b3c167060207bc11d80ef11022b34126c695008e093211dc167054a259457c816712ca018403783012a160a94233816703de56a411d8519085e258211dca551476011c0a3852d0499059e11d81ef02ce03bc06380c515424fbc4408149054a0c040378c03049a01240a78f63092608dc57b4493844626642498351000a20f2267c7ab123d08ee18081ef02ce22040a4824d009201847b18d5b15424fbc0a782a500de000411d8519099e2cac11b89990b7600144dc43f9939e0fe211dc2a50706059c180806103de03bc06380c515424fbc000841d1ec60efc30d82370406124c1a8823b2221186e8cd8a3a883b07bc07793ef00de000420e85af0b6209d464a823702f20e2a2e5d22b1e9e48d477090c88b5b01846408c7f0c16172a287cf9f0b064c8210cc94d046e247a0b3c14f0602024c037950b19e20004152814904322604ad48bf50a3210bc1128ba9175e059c5514219829e0c04049806f2a1633c400082a501c607bc030850f043214642c184cf134e4cd2267c0610ac90866037850f054a0e0c1808149029e024ca858cf10936038c1b481ef0432101434484ce8a1f0c04030814f00de542c00082a50292143c28c8599106d143e03083830126542c678849b08ce0da410c85ad06a227f431142198a4a024ca858cf10002119c0a182190bfa0892267d2f110ad0e762c6861a854b0a9412f4313a432486c90884d724290a961bd814f060201bc0f78259040e0b0c2878519292620bc15280ef27de1e4c4c1829d045628ac2fd800506262e443c38d5b099e1c7429d431387be215c33c42a586020dec12c850f0a3205240f782070586053c037800101c6126c2ce8599049a00c41ce8dc5062623a415288dd0a750e76ad480e306f60964417949300de1b2c5d18ee1060e0b4411589a3000a0e72365c259105e524c11680610a023b844a8876d2b920d5a287c1ef0002143c23f93ee8a1f0c041bd825900de14940a4814f118656a411585b90d9600142d5850f0cb62fd4550883d847614ea417c06f2a150c06180852312690c060f780e7018e2b9c41789350a3210bc18081532736259442a8960860324d428c80eb0b321674417814f000201bc0f780e7018e032441e842f108a08dc1808c950b62170431786b90e6a2492180c0d11fea0c02422c1ef01ce0324063806f0002) (q (ReplayFast.packedGroup 6 0x72c00e808908de03020e5c27d04f617dc27041c38016006417d8661155605320bbc19b244105b62cc8a2f0fd905ae6378a5108e631920acd1f91e7a092c886410f9faa3b54125900e821b1f5c49187fa81f3198414440f3a1c248b2077d22f1ea6111492b40e995b211d456b40e38b5e16cc3fc40dd81ba111c4c240dda64e10f47d940d79f4a4d0421f931a819329ac5ed40a791f2144479d40a3971a0a7a050c507123901be28e9070809f01847628bbc805717642e8925680431744313400f8be20842005c021009e002c1f083e3014655dc08d82c3040e01bc0158231001e02ac6c484f3129a0a2c16a404f80160b0c103825d0057053c010c0a30016072c0109547012601bca858cf08043002c051806f001e024c0538021001607440ea80f301450086a8b8cf0801f070c005c02b014601bc0f780a100160084090811b02ee003a010c0a328a604342df8fee8017028401580a300de07bc0058121023605140b5800f804203a2005c0a1005601bc0f7800b0dde0014771400b8016013c015800f014602ac053806f2a16089406b8e0f131a0b72007c00b057e028c050800f1185002e0f780a3009e02840a480ab005601bc000818d120a23441ee800b044a14642dc8005136e16ac1c58b3501922602050c02b014601bc0f7804f014e02840b6811b02ed02860a7802b009e01bca8580a10dde001406e879304ea08dc59540dd8056028c0f78c1901ba0afc0078aa11281037605181ef031a23444a040a18056013c05180ab044a0374051804f01560284015806f2a161e4c05380d7857e01bc0f7800101de4fbc06b889d136227f4087853a81bb028c02780ab014200ac037950b0f2600040d088d1136208947cf80d681430da41c080a1014600ac027806f2a161e4c055800101ba538c9ac87a281bb26dc1fe806117450286015804f00de028ca858793015600041d781a10142538c2c38c8326524d347da918324b203749a140a1936e04444bc80611f3d013e075802b81f2038c051806f03de087401580f901c6028c05080a703de013c2e394630b7e25aa027c02b009e03e407180a30142029c03781490dde133427089050c4a1adc0ae905104ee54d43a68302805703e407180a300de07bc10e815900de03e4a8580a301560284053800104be259401585c682b3013c05180f9015601bca8580e302921bbc26684e1120a057415f899517fa05640078b4282b30004afb815910ae3b845d1415980c2268c0ed404f82b203e407180a30292133402789050c4a028c05080e302921384055815d014e1d340a7806f2a1609dc11b80d1129a3e7c9b0864c84ef028c0ae80a701421d3412c415981f2028c12f80e301560284053806f03de056410ec8d70be9056600088130b8d013e0a480f90146038c266815d120a0afc4ca8bfd0c4a13840a780011c96028c07c80ab00de542c13b85d3009e01bc00080d1070608745f08f9f1dc24d840ac4277a7ea14ea0b3cff9137503e613b816704ee051c07c4109891e042444242858ea61d6c39b4277814600046e9891084d325d40adc15b1775086e1c98bea82ef235c0b5416d8d2a52820b5c5f509e616da0b3c0a30236048433b8976821b028c0f7863881f3028c08d812101f2181462b40f9814602ac514897681af2e9c2d68b2e8193032446140c78bba30bc69440c5987a4b7205cc0d715f902a65868b3d129e2d12051c0c5110203140f793ef0146148c06280b9021a00044db8241136e03e2051c0c503de4fbc0b5806f02ee542c0b380a90146043406280b903de03bc5508acd018e1a54408835f02da088c1cc416b80de05dca85810d018a07bc0b5851915420f743c98b2a82d701bc0bb950b0002043406280b9136e00040b6816b128e30120bbc0c501d505b65918a6d06ca1e4a0b5c88502124aca07cc86102d503160008e4b018a00040868467017207bc9c0939b06ca05dc0b682e701f105de000816d05ce2caa0b6c1ef270204dc1f1806f23da03242fa40f9980a03e2062c0b912ca0434595806f021a02e45fa851902da542c0b380a30152031400094810b8e21241b78ee082db146405c810d00de07bc5738153273603120b5c93f07822a5207ccc711802269c6378ac50c960de44a940c5a7fe2c8c14240b9821a01bc0f7800106d2053c062851b0a460dfc07c80eb11024fbc550950b07ba088c4db821b0f2602e444240f9818a148c5fa408d811a200c317870c81cf10bc216801326fd0316086816700de07bc00080f90db6031444093ef154240ac07382bf055e16f431e82770a4a26dc13485711206218491f40e7821a03e40b380c503de2a849f788810db600040a7828100de357c35b80051722002c29289b7043605da062c10d01f2059c06280a90146000436d80e72c2e2fd431e814f012633c407181ef0a32160c2cc806f07061adc00282d71ef60aa40b589a3136905ae189831f2059039e0628149029e024c07c86db021a059c0548cf10936038c000828100de07bc6af82ab07061adc00287130e5e1ca423f85190cda3dec2c180e704360b34168821d147a05ac4da893912020b4c122824316fa3eb44858fa881cf024c6788ee1165608dc55f83590aa2026c51e8e32818b00040b380f90db604340a7806f03de47b449a8dd301ce070c28c859d018a315415b82b10736086c52389628213) (ReplayFast.packedGroup 6 0xfae290851b0a4605840f4800b00320f3c8a89471034e059c05684b1109613844cb8c090ade1c140fa86ef0d290f76183929714310f1e5fb949c86431e241f0898b0e4e1a9435586e70af50b8e19082e28733550c45642e58ef60de41778e948577002c3db89f8856b0f041d88abc845f024c13082b4833323f40cc80b48123132c308405b89aa513a016d1fd073246548998061045e4a142ee802d0f9a1c8c8d792732736423a016c2e524f2024489992850bba0e648ca822f00c24e7c9c8883f00b649dc61c863d24e647140228621135e099c80a8009001a4fec7658527005a16a427b84a30a0649f2048d133250a17741cc9195045e018404890151a521f4c3e887ad11160aec93c87bf0eb90aee1cc9195057618f48e240918732465415d91c505720b9493c8091055618c2172d285250644cc1e3913300c2112c7ad420f8be21c8c3e787970f9a4e442f1822f00c2111410782e508490e6694191fd073244cc94191fd00c217f493b80071eb50f1e3e8888b24dd001e2eb824b089610fc00343b58bae092c21f83a180ae07421cec6c90de50e6e3d693c287331994942436f888a19942e880610c8e169c1e343619a52115c3e785a70c25093e3c28e0881db03b437d824e86bf026c2a5955503590d1e1a387950bca139c143435990d62f621abc73d032a4dd4544434787aa0adc1ea92f72a150c2608d8d5086031d44a6642eb89124d8c23e42db86e628fa143c0ad2725098e3bd86dc820b297423b8ca8811b015411981d0803b1e1c08280010032007404686ab04931a941fd408d820a15ac046401d820a15ac00e808d8f0e4bcc39a4075814e17f405b404f8d32008c633401d8492023408286db05b60bac00082870e52013c03a801c809f058c5df8c5f197e32845338c1504c65394ab288f6803b0234a7181050db60b6c000801d0b3e1e1c2b581a511fa13e409b804e850f15ac3c3948502090926180851f29c6167c00e81050002023436d869705b60bac3c3851904920f8c09b84a12702284c1d08369050d0c06a71801d0b3e3064124c519020a147c04686db0d2e0b6c1758001003a15ac47882490356517c47e95f706d210bc1434249820a0b6c28c94e300020234478856b0b3e007417a851f1d86337434b82eb075e2aa41ba83ef0492201c5278a6114e228c2046d4e305b600742cf87870ad60f5467181a72a6a02341574287850e0ed455442f58032005c00f8d310e890bae3c3856b0e0a36e216dc1050f0e5292159c5f3004d0a1e5288c691fa231c212dc51f2a1509260f183ed1016201c45587fd04923f44618424998be32fcabc8c48841b17ac1064075803a15ac03a420d927a0692082c07b29c502ae143841080f7002c241404f800222d427c8149016d007600e939b020a083403d804f07aa02ac159404f800227240274105803a0414106c78705ea4fac51c83d3286d041600e87870ad601ec0828cdd041a15fca9a8231122e4da415982d111e108360828cdd0a3e00743c3856b07aa0c1c47883e505a2083404d808b0e6a1b9c124420d85a2022c38c41058a3e1e1c2b5813b020a4faa09dc4df28b61bfc39a410587aa0c1c082851f003a1e1c38187070a0a12743578c1c80f704ec03d851919f501ee00e87870ad6337403d819b10ed01ee66e801d29c6167c3c3856b00f606a42bf953502be277203dc1130ad6162c38985011fea05c412d807b135a0834180407b9fea401c91691b52226365403d803d1bc108367fa84b92236402c8dd924b041a13ba12dc171245249448de82eb2b1d0836a988346827754dc28f811329c6119c3c3856b0b161c4c39e85910e6a066c37a875f0e061bfc156945b027607ee59c84c5097d04ee0b8813b0aba217c43188651036223445181fb041a48bc91687a92369083645d86f924b107ee41f9013200e4004696900b1fe240442ef83f703f619fcaf886210612102421386c10c8a182444a413b82e248a492891bd0a5e563a00ed4e3003a0b6c9cd80a5030e011c291814f07aa47042cf87870ad6338c2bf873d0e7654d427584df000a113c3828d450276083433086d4841b096c11e8b2304190b6e3ca801c841b083416d41c59dc22a9a00ec14f0a46007428f81890336538c9cd859f0016048428c811b06ae081ca4981c30586136c2fb88f1155207145534357816e096c11e89a71a662be200ed1c10f0e15ac39e873b2a6a08c42bf84eb09be1c1438082ad2736002c0a3801d29e206441c48e8f172e0ec416d4353807a58540ed4339807a00dc76a4303a82e24dc04d430190321042175c2eb068d0bfe377959285f7372c175d5311b29023e9fd808f03490b9e1c480d515490b8e1a9810a85bb4f64aec957c85b74a2c947929109ae4a1a16bc145038d07f610382c303fa2732169c853240d0afe517847e852f0e0414b42a985e62034335429b8d6e1ca42c0428b817e511c21087b085130a243be8b6485132d7c3bb8b6083a73fd44ed81d306150166185830d004a249a01fc03f00b2548a143c9c510f909f67f082ff0d8909ee17187e3113e566a13bc2b115c239e213ad20120ce443a12ec29b102d08c63a98988844b2aec58d421d8002282a108c30715a2284a0f7c09b06aa14aa0edc03d0409074601b8e8a839707fc42581ca8183048408d81ff005e233455a401d828e048408d81e903fe))))) (q (q (q (ReplayFast.packedGroup 6 0x29a45208a5f297e164c4fc93a70756129425f842b11d908e63c2874f0002060c0f382ef14d22904a5f89f9075612fc1db8c53184e202c11c8dae878f1e34338435ba752060a178c35b16920bc41778a6685e30d6c5a4800105e233221adc00b06b60ea69eb818285c3002c1ad4183875200040c184810a3e23820c1c3f707f2060c436800108960fe417083f7078e0dd4a0683eb11c1112e6068a5c87f30fe41d4c00b07510fe600084810a4623821e3cc0714cd035645980d5078d0a3e0bf862b151504ee39a8703027506069888efe801b05ec00640c78dee1c7a003d0a92096002c8558843051e429c1fc90a503023efc06390a3275a001a0c0c28f214e412c7788037108642ac2ee84f9213e060421487d1111652c4aee85b100721c6c9cc93ed2145060682584f9213e002c0c090aa87f3412c77883f90a0e112a1fcc84321563bc482586630f9e1e5c3ec85a70a0e4f221bbc3f92a4e34a2147d0ab0a1a210c82590ab000e428c30f828f08ae3efa147c4f91b86427a0c0c281051e0ddc83240079de2412c27c909f001642ac61c90a1000e0a0415381811f7d1436332906e83f3176c3ee81f889f33bc482584f90a0f018483744f9a15211144218a3689df0184610443b8876334c23c8c74887711cc2368c7e85cb183c17243a58a3e32aa17dc78b0b4103ae01e85dd05f5039e073823701d63d2421d85fd1e8903ae2238b5681cf3d8c0758447087e48c440b89810a42146c07340eb81d60e947a48f0908f22c141538f5081d703ac50543a5a012111c76a439984d60e940e4839889c749142cc852887cb17742eb92548587002c505423f945e12220bfc00b07ca13bc9cd84f90586138c0bf85d50a5a33f402a823e89f3002c1f2c3e50ed21d5c33883a889df355c277963b1c3a0cec6c844ef9bfe0c8c6c844e389c6581c71b8db7029e0c5c72644e39b6e35f42718ec72c760c8c71b44e39d6236da26fc5d52ab513763438cfe89b71c9c39681b489af137437244d58dde1eca267c4e305fd087610e8a10898b25fc97143e787ce29bc07f44bf85de293a208cb771c762ddc2238410896b000452844aba3fe288488886d7065e35fc837449da08e127483e44a38126119c6df449d84963baa045c08b08b512660588e7901690d662b6856718150996399857883ab09942fa40c78bba031a044c1d5011107fe0ff835881f31d9407c448f837e1262184c787091d04ce0998308893701743ea43e38a4223aa10fc3e3043d0c7e1d7831e8933073c28644938016280a247c70318511206339858b057d11fe979800100321e1439a847d8d520fea220c0011059037648c8af881af037406b443d984610f401c84bd207910f625d84c91f8d109e25d8efa884b415c212905d097a45da212c4bb09924152210d24522320cc4903441d87860f0454f441983d21d12208ceff08823bca206c5bb0b5e3632204c77f0eea332a13acb2304e900fe15b8557056100ee23c8a5c801b00ec206881f0f7600fc0068118847f08fc06d4403801612221fec51f26c500e601c8f02818f01f4694873f0c3e0a9c1a98553018d0fe622381008073420487490eb0cca00e482e42e185c229a201cc061000e126401c90c30c3e42ec61c90cc8743092c1d041018bae198c080845687ef002c20143ef8bae111404643eb8f1a22ba1f0c51509690f768218c6485cf06ac17342e185c2305a1e3c1ab1549028634380a08777048c05a436384ca0d8c02380b286df52c4770419d833a1cf201cc03906dd0ea66b782f31c610d8e040863686431d443ac876106bd0996190939b0126099468a814f1bfe0c5c70043218d5e0b0c10383e50016243c1f94315801602d2181d4db2a425382164c0610fca40341539250838717ac46d81a2833332bc6538c5918820eec652419185920ac20c0c04922d10226044830282cf06045a2413da77603c603e8de0818305841f0800b0032148c28d8521027a046c090814d0bee03c40cf8167132e12c4604856f0f0654dc19080c100ba38541b140f18a46002c09e811b02c20f840a68121105a12042fb8521261e053c0a381e9033206449b483af07a603c470a81c311e22a42078c0f10f1202dc1e3841881e320b424085f301e2490a0ccc523001604f408d816107c20534090882d090217dc290930f029e051c0f483cf287204ac27c8e15016e017c18a81990eb6303c35e83a8862b002c3768793151a2dc20ccc3cf0e3a4a3209ec13d0a460afa09ec3eb0a42146c29181e9001604f425883150332059a18ac4b105ea12bc38782990c7a53820ccc3eb027a06640e7851b0a4212c47fc852302c20f840f48535075a171437594528333146c29084b10a46002c416816107c207a400c850b093e2474a2082990b7616cc1d7863d082a150c3c9854707ba0e9a09ec523001620b41f5852102c20f840f4813d062a1a44266850b026606640d381a31b861e4c1ee82d283330f840b0850b105a0ebc1e98199034215bc3878c090c7a25bc2d984150f260f747f0897c833305849de879318ce03244ae86e0827b002c1f585210a3605840f4813d034a4ef447e842f0d2a1e4c377858d18cd04f61f5819907a6148c005882d0a420f842b7870f1812022c5f286eb0a9604f20ccc1cf0a42148c0b083e103d2002c0d381a3132e0664604856f0d2a1c14a9b82c90dd5) (ReplayFast.packedGroup 6 0xac068809b022a2a2c38284692bf62dec13c823704ae00c2068c5230016006435586a510d600ac28d80d10b72095c0059363090e097415240d18016148c00c9363090e1aac352886b0056146c00d862b01a20e2c15240d184ae00ae0bf851b0a461a9435586ad0f0600a40058019292600ac3ad886b1b8a121c9b188932c1e23f43c98fe1174500ae0bf800b003200a43c186ab0d4a00ac2918a8b090e4d8c946403190ae0b52015c17f061a306c382801f013621ac449402986fe097c097802b01a2002c70a802906fe1b2437986ab28ca1a2400c851b2926087c29185210f0600c400d81fd044e18ac4b28013090e215c57b93931ec500c60058019036a136c38282791afe41441738017004a2a5c248402b80520dfc3c186190ce100a60159465005235fc0978b9f06fe00c43c488b702a900c6014812f173e0dfc06884aa805704bc0148b9f06fe1b242c780d10bf100a6014812f0182235470a946506fe1b24369858f01a2146c290921f23fe48749108f41292600ac129921306664e8c00380310e3d00a6a3283051bee055c2f280c111aa148c0bf837f025e091c70a800b04be146c2a5949325e600a40688a851475055e2f285cf025e030446a8e1506fe1b4c183851b2926091c90e92112222484c7a080452745055600391ff065e4442097c15528ca1a24005812f0a42519428d84b10dda1b6c291868925e20ebc09b837f0d92002c060839707be099420783b3100a0c1c11f936312063d8c1d3412f87b20f5c1888d450e6604ba0aac37f073a0f7c06083d8825f07a417a40d18016382471285f2819711044db40c58196031400584ee81970184062842b177e018406280011436078c170836901962f04af5880b11560fe45c2869d0a65032e7398182818b060c062865710da0fe41708183018a5294215818301a20da406280cb0e9e1e341d589a5198a2d3462240d1830603140658a0525e60eaa062c18302aa10ac170800b06d208b415c806107f206140ab880b0fe21fdc45580c514f206f40f583eb05e6034466488cb106227fc19e86c3025e01043b785d7130d07ae215818302aa0b8400580c514f206f40c28157101622ac3fb87f107f20da411682b900c2299c5328a410d8603443b7834d069620c419e86010c0e04bc0208eca818b032c0058185003a0f540f58a65090a03120f5c0cb05c2060c67c83d50856002c0c28157100e1ff440587f707f20da41f582f301a2332462e89ff2af2081c65e826f0ace4704118940a830b060c065800b07620f0c53c8cf90309055e06582e100160da466f81eb003a055c0f18a6283d7032c17083f9030610ac005836908120fc40f18a6714f229041b68a4f079e06e613582ae830b0bbc1798a4e82af335466f8cc281a3032c0c182f705f206141e783988197002c0ab83bd01961c4c06840cb85c205541c08157077a0b841b48a7925d6202445081b905e60fe41f581bd199219d41b68cbd019631720dcc15707f229e41708369077a055452092eb101222841c081bd14ce19d41b68a61149e032e38780ca830b06e45274157830607ac3c6815704d624b20abc1eb0f0a0f6c0ab8261055d055e0f5878505c210043c6836907f20ea43398467076e06147388b4c8197060c068871304d6032c35b851f090a060c36d8bc710a21e4a065c0d1037a060c389826b0196085c0ab84830e26060c15c80610472149c2a9933f069215d20abc0d105c21c4c9b1814f0a3e055a11cd1e1122a4caa10bc65917ca4fb413b41bd8d3a378c1798a6682af1a8411c81170071032e170818304d60554a7382cf039203340658213042e0eb4158964101621c7460d804902ae1e3c28f84310d420a7c5e3415782fe1baa068c18302ae13fc005815701a2060c52782f31ce631720abc42b02ae03442008c61199a077c629880b0fee06f40058a78837b060c1358155283a52dc10382130392312c4ff82f7075a1d3ca5241b985e63172068c3f701a2060c00583f9148239cc1f5415786d20b82068c42b03be0dac00582f90772055c0c182b900c2112c0688a670d86232c62995e11d2e06e44078807040e1d2437e883b0ffa29841c68a5b04c22454230941d059e119c9b18b37037903460ab83b908960be40c182b900c2034422b880f100e185c41d87fd03720e34abc838f04c224543a387490696081ca0e82cf059a2cdc0e482f3197a327c73f936308c1115e17c81570772112cab485b518a6331428c8cb688970be43fa87f30ffe201c1c7874107e110ae170838102a90fde0aa83f7199a0e0417043f783be0ee40ab877b06ea0fc440588070fee1ff41fb8c4b07f305541bd82e087ef060c17c95e1071a081c130800b283a29e21f5c2f3188d0ef656c82f313f1061661b8ab9188a061462543b792b633121adc17f03d2216a178c3eb151d08e611c8caa85df0f041d88ad919f23172170c25f02a908e61798a5c82ab0b840aa81eb86b6060c15f93d082ab0554000892106b60bc411c800126ce1e143a7818306f20bbc53494bf13f20eac25f83bd11da4e9c2a3842b094e058c4d080ad29b905560c1800112420d6c17886d302aa0004505878516961d3c79983ab164a0edc4de81ea84731e143a7800112420d6c17886d303062c8c11c8a0b168a2d2c79983ab16562c9423b951c84731e143a7800103064d9c11c81e705de)) (q (ReplayFast.packedGroup 6 0x9761e98b99075e0bdca0093df19ba2f3a124d15715e9068e0f482850492097458382d1026a068c177853a84bb04d40058d3104ba1cdc12780ec84bb1bfc38283110a75092609a800b142603b209ac3d501f6002c124825d051a0fcc090811b0bee0f541428357026a1e6a154c01d09110a3612483d501f6002c00e9363242e49140a7832d240d097600583d50e7a03eca1a424987aa07ee06280ec83db2cb44f09320833b066c0ce41dd86d62e120ccc10518cd056e0058a2482971e243558001003209220a2c0810106080a04bc00b012d03fe00193fe818f35fc344871f018e0f4c06086b6819302c40a2814b0379013e001800b105a12dc20a8417009e0e5cb0785b3002e03241e983110006002c11f87c2819307a4583949f03d209dc29d407780ee4d8a02bc05b009e12dc00181e900160e5c20a960f277a06ac2d885b302c20ebc46d84b3051a015c23384890f0a22dc3e2408f9a9e4f2a02dc1e90016046c17a405781920a349d9404f896e000c2b781e902e2002c1cb8417082a01a4b0793bd05ea00542e785b10b660584259845d11b6109421e833d051a056c9a2932d04960d4a001c00b00ae120c15480570b32097402d81e90016120c28f85190b3a0774291801d009e06940b081fb06d21adc0018c1903320bc40bf4003803a016c02b8599009e06ac0f481a502c2002c0fd83d90502147c29186b705c214642ce825d03ba000c0478b41067a105c20a8069084a004c2e785b310f609dca108c83011a46a2047c51f003a148c0fd836900b6015c2cc81e904ba023c005851901fe07b400581e90a3e146402b859d04ba07742338523003a0db41c6806b16b22d6c7eb8b52871b1adc53a8a7b14fa138a1b6c6b70d423d4a0f6cc8303d907ee02d80570b32013c02fc1e928c60692027c51f2a16013c005818d02c21464001852303f5013e170805704ba016c0f4800b0906147c28c859d03ba000c291801d04061a4402f86b31682013a170c0570b32097402d81e90016147c28c859d03ba000c291801d0392073c9de81a5037a0b845ce80cf003e017435b8b4106d90dbe062802686db1adc2f3823704b22cc41f3836e85c3015c005848300ae0aa62ce94a483bb0b84241865703b9097602b859900061464291851f003a07a40058163277a1adc06286a1172a2a9a0f6c36d18f50716062861c80af000c28c85230a3e07a400580570ac2058c9de81c481cb232420b4057818a19cc001805b0a32148c28f80e50db64d943c98c6f18ce31a46358c71266a1234303860b244e3d2c02b923281cb19cc02d85190a3e039425884af095a005c00f85bb082e1b7c6128ba51796263a072c00300b6148c28f801d01ca07863c9806910f10396641924d00d203920eeca491a1a12ba045ca4d04fa3a3a02fc545016d000e28c801d03d2000c2b0859b071a10b40c181610e21000e28c81e9000607241c6400383d20974001859d0a3200740b08163085a1c440c140038116029c28f82a900be14640f4800302c607841b481ed00b6148c00e842d0d660772154c519085d07762c6803b8a46147c00582a918ce00ec1d2408b83d2016c28c884902a5016e28c85230a3e00740f4800b029e04841cb86b700b6062c0c3816102be06240b1808b292602dc24185a10ea21a8450285370d0a07720fdc01d03f5016e28c81e9071a016a0fdc6b7018a1a845538a051539016e28f85230a320e5c02d85990016071203ac0c5154d016e00580190a3e14640a6805b003a148c1cb807503da1adc06286a1154e07ec1a59244838b03144fd8aa680eb002c0a7848300ea022e28f8523072e146400580c50389016e02d888f0b82022a1cecfaf22fa0ed499143998cd61c5c301438f83c64e0a136c00b003217dc136838e8553319c6568cab055229721cbc123261d0e3e4258098871b000c21742e583c60b921b6ca531fa232021afc1b515021734435863282ff2f240bf9079097600e21a6c30705a217ca016c32300590d2e21d846a867b505401c84271df90a36212843d051a0a9c19e434983be2a9219ed06923ce12f48f1417f979212f4264924c814305fc050432182fe0c82182c17f0b110a6e0bf829a85e705fc1af41ef82fe07ba171c17f05c508960bf822485df05fc202421b82fe086a173c17f133106560bf8194855b05fc15642e182fe117a16ac17f0a250b360bf8624854b05fc247427f82fe291a13cc17f0a9909de0bf8a2c820f05fc083426f82fe2472135c17f120909960bf862884bb05fc285425382fe0f8a0a6c17f0299091e0bf88b4844705fc111423982fe1982114c17f0451000e0bf8002843f05fc2a5421782fe14aa103c17f09c9080e0bf84cc83d705fc25041e182fe127a0dec17f08c906160bf844e830705fc211415782fe078208ac17f0229026e0bf809a813305fc04c405780ae036a0aac69f007104be18b832f211504465f1904720e641f477583e50741039e0bf858904fd03467d88b028057002c01586f30702053c29185211c1203b4005814f075e03449b1800b1c1208dc2c2836901ce04445b1849d0cb6130c4cf82032235039e00580e70c1a04bc03584891e9104be3ef8a8681cf122492040d1a0920ebc704836912aa1c9424489c12482039c6e18f6280571bbc015403190ae2bd457983b12ad500ae0bf86ab0f0600a400580190a36) (q (ReplayFast.packedGroup 6 0x74436808104b21454284850526fa12149b181e1071625e2040c03d0e5e0614394809b06f60e0404040a987020dec09c80818da217ec12c406780ce23ec8894067808a0104838405f84be053c06681e9034e057401e816120a254d4005801d00be055c9b180a880bf07a406681a702ba00f40b0905100ca00740e1885727660afc463404d819a07a4032803d06e2017c0d5838107a60134aaa813f041a3fd2026c0cd06e2017c0f481a5039200f40d587290e5e0f4c1c0837b10822e04032800b00320074354851509ce013420c8081100609e403382528103139c35486b100320c1c454885d090e020209fc371007a04fcb07804c827f0dc4066806503560f4c0f4803d00be0e04aaa820d034a0574394872f06f60da40058019003a04fc568829b10060bcc28485e510da26fc2f98ee1133d04fe00580cd06e201940d581e9007a017c5c081a502ba40d41d78369003a0c1c4ab876b03da2e82095c1e9060a072a066c25f0256062c090803d02360334399872d0e4e07a41bd82d7013217dc12382588257033401e873300ca15b40f4800b2a8e2c1ca4f95af11be30643778c1b2aaa070c0848307069a526c1d1411f860e04264ec831f183e411a066c56d007a002c0328d31031e2914393872d0e6607a400e825f06f60e04aaa8c1b1ff2070c42b8259048e39cc4df80a9890a231a032c0c507aa0adc1ea82af015a042401e80cd0c5601942b6955480cb0f5413985c1021200f4aaa81e907aa02a40d3815d00160064a38884b0ec60d6ca9a886d02120d1c140803d003a12dc828811f00ca0e44770836926c61e7a08fc237121a09640d98274819b002c00c83d503d202a4a3880ad109600f4066856d0d621aa408f89670ec6069c01784e11252088447940cd801600641ea81e9015251c4056884b019a08b409589c301ce069c7fc835901520d1c140800b003a2a3c2449363178904ae005801907aa07a40549471109604ac1ad82c504b104ae10a8258819b00f40848005001600641ea81e9015251c4056884b003a04ac739813f019a0b34118958d07060e4209fc1e9045208dc254848514e504ae4e181e907aa02a40d3803d0212001417382370a8e002c00c801d072212a41b4919e81530f5401e800b003a046c090879509e204ac1188237117a0abc12c886d209209840544109807a1bbc01e86a50f06002c00c86ab07f6392c01e86a50f06002c00c86ab07f60f5400e9363240e485c194911881f7164443640819ec6118a01ec08104be00f2040c00b003a053c07d83d507a6042409f80810e621cac9b1814d060e07bc3e1408182fe03ec1ea81090102053c01e800b003a16440f481a503923aac168821304364d8c8f5417f821203ec1ea8081029e00f4005837b02fe50d40f481a517260aca0bfc00b021203ec1ea85f3003a4d8c0a6c14f09f904fe00582a9021303ec1e983d5029e00f443683070cae009c58e825881f7053c0fd4081829e002c07d810907aa0f4c0d0813f01020534a00817f0326287ca85858c832722e427a417f82120f4c0a69401027e06841ea80fb029e002c00e8193114e1214a00817f14ee13f20c9c081117105360a7802702120f5407d814f0016007403089bf23d504fe084814904d5042639e810902920b32084c14f01da1cf40a7853b06b200f41bd813f25ee03ec084829d04b10426084814f007a002c1a38259058a29fc780869f13da00e419a92e2827f053c01e800b055e54dc698837b061614ea07dc78501f64c64338413580aa3ada084c381007903c622c802906e60dac57940899c1252dc509404f83ee09fa01ec04f029e013c09a800b007a0a14180808901361bfc3828d45224902261278a20807b013c0ce813500161c4c0b883d3021202243c1824f08b2443c907920d200600f42f080eb236250dc90280f127310226084804f033e06241e9819d026a002c00e87350e06022422c94dd25e6146c1b99049043102260058135009e0f4c0cf94730b220ab4044811b02420844363408983120222084c04f033e51cc0c4819307a6067409a800b00323fd43b381090f060226044814c82132c8c09b8691027e0334237404f809e0184084802683470af41a74109809e018430e800b0346013c0d787530f0a1e0c1e981d300c208ec47a801d06d22c7411b9049021108ee16785ed0475074e0d1828d032e04d41e9804f035e1e14030800b003a57dc2f585c1004e09dc16282372092074a15ed4f1164508a61628228851b068c0d7804f00c204d43988ff503d206940e482ef004d074e24384fc835f0af414681af03a6013c0d18135001600740f481370b8a19c48248a34857b06bc7fa804e851b013c03081d304ba08da0d7c01d0016013c0d181a103a60f4c0cb81af00c2097601383510c3906be0498061075e08dc2c887350ce21bd438182bd059e009c30e885905ee0b8c05d81af16ba2d7c594882b162d06be0308fcf100e1ff40d78b27140e11ecaf241af835e4f7c58941d384ba013c0d181350b22068403080271fea18ac0e9425d83460f4c0278061042e009a027c1350016013c124ce09049e22da027c02703460f4c09a940119ba013c00e800b026a068c1d783d305ee500466e828d03c60b8440387fd04ba092430e8b6703ad0b861f6959b06e62c0a146ca25142e288c687959a809f27f40bf81a1009d) (ReplayFast.packedGroup 6 0xac416380a880ef00c41e88d7f0e521cbc34492f1007a1a54032c689062200940f78203056206445ec405b8a3e08fa018c04d00360f5c01e89db00b60d441bd803080b700f400d83d700b60134014806513b61ac423383af00ee0c1c55485190f8901de01e801b07ae276c054835d04ae00c2032c6890d72147c15f405b80360f5c01e8733018a1cbc1d7839329fa2a44399872f29fa19cc9b1404d80b6002c026405f801600f202dc689061e57ec6e6805b02ca00f202dd5fb07263fd402d86ad2bf60f441e986971d1e0d240628b8513262efa02dc00b2bf60f441e9873305ba031402d8aa517722ed40ee807880b700f4afd83931fe90136344803d0e66013cafd839307a20b7439787290036013402f80a9043e016c337806504fa05ac7f0405f8ce60134344803d0e66013c06295fb07260f4416e872f0e52006c100805f10d61aac0328fe129fa4d8a032c0c51d1e2a945dc80791769017e344830f003e4f64afd87db1502089437789db03da097c05c404d8d121cccafd83d10fb600f41d7801b04021ac402f885d13b60134552405f80be57ec1c98689061e007c978802527b21ccc2a087290e5e0804358835f0d5a12dc01e804f018a0f44054820300b6022c4ed82371d1e0b7a02fc689007a1ccc1878025018a007cafd839307a21cbc1d782010382033c2d088a900ee2a4202dc50904f1013e344804f0622005c4ab404f8d12016c00b83d10bca006c02f804e809b0c1c026405f8f32545a02dc3d10d120c3c014868900af1794027c4e70d71013650d8bbd176611cc6a1923f02f641da01ec01b007a0f4405a403d8d12006c6c9402b836a089a010ca372241006e01e81e9003615b409186a90042158c01587290ec609dc084402b83d2006c2b681230ac6006c01e84e720561454269856d0d6211fc0108123001600740b8802b16f6121c9b189fb247a41dc20592248057006c09181e900ca00f401595f700be07aa015c01b0ada00f4358847f00160074244801b0ada00f4358847f00421ab40f4804d00ca002c00e802b1fea215c1c5818d0e5e412413f8236805726044df9240804300f400d86b10ada0134032800b08fe382200dc04d00ca002c124805700ca00f4005801b004254dc69890508043015c01081e900ca00f40058085005655542f5870502c20f4c0d3872d1a62306c3489381126e0d5404d402b807a1a2403287830d5600a406081ff042d006e02b8065007a002c00c8ff900b6006c2f585b90b6218ac08a955480370084084805b0056055c3c28057004207a4026803d00160064394818d0152195c32a827f003606cc9e28b2313a900ae02d8057004207a40268065007a04243978729031a00ac02789d480570da4078802b0345013e05d8149009d016e0108109007a3fe402b806500b603442f5405b8ec21d6402b803d0016006402d80890bca526431981ac8113015c0d0803d0d06022401081e903da0a940a9405b80ae06340d0803d0d06022401081e9009a019405d80f907061ae40a185e503da016c761404f809e06ca05dc6e9029600aa044c02103d2013404489d527020b6a044c03d0dde01947fc936100ae024c01081e9009a00f4005801d070604dc04480bb0392031c07c87510ec219c411b8afd13a2283414488e2818f072400281b305ce0b2c05489d8811309ac0844057804207a40268065007a1a5c00e805f0112138404c816302ba40d4063905101d60ebc05483070b8a3fd407889d500ae2e645e78bd127c6201c3fe957917120dfc1b38bd509f6440c5e64057807a008402f81e9011202640ae84e120a2019406380eb01520c1c3998163206a015c0f640eb80ca00f40d5811f0745031e01e802100be07a404484e1009a019400587510ec21a0c3388e0904ee042401e87330042017c0f4808909c201940638ff5041a03461479554818f00f40f486830042017c04484e104ee013400580650ea21d843388e0901e2275449586e9130102260e48b070e660692010c1e9009a019401e811b0242051c01087330e5a1c9c0c581952bf222cc2fb827f006308dc57c402180ca01340a38121023607a401e800b003a05c401880c71ff20084068823126d206a40b1815f011256ac4d485b903fa5552044c8b30e2602240a68b9b243e444480280eb236503467fc8113009a019401e8697001600741d7872f0e5202a40c4804f0c860c1c2e28b5506ce3fd407880d1030a28944c887cb16f106169f1880b0fe20cfc1a0818505f22db41048a16830b4f8c40387e70f022e1c50a8b6b08e21f04119943e81a303c45818af315ea4f8c3f7867a8043048401e8031018e3fe4032804d028e046c0f4800b003a1c4c3a887590ec254d433883af0312382404c80bb0bee09fc0f582371fea41242498afd16062c145788afb01e2034413d85490c92349445f8d1700421182018c147033654d40c3819b0242046c0f4804d00ca00f40058019037a075444c85f70472284c0189537018255540954031abee41441b38237006105fe0058362829b447490d831d23ed04fe8fd9121064641fa066c70b0f8d02a63978729013502067fa819b10ad017e0e3873310810136040876100be00f412f804d031a1ca439781e9015209640a481f681530dec4b4408183d2013402f818d007a019412f872f030a1ca404d80a901320f4c1b483af0016)))) (q (q (ReplayFast.packedGroup 6 0xabc09180c100361adc04083cf02c20dc400181e9001600641388899047208f45b4809907e602dca8582b68133483c1cf8b2281030dc40918003001603140a3814f0036026406084e10d6e03c4040849b047a0efc5a4861502ae05dc41240f18d6e031408080f1241d026604c801b07b102661b8814703d2046c090812b013217dc0f5801b029e03145cf91ff010203c2095c1630312062c00d814f06e2048c0018b9f025603c41349290825706240c3801b029e051c08d812302420e2409585c11bda257a0c2c00b09124d8c05c418187820efc552416b858a080a0b4c0030169029e23380a680ef10fc1054045808a01da050c4d30141059e5b3896482cb03144b6415f818a24fa0aec0c50f3d02ae20380aa82af12dca3c40a1839e02820a6c51f0a461ada0a4d0dd0cc6436a036c55500d9033e9cd80ce828b0f6400d83d68287179417f41419e86419c784411f890e047a099d12324b248bc809858501a5049615f80cb00a5047e9b18052823b444c7848445223d045600585231059044e32b86550d262f92083c0c51e7d03263a1812510fe0474064410197da2f5a07ec3231dd503e612e8bde8107119c04140eb818a487206ac2b7060e0352066c5dd06c102e6062805280bf179426b405380be014c83b9119065e481c53989cb20ee12dc0808d5f17a5017e88c814f240e03ac912804b0171014e0299077023e012c88c805f240e02e619889572489017e0668053822644644e591190226014c26980b90bca490c9128ad5022a04c41918d7514e6402402f91f48173014c26980fc80a7041c029924509d6139c25b911901721bbc56a80f880a71a5c27e91190662014a083c1072232272c083814f084104c61539066820f041c098907701d6106c9124131a232041c08980b8820f041c91e814f20ee130425e9225247e17946af84cf063e485a083cad5020e41dc20d811f829e04560759224820f044c080922501d61bbc07c41018bca03f6089911910a60c8c90382ff23e903e6912911920ee29cc19191f5006234248338281102e3b3c2d140eba40e090420382d31ec6446451b831706620ca48fa9245242e040c27584f3102d03360a7907680a7053c903405180a2014c06640e9862e47ea06fc1690afa199a06cc1e3017e037c6a040d7808a2c7a020c04300823aca067c6db038900fe15b803e814f020c00886db082e078420a80d7002e16cca2484b30ce620a428b8309014e0d2c34d8283016711e466440a7850611e466540838ce6002c1fe402f84b6370c005802f2736542c2688083014e518c29f40a7803201240438a972855020e0248957005e002c9cd825f12ca020c0b38a8f26c6122405340838b2221b45f9402f8016542c27484d10092051405980b101060964067801912ae52c42d980d9031a065c1e78239092e00ba06cca8f05d5033e0248003028a02c2041d50b0a3e52c42d9950b09a2370c9cd80190092255c00880cf01b21a3ca159641016202d46e8808312e64ccc244936315aa03a4aea8b2b06224b9a074c16716563e845f3933c81b352c42d8801b266612249b18ad501b2059c31f40d9a7da1ce2067d4b10b66370c9cd804912ae033c3b1945d03d2314429d40a7a1a24ac4199933e80cb0cd419b803880234e6c00886db018a0192008c8f909d2004436d80a7018a13f2053c0a7057d0046065851f002103460058a5680231b6ca858415082e01a498785af002610cc28180d101b2004407440d99fc63c648ba80d90cc612d463740e981d203ac76e8d292a4e0402075c377207a0cec7e340e9a0763ea404fc2a7013d0046075824b048a0042068c069082e004c20a85af0866140c06880170b664c3ca8586db01d203ae062924881d3111c76e85c91df5034678c844722e9033e024849881930c1456840c7818a41b205dca590301027e06c85dd03b62fbc3e980090735023e92c86d924a9008e067803300462a5404f8ad30d8200044fc82e51589008e063802315ae023c15d8ad8811f031c019809f15a61b040118ad703ce03146a581b708ce1a5c07e854711a6023c56e402380661dec063809f15a61b04062800b13f2078c1fa880b1156033c56286e3109e07c405d843f29ea008a05dc033013e033c56280c5018e1dec00589f903c60fd4405884f03e20324011cab906f6306428f80bb261e524c01140c9813e2b4c562813129ea23bc064841f0916147c0f040cf818a031c019877b001627e40f183f5101622ac04f8ad315b21f8456240c786ea00ca05dcaaf261e02da04fc0bb00662b1428c8ad7018a1fa435180e9000227e2019c0c700662b6400589f915b6146c5698ac51a222b3a019cacf000227e406384710f02079456d80c50b2e1f7c38a886910de0ad43f3883502820e14aa48033013e4f5c558409fa08654b4148809e819300044fc80c508ce0a2c56740c795b6148c56b40bb8a360dd456d40b9a40e0cbc83b409b818a2814189408b8ef60e3a044ceff1de6278c772408587b6395c1ef4047808e032203bc03717f5019683f805ba4b20cec890404f93f21564531404d91aa56945cf403f818a0352017c133005d00c6005804d007a00c4394872f0d124bc41e88065062201dc0838085003e00940278201056200fc5ec85b90b6202a417986cf06ba016c12a823d0dbe2caa042c68907a20c44012887306ba) (q (ReplayFast.packedGroup 6 0xc54740a98152056a05ec30b061a007c68040b58056094407540a988ce013c7d840678292433a022c64b0179010606b80450081002600480258006032a004c02f018a0c5414080b50012448492a8f51076a48da004c06d06f601b403380250182002412c80c5045a011c0b2822b145616bc2dd85e90bf602a435d86b5096e1b4c176883312550096036806704b20314023802502ca03cc00481348183011c1b740b580da09640c280c1171d019e062806d04b217f40c340098572061418a806d04b20584062804700ce08b41408009034643f40fc911710720a646e780b48347061418a8281008e01b411680c5146e00262808067222646d47a182050c421f349cf8267001207420b0c047062a0314033806d045a0a040c2802501e637d432d812d0b8227f49f681d91fb243f40fc9116826b193c58e40f3845a0c541408025245a44847ec80f3025a0962060c37b00d902d6033802105da28dc4e98d3c80430084916406d818a02d418a80c1008e00bc036813502da3d8a09ac2811abe28dc0ec41239dd6417c1f7907c8183011c82380b500da00940b2802f1e12444c08e80c10996048a060d113223e00d44418d5f22460c9c8868887026a43ba05ac06d016a0304091cd5f2245030602380b5208e00940b28237064e221c88640b5808e01b46af8b0f049610d2036c02f008e02d403681230de200941ed8591278e1c0c16a82070181048e03680b5008e00bc01283af07b60e0c000816706d2048c3c38c3a8247164439a87030dfe058427a8ab280db02d4023802f062a0a040c2802507a2048c08a806d0a3225ec25780c18b1a00ca036c5e706d201b406083e916d23e7c3ce917d1f5e4c241ce820f169e46aa005c00b1d9906860058dee814f002c05340478016011a06ec00b01b9006600c8a96833f002c10e419d80320c820cdc00b1439013e005804e80eb002c03a4199801628020cbc00b0c810616005868e82f3006442540af801602ba0bbc00b1461058e0058a5a82bf002c5334151801627da091c00b03ae011c05a83af0a3e059c01d815e816b002c01780b51ba20da4377812307a21adc35384d30a2a147caec84d9086603040c8893282471bbc09186b702a2002c00081790309048e005964120a2048c1ed414792020c8c0a34123801600bc00081d70a3e14541e584850f26058a00cc00b00310466150812302ed010e02181190f72206c0e688a524a903ee0ae80d0807b0c8c003402b818a3d02000c67302da521c000825f005500060158785000203ec394801b1ba2529412c837b150100ae07d8001003637440158199007a0b640cb41998002006c6e8802b016e012407d878500020064a8b85e508f900ae3c280fb0e5252940154197a93606ca0a3c14724e249b421f8f5482d304dc09c415d82ba14640b482d915ca0004062851f18ce31cc6388a51178631a20b4c15d078e197c49788b105b200040b4415d8ce6119c16c8ae502b9065606283dd180103460c2852301a2324c0628197032a00ca0cbc0c5031b147c08fc00b023d050e01792008197032c0c6410b89ce050a025c04b0215065628c81f3190d064e0628954832306c45ee84452591046e2f0811a831f14e415882712c71045608a8523031b0afc05c418b898a001a04dc09b2b8906260628ee0830f00bc7704121801604820bcc48305f505de149914082470cbc18b908c817b02f41c3838f0246201a0b7c26306362fc206fc0df018d0106020904c82d3146403a4165801637420b1ca09023d009600b80250163002c058416187c2081a09cc08128a504ae040871e820b411c125907c81831dc455f403b895200040bc403398ce03040198105195a0dd401d41058a4603060198cab195211d409c4033800204ac0608523020a00ca060c12b052e0302095c00114ba0314656812b19520dd435f412b825632b4062886d0a322b8c1ba94031dc20354901412b995a32bc095800100460314677880f10e205840008a5d0a323f5c6524161995204142ca412b8002000c082867d02c9049e239944681830314093812b0002058c11f8052806732bc36981650f920f240608032825732a463380c5195611d409541278a462cfc0628cad02c2000452e816918ce01ac64b80bf024e17fa0b4c1610002297464b846d18cd058e000819882c3002c52e8cab2082049c7f58c9681ab19cc15f81f10f1a000c00083c725e65294329814f0b321b6c01785190a3e0bf406a8415082e16cc00a8017173a09bc22d82030a7a05bc3c883de82af002c0b44147828e2e2c7ac41478872111493a4139818a04ae2018052825341d47a74127967e0de465641238fce08bc1604121810253aa08dc5dd1e09042e08184e90102049a080cab70d1903c634f8c7081373c1c12882451e3d026600583ba8103026404d808081cf00bc05b409b855e066c15840998102046c09081e9013209b40c38189056d0266078809b0312006c04c812303d204046f680e68203026406281e9020217040734101813258c408d8123000607a400580191a8a040444784b302720c1418141018a7e04a4a53409b813258c40788081024604040528d050606006c2d885c128b60a1c04d4101856e0202073c14701cd03c6040811b024657e45bf4099829e026404083cf02c2046c09081e90bee0eac46286910e12042a04cc081079e) (ReplayFast.packedGroup 6 0x1e9c0ba817318660144039406d86320cac197911100624432035c58b0195018e005806300a603ec01786630252128c8074063814e014a02ec023022e00ca000c0010165016e0008b4680ab00044d3404f800201ea026c0011825012e81582371fb23d0c046918880930cec01240438cc6002a01bc0c501da053c510402983b210d42228b0e804b00040c880010016495c33180d1088e3d4a010c35101790066000818c802b03140008075023d003e9cd800f002a0cc40a789651dbe541a007c019001e4e6c077400f829e106c000896504be2d1c005800f00a63d8c04f8128801f002c4b28015001e3d0c0a080d31dc213747a584b902da3d32007c00b12ca34a43e9881d0672003c09880d308a23b8426e9249097205b4927400f801634a43e987a50f9a48ac90093912c46488c2fe836523121f6c02a800f068a47ca00cc0150672002c2ee8ed52026043c10287d3103a106c80380631135005600582a7002a20940a7804320060c5c800401580160a9c0a783312005002e7a88015224200a49068019006e463c0058317009647ea00cc029241a009404d8019002a023c20d9121002a008402180e8806f00a49069121006e026c92a8019002a17f491b85ef0662137c92c841b2459002e04d800b24a9010e4ed8d7e8053053c00a402581360064017801500420a040bf4019803248b49cd80148033111492a4015a4aa41fc02d91bf224200942a7922d20fe005451b8281027e1a2401480490cb60d44096924b0032356c26081710085012683f80251286153c9168eaf103e1e9c0784029804a00547a889db0016125c8c7401981ee03d400c4025a242005483f833b027e042c92c4019a3f64f649254015a0fe48341979120801701544a1922d0a9e036a002c68d155a0402000c00101aa0012000c00b000208dc06285fd01ad0006339846725e6526c02780c50002197c57c8015168a19745958063167a2c342b98295018500563398467000a0da40db400b850200141b4800b0002197c06282b7002a0ebc7a88f471daa3c2430f807d0672177431d813d013a22240ef882107da114c22a880f017e01e43da80e1010600ca00ac0150182008a00ac019018a0014065886d0a32035432a801480330314002836900020adc1d781df07da201c3f38171056209844f2813b018a00141b483af03be0fb440387e7009e006458688f7167900660358194802b05742168ee0800b032c0678015009e16642cf80190a3e001401980df02a6028417440198a46049c5914015809e061c065878d024e04ca005c00b2936032c3c682650a3e116c00a84168017002c065804f016e044c1e3400b804a002c31e800105622a94062836900324c2c7f988390ce60f1c436846707be013404b80a88033013c31e80010562031400584490cbe19cc23380190f1200a4338899b046e067c57d80dd0302036200cc67308ce013c31e8001056203141b4800b0cbe006432b8113046e067c57880dd1692066c04540198ce6119c55283c710da0f7c714810c8017000431e8ff48003002c060804f00da00bc16c814f003200040ae8049083a2bbc0cc860f00d62ba200cc00105b21adc005804f06d2135428f80c10ce6119c0ae801900da0126062837c803310744d5844d0331002e16c865f01e612dc090810700320a04062920d0016026404392051b52050a005c0f30242006402e804f001603140008049016e147c8658bf912ca24ca04cc0f302420064058805d827202940568178801703cc09080190cae224409b80f30242002c062805c8017195c448800a80bb195c00c8001016e0174a7382d105562b0c8ff405d8382073c02e80c90d290066083865f018a026428a910f28c602bc32b889116f600649018049240210dc90540af81ce0c5200cc019015d048601780b715ca03cc28a9493031103ce0278121005e02dc86580f281cf013c0b481e90446039a090c6571122048400086b7038904de0568018809f0524027804704bd013e0a4802f0ce605b406080c504be0da40a4865f001203ec0a4816505b2000409b854f00de2dd41ff837d078e05f43908c4d009e1afc57541498196057c0ae878d25e6000c28c8075030605ea061c0c302924a9c20f87551295057e06a825e829319448ef87eb0581025e0b8814916f22fa404b83c511b105263c089df0291049e0f8812682932f044728c16827705dc8218162826f0304062813b04be008c0a4924f273604da0a4c13b018a586451984348277197c07d825f004a19cc0628023029e04dc0b68b74826f41f40be81491855049e09b807502a504365dd87bd178103fe0938feb076a0e62078cf51224206ec8c74075829e00160018519000a1e3429180cf030e524c28f8185006601d43c9829f0b321a8409d810c800b01ec28f80ff2736148c28c80b9006602cc0d180050dbe01d2059c0f10d3e02cc0af41a3888601d20c8c07b00a5061e06780b6830b13ac0c2417b8f2624042098599004605ec0c840df81be00ca0c2c41b016e097c9ff86b7000a39cc113407f8e9601fa053c0a71ec5025e04b8bba82c3148c062814b03ea4bcc08f414b818a052c291811e808b1dfc022415b8bca139c35d4133a7a22ffa023c081008d02860df80a081df03bc099400d898e003205ac0b510e9006604080188293002407540f3818a035e770815c8183))) (q (ReplayFast.packedGroup 5 0x3ef2002c005005e00140098005019e001c007801500224d540b3804f0f9a4e440628343161e10d468580f8800f001c0178004800f001c002801f0bca106c01884ed007d007e01b8007800a097c00a80130012003c12f822d26aa013c3e6939f04b20d4400e8145000e0e14062800b0092418c7e58fba803b0d445c9818f02d60ac2009c68902b6052c02b4011822a0e0a003c39300b10016002800f000e053c008822d046e02d49fe833501760442008c007029e003c00280130022031400e8af68023004c003902b029e004400281b90042031400f4013800a00440038b0927b2053c062902b0082003c10287d3103a0074009833520fa3bac22890708027003c126899c80230314003800b0bba00140098011002a007e007801d003e0cd40919070803f003c015808d230d004e00a800f00260314003800501da00740258495003e04b200ec37d066a01ba009c007000a007412c8011896e196c1a880e300620044081812b002604d2018d59302c2275a00ec0150082003c1168007000a096481588c1040a268c3e78fd90f2e007419a9071011242bc85c8077216d0076007802b01d6267496680772585001e002800f002a001c08380c7066a4a1c0758445119d001600a801d0012001400e8d5f0d124bc401880710109007600283af04be259400e803b018a064c037832f1dbd00160028009038900160318005018a002c0248b0f020a017a002c00f00c6028c2fe80a300ca1114033906700ba0cec0024067896e2c2c151406595d201948338005046a0cec7734065896e2c2c85a4063818a0762016c33b005901864ea8317065e41aa02fc0d31f75001e1948006809b04bc4f34033818a01840008c17009a017c0bb80331801017e02f8c1480c3017c030806b18590186026837518221edc0bb403383c611e4019405f80d6148c60840338c121a741ba803280bb416483082331dfd013e08d8204806701fc0b7402389aa00044ab85e500be139c0ce840d002610c47684007865e001a00ec001029900464f680650315000602781f10f0e16842af8569003a148c28c8075000201a400880e510f20182000c0330046000402e815518e100064f780010171008e019802326ca018408b841080c300cc07d805d18d631a42468066808719a4021400f80c20064039800f00c200cc1ca807b104a01e426482c902da018a03dc07b0d6e01cc0078395006601f439982c9098e583c1e640738502055c039407d80e622cc1408156801f020400782811166065c42b400f85020684030800f1faa053c3b3808105020dc404a80dc80f7148c0394079872a132c1e6407380c20492028c89b103e) (q (ReplayFast.packedGroup 4 0x2c2e881150502004c15b9419001a00b2002c00f003204540118004801f0064018822d004a009c00e802104b2097432d800f002200dc0178e570616125c00b8c4e802300d40488815103e20fc3d3863509ee524c9e78010803b009c0768019005200bc00e8258803300c430e801f00da045400c86b6800b001408e403389fe00ca01cc005223d00de002911280630014823402d800a4472015c005222100860028f08803f00148874013800a3f52008c0052229003e002911a800f03ec0228150800b0054003800f12ca016c0028021003d003e062800f002a0042007c00f000e2be4003805b00560adc02380128057001c02d8369075e3f3c40787b5001e0b0c0f180ff1679008602686650231007e00280608023007c12182450021007e002802102b2092c07e4013800a042400f80130cca00aa003c00704bd00ae002814f108d001e00a8007018a0086002892a800f001c00a8005018a042200fc31d0079004e0029269066a4232003c22d04b2007c062800f002a001c6af804108521f4c40e85d70012001400a82ed001e02ac51b81ed0b86004a003c009000d007e00a822d005e1b6c007935508521f444458005005a1de401380390cca0c947de80cd0d3a1692009c005028d004600291dc800f0014016877900722004484832501a6) (ReplayFast.packedGroup 2 0xcb0002000c0628005080200aa002c3df022a001406280550071001600a80c50072006400780050042096408a8007004600da003c031006a03ec021805306d2002c2e8822d001a024c0b6802d00a20024084802b06a257ec3908c730066006c003400d8062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35136 : (runProg 6 (evenMask 217) (s35136,get4 s35136 0) p35136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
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
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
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
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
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
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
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
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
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
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h68 h76 h82 h88 h90 h96 h100 h102 h103 h108 h116 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s35136 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3593,(R Z6946 u88 88),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4767,(R Z7502 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5464 u38 38) u100 100) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2652,(R Z6354 u88 88),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z221 65),Z3793,(R Z7094 u88 88),(R u65 Z221 65)⟩,⟨Z1076,Z4891,(R Z7628 u118 118),Z1076⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R Z5772 u100 100),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R u49 Z2932 49),Z6566,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4186,(R Z7191 u82 82),(R u65 Z437 65)⟩,⟨Z1251,Z5203,Z7755,Z1251⟩,⟨(R Z2214 u44 44),(R Z5978 u68 68),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3152 127),(R (R Z6746 u68 68) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z692,(R Z4482 u103 103),(R (R Z7291 u82 82) u116 116),Z692⟩,⟨(R u76 Z1440 76),Z5340,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6162 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z6842 u68 68),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3642,Z6981,(R u65 Z26 65)⟩,⟨Z962,Z4793,(R Z7521 u88 88),Z962⟩,⟨Z1770,Z5491,Z1770,Z1770⟩,⟨(R u49 Z2707 49),Z6404,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z275,Z3847,Z7119,Z275⟩,⟨Z1092,Z5076,(R Z7649 u116 116),Z1092⟩,⟨Z2108,(R (R (R Z5794 u38 38) u102 102) u103 103),Z2108,Z2108⟩,⟨(R u26 Z2984 26),(R Z6620 u116 116),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u76 Z496 76),Z4238,(R (R (R Z7213 u82 82) u88 88) u118 118),(R u76 Z496 76)⟩,⟨(R u26 Z1295 26),Z5243,(R Z7791 u116 116),(R u26 Z1295 26)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6030,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3197,(R (R Z6763 u68 68) u82 82),Z3197,Z3197⟩⟩,⟨⟨Z717,(R (R (R Z4592 u38 38) u102 102) u103 103),(R Z7351 u118 118),Z717⟩,⟨Z1492,Z5361,Z1492,Z1492⟩,⟨Z2504,(R Z6194 u82 82),Z2504,Z2504⟩,⟨Z3351,(R Z6865 u68 68),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3701,(R (R Z7034 u116 116) u118 118),(R u1 Z43 1)⟩,⟨Z981,(R (R Z4829 u38 38) u102 102),(R (R Z7549 u88 88) u116 116),Z981⟩,⟨Z1830,(R (R Z5618 u38 38) u102 102),Z1830,Z1830⟩,⟨(R Z2779 u38 38),Z6448,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u15 Z315 15),Z3880,(R Z7143 u118 118),(R u15 Z315 15)⟩,⟨(R Z1153 u31 31),Z5135,(R Z7687 u118 118),(R Z1153 u31 31)⟩,⟨Z2145,(R (R Z5810 u38 38) u102 102),Z2145,Z2145⟩,⟨(R u63 Z3024 63),Z6700,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4290,(R (R Z7236 u82 82) u118 118),(R u79 Z556 79)⟩,⟨(R u26 Z1314 26),(R (R Z5279 u38 38) u102 102),(R Z7831 u116 116),(R u26 Z1314 26)⟩,⟨Z2344,Z6080,Z2344,Z2344⟩,⟨(R u63 Z3232 63),(R (R Z6795 u68 68) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4620 u38 38) u102 102),(R (R Z7409 u88 88) u118 118),(R u79 Z744 79)⟩,⟨(R u32 (R u26 Z1512 26) 32),(R (R Z5389 u38 38) u102 102),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u113 Z2534 113),(R Z6232 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,Z6891,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3745,(R Z7065 u116 116),(R u65 Z128 65)⟩,⟨Z1023,(R (R Z4871 u38 38) u102 102),(R Z7576 u118 118),Z1023⟩,⟨Z2001,(R (R Z5679 u38 38) u102 102),Z2001,Z2001⟩,⟨Z2865,Z6520,Z2865,Z2865⟩⟩,⟨⟨Z378,Z4028,(R Z7167 u116 116),Z378⟩,⟨(R u32 Z1190 32),(R Z5171 u103 103),Z7717,(R u32 Z1190 32)⟩,⟨(R u108 Z2173 108),Z5847,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3095 u44 44),(R (R Z6729 u68 68) u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z647 79),Z4360,(R (R Z7262 u82 82) u116 116),(R u79 Z647 79)⟩,⟨Z1389,Z5308,Z1389,Z1389⟩,⟨Z2378,Z6124,Z2378,Z2378⟩,⟨(R u127 Z3257 127),(R Z6820 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4696,Z7473,(R u15 Z762 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5409,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2550 49),Z6290,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3521,(R Z6910 u82 82),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3615,(R Z6952 u88 88),(R u1 Z8 1)⟩,⟨Z922,(R Z4774 u100 100),(R Z7506 u88 88),Z922⟩,⟨(R Z1733 u38 38),(R Z5472 u100 100),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2664,(R Z6360 u88 88),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z232 65),Z3810,Z7100,(R u65 Z232 65)⟩,⟨Z1080,Z4899,Z7634,Z1080⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5779 u100 100),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u113 Z2947 113),Z6580,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4194,(R (R Z7199 u82 82) u116 116),(R u65 Z447 65)⟩,⟨Z1280,Z5207,Z7765,Z1280⟩,⟨(R u108 Z2223 108),(R Z5994 u68 68),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3163 127),(R (R (R Z6750 u68 68) u82 82) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z703,(R (R (R Z4553 u38 38) u100 100) u102 102),(R Z7310 u88 88),Z703⟩,⟨Z1464,Z5345,Z1464,Z1464⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6170 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3295 127),(R Z6847 u68 68),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,(R Z6998 u116 116),(R u65 Z30 65)⟩,⟨Z967,Z4797,(R Z7527 u88 88),Z967⟩,⟨Z1788,Z5498,Z1788,Z1788⟩,⟨(R u113 Z2738 113),Z6414,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z285,Z3859,(R Z7125 u116 116),Z285⟩,⟨Z1096,Z5085,Z7654,Z1096⟩,⟨Z2121,(R (R Z5798 u38 38) u102 102),Z2121,Z2121⟩,⟨Z2997,Z6640,Z2997,Z2997⟩⟩,⟨⟨Z512,Z4248,(R Z7217 u82 82),Z512⟩,⟨(R u26 Z1299 26),Z5255,(R Z7796 u118 118),(R u26 Z1299 26)⟩,⟨Z2300,Z6040,Z2300,Z2300⟩,⟨Z3210,(R (R Z6776 u68 68) u116 116),Z3210,Z3210⟩⟩,⟨⟨Z721,(R (R Z4597 u38 38) u102 102),Z7387,Z721⟩,⟨Z1496,(R Z5376 u100 100),Z1496,Z1496⟩,⟨(R u49 Z2515 49),(R Z6202 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3372,(R (R Z6871 u68 68) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,(R Z7040 u82 82),(R u65 Z68 65)⟩,⟨Z985,Z4835,(R (R Z7554 u88 88) u116 116),Z985⟩,⟨Z1871,(R (R Z5623 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u63 Z2814 63),Z6472,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3885,(R Z7149 u116 116),(R u79 Z334 79)⟩,⟨Z1171,(R Z5154 u100 100),Z7693,Z1171⟩,⟨Z2155,(R (R Z5814 u38 38) u102 102),Z2155,Z2155⟩,⟨(R u127 Z3051 127),(R Z6708 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4298,(R Z7241 u82 82),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1356,(R (R Z5283 u38 38) u102 102),(R Z7841 u116 116),Z1356⟩,⟨Z2349,Z6100,Z2349,Z2349⟩,⟨(R u63 Z3238 63),(R (R Z6799 u68 68) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4636 u103 103),(R Z7431 u116 116),(R u79 Z748 79)⟩,⟨(R u32 Z1516 32),(R Z5395 u103 103),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2538 113),Z6244,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3465,Z6897,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z148,Z3758,(R Z7080 u118 118),Z148⟩,⟨Z1048,(R (R Z4875 u38 38) u102 102),(R Z7586 u118 118),Z1048⟩,⟨Z2035,(R (R (R Z5755 u38 38) u100 100) u102 102),Z2035,Z2035⟩,⟨Z2878,Z6534,Z2878,Z2878⟩⟩,⟨⟨(R Z401 u68 68),Z4040,(R Z7171 u116 116),(R Z401 u68 68)⟩,⟨(R u32 Z1196 32),Z5188,(R Z7732 u118 118),(R u32 Z1196 32)⟩,⟨(R u108 Z2177 108),Z5864,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3101,(R Z6733 u68 68),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z658 79),(R Z4440 u103 103),(R Z7271 u82 82),(R u79 Z658 79)⟩,⟨Z1394,Z5312,Z1394,Z1394⟩,⟨Z2386,Z6132,Z2386,Z2386⟩,⟨(R u127 Z3261 127),(R (R Z6827 u68 68) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4712,(R (R Z7486 u116 116) u118 118),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u32 Z1623 32),Z5414,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2594,Z6298,Z2594,Z2594⟩,⟨Z3538,(R (R Z6915 u82 82) u118 118),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R (R Z6957 u88 88) u118 118),(R u1 Z18 1)⟩,⟨Z941,Z4781,(R Z7512 u88 88),Z941⟩,⟨(R Z1737 u38 38),(R (R Z5477 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2668,(R Z6372 u88 88),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z239 65),Z3817,Z7108,(R u65 Z239 65)⟩,⟨Z1084,Z5058,Z7639,Z1084⟩,⟨Z2089,(R Z5785 u100 100),Z2089,Z2089⟩,⟨(R u113 Z2956 113),(R Z6592 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z455,Z4208,(R (R Z7204 u82 82) u88 88),Z455⟩,⟨(R Z1286 u90 90),Z5215,(R Z7774 u118 118),(R Z1286 u90 90)⟩,⟨(R u108 Z2269 108),(R Z6008 u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3175,(R (R Z6754 u68 68) u82 82),Z3175,Z3175⟩⟩,⟨⟨Z708,(R Z4568 u100 100),(R Z7319 u88 88),Z708⟩,⟨(R Z1471 u31 31),Z5350,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2476 u44 44),(R (R Z6178 u82 82) u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3317,(R Z6852 u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3668,Z7008,Z35⟩,⟨Z972,(R (R Z4804 u38 38) u102 102),(R Z7532 u88 88),Z972⟩,⟨(R (R Z1814 u100 100) u103 103),Z5506,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2745 113),Z6428,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3864,Z7130,(R Z295 u102 102)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R Z5093 u38 38) u102 102),Z7669,(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2133,(R (R Z5802 u38 38) u102 102),Z2133,Z2133⟩,⟨Z3008,(R Z6662 u116 116),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z531 15),Z4256,(R (R Z7225 u82 82) u118 118),(R u15 Z531 15)⟩,⟨(R u26 Z1303 26),(R Z5271 u100 100),(R (R Z7815 u116 116) u118 118),(R u26 Z1303 26)⟩,⟨Z2312,Z6050,Z2312,Z2312⟩,⟨Z3219,(R Z6781 u68 68),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4602 u38 38) u102 102),(R Z7399 u88 88),(R u15 Z727 15)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z5381 u100 100),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u113 Z2526 113),(R Z6212 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3392,(R (R (R Z6881 u68 68) u116 116) u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3721,(R Z7045 u82 82),(R u1 Z89 1)⟩,⟨Z989,(R (R (R Z4859 u38 38) u100 100) u102 102),(R (R Z7562 u88 88) u118 118),Z989⟩,⟨(R Z1893 u38 38),Z5648,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2826 63),(R Z6488 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z353,Z3992,Z7154,Z353⟩,⟨(R Z1179 u88 88),(R (R Z5158 u38 38) u102 102),Z7698,(R Z1179 u88 88)⟩,⟨(R u108 Z2164 108),(R Z5819 u103 103),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3068,(R (R Z6714 u68 68) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4308,(R Z7248 u82 82),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1369,(R Z5289 u103 103),Z1369,Z1369⟩,⟨Z2355,Z6108,Z2355,Z2355⟩,⟨(R u127 Z3249 127),(R (R (R Z6804 u68 68) u88 88) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4648 u103 103),(R Z7450 u116 116),(R u79 Z752 79)⟩,⟨Z1535,Z5399,Z1535,Z1535⟩,⟨(R u49 Z2542 49),Z6256,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3491,(R Z6901 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z164,Z3762,(R Z7085 u88 88),Z164⟩,⟨Z1057,(R Z4879 u103 103),(R Z7594 u116 116),Z1057⟩,⟨Z2039,(R (R (R Z5759 u38 38) u100 100) u102 102),Z2039,Z2039⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z6542,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z4128,(R Z7176 u82 82),(R (R Z405 u68 68) u88 88)⟩,⟨(R u32 Z1200 32),Z5193,(R Z7738 u116 116),(R u32 Z1200 32)⟩,⟨Z2181,(R Z5958 u68 68),Z2181,Z2181⟩,⟨(R u108 Z3116 108),(R Z6737 u68 68),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z671,Z4458,(R Z7277 u82 82),Z671⟩,⟨(R u32 Z1401 32),(R (R Z5318 u38 38) u102 102),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2396 u102 102),Z6140,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3266 63),(R Z6832 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4724,(R Z7490 u88 88),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5436,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2598 49),Z6320,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3566,(R Z6932 u88 88),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,Z6972,(R u65 Z22 65)⟩,⟨Z951,(R Z4789 u100 100),(R Z7516 u88 88),Z951⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5484 u103 103),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2672,(R (R Z6392 u88 88) u116 116),Z2672,Z2672⟩⟩,⟨⟨Z268,Z3829,(R Z7115 u116 116),Z268⟩,⟨Z1088,Z5069,Z7643,Z1088⟩,⟨Z2102,(R (R (R Z5790 u38 38) u102 102) u103 103),Z2102,Z2102⟩,⟨(R u26 Z2969 26),Z6600,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4224 u103 103),(R (R Z7208 u82 82) u88 88),(R Z481 u12 12)⟩,⟨(R u26 Z1291 26),(R Z5237 u100 100),(R Z7779 u116 116),(R u26 Z1291 26)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R Z6022 u68 68) u118 118),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3189,(R (R Z6758 u68 68) u82 82),Z3189,Z3189⟩⟩,⟨⟨Z712,(R Z4580 u100 100),Z7336,Z712⟩,⟨Z1481,Z5356,Z1481,Z1481⟩,⟨(R u108 Z2491 108),(R Z6186 u82 82),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3324,(R (R Z6860 u68 68) u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3684,Z7023,(R u1 Z39 1)⟩,⟨Z977,Z4809,(R Z7538 u88 88),Z977⟩,⟨Z1822,(R (R (R Z5608 u38 38) u100 100) u102 102),Z1822,Z1822⟩,⟨Z2775,(R Z6440 u116 116),Z2775,Z2775⟩⟩,⟨⟨(R Z299 u102 102),Z3874,(R Z7135 u118 118),(R Z299 u102 102)⟩,⟨Z1129,(R (R Z5118 u38 38) u102 102),(R Z7675 u116 116),Z1129⟩,⟨Z2141,(R (R Z5806 u38 38) u102 102),Z2141,Z2141⟩,⟨(R Z3015 u90 90),Z6672,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4275 u100 100),(R Z7229 u82 82),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u26 Z1307 26),(R Z5275 u100 100),(R Z7820 u116 116),(R u26 Z1307 26)⟩,⟨Z2331,Z6062,Z2331,Z2331⟩,⟨Z3226,(R (R Z6791 u68 68) u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4612 u38 38) u102 102),(R Z7404 u88 88),(R u15 Z735 15)⟩,⟨(R u26 Z1506 26),(R (R Z5385 u38 38) u102 102),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2530 113),(R (R Z6224 u82 82) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3417,Z6886,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3735,(R (R Z7050 u82 82) u116 116),(R u1 Z103 1)⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R Z4867 u100 100),(R (R Z7566 u88 88) u118 118),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R Z5673 u38 38) u102 102),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u127 Z2847 127),Z6498,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z366,(R (R Z4014 u38 38) u102 102),Z7159,Z366⟩,⟨Z1185,(R (R Z5162 u38 38) u102 102),Z7704,Z1185⟩,⟨Z2168,(R Z5834 u103 103),Z2168,Z2168⟩,⟨Z3086,(R Z6721 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4336 u38 38) u102 102),(R (R Z7254 u82 82) u116 116),(R u15 Z622 15)⟩,⟨Z1376,Z5296,Z1376,Z1376⟩,⟨Z2364,(R Z6116 u88 88),Z2364,Z2364⟩,⟨(R u127 Z3253 127),(R (R Z6815 u68 68) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4682,Z7460,(R u79 Z757 79)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5404,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2546 49),Z6272,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3500,(R Z6905 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z194,Z3767,(R Z7089 u88 88),Z194⟩,⟨Z1071,Z4886,Z7611,Z1071⟩,⟨Z2049,(R (R Z5764 u100 100) u103 103),Z2049,Z2049⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z6558 u116 116),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4156 u38 38) u102 102),(R (R Z7186 u82 82) u118 118),(R u1 Z421 1)⟩,⟨(R u26 Z1236 26),(R (R Z5199 u38 38) u102 102),Z7750,(R u26 Z1236 26)⟩,⟨Z2203,(R Z5968 u68 68),Z2203,Z2203⟩,⟨(R u63 Z3128 63),(R Z6741 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z688,Z4468,(R (R Z7287 u82 82) u116 116),Z688⟩,⟨(R u32 Z1412 32),Z5323,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2400 u102 102),Z6154,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3270 63),(R Z6838 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4759 u38 38) u102 102),(R (R Z7498 u88 88) u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5441,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6340 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3578,Z6939,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,(R Z6947 u88 88),(R u1 Z4 1)⟩,⟨(R u26 Z875 26),Z4768,(R Z7503 u88 88),(R u26 Z875 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5469 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2653,(R Z6356 u88 88),Z2653,Z2653⟩⟩,⟨⟨(R u65 Z225 65),Z3794,Z7096,(R u65 Z225 65)⟩,⟨Z1077,Z4893,(R Z7631 u116 116),Z1077⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),(R Z5773 u100 100),(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨(R u113 Z2940 113),Z6568,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4188,(R Z7192 u82 82),(R u65 Z440 65)⟩,⟨Z1254,Z5204,(R Z7756 u116 116),Z1254⟩,⟨(R u108 Z2217 108),(R Z5982 u68 68),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3153 127),(R Z6747 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z694,Z4498,(R (R Z7292 u82 82) u118 118),Z694⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5342 u100 100),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6164 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3291 127),(R Z6844 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3644,(R Z6990 u118 118),(R u65 Z27 65)⟩,⟨Z964,Z4794,(R Z7522 u88 88),Z964⟩,⟨Z1774,Z5495,Z1774,Z1774⟩,⟨(R u49 Z2712 49),Z6406,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z276,Z3848,Z7120,Z276⟩,⟨Z1093,(R Z5078 u100 100),(R Z7650 u118 118),Z1093⟩,⟨Z2109,(R (R (R Z5795 u38 38) u102 102) u103 103),Z2109,Z2109⟩,⟨Z2986,(R Z6624 u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z498 76),Z4240,(R (R Z7214 u82 82) u88 88),(R u76 Z498 76)⟩,⟨(R u26 Z1296 26),Z5245,Z7793,(R u26 Z1296 26)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6032,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3200,(R (R Z6765 u68 68) u88 88),Z3200,Z3200⟩⟩,⟨⟨Z718,(R (R Z4593 u38 38) u102 102),Z7352,Z718⟩,⟨Z1493,(R (R (R Z5373 u38 38) u100 100) u102 102),Z1493,Z1493⟩,⟨(R u49 Z2509 49),(R Z6196 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3352,(R (R Z6866 u68 68) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3703,(R Z7035 u116 116),(R u1 Z44 1)⟩,⟨Z982,(R Z4830 u103 103),(R (R Z7550 u88 88) u118 118),Z982⟩,⟨Z1831,(R (R Z5619 u38 38) u102 102),Z1831,Z1831⟩,⟨Z2806,Z6452,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z320 15),Z3881,Z7144,(R u15 Z320 15)⟩,⟨(R Z1154 u31 31),Z5137,Z7688,(R Z1154 u31 31)⟩,⟨Z2146,(R (R Z5811 u38 38) u102 102),Z2146,Z2146⟩,⟨(R u63 Z3025 63),(R (R Z6702 u116 116) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4292,(R Z7237 u82 82),(R u79 Z557 79)⟩,⟨Z1341,(R (R Z5280 u38 38) u102 102),(R Z7832 u118 118),Z1341⟩,⟨Z2345,Z6088,Z2345,Z2345⟩,⟨(R u63 Z3233 63),(R (R Z6796 u68 68) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4624 u103 103),Z7412,(R u79 Z745 79)⟩,⟨(R u32 (R u26 Z1513 26) 32),(R Z5391 u103 103),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u113 Z2535 113),Z6236,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3460,Z6892,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3746,(R Z7068 u88 88),(R u65 Z129 65)⟩,⟨Z1025,(R (R Z4872 u38 38) u102 102),Z7577,Z1025⟩,⟨Z2002,Z5704,Z2002,Z2002⟩,⟨Z2871,(R Z6524 u116 116),Z2871,Z2871⟩⟩,⟨⟨Z383,Z4034,(R Z7168 u118 118),Z383⟩,⟨(R u32 Z1191 32),Z5179,Z7722,(R u32 Z1191 32)⟩,⟨(R u108 Z2174 108),Z5850,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3096 u44 44),(R Z6730 u68 68),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z648 79),Z4364,(R (R Z7263 u82 82) u118 118),(R u79 Z648 79)⟩,⟨Z1390,Z5309,Z1390,Z1390⟩,⟨Z2380,Z6126,Z2380,Z2380⟩,⟨(R u127 Z3258 127),(R Z6822 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4700,(R Z7477 u118 118),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5411,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2551 49),Z6292,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3524,(R Z6911 u82 82),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3616,(R Z6953 u88 88),(R u1 Z9 1)⟩,⟨Z927,(R (R Z4775 u38 38) u102 102),(R (R Z7509 u88 88) u116 116),Z927⟩,⟨(R Z1734 u38 38),(R (R (R Z5473 u38 38) u102 102) u103 103),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2665,(R Z6362 u88 88),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z233 65),Z3813,(R Z7104 u116 116),(R u65 Z233 65)⟩,⟨Z1081,Z4900,Z7635,Z1081⟩,⟨Z2083,(R Z5780 u100 100),Z2083,Z2083⟩,⟨(R u113 Z2952 113),Z6586,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4196,(R (R Z7200 u82 82) u118 118),(R u65 Z449 65)⟩,⟨(R Z1282 u90 90),(R Z5212 u100 100),(R (R Z7766 u116 116) u118 118),(R Z1282 u90 90)⟩,⟨(R u108 Z2224 108),(R Z5996 u68 68),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3164 127),(R (R Z6751 u68 68) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z704,(R (R (R Z4554 u38 38) u100 100) u102 102),(R Z7313 u88 88),Z704⟩,⟨Z1465,Z5346,Z1465,Z1465⟩,⟨Z2454,(R Z6172 u82 82),Z2454,Z2454⟩,⟨(R u127 Z3296 127),(R Z6848 u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R Z6999 u118 118),(R u65 Z31 65)⟩,⟨Z969,Z4798,(R (R Z7528 u88 88) u116 116),Z969⟩,⟨Z1789,Z5503,Z1789,Z1789⟩,⟨(R u113 Z2739 113),Z6416,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z287,Z3860,(R Z7126 u118 118),Z287⟩,⟨Z1110,Z5086,(R Z7657 u116 116),Z1110⟩,⟨Z2122,(R (R Z5799 u38 38) u102 102),Z2122,Z2122⟩,⟨Z3002,(R Z6644 u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z524 15),Z4250,(R Z7218 u82 82),(R u15 Z524 15)⟩,⟨(R u26 Z1300 26),(R (R (R Z5268 u38 38) u100 100) u102 102),Z7802,(R u26 Z1300 26)⟩,⟨Z2301,Z6044,Z2301,Z2301⟩,⟨Z3213,(R (R Z6777 u68 68) u118 118),Z3213,Z3213⟩⟩,⟨⟨Z722,(R (R Z4598 u38 38) u102 102),Z7394,Z722⟩,⟨Z1497,(R Z5378 u100 100),Z1497,Z1497⟩,⟨(R u49 Z2518 49),(R Z6204 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3375,(R Z6873 u68 68),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R Z7042 u82 82),(R u65 Z70 65)⟩,⟨Z986,Z4836,(R (R Z7555 u88 88) u118 118),Z986⟩,⟨Z1885,(R (R Z5624 u38 38) u102 102),Z1885,Z1885⟩,⟨(R u63 Z2815 63),Z6480,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3886,(R Z7150 u118 118),(R u79 Z340 79)⟩,⟨Z1174,(R Z5155 u100 100),(R Z7694 u116 116),Z1174⟩,⟨Z2156,(R (R Z5815 u38 38) u102 102),Z2156,Z2156⟩,⟨(R u127 Z3061 127),(R Z6710 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4300,(R (R Z7245 u82 82) u116 116),(R u76 Z603 76)⟩,⟨(R Z1363 u31 31),(R (R Z5284 u38 38) u102 102),(R Z7850 u116 116),(R Z1363 u31 31)⟩,⟨Z2351,(R Z6102 u82 82),Z2351,Z2351⟩,⟨(R u63 Z3241 63),(R (R Z6800 u68 68) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4638 u103 103),(R Z7442 u118 118),(R u79 Z749 79)⟩,⟨(R u26 Z1517 26),(R Z5396 u103 103),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2539 113),Z6246,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3467,(R Z6898 u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z160,Z3759,(R Z7082 u88 88),Z160⟩,⟨Z1051,(R Z4876 u103 103),Z7587,Z1051⟩,⟨Z2036,(R (R (R Z5756 u38 38) u100 100) u102 102),Z2036,Z2036⟩,⟨Z2883,Z6536,Z2883,Z2883⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4044,(R Z7172 u118 118),(R (R Z402 u68 68) u88 88)⟩,⟨(R u32 Z1197 32),Z5189,Z7734,(R u32 Z1197 32)⟩,⟨(R u108 Z2178 108),Z5869,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u108 Z3107 108),(R (R Z6734 u68 68) u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4450,(R Z7274 u82 82),(R u79 Z659 79)⟩,⟨(R u32 (R u26 Z1395 26) 32),Z5314,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨Z2390,Z6134,Z2390,Z2390⟩,⟨(R u127 Z3262 127),(R Z6828 u68 68),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4716,(R Z7487 u116 116),(R u79 Z786 79)⟩,⟨(R u32 Z1624 32),Z5415,(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u49 Z2595 49),Z6304,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3542,(R Z6916 u82 82),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R Z6958 u88 88),(R u65 Z19 65)⟩,⟨Z948,Z4784,(R Z7513 u88 88),Z948⟩,⟨Z1758,(R (R Z5478 u38 38) u102 102),Z1758,Z1758⟩,⟨Z2669,(R Z6380 u88 88),Z2669,Z2669⟩⟩,⟨⟨Z247,Z3823,Z7109,Z247⟩,⟨Z1085,(R Z5063 u100 100),(R Z7640 u116 116),Z1085⟩,⟨Z2090,(R Z5786 u100 100),Z2090,Z2090⟩,⟨(R u113 Z2958 113),(R Z6594 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z459,(R Z4214 u100 100),(R (R Z7205 u82 82) u88 88),Z459⟩,⟨Z1287,Z5217,Z7775,Z1287⟩,⟨(R u108 Z2271 108),(R Z6016 u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3177,(R (R Z6755 u68 68) u82 82),Z3177,Z3177⟩⟩,⟨⟨Z709,(R Z4572 u100 100),Z7321,Z709⟩,⟨Z1478,Z5351,Z1478,Z1478⟩,⟨(R Z2477 u44 44),(R (R Z6180 u82 82) u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3318,(R (R Z6853 u68 68) u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,Z7015,(R u1 Z36 1)⟩,⟨Z973,(R Z4805 u103 103),(R Z7533 u88 88),Z973⟩,⟨(R Z1817 u103 103),Z5507,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2750 u118 118),Z6434,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R Z296 u102 102),Z3866,Z7131,(R Z296 u102 102)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5099,(R Z7670 u116 116),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2134,(R (R Z5803 u38 38) u102 102),Z2134,Z2134⟩,⟨Z3012,(R Z6664 u116 116),Z3012,Z3012⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4262,(R Z7226 u82 82),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u26 Z1304 26),(R Z5272 u100 100),(R Z7816 u116 116),(R u26 Z1304 26)⟩,⟨Z2318,Z6052,Z2318,Z2318⟩,⟨Z3222,(R Z6783 u68 68),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4604 u38 38) u102 102),(R Z7400 u88 88),(R u15 Z728 15)⟩,⟨(R u32 Z1502 32),(R (R (R Z5382 u38 38) u102 102) u103 103),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u113 Z2527 113),(R Z6218 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,(R (R Z6882 u68 68) u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3722,(R Z7046 u82 82),(R u1 Z90 1)⟩,⟨Z990,(R Z4861 u100 100),(R Z7563 u88 88),Z990⟩,⟨(R Z1894 u38 38),Z5649,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2834 127),Z6492,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z354,Z3998,(R Z7155 u116 116),Z354⟩,⟨(R Z1180 u88 88),(R (R Z5159 u38 38) u102 102),Z7701,(R Z1180 u88 88)⟩,⟨(R u108 Z2165 108),(R Z5820 u103 103),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3071,(R Z6716 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4310,(R Z7250 u82 82),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1370,Z5292,Z1370,Z1370⟩,⟨Z2358,Z6110,Z2358,Z2358⟩,⟨(R u127 Z3250 127),(R (R Z6805 u68 68) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4660,(R Z7451 u118 118),(R u79 Z753 79)⟩,⟨Z1536,Z5400,Z1536,Z1536⟩,⟨(R u49 Z2543 49),Z6260,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3495,(R Z6902 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3763,(R Z7086 u88 88),(R Z165 u12 12)⟩,⟨Z1058,(R Z4882 u103 103),Z7596,Z1058⟩,⟨Z2040,(R (R (R Z5760 u38 38) u100 100) u102 102),Z2040,Z2040⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z6546,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z406,Z4138,(R Z7177 u82 82),Z406⟩,⟨(R u32 Z1202 32),Z5195,(R Z7739 u118 118),(R u32 Z1202 32)⟩,⟨Z2182,(R Z5960 u68 68),Z2182,Z2182⟩,⟨(R Z3119 u116 116),(R Z6738 u68 68),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z678,Z4460,(R Z7279 u82 82),Z678⟩,⟨(R u32 (R u26 Z1405 26) 32),(R Z5319 u103 103),(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨Z2397,Z6144,Z2397,Z2397⟩,⟨(R u63 Z3267 63),(R Z6835 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4728,(R Z7491 u88 88),(R u79 Z793 79)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5437,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u49 Z2610 49),Z6328,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3572,Z6935,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,Z6975,(R u65 Z23 65)⟩,⟨Z953,(R (R Z4790 u38 38) u102 102),(R Z7518 u88 88),Z953⟩,⟨(R Z1762 u100 100),(R Z5485 u103 103),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2673,(R (R Z6396 u88 88) u118 118),Z2673,Z2673⟩⟩,⟨⟨(R Z269 u38 38),Z3830,(R Z7116 u118 118),(R Z269 u38 38)⟩,⟨Z1089,Z5070,Z7645,Z1089⟩,⟨Z2104,(R (R (R Z5791 u38 38) u102 102) u103 103),Z2104,Z2104⟩,⟨Z2977,Z6604,Z2977,Z2977⟩⟩,⟨⟨(R u76 Z486 76),Z4228,(R (R Z7209 u82 82) u88 88),(R u76 Z486 76)⟩,⟨(R u26 Z1292 26),(R (R Z5238 u38 38) u102 102),Z7781,(R u26 Z1292 26)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R (R Z6024 u68 68) u118 118),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3194,(R (R Z6760 u68 68) u82 82),Z3194,Z3194⟩⟩,⟨⟨Z714,(R Z4584 u100 100),(R Z7340 u116 116),Z714⟩,⟨Z1482,Z5358,Z1482,Z1482⟩,⟨(R u108 Z2492 108),(R Z6188 u82 82),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3325,(R (R Z6861 u68 68) u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3686,(R Z7024 u116 116),(R u1 Z40 1)⟩,⟨Z978,Z4810,(R Z7545 u88 88),Z978⟩,⟨Z1824,(R Z5613 u100 100),Z1824,Z1824⟩,⟨(R Z2776 u38 38),(R Z6442 u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z300,Z3875,Z7136,Z300⟩,⟨Z1130,Z5123,Z7684,Z1130⟩,⟨Z2142,(R (R Z5807 u38 38) u102 102),Z2142,Z2142⟩,⟨(R Z3016 u90 90),(R Z6690 u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4276 u100 100),(R Z7231 u82 82),(R u79 Z550 79)⟩,⟨(R u26 Z1308 26),(R Z5276 u100 100),Z7822,(R u26 Z1308 26)⟩,⟨Z2338,Z6066,Z2338,Z2338⟩,⟨(R Z3227 u118 118),(R Z6792 u68 68),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z4616 u38 38) u102 102),(R Z7405 u88 88),(R (R u15 Z741 15) u31 31)⟩,⟨(R u26 Z1507 26),(R (R Z5386 u38 38) u102 102),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2531 113),(R (R Z6226 u82 82) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3420,(R Z6887 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,(R (R Z7051 u82 82) u118 118),(R u1 Z104 1)⟩,⟨(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R (R Z4868 u38 38) u102 102) u103 103),Z7567,(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5676 u38 38) u102 102),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u127 Z2850 127),Z6500,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z369,(R (R Z4016 u38 38) u102 102),(R Z7160 u116 116),Z369⟩,⟨(R u32 Z1187 32),(R (R Z5163 u38 38) u102 102),Z7714,(R u32 Z1187 32)⟩,⟨Z2169,Z5843,Z2169,Z2169⟩,⟨(R Z3092 u44 44),(R Z6722 u68 68),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4340 u103 103),(R (R Z7255 u82 82) u118 118),(R u15 Z634 15)⟩,⟨Z1381,Z5297,Z1381,Z1381⟩,⟨Z2367,Z6118,Z2367,Z2367⟩,⟨(R u127 Z3254 127),(R Z6817 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z758,Z4684,(R Z7465 u116 116),Z758⟩,⟨(R (R Z1549 u90 90) u96 96),Z5405,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2547 49),Z6280,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3506,(R Z6906 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3769,(R Z7091 u88 88),(R u1 Z200 1)⟩,⟨Z1072,Z4887,Z7617,Z1072⟩,⟨Z2050,(R Z5768 u100 100),Z2050,Z2050⟩,⟨Z2912,(R Z6560 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z424 1),Z4172,(R Z7187 u82 82),(R u1 Z424 1)⟩,⟨(R u26 Z1239 26),(R Z5200 u103 103),(R Z7751 u116 116),(R u26 Z1239 26)⟩,⟨Z2204,(R Z5970 u68 68),Z2204,Z2204⟩,⟨(R u63 Z3138 63),(R Z6742 u68 68),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z689,(R Z4476 u100 100),(R (R Z7288 u82 82) u118 118),Z689⟩,⟨(R u76 Z1428 76),Z5324,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2401,Z6156,Z2401,Z2401⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z6839 u68 68),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4760 u103 103),(R (R Z7499 u88 88) u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5442,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6344 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3579,(R Z6943 u116 116),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R Z6948 u88 88),(R u1 Z5 1)⟩,⟨Z887,Z4769,(R Z7504 u88 88),Z887⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5470 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2656,(R Z6358 u88 88),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z226 65),Z3799,Z7097,(R u65 Z226 65)⟩,⟨Z1078,Z4894,(R Z7632 u118 118),Z1078⟩,⟨(R (R Z2080 u102 102) u103 103),(R Z5775 u100 100),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u113 Z2943 113),Z6572,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4190,(R Z7193 u82 82),(R u65 Z441 65)⟩,⟨Z1274,Z5205,Z7758,Z1274⟩,⟨(R u108 Z2218 108),(R Z5990 u68 68),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3154 127),(R (R Z6748 u68 68) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z695,Z4500,(R Z7308 u88 88),Z695⟩,⟨Z1447,(R (R Z5343 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6166,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3292 127),(R (R Z6845 u68 68) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,Z6991,(R u65 Z28 65)⟩,⟨Z965,Z4795,(R Z7524 u88 88),Z965⟩,⟨Z1783,Z5496,Z1783,Z1783⟩,⟨(R u49 Z2717 49),Z6408,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z281,Z3854,Z7121,Z281⟩,⟨Z1094,(R (R Z5079 u38 38) u102 102),Z7651,Z1094⟩,⟨Z2110,(R (R Z5796 u38 38) u102 102),Z2110,Z2110⟩,⟨Z2992,Z6628,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z500 76),Z4242,(R Z7215 u82 82),(R u76 Z500 76)⟩,⟨(R u26 Z1297 26),(R (R Z5249 u38 38) u102 102),(R (R Z7794 u116 116) u118 118),(R u26 Z1297 26)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6034 u82 82),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3201,(R Z6767 u68 68),Z3201,Z3201⟩⟩,⟨⟨Z719,(R (R Z4594 u38 38) u102 102),Z7369,Z719⟩,⟨Z1494,(R (R Z5374 u100 100) u103 103),Z1494,Z1494⟩,⟨(R u49 Z2510 49),(R Z6198 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3357,(R Z6868 u68 68),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3704,(R Z7036 u118 118),(R u1 Z45 1)⟩,⟨Z983,Z4832,(R Z7551 u88 88),Z983⟩,⟨Z1834,(R (R Z5621 u38 38) u102 102),Z1834,Z1834⟩,⟨(R u63 Z2808 63),Z6456,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3882,Z7145,(R u79 Z328 79)⟩,⟨Z1167,(R (R (R Z5148 u38 38) u100 100) u102 102),Z7690,Z1167⟩,⟨Z2153,(R (R Z5812 u38 38) u102 102),Z2153,Z2153⟩,⟨(R u63 Z3037 63),(R (R Z6704 u116 116) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z594 76),Z4294,(R Z7238 u82 82),(R u76 Z594 76)⟩,⟨Z1343,(R (R Z5281 u38 38) u102 102),(R Z7837 u116 116),Z1343⟩,⟨Z2347,(R Z6092 u116 116),Z2347,Z2347⟩,⟨(R u63 Z3234 63),(R (R Z6797 u68 68) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4628 u103 103),Z7422,(R u79 Z746 79)⟩,⟨(R u32 Z1514 32),(R Z5393 u103 103),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2536 113),(R Z6240 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3463,Z6893,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3747,Z7071,(R u65 Z130 65)⟩,⟨Z1045,(R (R Z4873 u38 38) u102 102),Z7581,Z1045⟩,⟨Z2003,(R (R (R (R Z5753 u38 38) u100 100) u102 102) u103 103),Z2003,Z2003⟩,⟨Z2872,(R Z6528 u118 118),Z2872,Z2872⟩⟩,⟨⟨Z394,Z4036,Z7169,Z394⟩,⟨Z1192,Z5182,(R (R Z7730 u116 116) u118 118),Z1192⟩,⟨(R u108 Z2175 108),Z5858,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3097 u44 44),(R (R Z6731 u68 68) u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4434 u38 38) u102 102),(R Z7264 u82 82),(R u79 Z656 79)⟩,⟨Z1392,Z5310,Z1392,Z1392⟩,⟨Z2381,Z6128,Z2381,Z2381⟩,⟨(R u127 Z3259 127),(R Z6823 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4708,(R Z7483 u116 116),(R u15 Z767 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5412,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),(R Z6294 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3525,(R Z6913 u82 82),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3617,(R Z6955 u88 88),(R u1 Z12 1)⟩,⟨Z935,Z4777,(R (R Z7510 u88 88) u118 118),Z935⟩,⟨(R Z1735 u38 38),(R (R Z5474 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2666,(R Z6364 u88 88),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z237 65),Z3814,(R Z7105 u118 118),(R u65 Z237 65)⟩,⟨Z1082,Z4901,Z7636,Z1082⟩,⟨Z2084,(R Z5783 u100 100),Z2084,Z2084⟩,⟨(R u113 Z2953 113),Z6588,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4202,(R (R Z7202 u82 82) u88 88),(R u65 Z450 65)⟩,⟨(R Z1283 u90 90),(R (R Z5213 u38 38) u102 102),(R Z7767 u116 116),(R Z1283 u90 90)⟩,⟨Z2231,(R Z5998 u68 68),Z2231,Z2231⟩,⟨(R u127 Z3165 127),(R (R Z6752 u68 68) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z705,(R (R (R Z4556 u38 38) u100 100) u102 102),(R (R Z7317 u88 88) u116 116),Z705⟩,⟨(R Z1468 u31 31),Z5348,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2469,(R Z6174 u82 82),Z2469,Z2469⟩,⟨(R u127 Z3298 127),(R Z6849 u68 68),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,(R Z7006 u116 116),(R u65 Z32 65)⟩,⟨Z970,Z4800,(R (R Z7529 u88 88) u118 118),Z970⟩,⟨(R (R Z1812 u100 100) u103 103),Z5504,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2743 113),Z6418,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z290,Z3861,Z7127,Z290⟩,⟨(R (R Z1123 u82 82) u88 88),Z5087,Z7659,(R (R Z1123 u82 82) u88 88)⟩,⟨Z2130,(R (R Z5800 u38 38) u102 102),Z2130,Z2130⟩,⟨Z3003,(R Z6648 u118 118),Z3003,Z3003⟩⟩,⟨⟨(R u15 Z525 15),Z4252,(R Z7220 u82 82),(R u15 Z525 15)⟩,⟨(R u26 Z1301 26),(R (R Z5269 u100 100) u103 103),Z7804,(R u26 Z1301 26)⟩,⟨Z2302,(R Z6047 u88 88),Z2302,Z2302⟩,⟨Z3215,(R Z6778 u68 68),Z3215,Z3215⟩⟩,⟨⟨Z723,(R (R Z4600 u38 38) u102 102),(R Z7396 u116 116),Z723⟩,⟨Z1499,(R Z5379 u100 100),Z1499,Z1499⟩,⟨(R u49 Z2524 49),(R Z6208 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3378,(R (R Z6878 u68 68) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3718,(R Z7043 u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z987,Z4837,(R Z7556 u88 88),Z987⟩,⟨Z1886,Z5634,Z1886,Z1886⟩,⟨(R u63 Z2820 63),(R Z6482 u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3986,Z7151,(R u79 Z343 79)⟩,⟨(R Z1176 u88 88),(R Z5156 u100 100),(R Z7695 u118 118),(R Z1176 u88 88)⟩,⟨(R Z2157 u44 44),(R (R Z5816 u38 38) u102 102),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3062 127),(R Z6712 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4302,(R (R Z7246 u82 82) u118 118),(R u108 (R u76 Z604 76) 108)⟩,⟨(R Z1364 u31 31),(R Z5285 u103 103),(R (R Z7852 u116 116) u118 118),(R Z1364 u31 31)⟩,⟨Z2352,(R Z6104 u82 82),Z2352,Z2352⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z6802 u68 68) u88 88),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4640 u103 103),Z7443,(R u79 Z750 79)⟩,⟨(R u26 Z1519 26),Z5397,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2540 113),Z6248,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3488,(R Z6899 u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3760,(R Z7083 u88 88),(R Z162 u12 12)⟩,⟨Z1052,(R Z4877 u103 103),Z7588,Z1052⟩,⟨Z2037,(R (R (R Z5757 u38 38) u100 100) u102 102),Z2037,Z2037⟩,⟨Z2884,Z6538,Z2884,Z2884⟩⟩,⟨⟨(R Z403 u88 88),Z4124,(R Z7173 u82 82),(R Z403 u88 88)⟩,⟨Z1198,Z5190,Z7735,Z1198⟩,⟨Z2179,Z5872,Z2179,Z2179⟩,⟨(R u108 Z3109 108),(R Z6735 u68 68),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z660 79),Z4454,(R (R Z7275 u82 82) u116 116),(R u79 Z660 79)⟩,⟨(R u26 Z1398 26),Z5315,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2393,Z6136,Z2393,Z2393⟩,⟨(R u127 Z3263 127),(R Z6829 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4720,(R Z7488 u118 118),(R u79 Z788 79)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z5417,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u49 Z2596 49),Z6310,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3547,Z6920,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,Z6970,(R u65 Z20 65)⟩,⟨Z949,Z4786,(R Z7514 u88 88),Z949⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5479 u38 38) u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2670,(R Z6388 u88 88),Z2670,Z2670⟩⟩,⟨⟨Z250,Z3826,Z7111,Z250⟩,⟨Z1086,(R (R Z5064 u38 38) u102 102),(R Z7641 u118 118),Z1086⟩,⟨Z2095,(R Z5788 u100 100),Z2095,Z2095⟩,⟨Z2961,(R Z6596 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u26 Z469 26),(R (R Z4218 u38 38) u102 102),(R (R Z7206 u82 82) u88 88),(R u26 Z469 26)⟩,⟨(R u26 Z1289 26),Z5218,Z7776,(R u26 Z1289 26)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z6018 u68 68) u116 116),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3183,(R (R Z6756 u68 68) u82 82),Z3183,Z3183⟩⟩,⟨⟨Z710,(R Z4576 u100 100),Z7331,Z710⟩,⟨Z1479,(R Z5353 u100 100),Z1479,Z1479⟩,⟨Z2478,(R Z6182 u82 82),Z2478,Z2478⟩,⟨Z3319,(R (R Z6854 u68 68) u118 118),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3680,(R Z7020 u118 118),(R u1 Z37 1)⟩,⟨Z974,Z4806,(R (R Z7536 u88 88) u116 116),Z974⟩,⟨Z1819,Z5508,Z1819,Z1819⟩,⟨Z2768,Z6436,Z2768,Z2768⟩⟩,⟨⟨(R Z297 u102 102),Z3868,Z7133,(R Z297 u102 102)⟩,⟨(R (R Z1127 u82 82) u118 118),Z5100,Z7672,(R (R Z1127 u82 82) u118 118)⟩,⟨Z2135,(R (R Z5804 u38 38) u102 102),Z2135,Z2135⟩,⟨(R Z3013 u90 90),(R Z6668 u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4266,(R Z7227 u82 82),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u26 Z1305 26),(R Z5273 u100 100),(R Z7817 u118 118),(R u26 Z1305 26)⟩,⟨Z2327,Z6056,Z2327,Z2327⟩,⟨(R Z3224 u118 118),(R Z6784 u68 68),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4606 u38 38) u102 102),(R Z7401 u88 88),(R u15 Z731 15)⟩,⟨(R u32 Z1503 32),(R (R Z5383 u38 38) u102 102),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2528 113),(R Z6220 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,(R (R Z6883 u68 68) u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3724,(R Z7047 u82 82),(R u1 Z91 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z4864 u100 100),(R (R (R Z7564 u88 88) u116 116) u118 118),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R Z1896 u38 38),(R (R (R Z5663 u38 38) u100 100) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2837 127),Z6494,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z364,Z4000,(R Z7156 u118 118),Z364⟩,⟨Z1181,(R (R Z5160 u38 38) u102 102),(R Z7702 u116 116),Z1181⟩,⟨(R u108 Z2166 108),(R Z5824 u103 103),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3073,(R (R Z6717 u68 68) u88 88),Z3073,Z3073⟩⟩,⟨⟨Z618,Z4320,(R Z7251 u82 82),Z618⟩,⟨Z1371,Z5294,Z1371,Z1371⟩,⟨Z2360,Z6112,Z2360,Z2360⟩,⟨(R u127 Z3251 127),(R Z6808 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4664,(R Z7458 u116 116),(R u79 Z754 79)⟩,⟨Z1546,Z5401,Z1546,Z1546⟩,⟨(R u49 Z2544 49),Z6264,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3496,(R (R Z6903 u82 82) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3764,(R Z7087 u88 88),(R Z166 u12 12)⟩,⟨Z1063,Z4884,(R Z7602 u116 116),Z1063⟩,⟨Z2047,(R (R Z5761 u100 100) u103 103),Z2047,Z2047⟩,⟨(R (R Z2909 u88 88) u118 118),Z6548,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4152 u100 100),(R Z7179 u82 82),(R u1 Z414 1)⟩,⟨Z1205,Z5196,Z7740,Z1205⟩,⟨Z2187,(R (R Z5962 u68 68) u82 82),Z2187,Z2187⟩,⟨Z3124,(R Z6739 u68 68),Z3124,Z3124⟩⟩,⟨⟨Z684,Z4464,(R (R Z7280 u82 82) u116 116),Z684⟩,⟨(R u32 (R u26 Z1407 26) 32),Z5320,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R Z2398 u102 102),Z6146,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z6836 u68 68) u116 116),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4732,(R Z7494 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5439,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u113 Z2632 113),Z6334,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3574,Z6936,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R Z6979 u116 116),(R u65 Z24 65)⟩,⟨Z960,(R Z4791 u103 103),(R (R Z7519 u88 88) u116 116),Z960⟩,⟨(R Z1763 u102 102),(R Z5486 u103 103),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2700,(R Z6398 u88 88),Z2700,Z2700⟩⟩,⟨⟨(R Z270 u38 38),Z3831,Z7117,(R Z270 u38 38)⟩,⟨Z1090,Z5071,Z7646,Z1090⟩,⟨Z2105,(R (R (R Z5792 u38 38) u102 102) u103 103),Z2105,Z2105⟩,⟨(R u26 Z2978 26),Z6608,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u76 Z489 76),Z4232,(R (R Z7211 u82 82) u88 88),(R u76 Z489 76)⟩,⟨(R u26 Z1293 26),Z5240,Z7783,(R u26 Z1293 26)⟩,⟨(R u108 Z2280 108),(R Z6026 u68 68),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3195,(R (R (R Z6761 u68 68) u82 82) u116 116),Z3195,Z3195⟩⟩,⟨⟨Z715,(R Z4588 u100 100),Z7342,Z715⟩,⟨Z1483,Z5359,Z1483,Z1483⟩,⟨(R u108 Z2497 108),(R Z6190 u82 82),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3326,(R Z6862 u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3688,Z7026,(R u1 Z41 1)⟩,⟨Z979,Z4811,(R Z7546 u88 88),Z979⟩,⟨Z1825,(R Z5614 u100 100),Z1825,Z1825⟩,⟨(R Z2777 u38 38),(R Z6444 u118 118),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3876,Z7137,(R u15 Z308 15)⟩,⟨Z1133,(R (R Z5129 u38 38) u102 102),(R (R Z7685 u116 116) u118 118),Z1133⟩,⟨Z2143,(R (R Z5808 u38 38) u102 102),Z2143,Z2143⟩,⟨(R Z3017 u90 90),(R Z6692 u116 116),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4278 u38 38) u102 102),(R Z7232 u82 82),(R u79 Z551 79)⟩,⟨(R u26 Z1310 26),(R (R (R Z5277 u38 38) u102 102) u103 103),(R Z7827 u116 116),(R u26 Z1310 26)⟩,⟨Z2342,Z6068,Z2342,Z2342⟩,⟨(R Z3228 u118 118),(R (R Z6793 u68 68) u88 88),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4617 u38 38) u102 102),(R Z7407 u88 88),(R u79 Z742 79)⟩,⟨Z1510,(R (R Z5387 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u113 Z2532 113),(R (R Z6228 u82 82) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3452,Z6888,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,(R Z7052 u82 82),(R u65 Z126 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R Z4869 u38 38) u102 102),Z7571,(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R Z1922 u102 102),(R (R Z5677 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2855 u103 103),Z6504,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z372,(R Z4018 u103 103),(R Z7161 u118 118),Z372⟩,⟨Z1188,(R (R Z5164 u38 38) u102 102),(R Z7715 u116 116),Z1188⟩,⟨Z2170,Z5844,Z2170,Z2170⟩,⟨Z3093,(R Z6725 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z645 79),Z4348,(R Z7256 u82 82),(R u79 Z645 79)⟩,⟨Z1382,Z5304,Z1382,Z1382⟩,⟨(R Z2374 u38 38),Z6120,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3255 127),(R Z6818 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4688,Z7467,(R u15 Z760 15)⟩,⟨(R Z1550 u96 96),Z5406,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2548 49),(R Z6284 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3517,(R Z6907 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3773,(R (R Z7092 u88 88) u116 116),(R u1 Z201 1)⟩,⟨Z1074,Z4888,Z7622,Z1074⟩,⟨Z2076,(R Z5770 u100 100),Z2076,Z2076⟩,⟨(R u49 Z2920 49),(R Z6562 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4176,(R (R Z7188 u82 82) u88 88),(R u1 Z426 1)⟩,⟨(R u26 Z1242 26),Z5201,(R Z7752 u118 118),(R u26 Z1242 26)⟩,⟨(R Z2210 u44 44),(R (R Z5974 u68 68) u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3140 63),(R Z6744 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z690,(R (R Z4478 u38 38) u102 102),(R Z7289 u82 82),Z690⟩,⟨Z1429,Z5325,Z1429,Z1429⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6158 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3272 63),(R Z6840 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4762,(R Z7500 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5445 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),Z6346,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3589,(R Z6944 u118 118),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3614,(R Z6949 u88 88),(R u1 Z7 1)⟩,⟨Z917,Z4772,(R Z7505 u88 88),Z917⟩,⟨Z1712,(R Z5471 u100 100),Z1712,Z1712⟩,⟨Z2658,(R Z6359 u88 88),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z227 65),Z3800,Z7098,(R u65 Z227 65)⟩,⟨Z1079,Z4898,Z7633,Z1079⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z5776 u100 100),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u113 Z2946 113),Z6578,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4192,(R Z7195 u82 82),(R u65 Z446 65)⟩,⟨Z1277,Z5206,(R Z7763 u116 116),Z1277⟩,⟨(R u108 Z2219 108),(R Z5992 u68 68),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3162 127),(R (R Z6749 u68 68) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z702,Z4502,(R Z7309 u88 88),Z702⟩,⟨Z1452,(R Z5344 u103 103),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6168,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3293 127),(R (R Z6846 u68 68) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,Z6992,(R u65 Z29 65)⟩,⟨Z966,Z4796,(R Z7525 u88 88),Z966⟩,⟨Z1785,Z5497,Z1785,Z1785⟩,⟨(R u49 Z2719 49),Z6410,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z284,Z3858,Z7124,Z284⟩,⟨Z1095,Z5084,Z7653,Z1095⟩,⟨Z2116,(R (R Z5797 u38 38) u102 102),Z2116,Z2116⟩,⟨Z2994,Z6632,Z2994,Z2994⟩⟩,⟨⟨(R Z510 u90 90),Z4244,(R Z7216 u82 82),(R Z510 u90 90)⟩,⟨(R u26 Z1298 26),Z5254,(R Z7795 u116 116),(R u26 Z1298 26)⟩,⟨Z2295,(R Z6036 u82 82),Z2295,Z2295⟩,⟨Z3209,(R Z6768 u68 68),Z3209,Z3209⟩⟩,⟨⟨Z720,(R (R Z4596 u38 38) u102 102),Z7376,Z720⟩,⟨Z1495,(R Z5375 u100 100),Z1495,Z1495⟩,⟨(R u49 Z2514 49),(R Z6200 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3359,(R Z6870 u68 68),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3706,(R (R Z7039 u82 82) u88 88),(R u65 Z66 65)⟩,⟨Z984,Z4834,(R Z7553 u88 88),Z984⟩,⟨Z1837,(R (R Z5622 u38 38) u102 102),Z1837,Z1837⟩,⟨(R u63 Z2811 63),Z6460,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3883,Z7148,(R u79 Z331 79)⟩,⟨Z1168,(R Z5153 u100 100),Z7691,Z1168⟩,⟨Z2154,(R (R Z5813 u38 38) u102 102),Z2154,Z2154⟩,⟨(R u127 Z3049 127),(R Z6706 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4296,(R Z7239 u82 82),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1355,(R (R Z5282 u38 38) u102 102),Z7839,Z1355⟩,⟨Z2348,(R Z6096 u118 118),Z2348,Z2348⟩,⟨(R u63 Z3237 63),(R (R Z6798 u68 68) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4634 u103 103),Z7424,(R u79 Z747 79)⟩,⟨(R u32 Z1515 32),(R Z5394 u103 103),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2537 113),Z6242,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3464,Z6895,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3756,(R Z7079 u116 116),(R Z139 u68 68)⟩,⟨Z1046,(R (R Z4874 u38 38) u102 102),(R Z7585 u116 116),Z1046⟩,⟨Z2030,(R (R (R Z5754 u38 38) u100 100) u102 102),Z2030,Z2030⟩,⟨Z2875,Z6532,Z2875,Z2875⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4038,(R (R Z7170 u116 116) u118 118),(R (R Z400 u68 68) u88 88)⟩,⟨(R u32 Z1193 32),Z5183,(R Z7731 u116 116),(R u32 Z1193 32)⟩,⟨(R u108 Z2176 108),Z5859,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u108 Z3100 108),(R Z6732 u68 68),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4436 u38 38) u102 102),(R (R Z7270 u82 82) u118 118),(R u79 Z657 79)⟩,⟨Z1393,Z5311,Z1393,Z1393⟩,⟨Z2384,Z6130,Z2384,Z2384⟩,⟨(R u127 Z3260 127),(R (R Z6826 u68 68) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4710,(R Z7484 u118 118),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u32 Z1617 32),Z5413,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R Z6296 u88 88),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3536,(R (R Z6914 u82 82) u116 116),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3618,(R (R Z6956 u88 88) u116 116),(R u1 Z15 1)⟩,⟨Z940,Z4780,(R Z7511 u88 88),Z940⟩,⟨Z1736,(R (R Z5476 u38 38) u102 102),Z1736,Z1736⟩,⟨Z2667,(R Z6368 u88 88),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z238 65),Z3816,Z7106,(R u65 Z238 65)⟩,⟨Z1083,Z4903,Z7637,Z1083⟩,⟨Z2086,(R Z5784 u100 100),Z2086,Z2086⟩,⟨(R u113 Z2955 113),(R Z6590 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4204,(R (R Z7203 u82 82) u88 88),(R u65 Z452 65)⟩,⟨(R Z1285 u90 90),(R Z5214 u103 103),(R Z7773 u116 116),(R Z1285 u90 90)⟩,⟨Z2241,(R Z6000 u68 68),Z2241,Z2241⟩,⟨(R u127 Z3166 127),(R (R Z6753 u68 68) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z706,(R Z4564 u100 100),(R (R Z7318 u88 88) u118 118),Z706⟩,⟨(R Z1470 u31 31),Z5349,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2475 u44 44),(R Z6176 u82 82),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R Z3316 u96 96),(R Z6850 u68 68),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3666,(R Z7007 u118 118),(R u65 Z34 65)⟩,⟨Z971,(R Z4803 u100 100),(R Z7530 u88 88),Z971⟩,⟨(R (R Z1813 u100 100) u103 103),Z5505,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2744 113),Z6420,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z294,Z3863,Z7128,Z294⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z5090,Z7666,(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2131,(R (R Z5801 u38 38) u102 102),Z2131,Z2131⟩,⟨Z3005,Z6660,Z3005,Z3005⟩⟩,⟨⟨(R u15 Z529 15),Z4254,(R (R Z7224 u82 82) u116 116),(R u15 Z529 15)⟩,⟨(R u26 Z1302 26),(R Z5270 u100 100),Z7814,(R u26 Z1302 26)⟩,⟨Z2303,(R Z6048 u88 88),Z2303,Z2303⟩,⟨Z3216,(R (R Z6779 u68 68) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4601 u38 38) u102 102),(R Z7397 u118 118),(R u15 Z726 15)⟩,⟨Z1500,(R Z5380 u100 100),Z1500,Z1500⟩,⟨(R u113 Z2525 113),(R Z6210 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,(R Z6880 u68 68),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3719,(R Z7044 u82 82),Z88⟩,⟨Z988,(R (R Z4840 u38 38) u102 102),(R (R Z7561 u88 88) u116 116),Z988⟩,⟨Z1887,Z5636,Z1887,Z1887⟩,⟨(R u63 Z2821 63),(R Z6484 u116 116),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z349 u103 103),Z3988,Z7152,(R Z349 u103 103)⟩,⟨(R Z1177 u88 88),(R (R (R Z5157 u38 38) u102 102) u103 103),Z7696,(R Z1177 u88 88)⟩,⟨(R u108 Z2163 108),(R Z5818 u103 103),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3063 127),(R Z6713 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4306,(R Z7247 u82 82),(R u108 (R u76 Z607 76) 108)⟩,⟨(R Z1366 u31 31),(R Z5288 u103 103),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2354,Z6106,Z2354,Z2354⟩,⟨(R u127 Z3248 127),(R (R (R Z6803 u68 68) u88 88) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4644 u103 103),Z7444,(R u79 Z751 79)⟩,⟨Z1534,Z5398,Z1534,Z1534⟩,⟨Z2541,Z6252,Z2541,Z2541⟩,⟨Z3489,Z6900,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3761,(R Z7084 u88 88),(R Z163 u12 12)⟩,⟨Z1053,(R Z4878 u103 103),Z7590,Z1053⟩,⟨Z2038,(R (R (R Z5758 u38 38) u100 100) u102 102),Z2038,Z2038⟩,⟨(R (R Z2906 u116 116) u118 118),Z6540,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z4126,(R (R Z7174 u82 82) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨(R u32 Z1199 32),Z5192,Z7737,(R u32 Z1199 32)⟩,⟨Z2180,(R Z5956 u68 68),Z2180,Z2180⟩,⟨(R u108 Z3113 108),(R Z6736 u68 68),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z669,Z4456,(R (R Z7276 u82 82) u118 118),Z669⟩,⟨(R u32 Z1399 32),(R Z5317 u100 100),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2395 u102 102),Z6138,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3265 63),(R Z6830 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4722,(R Z7489 u88 88),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R (R Z5434 u38 38) u102 102),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u49 Z2597 49),Z6316,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3564,Z6931,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,Z6971,(R u65 Z21 65)⟩,⟨Z950,Z4787,(R Z7515 u88 88),Z950⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5480 u38 38) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2671,(R (R Z6390 u88 88) u116 116),Z2671,Z2671⟩⟩,⟨⟨Z261,Z3828,Z7114,Z261⟩,⟨Z1087,Z5066,Z7642,Z1087⟩,⟨Z2096,(R (R (R Z5789 u38 38) u102 102) u103 103),Z2096,Z2096⟩,⟨Z2965,Z6598,Z2965,Z2965⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4220 u38 38) u102 102),(R (R Z7207 u82 82) u88 88),(R u26 Z478 26)⟩,⟨(R u26 Z1290 26),Z5219,Z7778,(R u26 Z1290 26)⟩,⟨(R u108 Z2274 108),(R (R Z6020 u68 68) u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3184,(R (R Z6757 u68 68) u82 82),Z3184,Z3184⟩⟩,⟨⟨Z711,(R Z4578 u100 100),Z7332,Z711⟩,⟨Z1480,(R (R Z5354 u38 38) u102 102),Z1480,Z1480⟩,⟨(R Z2479 u44 44),(R Z6184 u82 82),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3320,(R Z6855 u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3683,Z7021,(R u1 Z38 1)⟩,⟨Z976,Z4807,(R (R Z7537 u88 88) u118 118),Z976⟩,⟨Z1821,(R (R Z5589 u38 38) u102 102),Z1821,Z1821⟩,⟨(R Z2774 u38 38),(R Z6438 u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z298 u102 102),Z3873,(R Z7134 u116 116),(R Z298 u102 102)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),Z5101,Z7674,(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨Z2136,(R (R Z5805 u38 38) u102 102),Z2136,Z2136⟩,⟨(R Z3014 u90 90),Z6670,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4274 u100 100),(R Z7228 u82 82),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u26 Z1306 26),(R Z5274 u100 100),Z7819,(R u26 Z1306 26)⟩,⟨Z2328,Z6060,Z2328,Z2328⟩,⟨(R Z3225 u118 118),(R (R Z6790 u68 68) u116 116),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4608 u38 38) u102 102),(R Z7402 u88 88),(R u15 Z732 15)⟩,⟨(R u32 Z1504 32),(R (R Z5384 u38 38) u102 102),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2529 113),(R (R Z6222 u82 82) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3399,(R Z6884 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R Z7049 u82 82),(R u1 Z92 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z4865 u100 100),(R (R Z7565 u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R (R Z1918 u102 102) u103 103),(R Z5668 u100 100),(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R u127 Z2841 127),Z6496,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z365,Z4002,Z7157,Z365⟩,⟨(R u32 Z1184 32),(R (R Z5161 u38 38) u102 102),(R Z7703 u118 118),(R u32 Z1184 32)⟩,⟨Z2167,(R Z5833 u103 103),Z2167,Z2167⟩,⟨Z3082,(R Z6719 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4334 u38 38) u102 102),(R Z7253 u82 82),(R u15 Z621 15)⟩,⟨Z1375,Z5295,Z1375,Z1375⟩,⟨Z2361,(R Z6114 u88 88),Z2361,Z2361⟩,⟨(R u127 Z3252 127),(R Z6809 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4680,(R Z7459 u118 118),(R u79 Z755 79)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5402,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2545 49),Z6268,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3498,(R Z6904 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3765,(R Z7088 u88 88),(R Z167 u12 12)⟩,⟨Z1070,Z4885,Z7604,Z1070⟩,⟨Z2048,(R (R Z5762 u100 100) u103 103),Z2048,Z2048⟩,⟨(R (R Z2910 u88 88) u116 116),Z6556,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4154 u38 38) u102 102),(R (R Z7185 u82 82) u116 116),(R u1 Z415 1)⟩,⟨Z1235,(R Z5198 u100 100),(R Z7745 u116 116),Z1235⟩,⟨Z2189,(R (R Z5964 u68 68) u82 82),Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R Z6740 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z686,Z4466,(R Z7282 u82 82),Z686⟩,⟨(R u26 Z1409 26),Z5321,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R Z2399 u102 102),Z6148,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3269 63),(R (R Z6837 u68 68) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4758 u100 100),(R Z7497 u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5440,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),Z6336,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3575,Z6937,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R Z6980 u118 118),(R u65 Z25 65)⟩,⟨Z961,Z4792,(R (R Z7520 u88 88) u118 118),Z961⟩,⟨Z1765,(R Z5487 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2706 49),(R Z6400 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3832,Z7118,(R Z272 u38 38)⟩,⟨Z1091,Z5072,Z7648,Z1091⟩,⟨Z2107,(R (R (R Z5793 u38 38) u102 102) u103 103),Z2107,Z2107⟩,⟨(R u26 Z2981 26),Z6616,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z492,Z4236,(R (R (R Z7212 u82 82) u88 88) u116 116),Z492⟩,⟨(R u26 Z1294 26),Z5241,(R Z7784 u116 116),(R u26 Z1294 26)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6028 u68 68),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3196,(R (R (R Z6762 u68 68) u82 82) u118 118),Z3196,Z3196⟩⟩,⟨⟨Z716,(R (R (R Z4590 u38 38) u102 102) u103 103),(R Z7350 u116 116),Z716⟩,⟨Z1490,Z5360,Z1490,Z1490⟩,⟨(R u108 Z2498 108),(R Z6192 u82 82),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3328,(R Z6863 u68 68),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3697,Z7033,(R u1 Z42 1)⟩,⟨Z980,Z4812,(R Z7548 u88 88),Z980⟩,⟨Z1828,(R Z5615 u100 100),Z1828,Z1828⟩,⟨(R Z2778 u38 38),Z6446,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3879,(R Z7142 u116 116),(R u15 Z309 15)⟩,⟨Z1142,Z5134,(R Z7686 u116 116),Z1142⟩,⟨Z2144,(R (R Z5809 u38 38) u102 102),Z2144,Z2144⟩,⟨Z3018,(R Z6696 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z555 79),Z4288,(R (R Z7235 u82 82) u116 116),(R u79 Z555 79)⟩,⟨(R u26 Z1311 26),(R (R Z5278 u38 38) u102 102),Z7829,(R u26 Z1311 26)⟩,⟨Z2343,Z6076,Z2343,Z2343⟩,⟨(R Z3229 u118 118),(R (R Z6794 u68 68) u88 88),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4618 u38 38) u102 102),(R (R Z7408 u88 88) u116 116),(R u79 Z743 79)⟩,⟨(R u32 (R u26 Z1511 26) 32),(R (R Z5388 u38 38) u102 102),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u113 Z2533 113),(R Z6230 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3456,Z6890,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3742,(R Z7054 u88 88),(R u65 Z127 65)⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R Z4870 u38 38) u102 102),(R Z7575 u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z1978,(R (R Z5678 u38 38) u102 102),Z1978,Z1978⟩,⟨Z2859,Z6512,Z2859,Z2859⟩⟩,⟨⟨Z377,(R Z4020 u103 103),Z7162,Z377⟩,⟨Z1189,(R Z5166 u103 103),(R Z7716 u118 118),Z1189⟩,⟨Z2172,Z5846,Z2172,Z2172⟩,⟨(R Z3094 u44 44),(R (R Z6728 u68 68) u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z646 79),Z4356,(R Z7257 u82 82),(R u79 Z646 79)⟩,⟨Z1388,Z5307,Z1388,Z1388⟩,⟨Z2377,Z6122,Z2377,Z2377⟩,⟨(R u127 Z3256 127),(R Z6819 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4692,(R Z7472 u118 118),(R u32 (R u15 Z761 15) 32)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5407,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2549 49),(R Z6288 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3519,(R Z6908 u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3774,(R (R Z7093 u88 88) u118 118),(R u1 Z213 1)⟩,⟨Z1075,Z4890,(R Z7627 u116 116),Z1075⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),(R Z5771 u100 100),(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨(R u49 Z2921 49),(R Z6564 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4180,(R Z7190 u82 82),(R u65 Z434 65)⟩,⟨Z1248,Z5202,Z7753,Z1248⟩,⟨(R Z2212 u44 44),(R (R Z5976 u68 68) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3151 127),(R (R Z6745 u68 68) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z691,(R (R Z4480 u38 38) u102 102),(R (R (R Z7290 u82 82) u116 116) u118 118),Z691⟩,⟨(R u76 Z1430 76),Z5326,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6160 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z6841 u68 68),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4764,(R Z7501 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5451,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2645 u116 116),(R Z6350 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3591,Z6945,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35136 ok35136)

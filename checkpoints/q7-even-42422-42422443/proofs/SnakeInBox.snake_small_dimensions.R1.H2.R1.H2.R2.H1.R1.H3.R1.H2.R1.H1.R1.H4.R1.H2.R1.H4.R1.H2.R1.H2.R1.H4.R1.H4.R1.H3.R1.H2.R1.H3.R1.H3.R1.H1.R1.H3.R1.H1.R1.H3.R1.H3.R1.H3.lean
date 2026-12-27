import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s27639 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (node (lf 4094009387) (lf 8855364996966898057270) (lf 4094009387) (lf 4094009387)) (node (lf 1513271052682723344) (lf 122608163455032) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 113643749955258445950943288) (lf 9002857866071852417044) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 112709673787531) (lf 131951059927056) (lf 112709673787531) (lf 112709673787531)) (node (lf 67624059232299) (lf 9298239987019668127816) (lf 67624059232299) (lf 67624059232299)) (node (lf 48933972287513) (lf 1098989367538212938) (lf 48933972287513) (lf 48933972287513)) (node (lf 2056383) (lf 972870984980430890) (lf 2056383) (lf 2056383))) (node (node (lf 5838675991) (lf 14362001432) (lf 5838675991) (lf 5838675991)) (node (lf 97926090784102505085681668) (lf 12818104328) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106994141370981130044981282) (lf 891806189405683720) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522847) (lf 9002956967253887303740) (lf 3522847) (lf 3522847))) (node (node (lf 8117288054694580748428) (lf 918836583665713196) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 120410282221707) (lf 1004411578487455764) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194287) (lf 765688906225369100) (lf 16175194287) (lf 16175194287)) (lf 3227987))) (node (node (node (lf 4630618117) (lf 16107044931) (lf 4630618117) (lf 4630618117)) (node (lf 1581201) (lf 109963645616186) (lf 1581201) (lf 1581201)) (node (lf 1089990970752647314) (lf 891816086688284732) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255266875) (lf 9003001981259928535060) (lf 8255266875) (lf 8255266875))) (node (node (lf 13892722831) (lf 5637505048) (lf 13892722831) (lf 13892722831)) (node (lf 35738222026781) (lf 13825114190) (lf 35738222026781) (lf 35738222026781)) (node (lf 67626072694859) (lf 118760074444888) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249050817) (lf 9003001997752602951730) (lf 17249050817) (lf 17249050817))) (node (node (lf 84628054252200188107210760) (lf 10469343260) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 127008023060679) (lf 118760074313736) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986815079) (lf 111055640920072) (lf 7986815079) (lf 7986815079)) (node (lf 3227955) (lf 990899677141106756) (lf 3227955) (lf 3227955))) (node (node (lf 1319055) (lf 1135019264605519916) (lf 1319055) (lf 1319055)) (node (lf 42336231399437) (lf 105014769303590) (lf 42336231399437) (lf 42336231399437)) (node (lf 8255332403) (lf 76972793724940) (lf 8255332403) (lf 8255332403)) (lf 3539291))) (node (node (node (lf 40133852274697) (lf 9297861653864642740240) (lf 40133852274697) (lf 40133852274697)) (node (lf 102816619585683) (lf 9298059838636526469184) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327403610133) (lf 945863680263340100) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389566525) (lf 891816085010481190) (lf 8389566525) (lf 8389566525))) (node (node (lf 87970662170764) (lf 1080963973643681816) (lf 87970662170764) (lf 87970662170764)) (node (lf 16980123837) (lf 1135026961187029076) (lf 16980123837) (lf 16980123837)) (node (lf 68725718605909) (lf 76969572139016) (lf 68725718605909) (lf 68725718605909)) (node (lf 3522823) (lf 909835981346619448) (lf 3522823) (lf 3522823))) (node (node (lf 8043618171440365453450) (lf 9297996768450533867548) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57730333745223) (lf 122604942196748) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925227) (lf 972885277557686280) (lf 1925227) (lf 1925227)) (lf 3522875)) (node (node (lf 4362346525) (lf 9297978763947629002798) (lf 4362346525) (lf 4362346525)) (node (lf 121509793800333) (lf 12818645030) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727329300565) (lf 9002956940865608237068) (lf 68727329300565) (lf 68727329300565)) (lf 3309929))) (node (node (node (lf 13624270987) (lf 9298023783451228373008) (lf 13624270987) (lf 13624270987)) (node (lf 65424767508531) (lf 138551351017536) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804116164807) (lf 1004421477447696454) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153060609204125884) (lf 882798990016839722) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 7748434236364146507923) (lf 109956800512024) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11806492703664705601568) (lf 138554572243056) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 121510666272924) (lf 945837291111350280) (lf 121510666272924) (lf 121510666272924)) (node (lf 3293461) (lf 120953259130936) (lf 3293461) (lf 3293461))) (node (node (lf 103914386186389) (lf 136349911810076) (lf 103914386186389) (lf 103914386186389)) (node (lf 118760746303684) (lf 1098955282677751820) (lf 118760746303684) (lf 118760746303684)) (node (lf 8389533741) (lf 666609713215078412) (lf 8389533741) (lf 8389533741)) (lf 3211591)) (node (node (lf 10847144907794593103878) (lf 9297996782744185028662) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1071978770998050958) (lf 1099000916034355242) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712130791) (lf 801722104512135188) (lf 16712130791) (lf 16712130791)) (lf 3252619)))) (node (node (node (node (lf 548869) (lf 100060054863916) (lf 548869) (lf 548869)) (node (lf 1433647) (lf 117659958689846) (lf 1433647) (lf 1433647)) (node (lf 63228026216531) (lf 115461539381304) (lf 63228026216531) (lf 63228026216531)) (node (lf 113643749955257345633878072) (lf 8117450179329202356244) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 918820095555379338) (lf 85764859985944) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 103916399648923) (lf 1135019264605585484) (lf 103916399648923) (lf 103916399648923)) (node (lf 12691760790363645214744) (lf 1004421478253002834) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1958111) (lf 972875381952938034) (lf 1958111) (lf 1958111))) (node (node (lf 14429642899) (lf 1135026961187029016) (lf 14429642899) (lf 14429642899)) (node (lf 112163609419970) (lf 122607492284424) (lf 112163609419970) (lf 112163609419970)) (node (lf 1990891) (lf 1098971775351734280) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 990895279094595644) (lf 3309863) (lf 3309863))) (node (node (lf 8117414157133615890572) (lf 900825483422728236) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 129206509461643) (lf 945837291984273428) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911023) (lf 801717703244398604) (lf 16040911023) (lf 16040911023)) (lf 3424599))) (node (node (node (lf 1543577607) (lf 864770297587499024) (lf 1543577607) (lf 1543577607)) (node (lf 1466419) (lf 113262180548666) (lf 1466419) (lf 1466419)) (node (lf 64327403610195) (lf 1004418178241675324) (lf 64327403610195) (lf 64327403610195)) (node (lf 16980599003) (lf 97860293378086) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892706439) (lf 136347495268376) (lf 13892706439) (lf 13892706439)) (node (lf 68723570860061) (lf 117661569302606) (lf 68723570860061) (lf 68723570860061)) (node (lf 138003542139091) (lf 1098997064119607384) (lf 138003542139091) (lf 138003542139091)) (node (lf 1157563659344281792) (lf 909830483788398648) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 3959660571) (lf 9297942725255005323292) (lf 3959660571) (lf 3959660571)) (node (lf 118211393151111) (lf 122610311200776) (lf 118211393151111) (lf 118211393151111)) (node (lf 6912794663) (lf 6979780616) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 9003002008747719229510) (lf 3359031) (lf 3359031))) (node (node (lf 1269903) (lf 1117010363385823276) (lf 1269903) (lf 1269903)) (node (lf 6241755205) (lf 14965735462) (lf 6241755205) (lf 6241755205)) (node (lf 16443662547) (lf 846753702739410956) (lf 16443662547) (lf 16443662547)) (lf 3293533))) (node (node (node (lf 9740205143287027277830) (lf 9664036880) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16443220147) (lf 9298077853035035983936) (lf 16443220147) (lf 16443220147)) (node (lf 64327135043605) (lf 990899676537126980) (lf 64327135043605) (lf 64327135043605)) (node (lf 139105067245789) (lf 990895278289027110) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3422724115) (lf 981886979388424216) (lf 3422724115) (lf 3422724115)) (node (lf 1564735) (lf 1135039055815114836) (lf 1564735) (lf 1564735)) (node (lf 68725718556749) (lf 945832893064773640) (lf 68725718556749) (lf 68725718556749)) (node (lf 3260681) (lf 108858631045176) (lf 3260681) (lf 3260681))) (node (node (lf 51129505521677) (lf 8855301932278463594524) (lf 51129505521677) (lf 51129505521677)) (node (lf 4899512329) (lf 1004410478438940684) (lf 4899512329) (lf 4899512329)) (node (lf 7449960523) (lf 972886377069330440) (lf 7449960523) (lf 7449960523)) (lf 3440961)) (node (node (lf 10805813393) (lf 9298023799943902789678) (lf 10805813393) (lf 10805813393)) (node (lf 120960038027404) (lf 122606955462698) (lf 120960038027404) (lf 120960038027404)) (node (lf 13724936101522781798484) (lf 1098955282677825548) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3244397))) (node (node (node (lf 7453250302387237781643) (lf 7896134284241535614992) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135252682399922) (lf 8855355999663247949896) (lf 135252682399922) (lf 135252682399922)) (node (lf 8191327264458147414166) (lf 1098987168514957382) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007727) (lf 990885382684344362) (lf 1007727) (lf 1007727))) (node (node (lf 46731190542357) (lf 1135017065582231576) (lf 46731190542357) (lf 46731190542357)) (node (lf 1153027620231151776) (lf 12818571320) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 778331) (lf 1098959680723648520) (lf 778331) (lf 778331)) (node (lf 3490073) (lf 7748515319844572790844) (lf 3490073) (lf 3490073))) (node (node (lf 121508719730843) (lf 819750793317302316) (lf 121508719730843) (lf 121508719730843)) (node (lf 50033081294923) (lf 860280997248581652) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429734147099646853164) (lf 7231790286609372577804) (lf 13429734147099646853164) (lf 13429734147099646853164)) (lf 3342663)) (node (node (lf 58827831894059) (lf 105565330604086) (lf 58827831894059) (lf 58827831894059)) (node (lf 7583948877) (lf 1004413779524010034) (lf 7583948877) (lf 7583948877)) (node (lf 16577880247) (lf 891794094777892884) (lf 16577880247) (lf 16577880247)) (lf 3506553)))) (node (node (node (node (lf 1138823) (lf 13423370312) (lf 1138823) (lf 1138823)) (node (lf 11745452175) (lf 138550679928886) (lf 11745452175) (lf 11745452175)) (node (lf 102158438002440724053245970) (lf 122610311200824) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140754200477940) (lf 9002920916466635718676) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1171471) (lf 1080949679992307736) (lf 1171471) (lf 1171471)) (node (lf 138001260044443) (lf 119860458373196) (lf 138001260044443) (lf 138001260044443)) (node (lf 14564376776) (lf 115455701016658) (lf 14564376776) (lf 14564376776)) (node (lf 8658067577) (lf 7748479285549995622450) (lf 8658067577) (lf 8658067577))) (node (node (lf 963870385950048390) (lf 1117024657037197336) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 47834057990151) (lf 107764957872136) (lf 47834057990151) (lf 47834057990151)) (node (lf 860261) (lf 909824986230177800) (lf 860261) (lf 860261)) (node (lf 3391789) (lf 8117459212916736180292) (lf 3391789) (lf 3391789))) (node (node (lf 221207) (lf 981890277923356716) (lf 221207) (lf 221207)) (node (lf 8634004080183119200394) (lf 1004421474092253204) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584211049) (lf 9002812825677532119052) (lf 7584211049) (lf 7584211049)) (lf 3227993))) (node (node (node (lf 4764917767) (lf 1080943082922508304) (lf 4764917767) (lf 4764917767)) (node (lf 11289920815357227327522) (lf 9150566947541339553850) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 51132995624981) (lf 122608163815484) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846250203) (lf 108856349229094) (lf 16846250203) (lf 16846250203))) (node (node (lf 9346855575561) (lf 864786790262095896) (lf 9346855575561) (lf 9346855575561)) (node (lf 68723570745373) (lf 131955220676686) (lf 68723570745373) (lf 68723570745373)) (node (lf 138003407855819) (lf 1098999263142862940) (lf 138003407855819) (lf 138003407855819)) (node (lf 3219847) (lf 103361072824376) (lf 3219847) (lf 3219847))) (node (node (lf 10537361547) (lf 8855256896282189807644) (lf 10537361547) (lf 10537361547)) (node (lf 8486466154191170060422) (lf 134153237331976) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642343) (lf 909830483788398600) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211577) (lf 9003002015344788996178) (lf 3211577) (lf 3211577))) (node (node (lf 1564823) (lf 16643981356) (lf 1564823) (lf 1564823)) (node (lf 6241755149) (lf 122608700391462) (lf 6241755149) (lf 6241755149)) (node (lf 16846315731) (lf 7748515293456293724172) (lf 16846315731) (lf 16846315731)) (lf 3195235))) (node (node (node (lf 5033271307) (lf 6863008529720864587792) (lf 5033271307) (lf 5033271307)) (node (lf 1548437) (lf 1116998268757901376) (lf 1548437) (lf 1548437)) (node (lf 103367511432038939215151174) (lf 122608700686404) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141304224719037) (lf 107759119400998) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10403094675) (lf 900825483422728216) (lf 10403094675) (lf 10403094675)) (node (lf 516143) (lf 131955757547606) (lf 516143) (lf 516143)) (node (lf 12839492372788973043788) (lf 1098955282677071880) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3244301) (lf 111057654333496) (lf 3244301) (lf 3244301))) (node (node (lf 51131384569869) (lf 8855337961075482624028) (lf 51131384569869) (lf 51131384569869)) (node (lf 7047159881) (lf 945860934504169484) (lf 7047159881) (lf 7047159881)) (node (lf 16040943787) (lf 1098989367538040840) (lf 16040943787) (lf 16040943787)) (lf 3547567)) (node (node (lf 319523) (lf 117659421818926) (lf 319523) (lf 319523)) (node (lf 7449731147) (lf 1004411579963850794) (lf 7449731147) (lf 7449731147)) (node (lf 16980582645) (lf 945837291111497748) (lf 16980582645) (lf 16980582645)) (lf 3211631))) (node (node (node (lf 42334217707533) (lf 1080943082922999824) (lf 42334217707533) (lf 42334217707533)) (node (lf 66524816023607) (lf 8043744296414825070664) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777753) (lf 972888583004946506) (lf 1777753) (lf 1777753)) (node (lf 2105595) (lf 7969840210036866383914) (lf 2105595) (lf 2105595))) (node (node (lf 10182981046451145187346) (lf 1080976068271767576) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 680003) (lf 14966128703) (lf 680003) (lf 680003)) (node (lf 1827031) (lf 103358119854088) (lf 1827031) (lf 1827031)) (node (lf 3440925) (lf 7969885255928744820796) (lf 3440925) (lf 3440925))) (node (node (lf 103914654638221) (lf 900819985864507436) (lf 103914654638221) (lf 103914654638221)) (node (lf 99739700883462732043010058) (lf 122605479067668) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211051) (lf 9002677717688710758412) (lf 7584211051) (lf 7584211051)) (lf 3293515)) (node (node (lf 129205167055019) (lf 8855337975369133785142) (lf 129205167055019) (lf 129205167055019)) (node (lf 7583948817) (lf 1004423675128807474) (lf 7583948817) (lf 7583948817)) (node (lf 9150697582724241866934) (lf 81370840236052) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3375485)))) (node (node (node (node (lf 872488965) (lf 1597524) (lf 872488965) (lf 872488965)) (node (lf 1071961176664260750) (lf 7527136375461634375738) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605092909203) (lf 134148203995192) (lf 133605092909203) (lf 133605092909203)) (node (lf 140754200461528) (lf 8117540251321749930004) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 5301723143) (lf 102258474057752) (lf 5301723143) (lf 5301723143)) (node (lf 9224227824150619963546) (lf 138552156323916) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1794139) (lf 1099000918718709842) (lf 1794139) (lf 1794139)) (node (lf 8658034753) (lf 882803390479368242) (lf 8658034753) (lf 8658034753))) (node (node (lf 48932092846101) (lf 837755296490553372) (lf 48932092846101) (lf 48932092846101)) (node (lf 98531217821732469624815622) (lf 122608834625544) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 827461) (lf 1098976173398310920) (lf 827461) (lf 827461)) (node (lf 3457327) (lf 945863680867319876) (lf 3457327) (lf 3457327))) (node (node (lf 778263) (lf 1135012667535654956) (lf 778263) (lf 778263)) (node (lf 5167996997) (lf 122605479460884) (lf 5167996997) (lf 5167996997)) (node (lf 17181843694) (lf 909804095509299212) (lf 17181843694) (lf 17181843694)) (lf 3359067))) (node (node (node (lf 13355901063) (lf 7084252365015470014480) (lf 13355901063) (lf 13355901063)) (node (lf 12282388627) (lf 9298276008120105762874) (lf 12282388627) (lf 12282388627)) (node (lf 64327672078421) (lf 909834889686761540) (lf 64327672078421) (lf 64327672078421)) (node (lf 2072701) (lf 120952453529638) (lf 2072701) (lf 2072701))) (node (node (lf 2214731785) (lf 900819985864507416) (lf 2214731785) (lf 2214731785)) (node (lf 12685107357) (lf 14362001492) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029609626) (lf 134155384815720) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293443) (lf 972885277557686328) (lf 3293443) (lf 3293443))) (node (node (lf 14698111123) (lf 7379535384781250838556) (lf 14698111123) (lf 14698111123)) (node (lf 57729259987013) (lf 1004384090159480844) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040712) (lf 103361072824328) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359035) (lf 1098999263142936668) (lf 3359035) (lf 3359035))) (node (node (lf 8191210140627507527822) (lf 1135043453861691436) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6241755149) (lf 122609640030246) (lf 6241755149) (lf 6241755149)) (node (lf 2007157) (lf 9002893890470824935436) (lf 2007157) (lf 2007157)) (lf 3178857))) (node (node (node (lf 10403029131) (lf 102264245534736) (lf 10403029131) (lf 10403029131)) (node (lf 134153036513428) (lf 8855419045659984740416) (lf 134153036513428) (lf 134153036513428)) (node (lf 135804250415315) (lf 909835982755938374) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153060609606975676) (lf 1098993765584617510) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14161207443) (lf 12885426200) (lf 14161207443) (lf 14161207443)) (node (lf 1564847) (lf 136354072559706) (lf 1564847) (lf 1564847)) (node (lf 121510733389981) (lf 81367618715656) (lf 121510733389981) (lf 121510733389981)) (node (lf 3490065) (lf 1098993765584617528) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736280076) (lf 10469670940) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 119310502125765) (lf 1004421473555382284) (lf 119310502125765) (lf 119310502125765)) (node (lf 1126030764498567338) (lf 118754235842568) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3260741)) (node (node (lf 56628540203047) (lf 7084387493895012302902) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405532717199) (lf 972870984376451114) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147447) (lf 765693304271880212) (lf 8121147447) (lf 8121147447)) (lf 3195253))) (node (node (node (lf 81000834017453136398098442) (lf 8855401004873196158992) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1405189058262908952) (lf 131954818023496) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 66526426882121) (lf 1004423676739420234) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105535) (lf 7305793452179133595690) (lf 2105535) (lf 2105535))) (node (node (lf 10537312403) (lf 13825064984) (lf 10537312403) (lf 10537312403)) (node (lf 1728707) (lf 76972189384712) (lf 1728707) (lf 1728707)) (node (lf 876647) (lf 801734195516096520) (lf 876647) (lf 876647)) (node (lf 3408159) (lf 7969903270327254335548) (lf 3408159) (lf 3408159))) (node (node (lf 121506572181645) (lf 1116992771199516716) (lf 121506572181645) (lf 121506572181645)) (node (lf 120410416455883) (lf 882810540257738772) (lf 120410416455883) (lf 120410416455883)) (node (lf 110620845065368920025317422) (lf 891789696731234316) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3260753)) (node (node (lf 128655344124075) (lf 8855355989767643299894) (lf 128655344124075) (lf 128655344124075)) (node (lf 7583899665) (lf 1098983324385181746) (lf 7583899665) (lf 7583899665)) (node (lf 66528306077785) (lf 7453331363877431509012) (lf 66528306077785) (lf 66528306077785)) (lf 3359103))))) (node (node (node (node (node (lf 90117) (lf 9663963152) (lf 90117) (lf 90117)) (node (lf 3020251149) (lf 12214501430) (lf 3020251149) (lf 3020251149)) (node (lf 1513271052548505616) (lf 107764957872184) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 113643749955258445950812216) (lf 7305793440084505690132) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 112710479093899) (lf 136349106503696) (lf 112710479093899) (lf 112710479093899)) (node (lf 94902964506261946789871642) (lf 113263388508236) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 66526426865689) (lf 1099000918181838922) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023663) (lf 9003001993354556440618) (lf 2023663) (lf 2023663))) (node (node (lf 3691175955) (lf 1117010363385823256) (lf 3691175955) (lf 3691175955)) (node (lf 97926681079912863791333380) (lf 14965587976) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 909820588183601160) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 8117540273311982485564) (lf 3162407) (lf 3162407))) (node (node (lf 8117414157133615939732) (lf 12482723884) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 129206375243915) (lf 909808494965243924) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040943823) (lf 7969759128750899150860) (lf 16040943823) (lf 16040943823)) (lf 3277139))) (node (node (node (lf 4630683653) (lf 16644595832) (lf 4630683653) (lf 4630683653)) (node (lf 1974465) (lf 9298059835337991585850) (lf 1974465) (lf 1974465)) (node (lf 8929206034056095482002) (lf 1004411581171810364) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255135803) (lf 1098959680724336660) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745222795) (lf 119852807585816) (lf 11745222795) (lf 11745222795)) (node (lf 68723839311931) (lf 1080977167783460942) (lf 68723839311931) (lf 68723839311931)) (node (lf 104576584825608357357961242) (lf 118754235899992) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018097) (lf 1098976173398753330) (lf 17249018097) (lf 17249018097))) (node (node (lf 1269787) (lf 1116978477548273692) (lf 1269787) (lf 1269787)) (node (lf 118210990497927) (lf 118753631862792) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 115454224302088) (lf 7047274567) (lf 7047274567)) (node (lf 3277107) (lf 9003002007648207601732) (lf 3277107) (lf 3277107))) (node (node (lf 1564833) (lf 13825065004) (lf 1564833) (lf 1564833)) (node (lf 6241755211) (lf 105015306240038) (lf 6241755211) (lf 6241755211)) (node (lf 7718199347) (lf 1098955282677432332) (lf 7718199347) (lf 7718199347)) (lf 3195229))) (node (node (node (lf 9739988966106397196292) (lf 819734300642869264) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1089973376620322962) (lf 112163071557696) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 64327672045637) (lf 1004418178778546244) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329235005) (lf 909830483788398630) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1204243) (lf 1135007169977434136) (lf 1204243) (lf 1204243)) (node (lf 139101174472861) (lf 16107044948) (lf 139101174472861) (lf 139101174472861)) (node (lf 51133398294557) (lf 846753699786227720) (lf 51133398294557) (lf 51133398294557)) (node (lf 3178761) (lf 945864778902454328) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 7379562406379015110684) (lf 1286173) (lf 1286173)) (node (lf 57729259986953) (lf 860290892316508172) (lf 57729259986953) (lf 57729259986953)) (node (lf 909419) (lf 990899676335603720) (lf 909419) (lf 909419)) (lf 3350935)) (node (node (lf 2214797329) (lf 7084387489496965791790) (lf 2214797329) (lf 2214797329)) (node (lf 120960038027460) (lf 134153237332006) (lf 120960038027460) (lf 120960038027460)) (node (lf 112434676557187077582389332) (lf 972854492306014220) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3342697))) (node (node (node (lf 11476885643) (lf 8043681215233716191248) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407855638) (lf 9298239982621621616704) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 990900776048754758) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056887) (lf 891806189405798442) (lf 1056887) (lf 1056887))) (node (node (lf 1220629) (lf 13422362648) (lf 1220629) (lf 1220629)) (node (lf 11806492703664705568800) (lf 138555109113976) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 138553297944732) (lf 972858889278226440) (lf 138553297944732) (lf 138553297944732)) (node (lf 3326229) (lf 1098999263142838328) (lf 3326229) (lf 3326229))) (node (node (lf 121506572230805) (lf 138548935098396) (lf 121506572230805) (lf 121506572230805)) (node (lf 14497161414) (lf 1099000914021089292) (lf 14497161414) (lf 14497161414)) (node (lf 7583932461) (lf 6567707499954620760076) (lf 7583932461) (lf 7583932461)) (lf 3227975)) (node (node (lf 10847144912192639614982) (lf 7379562420672666271798) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1071978770998018190) (lf 882810542271004722) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130775) (lf 9002812830075578630164) (lf 16712130775) (lf 16712130775)) (lf 3375481)))) (node (node (node (node (lf 90119) (lf 136347495268387) (lf 90119) (lf 90119)) (node (lf 61026049777679) (lf 119858981978166) (lf 61026049777679) (lf 61026049777679)) (node (lf 50033618214931) (lf 122609640030264) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905775554777) (lf 882786897804951572) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 112159850864778) (lf 819740897712504856) (lf 112159850864778) (lf 112159850864778)) (node (lf 103916399583387) (lf 8043744298613848326220) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691900403601361141784) (lf 990907373118521426) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 1958079) (lf 97863514652722) (lf 1958079) (lf 1958079))) (node (node (lf 12282159239) (lf 16107044888) (lf 12282159239) (lf 12282159239)) (node (lf 13423386818) (lf 12818251784) (lf 13423386818) (lf 13423386818)) (node (lf 1925315) (lf 97860293378056) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 9003002003250161090620) (lf 3326247) (lf 3326247))) (node (node (lf 270363) (lf 918839882200645676) (lf 270363) (lf 270363)) (node (lf 129207314768011) (lf 1004418175557320724) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040714415) (lf 6936777489418304241676) (lf 16040714415) (lf 16040714415)) (lf 3490135))) (node (node (node (lf 2617319431) (lf 79170474541072) (lf 2617319431) (lf 2617319431)) (node (lf 63225610002451) (lf 12482936890) (lf 63225610002451) (lf 63225610002451)) (node (lf 48933972369429) (lf 972882535489667132) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980598971) (lf 1098976173398310950) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892968591) (lf 138546786959384) (lf 13892968591) (lf 13892968591)) (node (lf 35738221912093) (lf 8855401038958056620110) (lf 35738221912093) (lf 35738221912093)) (node (lf 121510733439131) (lf 1099000919121363032) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162371) (lf 945859281344233528) (lf 3162371) (lf 3162371))) (node (node (lf 6107144219) (lf 6863008536317934354460) (lf 6107144219) (lf 6107144219)) (node (lf 8486466157489772093634) (lf 12818645000) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911047) (lf 134148203675656) (lf 16040911047) (lf 16040911047)) (node (lf 3424567) (lf 1098987168515031110) (lf 3424567) (lf 3424567))) (node (node (lf 1564827) (lf 14630469676) (lf 1564827) (lf 1564827)) (node (lf 630853) (lf 105015977410598) (lf 630853) (lf 630853)) (node (lf 16443662515) (lf 9002857861673805905932) (lf 16443662515) (lf 16443662515)) (lf 3318163))) (node (node (node (lf 9740205143287027277828) (lf 1116971880478507024) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1466517) (lf 113262583201856) (lf 1466517) (lf 1466517)) (node (lf 102762974708232082422267924) (lf 1004423676336767044) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139105067245757) (lf 103361072824358) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5570207763) (lf 12482723864) (lf 5570207763) (lf 5570207763)) (node (lf 532543) (lf 1135043453861691476) (lf 532543) (lf 532543)) (node (lf 51132995575837) (lf 972854491231649800) (lf 51132995575837) (lf 51132995575837)) (node (lf 3293449) (lf 1098987168514752568) (lf 3293449) (lf 3293449))) (node (node (lf 33537050976269) (lf 9150449837458353291292) (lf 33537050976269) (lf 33537050976269)) (node (lf 57730333745221) (lf 891789698409218060) (lf 57730333745221) (lf 57730333745221)) (node (lf 8255266891) (lf 108858631045128) (lf 8255266891) (lf 8255266891)) (lf 3473729)) (node (node (lf 12953329821) (lf 109962840309806) (lf 12953329821) (lf 12953329821)) (node (lf 120960037978252) (lf 1004406082405629994) (lf 120960037978252) (lf 120960037978252)) (node (lf 139104933028083) (lf 81367618863124) (lf 139104933028083) (lf 139104933028083)) (lf 3260781))) (node (node (node (lf 1155085) (lf 8043708236831480463376) (lf 1155085) (lf 1155085)) (node (lf 1107989974220161174) (lf 113263120072776) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798002144061571222) (lf 1099000917913403462) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007711) (lf 93465468141610) (lf 1007711) (lf 1007711))) (node (node (lf 46730922074117) (lf 112155823800344) (lf 46730922074117) (lf 46730922074117)) (node (lf 565315) (lf 107764958093380) (lf 565315) (lf 565315)) (node (lf 778327) (lf 93461307244552) (lf 778327) (lf 778327)) (node (lf 3522841) (lf 7969876248729490063420) (lf 3522841) (lf 3522841))) (node (node (lf 88521223348365) (lf 11677319212) (lf 88521223348365) (lf 88521223348365)) (node (lf 58829979639883) (lf 1004396185324437524) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594112835628) (lf 7748299120674179547148) (lf 13429788193594112835628) (lf 13429788193594112835628)) (lf 3162443)) (node (node (lf 90068884478223274941366282) (lf 8855301946572114755638) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302231057) (lf 1004418177570586674) (lf 5302231057) (lf 5302231057)) (node (lf 16577781975) (lf 909808493555810324) (lf 16577781975) (lf 16577781975)) (lf 3539321)))) (node (node (node (node (lf 1204359) (lf 113255335444515) (lf 1204359) (lf 1204359)) (node (lf 16040452267) (lf 9298239977124063477814) (lf 16040452267) (lf 16040452267)) (node (lf 102158438020456222074355730) (lf 12818645048) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153058410315284696) (lf 8117513229723985657876) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3154255887) (lf 1116978477548142616) (lf 3154255887) (lf 3154255887)) (node (lf 7010609527555859234970) (lf 8855419052257054507084) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16644776150) (lf 122609640210514) (lf 16644776150) (lf 16644776150)) (node (lf 8658067569) (lf 8117414167024857743410) (lf 8658067569) (lf 8658067569))) (node (node (lf 13745439023113) (lf 1135039055815114776) (lf 13745439023113) (lf 13745439023113)) (node (lf 98531217821735768226848834) (lf 107758515421192) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852597349) (lf 945853783786012680) (lf 7852597349) (lf 7852597349)) (node (lf 3457325) (lf 891820485338775620) (lf 3457325) (lf 3457325))) (node (node (lf 221199) (lf 12885426220) (lf 221199) (lf 221199)) (node (lf 8634058123378647646346) (lf 1004423673115541524) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 925807) (lf 846753699786588172) (lf 925807) (lf 925807)) (lf 3277145))) (node (node (node (lf 4765048839) (lf 1116971880478343184) (lf 4765048839) (lf 4765048839)) (node (lf 11289920813158002606098) (lf 131953878499386) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327135158341) (lf 1098981670956818492) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846250171) (lf 111055640920102) (lf 16846250171) (lf 16846250171))) (node (node (lf 1140973577) (lf 11677319192) (lf 1140973577) (lf 1140973577)) (node (lf 12953559227) (lf 136353267253326) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956933029675210) (lf 1099000919389798492) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227907) (lf 1098981670956531768) (lf 3227907) (lf 3227907))) (node (node (lf 12550643867) (lf 9150404801462079504412) (lf 12550643867) (lf 12550643867)) (node (lf 8486466157489704943750) (lf 134148203995144) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642313) (lf 945859281344233480) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277113) (lf 1098993765584797778) (lf 3277113) (lf 3277113))) (node (node (lf 1826967) (lf 16912449580) (lf 1826967) (lf 1826967)) (node (lf 630797) (lf 108864469516326) (lf 630797) (lf 630797)) (node (lf 16846315699) (lf 7969876222341210996748) (lf 16846315699) (lf 16846315699)) (lf 3228003))) (node (node (node (lf 2885804043) (lf 7084369458605781860368) (lf 2885804043) (lf 2885804043)) (node (lf 2007229) (lf 1135012667535818816) (lf 2007229) (lf 2007229)) (node (lf 103367511432038939215151126) (lf 1098986074036666436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304224522429) (lf 1098986069003108390) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12013707411) (lf 918839882200645656) (lf 12013707411) (lf 12013707411)) (node (lf 1581247) (lf 136353804124246) (lf 1581247) (lf 1581247)) (node (lf 12839492372788972978204) (lf 81366410756104) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3293453) (lf 1098989367538040888) (lf 3293453) (lf 3293453))) (node (node (lf 85835946946058649289785356) (lf 9298059818845317169180) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 5973286921) (lf 1004418175020449804) (lf 5973286921) (lf 5973286921)) (node (lf 16846250187) (lf 990907372917112840) (lf 16846250187) (lf 16846250187)) (lf 3178821)) (node (node (lf 352291) (lf 131953073193006) (lf 352291) (lf 352291)) (node (lf 5302214671) (lf 945860936517435434) (lf 5302214671) (lf 5302214671)) (node (lf 138555110105330) (lf 990873288056291348) (lf 138555110105330) (lf 138555110105330)) (lf 3285391))) (node (node (node (lf 42334217805837) (lf 1134986279256752144) (lf 42334217805837) (lf 42334217805837)) (node (lf 66524279136281) (lf 117661166649416) (lf 66524279136281) (lf 66524279136281)) (node (lf 48934106603593) (lf 972888576562495562) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105591) (lf 8117414162626811232298) (lf 2105591) (lf 2105591))) (node (node (lf 10182981044251920580612) (lf 1117004865827602456) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1614019) (lf 12818645087) (lf 1614019) (lf 1614019)) (node (lf 1827023) (lf 111055640772616) (lf 1827023) (lf 1827023)) (node (lf 3473693) (lf 8117459208518689669180) (lf 3473693) (lf 3473693))) (node (node (lf 121506840682637) (lf 918834384642424876) (lf 121506840682637) (lf 121506840682637)) (node (lf 99740291179273090748661770) (lf 860290892853379092) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211047) (lf 801717702841647116) (lf 7584211047) (lf 7584211047)) (lf 3178833)) (node (node (lf 129204361715851) (lf 9150485880549023481910) (lf 129204361715851) (lf 129204361715851)) (node (lf 7583932489) (lf 105015306682418) (lf 7583932489) (lf 7583932489)) (node (lf 2039929) (lf 1098959680723943444) (lf 2039929) (lf 2039929)) (lf 3391869)))) (node (node (node (node (lf 1409359877) (lf 14362894422) (lf 1409359877) (lf 1409359877)) (node (lf 1581231) (lf 105565599039546) (lf 1581231) (lf 1581231)) (node (lf 1089990970954113218) (lf 134155384815672) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2056315) (lf 972858890352525332) (lf 2056315) (lf 2056315))) (node (node (lf 5301985295) (lf 105557411594264) (lf 5301985295) (lf 5301985295)) (node (lf 9224227823600260169882) (lf 9298276018015710412876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398278219) (lf 990910678095855704) (lf 51133398278219) (lf 51133398278219)) (node (lf 8657969217) (lf 9002893911361545863218) (lf 8657969217) (lf 8657969217))) (node (node (lf 48932092846089) (lf 864776894657429532) (lf 48932092846089) (lf 48932092846089)) (node (lf 118211393167559) (lf 122609103093768) (lf 118211393167559) (lf 118211393167559)) (node (lf 7852564549) (lf 103358120001544) (lf 7852564549) (lf 7852564549)) (node (lf 3506479) (lf 9002956971651933814852) (lf 3506479) (lf 3506479))) (node (node (lf 86441664369572614215221262) (lf 13422362668) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 630859) (lf 1098983322371915796) (lf 630859) (lf 630859)) (node (lf 1990771) (lf 945832893065134092) (lf 1990771) (lf 1990771)) (lf 3391835))) (node (node (node (lf 108861718642823) (lf 702640712344371216) (lf 108861718642823) (lf 108861718642823)) (node (lf 16308953267) (lf 109964048269376) (lf 16308953267) (lf 16308953267)) (node (lf 51133264076821) (lf 909834883244310596) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389615733) (lf 6979780646) (lf 8389615733) (lf 8389615733))) (node (node (lf 10035172900632860393480) (lf 918834384642424856) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16980091067) (lf 1117010363385823316) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956382669815962) (lf 666609712007053320) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3318163) (lf 990899676335603768) (lf 3318163) (lf 3318163))) (node (node (lf 12550627467) (lf 7527109337371195686940) (lf 12550627467) (lf 12550627467)) (node (lf 40136939708425) (lf 105012756004876) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757368004680) (lf 1098981670956531720) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3391803)) (node (node (lf 1318945) (lf 6863008546213539004462) (lf 1318945) (lf 1318945)) (node (lf 121509793849541) (lf 118760074313766) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528306159701) (lf 891789699013197836) (lf 66528306159701) (lf 66528306159701)) (lf 3211625))) (node (node (node (lf 11476770955) (lf 9150422809263519252496) (lf 11476770955) (lf 11476770955)) (node (lf 1499191) (lf 9298140903429819285568) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 945864779774967878) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445872513900345000124) (lf 801734195918815274) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12013756563) (lf 1080969471201902616) (lf 12013756563) (lf 12013756563)) (node (lf 1581121) (lf 138553095848026) (lf 1581121) (lf 1581121)) (node (lf 139103053766813) (lf 846758097832804360) (lf 139103053766813) (lf 139103053766813)) (node (lf 3178773) (lf 990910671452045368) (lf 3178773) (lf 3178773))) (node (node (lf 85837127663780156267462668) (lf 117658213859356) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 118760746303684) (lf 105012756545548) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584178253) (lf 1098997064119549960) (lf 7584178253) (lf 7584178253)) (lf 3293509)) (node (node (lf 56628003266567) (lf 102266795671606) (lf 56628003266567) (lf 56628003266567)) (node (lf 131405532684431) (lf 1004421475568648234) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986896951) (lf 7969759133148945661972) (lf 7986896951) (lf 7986896951)) (lf 3228021))) (node (node (node (lf 81000834017453136196747268) (lf 119856431841296) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1405189058732695576) (lf 136352864600136) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 48934106505241) (lf 111057654505546) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056439) (lf 7969876238833885413418) (lf 2056439) (lf 2056439))) (node (node (lf 10470203538) (lf 688152) (lf 10470203538) (lf 10470203538)) (node (lf 1613893) (lf 105013292728328) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 93462246801416) (lf 942183) (lf 942183)) (node (lf 3440927) (lf 8117477222917199183932) (lf 3440927) (lf 3440927))) (node (node (lf 121508719730837) (lf 1135007169977434156) (lf 121508719730837) (lf 121508719730837)) (node (lf 129206509478091) (lf 882786897200971796) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194347) (lf 972854491231862796) (lf 16175194347) (lf 16175194347)) (lf 3293521)) (node (node (lf 128654538793098) (lf 9150503894947532996662) (lf 128654538793098) (lf 128654538793098)) (node (lf 1513271052682756168) (lf 1099000916571226162) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 66528306077753) (lf 7969840197942238478356) (lf 66528306077753) (lf 66528306077753)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 9664225296) (lf 155653) (lf 155653)) (node (lf 4094009357) (lf 1116992771199762486) (lf 4094009357) (lf 4094009357)) (node (lf 1728595) (lf 122608700391480) (lf 1728595) (lf 1728595)) (node (lf 113643491687329514818043960) (lf 7748515297854340235284) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 112710479126669) (lf 138548129792016) (lf 112710479126669) (lf 112710479126669)) (node (lf 94905178124558541550665754) (lf 13690896460) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426767385) (lf 972892981051457618) (lf 66526426767385) (lf 66526426767385)) (node (lf 2023647) (lf 846774590507515954) (lf 2023647) (lf 2023647))) (node (node (lf 5838921751) (lf 14630469656) (lf 5838921751) (lf 5838921751)) (node (lf 97926681115941660810297348) (lf 105014769303560) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 972870983906312200) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 972880880585080892) (lf 3211559) (lf 3211559))) (node (node (lf 8117414157133615939724) (lf 1116994970222805036) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 129207314800843) (lf 1004413777510744084) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 765688909446594572) (lf 16040943791) (lf 16040943791)) (lf 3424597))) (node (node (node (lf 1105927) (lf 79167790186512) (lf 1105927) (lf 1105927)) (node (lf 1974417) (lf 112162668904506) (lf 1974417) (lf 1974417)) (node (lf 51133264076883) (lf 1004413780195098684) (lf 51133264076883) (lf 51133264076883)) (node (lf 16980599027) (lf 93462246801446) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892706443) (lf 360472) (lf 13892706443) (lf 13892706443)) (node (lf 33539064438813) (lf 1135020364117213262) (lf 33539064438813) (lf 33539064438813)) (node (lf 104576584825608357357895706) (lf 122610042863704) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018049) (lf 882808885621522488) (lf 17249018049) (lf 17249018049))) (node (node (lf 1946378259) (lf 1134992876326191132) (lf 1946378259) (lf 1946378259)) (node (lf 127007083520135) (lf 122610042732552) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047274535) (lf 118753161838600) (lf 7047274535) (lf 7047274535)) (node (lf 3309875) (lf 1098986069003403332) (lf 3309875) (lf 3309875))) (node (node (lf 1826977) (lf 688172) (lf 1826977) (lf 1826977)) (node (lf 51132458688525) (lf 122607492284454) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577896691) (lf 7231970430594467725324) (lf 16577896691) (lf 16577896691)) (lf 3244381))) (node (node (node (lf 9740205138888510980100) (lf 864770297587662864) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1548467) (lf 8855355995265201438784) (lf 1548467) (lf 1548467)) (node (lf 51132995510293) (lf 972885278027612228) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389369917) (lf 945859281344233510) (lf 8389369917) (lf 8389369917))) (node (node (lf 1543675923) (lf 864793387331960856) (lf 1543675923) (lf 1543675923)) (node (lf 16980091037) (lf 16643981396) (lf 16980091037) (lf 16980091037)) (node (lf 51133398229021) (lf 882782497342062600) (lf 51133398229021) (lf 51133398229021)) (node (lf 3211529) (lf 972886377069330488) (lf 3211529) (lf 3211529))) (node (node (lf 51129237069837) (lf 7527136358968959959068) (lf 51129237069837) (lf 51129237069837)) (node (lf 5973286981) (lf 882810539720867852) (lf 5973286981) (lf 5973286981)) (node (lf 876619) (lf 107759119400968) (lf 876619) (lf 876619)) (lf 3375425)) (node (node (lf 4362346521) (lf 102266258800686) (lf 4362346521) (lf 4362346521)) (node (lf 990904631520952460) (lf 134148203995174) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13724936103172250681444) (lf 9002983962463372509196) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3178861))) (node (node (node (lf 13624369291) (lf 109960827043856) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407757334) (lf 9298276011418640646208) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116066455) (lf 108858631249990) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056863) (lf 909820588183715882) (lf 1056863) (lf 1056863))) (node (node (lf 46730922074131) (lf 1080973869248479256) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953559201) (lf 122605479125012) (lf 12953559201) (lf 12953559201)) (node (lf 138553297830044) (lf 990873288056143880) (lf 138553297830044) (lf 138553297830044)) (node (lf 3408153) (lf 134148204068920) (lf 3408153) (lf 3408153))) (node (node (lf 103914386186381) (lf 9150666010240467468316) (lf 103914386186381) (lf 103914386186381)) (node (lf 14497161412) (lf 105013292875796) (lf 14497161412) (lf 14497161412)) (node (lf 8389238829) (lf 666609714423037964) (lf 8389238829) (lf 8389238829)) (lf 3260743)) (node (node (lf 1400875) (lf 7527136373262611120182) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 882803389875388466) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130743) (lf 846758097833099284) (lf 16712130743) (lf 16712130743)) (lf 3424633)))) (node (node (node (node (lf 155655) (lf 837769590745808950) (lf 155655) (lf 155655)) (node (lf 11142328850567594852366) (lf 131953610063926) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63228026183699) (lf 118760074313784) (lf 63228026183699) (lf 63228026183699)) (node (lf 141303956283609) (lf 9002893894868871446548) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 112160656171146) (lf 864776894657298456) (lf 112160656171146) (lf 112160656171146)) (node (lf 102816351084699) (lf 117661435084876) (lf 102816351084699) (lf 102816351084699)) (node (lf 136903762043081) (lf 1004423677276291154) (lf 136903762043081) (lf 136903762043081)) (node (lf 9445859000902036996286) (lf 1098976173398360114) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14429642887) (lf 16643981336) (lf 14429642887) (lf 14429642887)) (node (lf 13691822274) (lf 14965735432) (lf 13691822274) (lf 13691822274)) (node (lf 1990851) (lf 846774590507466760) (lf 1990851) (lf 1990851)) (node (lf 3162411) (lf 1098981670956892220) (lf 3162411) (lf 3162411))) (node (node (lf 270351) (lf 105558753935404) (lf 270351) (lf 270351)) (node (lf 8634058124478226456770) (lf 972882532805312532) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8855513644349823500462) (lf 7305712370893166362636) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178841))) (node (node (node (lf 4764803079) (lf 981863889643962384) (lf 4764803079) (lf 4764803079)) (node (lf 63225878437907) (lf 117660227125306) (lf 63225878437907) (lf 63225878437907)) (node (lf 51132995625029) (lf 1004423675799896124) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315739) (lf 103358120001574) (lf 16846315739) (lf 16846315739))) (node (node (lf 7600842263877932630150) (lf 819750793317302296) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723839311917) (lf 119860592590926) (lf 68723839311917) (lf 68723839311917)) (node (lf 138003542139083) (lf 120953259155548) (lf 138003542139083) (lf 138003542139083)) (node (lf 3187075) (lf 972880879511109688) (lf 3187075) (lf 3187075))) (node (node (lf 6107389979) (lf 7084369465202851627036) (lf 6107389979) (lf 6107389979)) (node (lf 7896134315035445444742) (lf 6980100104) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781959) (lf 882808885621522440) (lf 16577781959) (lf 16577781959)) (node (lf 3506487) (lf 9003002010946742485066) (lf 3506487) (lf 3506487))) (node (node (lf 1826971) (lf 1117012562409111596) (lf 1826971) (lf 1826971)) (node (lf 5167947789) (lf 107764957872166) (lf 5167947789) (lf 5167947789)) (node (lf 16577880275) (lf 7305793435686459179020) (lf 16577880275) (lf 16577880275)) (lf 3514795))) (node (node (node (lf 1138699) (lf 1134986279256424464) (lf 1138699) (lf 1138699)) (node (lf 2007219) (lf 8855365002464456196160) (lf 2007219) (lf 2007219)) (node (lf 1761367) (lf 107764958167108) (lf 1761367) (lf 1761367)) (node (lf 139105067049149) (lf 1098981670956531750) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 5570453523) (lf 1116994970222805016) (lf 5570453523) (lf 5570453523)) (node (lf 516155) (lf 119861129461846) (lf 516155) (lf 516155)) (node (lf 68725718556701) (lf 990868890009567240) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326217) (lf 972888576092618808) (lf 3326217) (lf 3326217))) (node (node (lf 51129237020685) (lf 9298023790048298139676) (lf 51129237020685) (lf 51129237020685)) (node (lf 48933166948361) (lf 1004411577950584844) (lf 48933166948361) (lf 48933166948361)) (node (lf 7181262891) (lf 1098987168514752520) (lf 7181262891) (lf 7181262891)) (lf 3506497)) (node (node (lf 12953329809) (lf 112161863598126) (lf 12953329809) (lf 12953329809)) (node (lf 1695823) (lf 882810541734133802) (lf 1695823) (lf 1695823)) (node (lf 16712114419) (lf 846758097832951828) (lf 16712114419) (lf 16712114419)) (lf 3309933))) (node (node (node (lf 24740957921293) (lf 113259361976336) (lf 24740957921293) (lf 24740957921293)) (node (lf 135252682399894) (lf 963880277192114248) (lf 135252682399894) (lf 135252682399894)) (node (lf 9076798002144061472918) (lf 945866978798223434) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974943) (lf 1098971775351849002) (lf 974943) (lf 974943))) (node (node (lf 46731190509573) (lf 981896874993221656) (lf 46731190509573) (lf 46731190509573)) (node (lf 581699) (lf 122609640030271) (lf 581699) (lf 581699)) (node (lf 778319) (lf 97859890626568) (lf 778319) (lf 778319)) (node (lf 3375389) (lf 882808888037507132) (lf 3375389) (lf 3375389))) (node (node (lf 103914654638229) (lf 837769590141796396) (lf 103914654638229) (lf 103914654638229)) (node (lf 58829979607051) (lf 1004400583371014164) (lf 58829979607051) (lf 58829979607051)) (node (lf 13429788190295175299116) (lf 7969660049559096819724) (lf 13429788190295175299116) (lf 13429788190295175299116)) (lf 3195211)) (node (node (lf 90068884532266470469812234) (lf 9298023804341949300790) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7583948873) (lf 972882534818578482) (lf 7583948873) (lf 7583948873)) (node (lf 16577781943) (lf 945837291111645204) (lf 16577781943) (lf 16577781943)) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 13826023502) (lf 1204363) (lf 1204363)) (node (lf 16040452239) (lf 9298276005921082507318) (lf 16040452239) (lf 16040452239)) (node (lf 133605361377491) (lf 14966128696) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905708437720) (lf 945837292588253204) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5301739535) (lf 1134992876326060056) (lf 5301739535) (lf 5301739535)) (node (lf 9224227824150620029098) (lf 131955086458956) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136354006221000) (lf 1098993770618060882) (lf 136354006221000) (lf 136354006221000)) (node (lf 8658067521) (lf 846774593460338738) (lf 8658067521) (lf 8658067521))) (node (node (lf 31337759285257) (lf 1135043453861691416) (lf 31337759285257) (lf 31337759285257)) (node (lf 98530627489893313900199942) (lf 122608700391432) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047258181) (lf 990889780730806280) (lf 7047258181) (lf 7047258181)) (node (lf 3359023) (lf 9002902928456405270596) (lf 3359023) (lf 3359023))) (node (node (lf 778267) (lf 1080969471201902636) (lf 778267) (lf 778267)) (node (lf 8634058124478159274122) (lf 105013293416468) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8657969257) (lf 882782497342423052) (lf 8657969257) (lf 8657969257)) (lf 3293529))) (node (node (node (lf 79187223900077411688054791) (lf 1134986279256260624) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 11289920815357025861650) (lf 136351925076026) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 46734814781461) (lf 1099000917242314812) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846119099) (lf 115454224302118) (lf 16846119099) (lf 16846119099))) (node (node (lf 18143082815497) (lf 1116988373152940056) (lf 18143082815497) (lf 18143082815497)) (node (lf 106115557187741) (lf 138552290541646) (lf 106115557187741) (lf 106115557187741)) (node (lf 8191345281055680184474) (lf 134153237332072) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3260675) (lf 909834881834975288) (lf 3260675) (lf 3260675))) (node (node (lf 14698127515) (lf 9297978754052024352796) (lf 14698127515) (lf 14698127515)) (node (lf 1646665) (lf 134155384815624) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487820872) (lf 972880879511109640) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309881) (lf 990910672257384536) (lf 3309881) (lf 3309881))) (node (node (lf 1564815) (lf 1117024657037197356) (lf 1564815) (lf 1564815)) (node (lf 51132458639373) (lf 122608834625574) (lf 51132458639373) (lf 51132458639373)) (node (lf 16309182643) (lf 8117450174931155845132) (lf 16309182643) (lf 16309182643)) (lf 3309923))) (node (node (node (lf 5033517067) (lf 100065222246416) (lf 5033517067) (lf 5033517067)) (node (lf 16443220117) (lf 117660629778496) (lf 16443220117) (lf 16443220117)) (node (lf 103367511432038939215052822) (lf 1098986069003329604) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664395965) (lf 972886377069330470) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14161191059) (lf 105558753935384) (lf 14161191059) (lf 14161191059)) (node (lf 1564859) (lf 138552827412566) (lf 1564859) (lf 1564859)) (node (lf 12839492372788570325020) (lf 765693303332175880) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 3326221) (lf 990907372917112888) (lf 3326221) (lf 3326221))) (node (node (lf 85837127537679366701088780) (lf 112160655638556) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7047028745) (lf 972882532268441612) (lf 7047028745) (lf 7047028745)) (node (lf 16846250155) (lf 1098993765584617480) (lf 16846250155) (lf 16846250155)) (lf 3195205)) (node (node (lf 417827) (lf 136351119769646) (lf 417827) (lf 417827)) (node (lf 131405532717255) (lf 1004418177033715754) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147495) (lf 81370840088596) (lf 8121147495) (lf 8121147495)) (lf 3482023))) (node (node (node (lf 81000833945388945089052676) (lf 8043744265628499492880) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 66524816023577) (lf 119860189937736) (lf 66524816023577) (lf 66524816023577)) (node (lf 66526426882133) (lf 1004421477716131914) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105583) (lf 846770195413827626) (lf 2105583) (lf 2105583))) (node (node (lf 10182981046450943836164) (lf 1135019264605519896) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1630403) (lf 134153237332063) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 6979633160) (lf 843877) (lf 843877)) (node (lf 3490077) (lf 891816087292264508) (lf 3490077) (lf 3490077))) (node (node (lf 121508719763613) (lf 12214255660) (lf 121508719763613) (lf 121508719763613)) (node (lf 99740291233316286277107722) (lf 846758100181942292) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584210991) (lf 76969572352012) (lf 7584210991) (lf 7584210991)) (lf 3211601)) (node (node (lf 129205167022219) (lf 9298059833138968330294) (lf 129205167022219) (lf 129205167022219)) (node (lf 5167980561) (lf 97863514972210) (lf 5167980561) (lf 5167980561)) (node (lf 66528440393833) (lf 7231970434992514236436) (lf 66528440393833) (lf 66528440393833)) (lf 3416479)))) (node (node (node (node (lf 4630585349) (lf 14631329882) (lf 4630585349) (lf 4630585349)) (node (lf 1433745) (lf 9150449853951027707962) (lf 1433745) (lf 1433745)) (node (lf 981902380672499858) (lf 882810542942093372) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389615707) (lf 9002983966861419020308) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956875) (lf 109955994976280) (lf 9731956875) (lf 9731956875)) (node (lf 1548349) (lf 963883575726997582) (lf 1548349) (lf 1548349)) (node (lf 67626206978123) (lf 990910671653404760) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249050873) (lf 9002902918560800620594) (lf 17249050873) (lf 17249050873))) (node (node (lf 84628054144109948558278664) (lf 900805692213264412) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 127007486189767) (lf 115455096930312) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 107756703383560) (lf 1892455) (lf 1892455)) (node (lf 3162419) (lf 972885278631592004) (lf 3162419) (lf 3162419))) (node (node (lf 1319067) (lf 1117002666804314156) (lf 1319067) (lf 1319067)) (node (lf 5167996941) (lf 1098959680724262932) (lf 5167996941) (lf 5167996941)) (node (lf 7852679251) (lf 972854491232010252) (lf 7852679251) (lf 7852679251)) (lf 3440987))) (node (node (node (lf 13745036271623) (lf 8043483056850111528976) (lf 13745036271623) (lf 13745036271623)) (node (lf 12550824083) (lf 8855337980866691924032) (lf 12550824083) (lf 12550824083)) (node (lf 64327403610181) (lf 1004413780731969604) (lf 64327403610181) (lf 64327403610181)) (node (lf 8658067573) (lf 134148203675686) (lf 8658067573) (lf 8658067573))) (node (node (lf 9731956877) (lf 927841584031383576) (lf 9731956877) (lf 9731956877)) (node (lf 139100906021021) (lf 14630469716) (lf 139100906021021) (lf 139100906021021)) (node (lf 1810525) (lf 76968364179464) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 107759119401016) (lf 3326211) (lf 3326211))) (node (node (lf 14698111115) (lf 102265050841116) (lf 14698111115) (lf 14698111115)) (node (lf 7047028807) (lf 122604942049292) (lf 7047028807) (lf 7047028807)) (node (lf 13282196226605860044872) (lf 891820483057057800) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3440955)) (node (node (lf 2214830105) (lf 7084369475098456277038) (lf 2214830105) (lf 2214830105)) (node (lf 112713566560397) (lf 122610042732582) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727329415253) (lf 9002902897670079692812) (lf 68727329415253) (lf 68727329415253)) (lf 3228009))) (node (node (node (lf 13624254603) (lf 105562780467216) (lf 13624254603) (lf 13624254603)) (node (lf 31339772796967) (lf 131954281152576) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415303) (lf 1004418178912763974) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153060609606779068) (lf 9002812842170206535722) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14161240211) (lf 1116998268757737496) (lf 14161240211) (lf 14161240211)) (node (lf 11806208975238779568160) (lf 9298276025712291807322) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 139103053652125) (lf 882786895388639240) (lf 139103053652125) (lf 139103053652125)) (node (lf 3195157) (lf 118754235842616) (lf 3195157) (lf 3195157))) (node (node (lf 85837127663781805736230924) (lf 119857237147676) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 118760746303684) (lf 76972794044428) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584178221) (lf 1098999263142838280) (lf 7584178221) (lf 7584178221)) (lf 3342661)) (node (node (lf 56628540137479) (lf 8855274924974350483510) (lf 56628540137479) (lf 56628540137479)) (node (lf 1071978770998051014) (lf 1004423674591936554) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986667575) (lf 765693307493105684) (lf 7986667575) (lf 7986667575)) (lf 3277173))) (node (node (node (lf 81000834017453136398098436) (lf 8855419019271705673744) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1531963) (lf 138551887888456) (lf 1531963) (lf 1531963)) (node (lf 66526426882073) (lf 122609103339594) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056431) (lf 882798992432857130) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 136347495596056) (lf 1237015) (lf 1237015)) (node (lf 46734412161093) (lf 122605478772744) (lf 46734412161093) (lf 46734412161093)) (node (lf 942187) (lf 846770192460890120) (lf 942187) (lf 942187)) (node (lf 3473695) (lf 909830485801779260) (lf 3473695) (lf 3473695))) (node (node (lf 121508719730829) (lf 864793387331960876) (lf 121508719730829) (lf 121508719730829)) (node (lf 113813212455051) (lf 1004410478975811604) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194343) (lf 76972793577484) (lf 16175194343) (lf 16175194343)) (lf 3342673)) (node (node (lf 128655344099466) (lf 9298077847537477845046) (lf 128655344099466) (lf 128655344099466)) (node (lf 1513252360850833424) (lf 105015977410616) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 66528305946681) (lf 8117414150532183326740) (lf 66528305946681) (lf 66528305946681)) (lf 3408255))))) (node (node (node (node (node (lf 286725) (lf 1116999919636250640) (lf 286725) (lf 286725)) (node (lf 1351112876580225036) (lf 1135007169977679926) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 50033618231379) (lf 122609103093816) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445145505848) (lf 7969876226739257507860) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85771571798154) (lf 9150666003643397701648) (lf 85771571798154) (lf 85771571798154)) (node (lf 94905178124558541550600218) (lf 1080976068271833164) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12691900403601495457864) (lf 972892974609006674) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2023615) (lf 891810587452309554) (lf 2023615) (lf 2023615))) (node (node (lf 12282159251) (lf 1080983764853276696) (lf 12282159251) (lf 12282159251)) (node (lf 97926681115943859833552900) (lf 105015306240008) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 93465468026888) (lf 1892547) (lf 1892547)) (node (lf 3260711) (lf 9002983988851651575868) (lf 3260711) (lf 3260711))) (node (node (lf 8117414155484147122316) (lf 1135009369000722476) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 120410416439435) (lf 945860935041040404) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911055) (lf 9002776796880513089548) (lf 16040911055) (lf 16040911055)) (lf 3408215))) (node (node (node (lf 1006706695) (lf 819734300642705424) (lf 1006706695) (lf 1006706695)) (node (lf 131954281660560) (lf 9298077849736501100602) (lf 131954281660560) (lf 131954281660560)) (node (lf 48933972369477) (lf 945860937725395004) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980599019) (lf 846770192460890150) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745222791) (lf 131948911886360) (lf 11745222791) (lf 11745222791)) (node (lf 68723570860077) (lf 8043744299713359953998) (lf 68723570860077) (lf 68723570860077)) (node (lf 121510733439179) (lf 1098997069152944216) (lf 121510733439179) (lf 121510733439179)) (node (lf 17248952513) (lf 891816085010481208) (lf 17248952513) (lf 17248952513))) (node (node (lf 1946378251) (lf 95667980976156) (lf 1946378251) (lf 1946378251)) (node (lf 127008023109831) (lf 120952655151112) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449927719) (lf 120952453529608) (lf 7449927719) (lf 7449927719)) (node (lf 3326259) (lf 972886378143219782) (lf 3326259) (lf 3326259))) (node (node (lf 1269911) (lf 14362001452) (lf 1269911) (lf 1269911)) (node (lf 5167996941) (lf 12818251814) (lf 5167996941) (lf 5167996941)) (node (lf 16846332147) (lf 7969840193544191967244) (lf 16846332147) (lf 16846332147)) (lf 3277149))) (node (node (node (lf 9740205143286557491204) (lf 79170474704912) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12685041813) (lf 9150503900445091135552) (lf 12685041813) (lf 12685041813)) (node (lf 64327672045589) (lf 1004421477313478724) (lf 64327672045589) (lf 64327672045589)) (node (lf 114852675792889672658288700) (lf 972880879511109670) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1812111379) (lf 102260219002904) (lf 1812111379) (lf 1812111379)) (node (lf 1135012671898730652) (lf 16912449620) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 68725718605853) (lf 891789696731021320) (lf 68725718605853) (lf 68725718605853)) (node (lf 3227913) (lf 990900775847247928) (lf 3227913) (lf 3227913))) (node (node (lf 18143888187405) (lf 105563585773596) (lf 18143888187405) (lf 18143888187405)) (node (lf 7047028805) (lf 882782499154460684) (lf 7047028805) (lf 7047028805)) (node (lf 876587) (lf 1098986069003108360) (lf 876587) (lf 876587)) (lf 3408193)) (node (node (lf 4362346513) (lf 105564793733166) (lf 4362346513) (lf 4362346513)) (node (lf 112713499443340) (lf 134155384815654) (lf 112713499443340) (lf 112713499443340)) (node (lf 13724918087124272316500) (lf 990868890815528972) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3195245))) (node (node (node (lf 13624500363) (lf 112159850332176) (lf 13624500363) (lf 13624500363)) (node (lf 104465887019158) (lf 112163608428616) (lf 104465887019158) (lf 104465887019158)) (node (lf 9076798002144061571270) (lf 122608834904134) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007735) (lf 972870983906426922) (lf 1007735) (lf 1007735))) (node (node (lf 46731190509587) (lf 1117002666804314136) (lf 46731190509587) (lf 46731190509587)) (node (lf 17248559293) (lf 105015306608690) (lf 17248559293) (lf 17248559293)) (node (lf 1826911) (lf 81370839941128) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 7453367414664683094076) (lf 3424537) (lf 3424537))) (node (node (lf 121506572230797) (lf 9298239962830412316700) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663051) (lf 122605478920212) (lf 1663051) (lf 1663051)) (node (lf 13429788193594113032268) (lf 6936642381429482881036) (lf 13429788193594113032268) (lf 13429788193594113032268)) (lf 3293511)) (node (node (lf 32438747504683) (lf 864791189650931766) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302231113) (lf 1004410480989077554) (lf 5302231113) (lf 5302231113)) (node (lf 16577880279) (lf 882786895388934164) (lf 16577880279) (lf 16577880279)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12885450816) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328850567594819598) (lf 136351656640566) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020456222141603906) (lf 122610042732600) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1153058410315284696) (lf 891794097059708948) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 112160656195725) (lf 10469212184) (lf 112160656195725) (lf 112160656195725)) (node (lf 138001260109995) (lf 8855401037858544992332) (lf 138001260109995) (lf 138001260109995)) (node (lf 136354006221000) (lf 115461539561554) (lf 136354006221000) (lf 136354006221000)) (node (lf 2105473) (lf 7305757427780161077298) (lf 2105473) (lf 2105473))) (node (node (lf 14429905047) (lf 16912449560) (lf 14429905047) (lf 14429905047)) (node (lf 1630279) (lf 105015977410568) (lf 1630279) (lf 1630279)) (node (lf 133056612319426) (lf 882803388063301640) (lf 133056612319426) (lf 133056612319426)) (node (lf 3244331) (lf 7969885260326791331908) (lf 3244331) (lf 3244331))) (node (node (lf 778273) (lf 963875879145439276) (lf 778273) (lf 778273)) (node (lf 8043708269824413548682) (lf 972858889748545556) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974385) (lf 801717706465624076) (lf 1974385) (lf 1974385)) (lf 3211609))) (node (node (node (lf 2617368583) (lf 9663873040) (lf 2617368583) (lf 2617368583)) (node (lf 11289668611578869858322) (lf 119859250413626) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 64327672045651) (lf 105015977771068) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315707) (lf 107756703383590) (lf 16846315707) (lf 16846315707))) (node (node (lf 1187857) (lf 837765192095219736) (lf 1187857) (lf 1187857)) (node (lf 68723839311901) (lf 8855419053356566134862) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510733373595) (lf 122610311299164) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195139) (lf 990895278289027128) (lf 3195139) (lf 3195139))) (node (node (lf 10537361555) (lf 100066027552796) (lf 10537361555) (lf 10537361555)) (node (lf 8486430125394151096454) (lf 14966128648) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135255904018630) (lf 891816085010481160) (lf 135255904018630) (lf 135255904018630)) (node (lf 3178809) (lf 8117540285406610391122) (lf 3178809) (lf 3178809))) (node (node (lf 1237135) (lf 16107044908) (lf 1237135) (lf 1237135)) (node (lf 761933) (lf 107758515421222) (lf 761933) (lf 761933)) (node (lf 16577880243) (lf 7453367388276404027404) (lf 16577880243) (lf 16577880243)) (lf 3162467))) (node (node (node (lf 2885787659) (lf 95667175669776) (lf 2885787659) (lf 2885787659)) (node (lf 16443138197) (lf 12885590080) (lf 16443138197) (lf 16443138197)) (node (lf 48934106587207) (lf 107759119622212) (lf 48934106587207) (lf 48934106587207)) (node (lf 141304224719069) (lf 945863679390810150) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10134659219) (lf 1135009369000722456) (lf 10134659219) (lf 10134659219)) (node (lf 516151) (lf 8855419057754612645974) (lf 516151) (lf 516151)) (node (lf 68725718491165) (lf 76972793364488) (lf 68725718491165) (lf 68725718491165)) (node (lf 3178765) (lf 990902974870536248) (lf 3178765) (lf 3178765))) (node (node (lf 51131384569877) (lf 109961632350236) (lf 51131384569877) (lf 51131384569877)) (node (lf 57729259970569) (lf 909804096918732812) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 945866977925742600) (lf 16040943819) (lf 16040943819)) (lf 3522881)) (node (node (lf 105563922071696) (lf 11677630510) (lf 105563922071696) (lf 105563922071696)) (node (lf 5302214727) (lf 1004410480452206634) (lf 5302214727) (lf 5302214727)) (node (lf 16980549875) (lf 882786895388786708) (lf 16980549875) (lf 16980549875)) (lf 3342701))) (node (node (node (lf 42333143965709) (lf 9664364560) (lf 42333143965709) (lf 42333143965709)) (node (lf 35737953558553) (lf 13422461000) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798001593970114710) (lf 1004418179181199434) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138689183988937637950) (lf 7231970447087142141994) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10182728842672787832836) (lf 13690830872) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 614467) (lf 118760074371160) (lf 614467) (lf 614467)) (node (lf 1827035) (lf 3758407688) (lf 1827035) (lf 1827035)) (node (lf 3391773) (lf 9002893916859104002108) (lf 3391773) (lf 3391773))) (node (node (lf 121506840682645) (lf 864791188308672556) (lf 121506840682645) (lf 121506840682645)) (node (lf 99740291233317385855918146) (lf 105013293023252) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13429788193593710182444) (lf 666609717644263436) (lf 13429788193593710182444) (lf 13429788193593710182444)) (lf 3244363)) (node (node (lf 102816082649227) (lf 109963377180726) (lf 102816082649227) (lf 102816082649227)) (node (lf 5302198289) (lf 972875382422962226) (lf 5302198289) (lf 5302198289)) (node (lf 16577650871) (lf 990873288056438804) (lf 16577650871) (lf 16577650871)) (lf 3219847)))) (node (node (node (node (lf 106662426919046) (lf 1080977167783411747) (lf 106662426919046) (lf 106662426919046)) (node (lf 131403384971407) (lf 7379562422871689527354) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410953375891) (lf 134153237332024) (lf 120410953375891) (lf 120410953375891)) (node (lf 140754200477912) (lf 9002956945263654748180) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 5301723147) (lf 100059182366744) (lf 5301723147) (lf 5301723147)) (node (lf 9224227824150620029082) (lf 136353133035596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16644776136) (lf 1098993765584724050) (lf 16644776136) (lf 16644776136)) (node (lf 8658034801) (lf 9002857882564526833714) (lf 8658034801) (lf 8658034801))) (node (node (lf 48929945329673) (lf 819740897712635932) (lf 48929945329673) (lf 48929945329673)) (node (lf 98531217785703672605851654) (lf 108858027065352) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 958565) (lf 97863514603528) (lf 958565) (lf 958565)) (node (lf 3408175) (lf 8117513256112264724548) (lf 3408175) (lf 3408175))) (node (node (lf 188431) (lf 1116998268757737516) (lf 188431) (lf 188431)) (node (lf 1679437) (lf 81370840555540) (lf 1679437) (lf 1679437)) (node (lf 925801) (lf 891789696731381772) (lf 925801) (lf 925801)) (lf 3342681))) (node (node (node (lf 13355835527) (lf 702640709660016656) (lf 13355835527) (lf 13355835527)) (node (lf 12550856883) (lf 138550948364346) (lf 12550856883) (lf 12550856883)) (node (lf 64327135158293) (lf 891820484734795844) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298289549712696230074) (lf 118753161838630) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1140957193) (lf 837769590141796376) (lf 1140957193) (lf 1140957193)) (node (lf 139101174472891) (lf 9298276019115222040654) (lf 139101174472891) (lf 139101174472891)) (node (lf 9224371956933029675162) (lf 134148204068959) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3285391) (lf 945863679390810168) (lf 3285391) (lf 3285391))) (node (node (lf 12550627475) (lf 7084387479601361141788) (lf 12550627475) (lf 12550627475)) (node (lf 4899528773) (lf 860268902083624972) (lf 4899528773) (lf 4899528773)) (node (lf 13282196226605860044900) (lf 990895278289027080) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326265) (lf 9003002018643323879512) (lf 3326265) (lf 3326265))) (node (node (lf 1826959) (lf 1135039055815114796) (lf 1826959) (lf 1826959)) (node (lf 5167947789) (lf 122609103093798) (lf 5167947789) (lf 5167947789)) (node (lf 9224480056519836713138) (lf 882782499758440460) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3342691))) (node (node (node (lf 9597722763) (lf 9150404794865009737744) (lf 9597722763) (lf 9597722763)) (node (lf 2007189) (lf 119859653066816) (lf 2007189) (lf 2007189)) (node (lf 119311441748167) (lf 1099000917779185732) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153060609606975708) (lf 111057654333478) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12013723795) (lf 981890277923356696) (lf 12013723795) (lf 12013723795)) (node (lf 1564855) (lf 131956025983066) (lf 1564855) (lf 1564855)) (node (lf 139103053766861) (lf 801722100888010760) (lf 139103053766861) (lf 139103053766861)) (node (lf 3457297) (lf 115455700910136) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736280084) (lf 113260167282716) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57730333745161) (lf 972854491702034444) (lf 57730333745161) (lf 57730333745161)) (node (lf 15772246187) (lf 990910671452045320) (lf 15772246187) (lf 15772246187)) (lf 3227973)) (node (node (lf 30239724199943) (lf 138550143057966) (lf 30239724199943) (lf 30239724199943)) (node (lf 113813078204559) (lf 972882534281707562) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147479) (lf 1098959680723795988) (lf 8121147479) (lf 8121147479)) (lf 3178869))) (node (node (node (lf 81000834017446539126980612) (lf 117657408552976) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1405158271937331224) (lf 8855419050058031251528) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 48934106603545) (lf 990902975072010314) (lf 48934106603545) (lf 48934106603545)) (node (lf 2105567) (lf 9002857878166480322602) (lf 2105567) (lf 2105567))) (node (node (lf 10182981046451145187332) (lf 113255335444504) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1663171) (lf 105012755791880) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 134148203528200) (lf 876645) (lf 876645)) (node (lf 3522845) (lf 9002902924058358759484) (lf 3522845) (lf 3522845))) (node (node (lf 103914386137229) (lf 1080963973643681836) (lf 103914386137229) (lf 103914386137229)) (node (lf 99740291233317385788735498) (lf 1004406080929234964) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 846753699786440716) (lf 7449731119) (lf 7449731119)) (lf 3244369)) (node (node (lf 102266259726474) (lf 112162400469046) (lf 102266259726474) (lf 102266259726474)) (node (lf 7583932433) (lf 122607492726834) (lf 7583932433) (lf 7583932433)) (node (lf 70926621122665) (lf 7305757411287486660628) (lf 70926621122665) (lf 70926621122665)) (lf 3539325)))) (node (node (node (node (lf 1409392645) (lf 16107044899) (lf 1409392645) (lf 1409392645)) (node (lf 1974447) (lf 9298023806540972556346) (lf 1974447) (lf 1974447)) (node (lf 1089988771729391762) (lf 882808887433527356) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389615675) (lf 990873288862040084) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956871) (lf 113254932512792) (lf 9731956871) (lf 9731956871)) (node (lf 35738222026797) (lf 981897974504915022) (lf 35738222026797) (lf 35738222026797)) (node (lf 51133398212635) (lf 1004423677678944344) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249050865) (lf 9002920932959310135346) (lf 17249050865) (lf 17249050865))) (node (node (lf 84628054252200188107210772) (lf 918820090991181852) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 113812943986823) (lf 122609640030216) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449944167) (lf 108856349229064) (lf 7449944167) (lf 7449944167)) (node (lf 3195187) (lf 9002983993249698086980) (lf 3195187) (lf 3195187))) (node (node (lf 1319063) (lf 13690830892) (lf 1319063) (lf 1319063)) (node (lf 5167996997) (lf 1099000914557960212) (lf 5167996997) (lf 5167996997)) (node (lf 7852679219) (lf 990868890009927692) (lf 7852679219) (lf 7852679219)) (lf 3490139))) (node (node (node (lf 13745036271621) (lf 85771570872336) (lf 13745036271621) (lf 13745036271621)) (node (lf 16308986035) (lf 9150485886046581620800) (lf 16308986035) (lf 16308986035)) (node (lf 48933972254741) (lf 945863686705791044) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566557) (lf 882808885621522470) (lf 8389566557) (lf 8389566557))) (node (node (lf 10805715085) (lf 12214255640) (lf 10805715085) (lf 10805715085)) (node (lf 12953559197) (lf 1117012562409111636) (lf 12953559197) (lf 12953559197)) (node (lf 51133398294605) (lf 801717702841434120) (lf 51133398294605) (lf 51133398294605)) (node (lf 3350935) (lf 1098986069003108408) (lf 3350935) (lf 3350935))) (node (node (lf 14698373275) (lf 9150422815860589019164) (lf 14698373275) (lf 14698373275)) (node (lf 4899528713) (lf 1004400582834143244) (lf 4899528713) (lf 4899528713)) (node (lf 13282196226605860028488) (lf 945863679390810120) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3506491)) (node (node (lf 2214830097) (lf 100067235512366) (lf 2214830097) (lf 2214830097)) (node (lf 121509793849485) (lf 122610311200806) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727597867093) (lf 909804097522712588) (lf 68727597867093) (lf 68727597867093)) (lf 3260777))) (node (node (node (lf 11476787339) (lf 9150449830861283524624) (lf 11476787339) (lf 11476787339)) (node (lf 31339772796951) (lf 136352327729216) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441649815) (lf 972886377539240006) (lf 119311441649815) (lf 119311441649815)) (node (lf 1139548161054572732) (lf 846770192461004842) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14161436819) (lf 1135012667535654936) (lf 14161436819) (lf 14161436819)) (node (lf 96718788228421268288241696) (lf 136355548954736) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 138553297944780) (lf 891794094777597960) (lf 138553297944780) (lf 138553297944780)) (node (lf 3277077) (lf 1098997064119550008) (lf 3277077) (lf 3277077))) (node (node (lf 86322065875085) (lf 131951865233436) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490503876) (lf 122604942589964) (lf 13490503876) (lf 13490503876)) (node (lf 8389533773) (lf 134148204068872) (lf 8389533773) (lf 8389533773)) (lf 3162439)) (node (node (lf 10846928735012479320070) (lf 9150422830154240180278) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 999912930287337614) (lf 105014769811498) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712130803) (lf 6936777493816350752788) (lf 16712130803) (lf 16712130803)) (lf 3309941))) (node (node (node (lf 86321394720907) (lf 9150566924451595370512) (lf 86321394720907) (lf 86321394720907)) (node (lf 33539064487979) (lf 9150666034429723279432) (lf 33539064487979) (lf 33539064487979)) (node (lf 66526426865737) (lf 1098989372571549770) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056415) (lf 891806191687614506) (lf 2056415) (lf 2056415))) (node (node (lf 3691192343) (lf 138546787287064) (lf 3691192343) (lf 3691192343)) (node (lf 97926681115943860034904130) (lf 4228169736) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 876579) (lf 882798990016725000) (lf 876579) (lf 876579)) (node (lf 3490079) (lf 945859282820808764) (lf 3490079) (lf 3490079))) (node (node (lf 6936696433977169445004) (lf 900822184887795756) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 129207314784459) (lf 891794096455729172) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194319) (lf 1098955282677284876) (lf 16175194319) (lf 16175194319)) (lf 3162451)) (node (node (lf 1053944579064422538) (lf 113261912113206) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12396716463577138528272) (lf 103360468844600) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 66527500640313) (lf 846758100785922068) (lf 66527500640313) (lf 66527500640313)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p27639 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1edc28046fd8f6a14020cdc6ff03351bee37e819a8d831c040cd46bd8df6066a01ac6c10069003e35e800e8d731ae400746b58d6a003a359c6b3001d1abe357800e8d571aac0074283859a0a0a142c2cd05090a1e1668286894713a4251445189d61142229c4eb08a5115627584549e830fcc7a0437185de0dc21bac2ef06e90dbe177836ea0270b548094ffd85a63ff27bcc2f31ef13ffe16a8ffea0170be48054fb585ee3ed27dbc2f71f6d3ef62da8fbc9f570bdc7d54f7d85d63df27d6c2f71f591b1617686c49e9f136c7a7421985b208621f2c4f307c93cee17b8f3a896713bc259439585ee0e521c7c2f7071d0e3617b838c87bf13cc1ef43dd89e60f721f1c4f307c509a616b826884db0b5c136441b85f2106a14dc2d505350a5616a829485270b54149442385f2108a20ec2f908390cc617a833088df13c4237446d89e211b2235c4f108d5099e16b826684d70b5c135433385ea0cca197c2f5065d0cae17a832a865b0bd4196439185ee0e421c9c2f70725108617c842088cf13c4233446989e211a2174c2d305d112ee27784ba896f13bc25b44b589de12d225cc4ef0971401617c90049eeb13c47ba4f8385ae3e0a373c7e70dcd40866ba82031c491be637c819aa03f008c182478b8f5a1e2a395c7e70e5540762e383050eb61f7a729c0c9127d373e6e78e52a037389c1018d76a0330844727c05f03f5374637087de814f029c0518016860b0bac182441f85f2107a6e7cdcf1ba211247274dcf886e10cc6e7501783820a8409481569e2f10dc78b4f19889210dc78c46f78ea21bda80ac12d0c46101c25150138c560a52808c1f1052911d624184751201403e2be857b0a1d1f963f387e49e6334e4667814b19cd33367988ccd029e054465d4ccd99ca052c6664f3199b6330c0a68d369e47388479184351e612616339867b0cad24fe175802301e63f64182441f8b6a107a491c985129624fc14f89229cb313c42f5832108d9394e6eb8e59086a394a806ce011e0210d4777441f81be107a801c8dd119a0a7c4544985a006265c1508984852f0b5414b430d87760c3279ecf3d080e2b4a805c0d5084140262788492a00f090c00b81ef02760a62802c4ef09e2106a119c1d50465400e15282ab1439400617c80d5083d3ffe31582969f4f1a7c7d34ffd8d420ba27fdc2f9083d3fe6291802d0a763fde0238ff58f821b2e3d586ca85330b5414c4ff385aa18ac14c4ff18aae019c0fe4fef8a2a14ea7f6c5890b0a143a180c2eb060107b60e9804f03d93fae7f58f1d06863c3a7f5c34f06763c9a7f4c48514e53f9e23e847b14f53f967f2811b022e35927f2cd9d022a35b27f1c34f0a2a0c127f0ccfb1bb2045c7334fdf8cf619c430b4fdb80423f6a7eec2d50b4e16ac14a4fdb8a320c1a3adc7ab0eb51b863d586e09fb31d74371c7430dc5354e6a98447086235526a9cd53086e35727ebc5030a0a18da7eac6a10cb93f4e2ba82d1012608327e8c69505bd3f3e17583ab0a320c0a7e6c04f1f393f2e28b86410ad93f262cf8441019203cc119871d0db53f1e312869d0d193f1617a84f309e20cca7e1c117088203ca38ec7ed0e393f067e085610ac62a627e0c99f0abe26ca7dfc0a101813ef606f842284c70b3c1314fbb8c321d527dcc01d06053ede02e838e9f6b04d4098838e9f6713c47a98017025e06e238ac7fb0e293ec60d181b501811bbe3fa86ee8c4b189c312850e9f5f153c2c64fad80ba0e421f0c4f301560f827d5c05d07253ea67b180169f4f15ec346418989de0b5431a868c830f061c0ce81889f3314047cc856c9f4b112406480f48d8b14a401983188c331fbc36246158c3219cc30a4fa38d3e195a7b3cf670acd3e8631486569f3f18fc1dc856c9f3b00641d980b700ed3e6e2808f998f8a1fb43d74f978c7e111c2e44f958a8a15a2069c0d3002d3e4e2a382030ad13e4632084f69f1f021c0af816b03713e3614581b89f170c0c2b68f898eae1f263f087c89f0f19042e44f858b2e14e27bfcf7f1d711ade35b87dd0b913e0e2f7810f04d51dae3b587ed0ea53e062cb85689eff0d1c76e4f7d8a36008c22483069ef714347bcc3c106193dde21b80cb01e93dd62f7810f08d51b7e3e986de9ee71dac3f686ce9ee3181c7b7c6e90f5a1fa22b7c7290ff61f8a2b5c05b010d00261cd800889ef15bc27b856a9edb046c2fe88329ed737941298df29ed3094c1228de29ecf13e429c4007800e00147b34f6381a2033c0dc47038e3a1fb43eb46619ec61c0a1f0c58b07c10c2617983088cbf197c33886609eb300e400b40098012000c7ac4f678b3e08ca385c4f307c11afe35f870a8ee31c243b3c7ab0ecd1c363b8870c8ebf1fb43b546ad8d5a1d7a7b2c75f1ec71fb43dc4f6185e60c327afc7ed0e193d763b0876c8e6f1afc39b4f5b8e5e09e23c1c6b70f051eee00480010a460c5a358c6b10f751c8e35b87228ec31ac43b04f598a8a0dca185c2f306153d5e3b587718fda1f12382c7ef0e091aee35d87708e431fb4381470f8e421f843874f558a4a14ea36bc7d50dad3d4e084810d002d3d460858107002d3d3e3148135096d3d3639c87fb0fe10b8616582e09e9701b405d4f49833e069c0c24f47834206a40c24f458cf219c409982969e87165c7584f4187da2a0a79fc3f307d229aa79ecad908ea2b3279dc3bd0619) (q (ReplayFast.packedGroup 6 0x95c5b2817f0296245c48c891b04e20a8c49185d1124943365d58bc3167608145d386790d0e2f0430885fb11520b5c1698979932e09bc4bc50cb8b3e032486482330e4a1c7437087d701e609d42e350c984e209bc863c0f31ba2171a862c7cf00f5430e027807aa18309fc2a381eca17f165c29f50bd80b607da85dc3430a4600b418c50b98672148c7f750b78b3242d616c82d3044d42ce22b9000a16319e43438610a15f167c2e350ad94f229ac1f888648b67106423745af8b6616ba855c6ab0db603ca854c1a7097540b638583e3070a40b2853c06100ae0f1a852c08503920612851c02b003a011c7dd83009eb306e406c8f58a14304fc31a84b68fdf027404f80168db31fbc36c82e2a13f04a430f8284a13b036400b50959ea2005c11c826a9f53016c7d44fc1a12a3f044d7509b898e130c563426584e603fc2ec8264a12b3f04570856515293fa623e848315713f9e7f3890d11c611e623c89009fcf3f9c7f48ad2a10f043c23740d981ba03640dc50859156157c45350618ac6244a81fc133057205fa43fc2d5026606e242dc1330531208e09a837f0971034e020905281230244830909b2132421c26e90951046034c31582bd02663ffc32e865f0b5619d41f1870b063a201e1bd850e81a70b14830909b0122426406986238b160f847f88218858709bc48640d3a0c2426c84c9087207e26c484e8883210a072c7fe4091a13a418484d9099210e40fc4d881a1014a02a405589d50aea024441180d305864212069c1a909ba034a048c1a10352024426e880710fe188c42d80d3857a034c7ff462383ce188c096820d0e2e1cec817828710be0a747fe509da0c22b7a84dd06115be26c484d9067010a158c54b506383f6160c831509b83922acc1f48a9709ba021406082c51e8d426656f888307e22aca84bc58b01560f8a84ac88315be0fe453d508594be28d456c829f025a4212069c1a101a6060a817c29f03ce40ba848c28721220b82849c28721231cec3a3508f83960b0e1618ffca11b0fcc53d5061844a418281fc4d7207d418634f888320c22acc1f58a9709ba166433e908b858a1972843d087110542260998ffea10f2b7c1fb8a96a10b28d44d889d520e7188c839472d8e5a098a841c02b03c541d683a8156a103041c133507383ce3f4c8398286a0ff0e0409e84b8a0f70de483d507d827206e283dc6710cea41e625c907783521c2a518c61f0c3a28c283ac6f50e7d41ce39d87168d7b1b9c35e4f9f805614947cf5071a062191a837c1a9097141b635887aea0d714ec834c6b10ea9419e0e48fbea0cb019c0fd50638aae1c2a82dc69f20b5408e3149022a0c31a7c7a5505f863e0f7a82ec6ef02b140ce0fd81f70aae40ca313c62703f9416e32e90598cfa16620aac0e902a9415e17081590dea1d3235ac7230d69410e0949042a0ab04bc0988016a0870aa4821505381fe0482828c6730cf61972827c56d0f9f1b543e7504d8bce1a322d7c5af0d1915de2bb820ca09718cc14c504982520a840ac5029855e40a2823c1e51fa5411609490438c3e0a1a3e8c7d10e8d41060f38286a07f18a481ec135204540ee0e480851f7d40e635887c6a06f3d4413650358c6a12ea819c13f097140c637b87f6a05f04b4311828684830904133502d863a143a815c1f71fe2020c1e450298d2a0b827e6cfcd0239409e09a84b8a04b06a406044a58256131c30e84a4a0470de425c501d86f20f8280ac13f0c6a12e2808c31b07bd3fe607481569fc707047edc69b05c11b6636c874c8e971c4c3a54fd180ba02327e6c6ef0dc93f26374874c9f8704ac30e8fb9880e128a3c1c7830eb13e9e3ad86fc9f4b0f2c1e3837909c53e7e35c86fc9f2f066c3d94f8b8afe0f8a7b4c51b20393d2e2bf85989e7b0c6c236480185d63e2a3ffc4751e791ff61a18ff88ff707547e447f980363f0a3fac5171f2d1fce28b8f9e8fdf06fc7a547ed89d240523f3c2d920211f861db8fda8fbb00747f147d58c4e3e9a186c2f706191f4e1658fd08f5b0bac7dc47ab84063f323cfc0231f491d461288f68845f075411742e385960b8a106c2d1041907ae0e981ea86ef0bbc1bb431385da0c4a18cc2ed06310996167826483c707440f141e183a207820efc1d103bd083e168820e86e70bbc1b9423583aa08d2118c1d504610b7e16582de85bb0b2c16e430385d60c0a17fc2eb05fd0c1e175830688230bc4208431585da0c5218bc2ed062d103e178840e88270bc420944a589d21292360c7510d8100d63a880348e9f1d443a747418ea21d02375c7510dd5066e3d6819a8deb1eb437a47438f5a1e7a36cc7ad0db11ba63d686e8801f1d0c00746d58e861b52366c7430d991c9e3a187268d731eac35c47a98f561ea23cac7ab0f291dee3d5877a8da71eac36947198faa1c62389c7d50e251e163f387848f131f9c3c447d18fea1fca3cdc7f50f351cee3fa873a8e231fd438847b18ff61ec23ccc7fb0f311ce63fd87388e531fec39447b78fa61f723d3c7d30f4d1e4e3e987928e671f4c39947a58fc21e923bbc7e10eed1dbe3f0876e8da31f8436845798fde15e23c7c7ef0f1d1dd63f787748e631fbc39847018fda1c02355c7ed0d551dfe3f6877e8cdf200433747b58ffa19ba3d9c7ff0cdd1ec63fc866e8af31f442bc45018f6614023d7c7b10a011c063d785008dff) (ReplayFast.packedGroup 6 0x314421a8b98a25723ac4649127173244dc5af83c111f644ac628513789de401428484f309e2107400a839518fa0bbc28280131f8a319c8938b99083e2fdc0ea80c31192026431c84e30286007c02880ef0db61aac0168b2ea25b449c64948ed869a2cba04cc09911d72324897867f0cee13bc27084df225a23b44758407192640142d49135858a1962896c7ff1ec231423ffd12d073e31f204cc8c90d1219dc27987ff1732166447d912b18a20f0447c81b7034a242c1f880c1105d025e04b80990d551ffe89784ef224e324c3ff8909080e23fa3ffd12719261ffc2e891348fff13c42778493194a1ffc47d5135a24e324c33b84f10d0a32e460a86110926329421485fd11f944ce27884ef09e60cac196850300220e52898c2570cad235e1da8306919332bc33f86771192235c32d82c509de223c48284c311f5235e657913109de2412464ccaf09de232446b8c31911e2414263890e91af13c42e885cf200a124c6498ca5084a23ea464ccaf0cfe19dc0d281ad226630c41748183049e0a5c32e84ef2262235c46482a3121144ce27782c5120a44c648784c111f5026e04d8576a25f13c4480478f8f1e1d52896c4ef09e63edc1db8b5ea257112421a8cb92246324a894c6d10d8d1f463e88646a24f13c42779120a24b184480451238b524012890c0d508392e6e2cf80c9060a1d4c3ae87590e3a1b8c5cd511f85f23ef288ec5f32011446e31a813f053116862d0861f0469446615d8ffea22f1a8c30b5115a0d214e2889c34b0a2a4392812c19d204943be02883a521dd1c3e11a870f03d9444634185989f373e6c7c0510f8bf2121a886c62909653e061d98f80a21701441d38076a213125c86d91078d461a32880c4df09ca43fe09a84baa1b7125c2f18490978315142cb8bc0a193149401581e0985f01442a28c2ea10f148c1a1802d062d3d7629183431eb93dde0f4814b0fbe1b847bb41ed8a8e080c0f650578c5619627c2c5252105325629183430a75323e1aa8f84985f0e9c1b94c278dc603ca5fec3b706052f7e2f7908697a7129c8054b9b8f6e08d43cf82a90b912e1e0e0905696e70e7c2a2856c96d3045c0234b518e9e1faa59dc3bf16752d0e34c8b378c061fac3a782e293c31a64171402f83a2014c017800e93b3035407d49c98a12174a4e0c2d505ae0b4c4ec89e1055e24aa3ecc4fb0465156e1cb808c83b3092c88088dd048a2e6c0ec8c0316de30244e08bfc83b32e6c122824d0496440446e88b103a207645a28c3f16f2307448c82f10b3a07a45e687d70a8e1c042928c4c83b322c40e882eb03b22e1c59b8b730b3a10cc48c864116d217242a387d70e0214945ca41d985d619e4340865905ae1a1c01184490ab6323c2ce80cb139224643088bdf185e080432081e90fb21f5c4dc81d904e225ea4e4cb43138307a43ef875b07563df23ecc2d705b20b4c4e490c91381156e33c86810cb222c40e886870a4a17ec308855b0b3a2d4461389190c822f4c10089b88ab7112417585c70fae1f7c3ec87010eb61ac47be855b0a6d2e6e126824b2202237487f8b9b192a305c86d8435196a2cc41a38115127d441639081e0a20717ec4915101a202144c28d8c4ca20343fc28a824d196943fe1268c52a1fb005404550fb8a8e15a287cc011011543de00a8088a1b7030c86d50f5802a0232879c27304ea279a7c3c02b0692435a021c02b022a010a0f4c4370b3a3e1a0ecc8b103a20b5416b82d312de25f40ec81e90e0143c62fd85c68fe7151c3f950ef89360dd2876c34706053d760168f5ca1d7148c2cb833d0a7143a602290e79fea14e2872c5ff0a753d761e783168f7704640794009879e00247ae87baa1c7438c00e80191689438e588802115ed42de3458679216d43862918538a1bf080c2a385110a460cf42cb8539207215a286ecf5d06e528fe2d48ffa93c7278c1398a3ea1b7032c16a82d711ba090c2d58c94a1b3013c0288bcd200630e286bc01d060a3eec02250d58ece1bf2869c01d0eba1d5436686b1008e09cc7f750d184e609d44b750cf869e3fba7b7cf6f023d43363db85c6a197129c20d4e538892394a836c02d008d400e16a82d903ff155c03381fe9ba31e2c3d94bc38f723e125e0c39b0ad12eee836853a976715341b948f391e6291e4fd826f04e6291a5d6c0c9143a37443fc4a1d8a2628725d5c4ed0136066a414c7610d5d209e4138271105128762cf8a1c974f168c3804ba38be6125a5d0c11b008d2d9629183129677129c7d54b0180aa15341ba4a1d8bf211042e349258b52174a46ec2d505ae233606f85b5048522d613988de9163237448c8ba1174e0b5433c82d70d0e0b4c5e088b116ca095c1258251178618445d18bab0bf609fc4ef8a1d04de400a458c8dd12322e845d382d505ae0b4c45888b5049a094c5d18bab04fe2c0408a88b7113209c415690030ba2233a45acbc111ba24645d08ba705aa19e434382d9178618442fd8b01022a22d445481e7119922c646e891917422e9c16a82d905a62c0408a88c51162079c44d491985aa0b6485e48dd974e19e434382d3123209441298b65178624945e086110bf62c0408a88dc924b2f0459d891904a22d9400f8253178609145d18ba70a2617ec865844108922eec5d6830b06b22c045d9891b822a1ff248ccb3b174e0b540d181ab05ae0b4c5d58205219a))) (q (q (ReplayFast.packedGroup 6 0x2f043e78f9c893b14442788b1b163e01442a2859717821f143af83751586101c568400980322c6c00c802100d62c540178689036e19dc0d2868509e60c2c2cc8b0d0182002458c8359164a185c2ff9098881b0d3c86943a1840a02c403586890cee166401781b70cee069434284f304ae184412880c1186a30042fd909880130cf4004436b8a4a14e20a2c25718ad040e64c85fb1815039608180e518de10cc64140e5805e19dc278868507420394181860f066a1242081c3ad060d03961d0810306062a1c072410387420d2c18140e5988e31d46558c89086644da058cb8501620bbc01787410d1219dc27884ef09e60e741e7833d0b3214442a28597185e205c5578aab0eda1d7c35d86b10f8a1bf455185350ace166c20485bb0be618e480285d31c2d02c65c2802f170202c45b38afd005600640758b8b03a2014417787410a22151407287b9191d0396355840d0e0102d61a78afc81632bf4035802f0d1206dc33b81a509de03042cc80b70b2e21f2018c02f09ce1acc0588b93170a2b945cf82ef00a20e94289814516fa008422188d70ea61d743aa87210ebe1b3436a86b10d5e11c43a0803106ea13fc2a4854b16ce2bf4015834f016a1aac7f7804703c6040c2fa85fb0bee1bac08f40318e82110c289802111ae1d643db87530d5a0bbc57284f109ce13bc24d849d17160be47de8b6d03aa167c85785f50bee1c042a4836b0f661e2c072845108a60ce401883168e8314945b346af973e2e4c5be8443005e19dc3428b910c1e17e45624145973e00bc33b8685028a2e4430785f9151d05160a28b8b093601ac0db81a509de1abc57e80c106aa218a357c06b036e069427784f306b22e0457e80c122710516179805105de13c42778fbd16da401420e81d50a0a030c0098fc515fa2e0400c83cf005a1abc3b0908681631acc03581b7034a13cc41e80b1224e05143b58a8915260d64060874118ba2c7c1e780b710d91d06359883d016205143b58a8915261ffc2178740952713c4248474180d606dc0d2835918d6030459a83cf016e1d023ffc6b3107a1ffc0a24a89a24e19dc34284ef0c1e2a24549849b084a2afa549cc99151f10e45624a8989de32ac644842f151d1dae41e86b3028a449c88e876a90c702dc431476b89de1dac6558c99084a2a4a3b5c02f0bf2322421787fe893f127c2fd85f9181d127e65585ff18350ed68048c74828b449c6378c83085e01ac33f86770762195c1e4863f151102c641e86b3005e449c59782eb0a2a00841da8145016231bc641842d0b3a0c1c3a983c50e0207541258be8878b14945db40b1876a00bc28a82eb224e139c028876b15da32641e28443069e1f7405887530eba1d54390875f0daa1ac41ba80b5177214940158f8503c2428c29d85390bb215d407f85f7093d1dae1da8021085a43bc3b58306878b449c58f41498be642e20a2c83d0d662cbc017912709f205246378c9900a215242a58b1f224e02dc1da84430162008428a83070eba1b5405a834f0eaa1ac457684e700ea051486790d70bea17dc0148f9681630d3c28a80270161052641e86b3078a2cba058c0b121ad02d61da8021029202d403a43c5876a10b403583c515091bae375866e8623102c18886aa965f00bc61e8c57165e17ec6024b5f8a4a2ec2597cc57224e310c217849b0cee1a1430884ef157d127e24f849d1f2d2a4e24d8abc951f126c55f4a8789e20cd424a483d98f220f48938c8d005e1a2433b84f109de0e9c2cc859715262a3c2038a8695e3092c5f848ed8a4a2efa359c2570d6521ae27784c3152120f603583c88fff126c89746b3a24601ac0db81a5035a13bc5c98b8503022e2c24d86b30ffe2bf406080b710791ffe5c28b9322462e2c24d806b00da06dc0d284ef018221ea359c49b09de26aa072c4f109e62aa204cc0330a520c5a017c02f01323054597811504ae2e62017c02f072e03943ff8c5081cb00bc07283b316bd00be0178c510d66039689d8caf01ca32e433f86770cae1e7631f8ac68d672cbc5af802f18a203940db81a5018202dc43740eb89e213bc20e9005002614147e240e585e632e404c84f109de1e745cc80eb086e110422380e5192632946578fbd200a12445fb8f7b06b207541868b5f18ce2cbc63e82ed005a01441e786b30f431dbc617479d997206dc27881a5224e324c2178429195e3294248913b06b22d7c0608c67165e02dc3a083cf061a31f23a0c4f109de13cc434840710d500be65c912d005e32942d0c6770d0a4492017c02f00462e6465c851b11da0bfc3ac87b7182a17f42e3859f04962fda251c203218500be04c84f1005e17cc8048fe9194900be65c802f0b3a146c18390cd0eb100be8978cb90a360c1c3ac87b70ea61c743ae809915e213c427384ef19260be47de8bf72256167c371851b05d61e7c06485c90b8e06f409585a1046a08cc26384a3055203fc3ce87a10e561d043608265005e4112896c449086644b45cc513b8cfe19dc27783c109be13840be86588d6f1adc3ac5139816e0f3c435513787420c1a897c4ef157944ae8938b988fe7080c3f94c27984e1d72475c4ef09e623260338557072920ee05b883a905b18e4271482b8022021a04cd12f036e0694277912b192602645af80c1165e02dc4168407105502668958c9309de232404c863909c623ac1e0817911f6) (ReplayFast.packedGroup 6 0x147427884ef09e60cac7e28ba516060cd41ac8013019204545af893f086a10745dc454b81c6152a2e1c7210d850786015853b0cc207821e2c05b03f50da63668768820713bc27983bd1f6d02d60178103078a152c3a0836922463de45c58b7d0a2a02d42fb8397077e2e142a285c28bef152c0178103078a0da47bc8b7d016a14548918b8b0e8213bc2798fb7170a15141cf85c385e209345b681d50b461bf43ad87ad15f90da6017854b173e144c3a083c5020619dc342861106d20e5c1e08b7d068e170c57e4369973e2dc42fd84ef09e63edc5c2836902fa13821b4cb9f0cfe19dc27784f316ee19643208ab715ba0da454d454b82060f140bc84ef09c2095c01783c50206152c1a386890cee16643428611201219dc3428611078a040c1e0802f093e0d942fac59714fd170e3d69069191d152e34486770b320f040178685180a165c12b861118ae17ec56f44ff8f7214d21e2c009167200bc0d986770d0a2d041368b3d04ae18445b183c50bf62d3412b8b63224e2d4c27f8a0504ba092c59f44ff886610a45a48b59089f0d6418543c5968200bc8938b530cee1a143088b630bf613fc22783c489ff449c5a984f1157610a41e2d00916b1040e33f8677078a44c41e2810304ae094427f85219966191461a44ff8c7e19041288c2c82070f1401786770d0a095c3088103196630442fd8c1103661a141368bbf142a0974578410384a219dc34282570c2200bc29091270b8613fc0818ae289ff00bc24d854b09fe30d22a5c02f0d1219dc2fa8c8311d6152c5f045f58bf610bc56545c39802302c2e1849b180d170e01786890cee23ac5e4854b8b320804298c597136d14860d2867705d2095c2778add14b6449c0818521183610bc560452189de09d448443c597260f145cf863f0cfe19dc32b8b9f005e19dc3428b710c2213fe2fd8ae2878b002459c8b930cfe19dc0d281ad049a094c5b6829703062ddc32e8645146e09fc5b5805b03ee051610e856a81cb005407d4009801200bc0a283c511d62dac288830d16fa00841db80b501ca0c0a1e2c145001223ac5b58b93078a2e7c3f987cd0da61eac57e43c5805e05140358689036e19dc0d291231716166457e80c1076b165c0f6c0b70769074e2638abc828b00bc288800911d613fc0a291270a96170c017800909fe05141e281d311d6095c5f0851100420edc1a583030eaa1ac42fc90be83a700bc2888021076e002427f8145078a0d2c18187570f921d7436a87531ebe0bac2a58471097a19dc273868509de074c02782030a8e095c29881ed00ee200486185690e02183c166827d146204a415481bf0b22165429081570dee19ba2a5c3c5224e13f42fa834b0a9616742d182570bed152e2888021076e0c0c3ab87c911d62f541018f80878b449c47583c50bea1abc2a58bd48d5f23ac2ce82570a962f822fad127188616742d18c57049e2f9a1e2d1270a2223ac1e285c3979e2d7c62181d30406151c1788f9a878b23ac2a58bdb223a0f122a5c3b70042144487680e58a8e080c02783b7004203921e2c511078a095c5f04501a0d23fba1e2d12717aa0bac27784330fc21d643db85c30c721904271817b1795051627f802f0a2223ac1e2814517ba2f3c175912717aa10b43f087590eaa1edc358854b0b3a14022a5c8eb005e17d47f790b9066a44cc5e845018c7e170a205d0690605051627f802f224e102c0a2802f09fe449c20585f50a22152c28082571932168c2fbc24b17f517d6017852504ae2f1a280c3b700420bac2a3820303a614043808f990da21d4c86184cd0fc1152e12b8cb28817151c0e9851108160bac2a588ed191a10cc2ce8fa70fc1102e2a3820303a614446218b5f0bea312a1e2c4ff005e144447583c5224e095c2058bcf18862d7c6258c5703a6080c2a385f585e20ee431f859d1f31102e2f988eb150e102c5f085fb1791102e2a38203076e0084288830308161d5a1e2c8eb005e0f142fc8bdb188e327c2a5c2eb08861fcc7c487e0878b0f1412b8caa878b00bc2ff8c11005e23ac12b83c48a63151c0e9851105d60c0c3a987570e021f242988568878b0ee42888c5717c200841a583030406151c3ae88010daa0f1486144ff84ae449c475802f0d1219fc33b81ad061a3d8432b83970b320944125829909fe17d40e982030a8e152c6148beb0c8209fc51b454b8a220bc42ce854b1f9619043e58f990f6e23b421785c88a97152c61644ff97c2326461a8bfb0b46033427f45f597aa2f742a5c63f085e165c564449d880e2a82205c7c91f010f1627784c713550ed627884ef0a950e861e7809881cb13bc1e240b18a22323a018c34f0f59002605883b504ae2c6c01880b1074215140289127093a0ed458a83b7001200bc28884ef01ca0f163ae87570daa1f2403d856d028620b21dac0b1074212740049127005e0ed417780510a8a0f146218257081513fe13f870e881700bc5af85110cee13c434284ef18ae167460286110bf626a44d6880b08161bfc007802b17610f1601783a100620e9c2a2805100121444277834f0f5a20043ae86390daa01ec0a184e2876b14441e28c3d076e0d3c3d687550d62301c7f785f30bfe0ed224ed12700d600bc34481b70cee13c40d284ef1ec20e5c2cc80c1093a13fc6378597016e152e438887d080e21e22a4c25704a2196227fc0510a22)) (q (ReplayFast.packedGroup 6 0x3dbe13a8f6e9e9f09d47a74f7b825a2aba7bbc55103f13dc62a890649edf0aac07484cb03213d3e15580e909860642789c5cf0811387e7b786069a9b1a440de848301d216fc6524c99993208d269ec67d0cea196265cc2b9047e2cfa659c5cf0b6d32be28285090b1906460de82df0e921d3437386f50321329607f85d917c12b9614a8ae5052d327e09d81fa97f713345fd4609936218244d2450b8a16163264cc0450d961c92649c133057208dc14b4c8f8aa20f120c8c191023d2a8e33e8675226918762758aa30c3a1e6c3da4c8d8d161a240b187ef0371320e54e82a9025241d263ec74d0dea405a3ddc5870f7531e611f829698eb09bc4bd4c6b8d161a247b180fa98cf3ae41db8d9c8a6714cc6114c57847609a2628c6750d0617343084c4b88d6119c086832e92e326241378970987b0be417a846692f343444bc4c3585f216d42874c2d847609aa611c27100f9198e7a9846c8c13120c45246058c12198c3024c1b826a108260ac5bf0c8d301e05681b8980312ec0d3846e97f7191c818815697ef266c4d183e7133d2fc6157892097d303a40ad4be789b6409a5f0cf6f0c052f76202846e88a7005400980ac820b04142294bdb936209cc4ba4bd58cea1a0c3084bd1880e114a5e7c1c910592f2e07f8262979312e425981391ff511562eb8454978f00b45b190e097833d8c0884bbd87da292a5dcc5d904e6181a5dbc31b0b191af635e811e976b036c0dc4bb18c8a19047714bab827e04dc210415d821e09b20adc15b031605720c8c19102ad27c651e89f104de23925d4c3c106112dae02c8b6a974b135c32b4b9f96fa2b7a5ccc13f05352e4e7dd804a81a717647b880d2970b00ac5a64b818a4a4324330c6610a712df6485848315852dde6a68d5f0672351a5b9c6c300892dc6705883d1c452db62ec80ff1f2d2dae0b28086933b267413a898896cf09c444b428b851607f25b1cff500892d7e0168b4c96b30054043407d8bb2181a03cc07d000601e25a6c01d008a2d267dd87ac967f04cc14b4b3d877e3eb259cc75b00612cd602d808a965f0a6442d813b01192c6600e834f005643242e18044960707240bf4afd8b3e032411a4af1a22a0c0a576c0c902052b9603181fa8db3071c36c48018a3220024d6c5e713592b7628990f095a7145c7bb40d38386034a405c47510152b2e2929112958314448754abf8a322dca55bc51117812abe1688baa955708048604aa389863f0a0f5c20303d52a7e085826c90d7132c43545b38bce16ca54ec2a9213d208e26c8822953707048144a9389ae408a547c4d920791f9e31987e68fc30bac3f047dd85d61f72544c0a11f152a1e2778f4e806314540184a5b877a3f420f5c04f0a8e07aa518c4a7072526b62868f53002e0c8c23649a986fa02941ef42638bb2098a48dc3ef2159242609a84b691af18b446b48ed80720cb2475cfeb1a920cdc6a048e1834e067c0c048d7826a105426c84b687df235c1f783f91561235e43683ed1101231e2a7839491431364210487d8a560cba01bc037037121e643c888107e6219a43cc3f907ea2a52438ca7d158e120448748638392027c0dc483d8886112470f483b907a218c41d833d1a89218e431883d869220f2431c83b1a7920f61aa833f1e2520ee1a383371a9520b627980a10371205e0e2811e8f4b1e943c0481389d62b4a405c90d08ee2b4a3ffc55700ce137426d83928f77160c28746eb80ca12bc1c9442b80b607f2204c6750cfa195a1b6c4ef20f90d6e315823705760a5c0d382668683072c17442c3838241220f6c2710585052628985fb1235040e2cf8232801f140c0fc4009816a07b437f800f17620ce41ad8515060a1d543588009177a0524804400f86822ee421581ed0dfe2c0c00d8103176e144400741039606038c0db81a5035a0c340818bbf03022cf4060814d1075003e01682ed0bee13c427784f3079e204c54e8a9f210e10243b48761001e0db43d7434180122ef489185a080131bfc1a08009016a07b43dd8b02885713c427780cb01922ee488f8ba486b7008c05a400980122edc37f84f30d76165c1e78ab080131bfc238830f00120c341ad40098dfe0c3c23886eb167a10ac00446eb82060d6a215c6ff08e20c3c0f6835b01c62efc0d281ad02062cf40c0814d12b107b60f6842b0dd6315c22085a1188d1bae224843f0b4232aa215c6eb03da1bfc21a842b188e0c3c278835f09211fce21d8431191107b63f986bb224606dc0d28b03177210c42cb8bbf1ef203040f68b3c8fe70c2c37f830f0b420d8a37fc6ff17691eee08b88e08dff02d437f80eb17720bc458187bb17620d3c3ee87550d621fcc8048b03069e17dc2f98fee8fe72c0c5de811706ca23823ddcb0306160d645de811711f51bfe0758bb90dfe10d45de844f17611bfe220842b0dfd1dae19a830a8e83032c21587ba8e1f10dc2e346ff8dd62f1a37ec023060a1d4c38e80c90466099449f46eba2462ee236ec6190db91aee34486770b311ace3ab86af8f92159a2fbc0b50bee14945de8ba902321a1433b86170bfe24322fbc5f7049a16822fbc5250a462ea42a58741160604542fb867f0cee06b434290090c221abc12985d1052e308c47f88a1054e231a357c523224631742928b030d1206dc33b81a5086a10c45af88ed1ef22d341dac0c10b320ed22fbc52509ea) (ReplayFast.packedGroup 6 0x2df4512899f1242132c4d24a2597ee158c54b8955144a23bc54289cd04ea03a45514bf7a262257a5bec683136a1d345be89210c123bac4d84b7d97ee2df477c8a9696fb37642b18b7c97ef1a0c4da874d1c263dbc2b18bf680e70b1415d829d044a08840398f999486264c2b18a5c80e719d433e8657097a08941108683136a1d3437a8f990c123f0c4b08a9700e644527e1cb7d0ac63be27ccc221044a12f434189b50e9a384c5fb8f6f0ac62484775c8a51dd626927b7c95511de2a14775c0e92265026e04d867d0cea197477581c901820724112821d0d161a247bc807f02ce06e47b78f5309260d7401c909c9edf160c5db4eeb8cfa19d432c85cf044a08847758f6e9f03297c7cc88d89edf1eec81e4ef991de120c5424ef185420aac4c04eeb9dd6026c7b083649dd719f433a86590b9e1eec61ac225186a384e4d88a971bb3158c56f4c358cfa19d432c81c10b7211c434c8493186a376470988bb05c61d243f286030bb227da709cb37140622fc7c089749bb31a0c0ae4c3597ee3c9c4aa46058d3218141714bf78d322a54561890b135e3dbc4af4b5f854a2862460c68b0d12222e06c841c88f309d444542c384e209d4460409b9f3a089404d82c2880b447c53d42c394f2299c2b1899a813719f433a8fc50586089410e8221080a03040e484790136452223cc4970612435c23c820517ed026e341829d057626d43a287151e82274c5198ab1135e079c04d4405858608941108b5f080a45225afc1c90181101618482c309c208841128497097a19f447583d52272409425d882d0b0e160c33e86750d06196414e82bb04da30d44da87490e9a1e243f2850f082a42341ea912f080a44cc55c80e912012a8e0f38dd88a6723ac7828d351df23bac778851116bd11ce341852b189641a2161c225043a0884345867d0d1219d405f853306122a8c2dc84971f3a0b0c162807f0cba059c0dc8f531ea241a4239903d1c2607144714e1393de2cdc53d42c395460c24647806b1f4e40f443e883b0cfa19d43418fc3097a1954270911b0586447c4914aa3861201ac33e86750d062a8c32c86571f4e0a7415d84bd10fa20ec81e82c3936a1d3437a894f05862882299c533105b173c3dd4533817e0894110867d0cea2a8c32c8657053a0aec70991491f3a125c2c3868b0d0626d43a4874d0fca1bd425e8fa700d614cc88a882d06620f7c52d88eb223f29bc4a78a6713363e04471482d9eea043c255882c9c2719d433e8657154613824dac1c1136a1a6417041ed83da447c13a88be8a6714cc88a499d933a2272704ce1308663822659c67d0d0632ca7cecf9d11c623ec23f890ca2a71a6c17148bb84e209d445d5151941a09bc485514f8cea1a0c8a1514d867636ea8a5c3491cf92ef652e8bbd1475327e15d823f193d452652e8a4307e628ea8a3ca5f11b2121451d513da27a24f414f8920a28b045c6f251438ba218428a0c5d10c2544fe0f38e5ea27b0aac15089829e9f1a6459b88bf140624bc4ba8f4f14152cde34c85f30bb207b459b4bb786be0d945db849288eb3fa423a88faa05f22cc4528905205e232a89dc93d12ba2484817892688a302047a844058cfa1a0c3dd83df0b6e0c3c2028450993f404c64f8ffea1af370c1aa8cca8b1b1a2c34486831ea6142c0dc846b0a5603742c690d7002d44ce34c913304ea064289cc19f226f06bc06049b5838226d488f8fbb12463f6c56f508d95be423454b49b585ba0b8c34d89b4a25b1bd44d8912d12c144d6135819f018144ce37a88cb202e223a228c5d708a144c656184cb152914ce34c912f0586276c5108533146544be34c892f129e14cc4af512d855605624dac965055626d2895c2f505e60d720e0c1c50382223a892d12505460abc49e5125946e0a844b149338cfa04dc5da829a912724cc1378892a23f07b4507511d95be2acc1f68a7aa22b25841618a34a22724541378a14976f14ac5db447388e623aa302cb510c0943c601981e29ff313347fc50ef81c6047a876ce590a1d43ae37187c29f6f0fac558485f976a005a42bc171039d214e06f8420906708dc7db8296904f20cc413827504e6214a419c85f106609bc42b50d781523d4c869c32900753e767ce8485090629ba868c31f0075433e0cf826c980319f43418c0091172234138888aa183231413888b6a17f238c1f688f8976b1a2c34480d7176942e634c82de8a0f0bd428350af928e286c1548a60a15b2b7c48590a388fa2b4284fc45706bd42762958332a10f0c6c249450785ee141c83ec0a107bd41d634c8a5c9e4f0fa44ab4ec5813e00ea72ac019003635b26a4cecd1d723b14692851916bf0e7c5af4abb805a00ac72a490392060d5419e8d489207356419f8f26869b0d341a583571a590d36776834d1a7111e67828eeb069e34d2239c47308f612142408aba88e711e447e8473120541a6295832aa0cb00447a8803aa093238c13a8a7a8cc730f4331504591b206f44a3503d94ba292c1f48a42a06314645a6450b8d161a24341803b08de0be484e45078a0e142a814c54f0721408e02c805703713e3634586891eee393c7c650098aa207ea802c06303713fae21a87dc9f8b195c7e1c2530cb93ef6122829a9f7708dc88c8fb7834e09aa7d3c01101193e76562848114f53e6e072808c9f33120c5274d4d84e635327c0c4830d32)))) (q (q (ReplayFast.packedGroup 6 0x376611386238156188a6d9c2bf068136c67e491529b5f1a7432b40798636425a025c4f70f9e01e2024c04b0002012269fc5030a1234fa6a4c46d0cc6020c7a44d3f8842004c1974b67865641a4302c52d0d19064e0e382e0831b071c302418b96ce3c9207bc29f03ce1a6c2ba80f7041a06340c9909081ef1c5c38a873b0e8a0a1c0c58fda81e303dc00280f098d70bd46354d13a24a42ba681ca7d14760abc4a740438036010a0f4c51703d12b4e00f8ad299f305e44ec4ce38d2e41d2616c5e91859315e2f48c56998f17940ae4bcb84e62f2a65cc62f19712f9e3148be6996717bc0ae45b3821216ca411c6311045327e15e9088991f0bd47ac431185da0c42646c3b307363662635c52b0a1d30d61d583b3073636ba5fbc3ab076636525dbcf8905fd2ed61cd8eb49017202c5628fe911f52ece1df8fd0923f262c778891e87cf3d041f34b9382423f2416e44c5898a2af25bec4371b612d9e79984351c452aee1c384e0944b03fc0808a08940315142a38e64832303a40c849b587d22aca4cecd2506aa3b72202d13d080924e66638339199d24ce1a7833b1e55248e02a8bb292230b047fe49039bce37cc2198dec91d723ac22484351db123ae75f84371d6d23562ce859f1a2523064608cdd19c210cc67448c19182112421a8d549183351c21b8d3e917b0eac818487d88de124a2e4c59d0b911636539847711c514ce33e86750cb2142e2e7900e81370a8404d45078b063eac83e436d9c160d2467341c1838233fc1a38d0683830d548a54149829234e41a38d2c82930d541a48eec80e724e403981c102920874112850b204a44e489584d709ba0884283867d0d0616341b6836304da18247c0852b0a6623ac43e8205040626d43a28739205e3f8445e811919a922f608d8fe090fb21f47f28b67199d21f67c0860910fa248c100829f2182360243ecf81136a1d1439c902e8b1b01cc0e08149043a08942859139225608842838397015e1a0c1b6836304da14ac29986390b1a144470d8d591b863b7446a8e808b1b163472a88bd176a399c6ed8e81022a21f245ecdc31b3a3f9443ec59712222972299c55103f2327c287450b80e6089410e81490382141c31c836d06163e741cb80af078e142c7b8883b0a66144428c8f1c8a6714cc2c6cccb19c62df468245339caa21f46d98bb51cf5142e295850b1f5d05260e081490a0f19d43419140829302bc03981c1010a0204110821d044a02f405f8507029111ce1ea8fae86bb1eb400e8b928293323c1cb893906da135c1e083bf06ca3e742c68caf08e6240c6a4899d02921954126853320260d741008a5d0b2e3a020a4c90306ca22f443e8e071e1e3c7c78e801b029122f66ac8d5b0bf6447243ecabb206116362c68245105911ce43e8473002610822c6c5830b1a1eec4608cb290a7008c2248f688383453c0e045498b6a214a285c3d5078d0db633e86750a9107060398497038244e410e82250a0e124c226833504420e5c31c80af0d06142c1ac846f1266027405090090fde105c06a80df118e40dc1b688bc9267409410e8225044201cc1cb8639015e1a0c06081c913b228941ef83c9126632bc26b8853226a44647bb836d8a220db45db8b6721be33e46758d0319f609742cb83cf14012d9e5b38cc0976f331c6808cdf16fb007c5da436d96fa0db485d4b7d8a222df400c8bb516ce398a5dac5470406013c827807696fb365c5b3c597058729741618ade944b0c3449c4933844a087411080af0d060f7c1e48caf09ae10844298015226a402445ec8bd1a52341c68b8cf5199e080c12e88a912dd22f6499802d117a006402286c30d5a1b1418a83cf1cad22f66b78d8f1b4235f445e8dbe926739fc6dd8ec91c1e235610181151152226a45ec11504ba0f3c45e450b976e153c1e341c1843a089403984970a0e124c11080af010a020405e80bf144a124c7a98c8f00d60704285436d8d5a1ee456041c18d161a242498f530372048c6358497066a11c41cb86830a560c8c1ac84571f5e005c1e18933176a0db425e8b67053a19540e08a5d206e165c5fb88d51e4a382c5be8ebc97ef34a468b8ce719ea09744f38f191abd2356818802b1baa38ec6e788d496fb3c6446ac11511a907060e089b50e9a1d1437a873902b244ea5b3c67d0cea1a0c32c85b9206e2d9c5be8a5d0b2e34e47258eed005640c25bec1c1136a3d3c896874c96cf07044918f4f080b10144a34a2580e602f410e82250b060c6c1ef83bd176d2446161891092ff0d744a18989054a285a4bcc457092107060e09044905b19f433a882d0cb124e633e86751f8924764bc889a80e7453c03943e787ce2ac2202ca1b054a264a1aec35d05560a844bf435d923a0a7c49c409b82522e1a039c225043a141c04d81a9034206bc05e8073058a3d1c0bf80f9191901ce04d82250142088481e809b0142027c2028073144a42747b0835c944b026c0d481af013a19f410e900911d60894110868300e611ac51284e1082e1fba512c67d0cea197432b829d14492a8e793895e80e7026c0d4809d014219f410e900911d608941108c35053a01cc512c255144922a64bc8b67115123ae15d8298880b088443e8405228e28ec24b8902880b125c7ce830911d61012449c273194911e623c88928137089410e822101360a7415d82c500e609547cc8a259eee) (q (ReplayFast.packedGroup 6 0x129c5188509083507a617f8bb302f207a45bd87d7086e3202212c0fb16f50fee207816105fe165c276842507f61dec3e08b13016214945d74425881e058417f87a488031004207c089089e0ff2200c16105fe31243d28161075e18fc2cb851309da0fec3ba877b0f8e1f047b3408982c20bfc2cb84ed011210042078c49186e0ebc2128b8307f5103e2cb84010eda02240b084ed09d2112c1fd87730ef21ab43d38fc518c6316431f8b9d088e3cec2698b7f169605441288c2081130224200c33d06aa2c5a044c16105fe165c3b68089186e0c3462c40898b2e1db40b082ff0a2613b41768523084a1d943b186ad0ec21edc3bb87b907f6100429a8397076602bc2078f61188230ec5a3805d0111103e2898f6118762d1c2538b3b0a9231542a08be50b7607543d743fd82c20bfc2cb851309da0ff4207876d09a2121c27f8523084a1d8c3b387c10eee14d41fd85f907661b5462244ff986e31641dd8c7689a3103c2cb84ed075e0fec3b987790d5a1e9c7e28b9d0872317a243c513193a13fc631440f867a0d4462f43fd82c20bfc2cb84ed09d60ff4207877d0f1a0ebc2688c8706a217e421c83fb0f22121a207c4eb188a31041a885f90852103c243477d87fa1df41aa835116451df62cb876d0efa0c34639477d8b2e1db40b0877d08520c34636477d82c217e42cb85130efa3d3a3c6cc9d19160d44214878c87fb05842cb851309da0ff41a885f90f1e3d641fd478f8b2e0ff41a8876d02c217e417f8513075e0ecc2258c3b18922d1c59d850917a61df63c987bf0a7d0ff60b082ff188a0ff41d783b3193a1b567bc8b5687fb1b540b082ff188a0ff45ab877d1ef232723bec16105fe31142cb851309da18fc3be8f570f4631cc3ba83bd07f60cd418443fd8daa2c8c0b082ff188a165c1aa83fd0eda1de463987a70efa0c3464e477d9f322e7236ac16105fe311417a859709da13ac06a8f6106160e5c19a8b230eda0fec57a8c730efa2d5c36a87ab016e2f642ab8067002e0c8c18f81fb043a21a217fc5970a260d1c1d58b610eda1e3c3b987750d5a1d547e28f7d05fe3f3c3d684430866008457c8b4f16460bfc21987ad16662c7417f84430f5a115c59384e909d60efc2538a8a966710cc5998c5a9f8b0cf42124fc386f22aa21fec4ed06aa0ff23c8c7770f211e3664e8c8b1e9e103e3c6840e9f5f0c6c55c4fab89da2a827ccc439088e2e3a63bc36306112e0e3bb876287fb02dc1fe4b4f969e31dc5c18c6c86ef13b427480550a9a0dda7c8c4ed09d213ac566831b15593dce651835316593d5e2a287851eae159a3b6c4ed07361e141fd87750ed93dc635185989edf1a8c2f1860e95eb13b41cb83bd07f631cc57a87729eb31dec3e0853e9e9f13ac88744ff8a4610942fc86ad09fd32de27484d914e932c62cb8c4e811307a40444ca9840a3e425e9c4eb0bf2121c220842916f62f4c6204c9780ba022a640c77f081d2d8627683ab16c11e3e275843d0bf20bfc3c78486970733e45c1437189da13a41b84c69894e31ec1cc87ad15ea1d4a62ac4e915792e762748b9c98670c54632478388660c143c1840f89d213ac2ce840e983330641a483471659306662787a586aa2c4a0f4c17902fa2dec0f48c1e89a313a4275859d085e13443d2840e89a313a431f842f09a12f160098ffa973b18fc2684b33888611246318cf916fd05860b08b33075631525b2c0b70c311e363bf878c96670584225c3971ec105865998cb7183205845ce81150036112c5b2877d0d9a011c0158bc497bb015c02e870a8f0b13b4274878496cb112c2768b618b2e0fea2adc0450d9a1df2212c4ed09d62d921b8c05106e1058665b855b02c2320457a877309da165c21283fa95eb13b4274875f0f0b15141b744259eb21dac62a41619eb231541868f5918aa3d846588f5918aa0bcc27684eb02c20e041bf837915422aa47a987851952109464b8415135a29ac1a88cb6935b0bcc87647858ab63d6462a84ed09d632dc2cb8785066a0d641fd8b3318d21dcc35690ba8f0b13b4535844b9e9e2cca0b6c27517c105866588f5918aa0bcc0718af509da13a4273818f0cca13ac5668aad157a0df47a989ad08e232dc2cb8ad70afe1664339869f0d4e2b6c52b84cd0c8a0b844ae8c330e9205840b687850372112c1eb8bdc935b32a42128c9701aa402c4d6830a8ab70e6c64083b316c201742ad8179075e32c27b4c7770f793d665998f4f09da3d647b48b61075a3dba7b4cf591e9e13b47b48f6f87fa1dd43aa8031196d3da61d48399196232040bc8bb29eb302bc05b8b611eb232dc60c8031081a2f127acc3970752023c0bc8cb09e9f0d5465b4f4d8b4608ca7a3c5ff06ae14fa398c54506e9186600c8044881b14940158753081a1c84841427b8e62186435885250a2617ec08a80430a6e09ec057858f05b6089a7a0cf7703fe1c2a799c5cb0f753cae16b85e50d19034e24280d29cfb0b1432f4e798bc6184267fce791cfa0d0c67f4f278bd611b278fc5b10b5a1a32787c6910c3e410c7a686469df3100c3bb87569de3169c2d2868c9dd7071c76cc2ad05c13ad607c80a69d032b541518a2c981f0a5c07086350c5e106a606cc0f181a06e273dc5e10bbe143a72bc69d1cab436c3084e1b8d4a36ca709c5e31c0f0c6c79e81af07c537b68858f73185d1156080847d08a9) (ReplayFast.packedGroup 6 0x2a442078ad707ee21ec05083e30d06141c89c846c881f3e4427684e9155a13ac566857f1f160f7470981af00c20e4c56c8f3d0aa616fc3398adb130a196416284e082af13a42768aad1f2213ac56682f913523d4c7938f3d0d06179c40383dc82ab02240b084ed09d213ac23881550eca055c5668aad0ec2115c1ee907d07be19d42bf887b03422b5c1fc8a75091a241456c85bf081e2b6c36a8a568ec3055427684e902ae2ab42758acd0eca02240b085231f220bfe648843305fd148e1ee83df0d060f9e0d7846e82af0554044816102ae148c3b083e707ba0f7c33e81a909751d860ab81550ef20f740aa81570ef20be42bf87750ec213ac3bb8ad08ef3148c19a8765011205841ac8c4f165a146c2218c6919591dde275907d096621dc26b83f715191dd617c81570eca0584275877315aa1eec2df8c5110251dce17c87608c0f0ca43034523892205542918157091e0bd42dd815702aa148c247867d09760ca409c813d0c0f0bd400b452382aa055c17c849108ae10543dd83dc89670f741ef867d20dd109625984b50cfa41da0abc7650112058427684eb1552109455a85bf1566123429184ed09d62aa40b08765084a2ad42df8ab3091a29ac044815708ae181c19b46e5a01e4422303c4ed09d62aa40b08765084a2ad42df8ab3091a0c2a0abc4bd09da13ac55481610eca109455a85bf156623e42468a6b02aa11c430384d912ae03a43168a290616055a316c13f2069055e0ca818f03320aa40ab86e51f99181e27684eb155205843b28425156a16fc559848d02aa022454184ff861218b2212c4ed0eca0554044816117ce18a427f84d715061dcc25d8f61027213b44ab88f90c0e03a4212477389da058404481550eca13fc26b8a8317ce255c7b088f90c0e03a461d8b7b073a33e45a3476795d61a3227fc4ed17ce255c31484b9033a13ac2768aa908e223e40748523091a2acc27f82751222292a3b2c4e90eca2af22b7cbb90ade2f2a3b2c4ed15420554374876507ba0bd42dd47658afe19f434181550dd21d94537881915861eec1fc841510de300425d85b701420ca40ce813d10bd1d9627684e915422af440c831b0b7630043b0c4150f751ba62758ab88dcb0d245bd8251183d1b5616082e88c5b31ec1cc8c4e8c0f0ea421983ad073211245a745bb87ba1c2c22b832703520ff425d448f98020f721fec62d0c62143a0aac3fd02aa02240b08cad091e313c1d484431509123e7b083fd89da13ac1fe83791552123c1fe837902aa02240b084ed0a461234559448f87fa0de40aa8089091e0582291c4ed071a2a82247ccad09da2a842df842f088e123c55a44ff8cda063c0cc86651c3d0ff60aa8089195a13a41fe8ad902c22af42df842f088e2b6c247cc91172e39f44ec433798ca0cdc627440f8cda063c33282750c0e2d448a9440181420f8a1fec15509a202240b084e9091a2af41c6ccad08860bfe1858c4e82ab13a4275815505fe2b3427684eb1f850bfe044816105fe0e3425383e707f73d841af43e7866a0d645968c4f1922007428d8782871b055426842ff82aa13b427484eb05fe0e345458aa714e20fcc1fa8acf151221d21c6c4a705fe0554184808902c213ac6488c65189e10cc19b8a6c85ff05542758a8d02aa0bdc27684eb05fe12b41c68aa914e60f541f383fb07e62b421fdc4e7091e39ec88343e781122bca1c6c503070a0caa17fc15509d213ac53883f307ea2b3c112887482ab02240aa82ff07f60f9c1c6839300c20ff4274831b1f162a4426f83e315ae0fdc039887a87cf0fec04483e687f70bfc0aa8401081e01941c983bf072e058428d808909da13a4275890507f60d243d6902514ea1d4c43d8f910d5a00f461943fb89d20bfc4828401081e069c238808902c2063c0cc866507f6115c06e8abd0842112408e86e90fd213fc2468ad9177230b450544ff89d229d419b8b1688030bfc17b816109da13a4273819f0342068c556840109a60f8c22e8f91064e2af42248433171205bc2718fc7092d134e34183d508dd100617f84ed09d22ab40d0845707c615fc56b8401152213841fb81c910f5100617f84ed09d22ab40d0845707c60584269848d080229d2269c67d0cea13a455e8ad90b7e2b6c26e865900e60b040e7440f85fe13b42748aad07f6115c20781b50d160f8a207c2ff07f6152422d845702aa12f4238816109d2139c0c78199037201845188abd0892100453a848d120a2b642df8adb09ba44644ae8a2f081e047c243c2731f06282a207c4e9032a063c37286ef02ae405c14e8ffd14ad100619b8349162d0fee17f808902c20fec62a42ff82c2022417f84a707f6058404482ff08020eac5424401894e13b41bc83fb15410bfe04482ff07cf0eec62742ff81123d8462741e987662d1a0aac5530a9e07a4253837f070a3eac17f83b3075612f427684e702aa1234535830907ce2bac884415588e202240b084ed09ce06540c781990cca2acc2df8ab5150e255c47c80e902aa1bc437387e5023e2ee413a89ff14960b5c2f786a10d190ff61848c4e85ff13b454141e987fa0bfc0f443fd89da13a41bd8aac87f710cc64842ff89d22a442b189aa83d3153c27684e915ae2ab42cc869f06f6137a044c16105fe0ff40448401081e0fec1cb839b076630ec5a3805d090e07a462044d189d213ac566448788ae))) (q (q (ReplayFast.packedGroup 6 0x199448284bb141609cc5f080e9166e064c4ae44bb97be15247c144b18652055427480a110f6119e1fc8f4b15ad11861718b510c0110a617b8468876332741d483b1188a3cec5ab4329865205541c583db07ba0e1417b85eb036a139c0448ef10a1d0fd6533886507ee29e21edc67b08c2055a1c5c1b5035e139c346838b05ea0c9c1fe438b88de12c41ee437186be125a194c68302aa06bc1ed846f011216a417c87ba82ab02242dc818f0cca0554238840f06e20ca41fa848d06360f7c7c582f706f20e144778a9707162f7c4fb8273194a03a44aa8a871f810fd6194837102aa0fd422b845d08521c2c1bc8a670612119c62785990b2e2a52233c4e7068e3244579842d0d1a12b4656442982aa125c1b8867d02aa0ca41fa845707aa18b421290ff0b060bd4044846709ae0c2c332818f032a19ac04485b9097629f4471894f0852288227fd15114b912ee6358161068e1e92233cf3309c90fd61ef83e306f2299c18483f486530554233848d0651119e233837102aa125c18d83df07c60bdc04484bb09a616a43dd44bb85ee18a404481a708b612dc32a882c88cf0ca418d8f8b072e3f0219bc3af066d0ca61cb837102aa0224184810908ce182c194848589ce0ebc232868d095a0cde1d58c4886530e5c184857f07aa0cdc1948a7888cf125c0aa446587562baa20ac4cd082910a626682a9082b41c47fc43778112139c77885d286e30dc41bb84138e160f7c2c18c6a86ef0dc417b837706361eec1f1440f8b0e0c9c1f143f587aa0cde19b8347067a30da1bbc37105ee13a453a837707c60c9c2cc8ad707e6201c548437785ee1eea1b8c155011216e433684e9031e066433285a906e2173424b437188e2123418d890515b23e2c5ef8ad7141609cc5f0860301d21fac4ae874f22a6064e6d98a5682c302242d485ab0b3605841cb84fe82c313a42758c7b17ea324406684130f021dbc3c24155811213a4275815502c2160c2bf858b0326166c2d585a908ce0c6c1ea8a7515ae24141f9848118e6321c5f780cd08261e043b7837706e22f641e28b5682c3055427483e306360c2c17f8a7482ab05841f183270e160e1417b808909ce0fd428781550b4a06c423543f585ee0e2e2d4850e86530eac6584161811205842d481938d0630f43dd41618d06103c233415587fa1a3438585e707e904261cd83ab1875035633a86731c0d034e282832708d102260aa808902c20354194838b021213ac7d780d307160554275842881a70e2c069815509d60be40c9838b021213ac7d741939572105423440d582aa0e2c08480d5032510a62338ab8832713ac7d7836281ab10a40b0815501a60e2c2328109011203546518441172d035624282f301aa3d840c984b3063e005c1fe907e88530584044842902aa0224651448586f23d82232c38b0212055418e8362871713b4044815501a60424232838b15420cd40b08ca3165a31ec21c8cad1ef23d845ae84d7016e006455a876d0ac237b2214c42919210e2e276838b1541105e09c8016871713b440a84eb15520424069815501120584651836308520c8c1908c91082e1054287838b002d11960aa836502110ca63b08ca2832713644ec410989da0424535815501123dca084c0d302aa0584273866502120be42328415065229bc3dd846908c20c9c1fe850f070a0f8438589cb035206d405084b90d1a21942428a7907ee299c65b8a9314fa16fc53d86a51476340c0c987450ab21c54823448589ce1f543518a7d0b7e29ea234c7bb07ba0f8c1c281af1e4e143a194c30b065111960aa8089194613ac539835301122cb217fc2ff188a0d2459142ff86a60d14589410989d60424044816105fe2ae2084c0d302aa119c0848683081f19f41ea90a908d50426069840f035e1c2c1c3810902aa181c233440f82aa119c19382f501a611ac33d85e702ae1c2c1fac3850a1d055e0d483d70975034e0aa808909da13a433284eb02ae2b345568f751416103c2338f9114ea11a423283f508d602842f1887b15b2034c482446989d205540ab84eb159a13b455684671f22022434186750c1e141a1fac4e902aa055c2758acd09da2ab42338f9114ea0c9c207881d01121c2c232846b0bce143c1bd8a9107e60fd456b822510f51196274881d09d62b342768aad064e3e4453a84e7036211947e38905090a2b62233c46908ce06bc34183e2881f13a40ab815502c2103c56d450789d22b6453a8905090b121465140d384e6034a207c4e909d62b3455e85bf15b2178c23389051f2229d42408c8708660c2c622438d863a161c1f1432982aa02246518345189d055e0aa816109da13a42758acd155a055c53a840f06520c9c230838d036a0284052887b07f22b5c27484eb159a0be427380170832143c55e87d515b616fc7b78ad8871b141c27484eb159a103c230815714ea05540b0838d15220fcc56b8765157a0bf48058309188a11045bd476589d22a4453a84e70b621d9455e830915b20bf43518766871b13b42748aad0a0e1c2c0ab8155011205841c68abc8ecb13a455e84e70b7e11fc56d8aef0d3e3c7a1c6c38d19460eec3b0c43d189d141e27484eb159a103c230815714ea05540448675157a13a43078ca308fe2b62207c4e902ae29d40aa8905157a120462f833f1645055e2748abd09d213b45568f9102aa13ac566816102ae) (ReplayFast.packedGroup 6 0x174c24689ac82bb055c27680d308962a0a0abc0d309da055c1e5808901a6057427584ed155213a45568507102a208c28785eb01063d4c09a81610c6a0626129824d052d05862768a2909da268c2748aad026a095c129824d030609ac0e589ff11f2292c137829f17fd057627680d302af0cdc54141558ce2416206ac4ed183229aa069c15702aa19cc17b8c3d01aa06240b0867501a60ddc0ae850f070a1c2c05083b190f20fd20aec15502c20574044437782ae055417b80d50312058433a8671011241ec1bc8a8f0c9e1c2c2e9815d0352028435283b106ee2b8453e83f911090ec65378ac307f221ba1bbc15702aa0bdc06a83b10ce202242dc866b032a063c332837701c6093c12a8bfb052e344a1bbc15702aa0bdc06a83b106ee0ca21d8c94f0717257c1fc883e86ef055c0aa82f701aa02242dc866b032a063c332841501d2340c5c78351172d0ca647182f992160fe441742f7831205840aa8671011216e43358195031e199427582f720f62a3c327895b0ba62b5455c86a514aa0ca448042f789d6206c0c4816102aa19d40448a8d02ba2b441fb83f310ee29cc050902c82bb1a8c34f85d282af06240aa86750ce20224306815d06f20f740ab828588ae124a0aec08902aa183423881610ce616e40c784eb050a2a3454b85d30d42290c59b815d13ed0a1604481550c1a0584258864f0ba5062627484eb159a062417b8a0b04c73e0c2a48f7483130554142826303122e8a17bc4e902aa0a14131827114ae1a841bb8ada831313a42758acd0cea19cc18d8189120a15242434263850a17cc0b08155011216e433684e9031e19942758acd04c629d406a84710c061fac2e9874f05c61a8452b4263850a0554274826315b61a8434f8a5705ee2b5a131c28505f21fac3a787e30e52055433884e9031e06641bb8a5704c642e21bbc15509d21a9c56b856113550be604485b90cda199430183510c01098e14e82af054625745178f45192608a41318a0a85ef02242dc866d031e19942cb8460850b055426881610cea0224274881d15b218343518e1315ae29d41f983f9152221ec050840f100e1c2a0b0c285011216a40aa86750ce613a42758acd03120c6c53a816108d606bc482870b05ee13a455e848116450bde274804105fe21ec79d913882c30a1427481550ce619d404485a909d62b340b08188850b02242d481550cea19c433984eb02ae0de414284b71212069c17c82f708d60ec455c895b0996322c2138f6118910bde17c81550ce219d404485a902ae0de414284b703520f8c17b833685f305543388675011216a40ab8379050a12dc0d381a907c619cc2758a8d02c211aa17bc35906110a160aa80890c9e19c433a85a902ae0de4335818f0cca13ac17b84e505f22b5455c86750b721a9c52a8cb91d020a120abc3dd02ae1c2a17cc4eb15a2119456a42f782aa02242d4850d0cea19c4339818902ae1c2c1c381611ea611aa0b0c60d02c106261f383e282c30c6c24b4155811205540c482f70b4e16a417c8523063631540ab870b0afe2b0c2cb816085f305542748abd06f20e1c04482f70b5214341bb818902aa2a1417c868b0afe0f642698ac3033e04341fb886f1f6601cc27242f98b56139c77882d711622b9c501825d15d10bde0c4842505ee0be43dd85bb070a143c2f5838b081d0be60c4842505ee139c1ed42f785f20bdc17a848e87b71eec069846907fa143c1c2870b036a0f6c346442582aa31521bbc15509d22af40c4815506ee1094259831b08ae29bc18582fe86ef062404484e706ee06a40da83d907ae3bc41c5867b096e11642144377870a0624044840f06ee169c233437789ce02240c48377081e0e14233c2f70a1d0dde2d484b7034e06ac2698ef083131ba40aac1890be60554044846706ee1212283c5a70b522422242cf4b09d62b542748acd15a211941bc8925084911962af8a8c85bf04fc316841f05bd0dde25e81890be60224233815509d62b542748acd0b72174c2d48377151a0de480e84d90c5a27444ad8a2d05523c3c0f389a686ef022423381890be6174c2d485a709d213ac0aa8acd072e139487f83771e76419c43b83f71e962b421bbc4eb02aa119c56a81890be611941bb857f0abe2b42233c4e909d60554566808909ce18a4233850709b6135c54684850b4a1c2c1ee81b50142055c7788ffb21ee3d8461a45a589d6119c40d882c890b13a42758155159a119c28384d7151a3d8427484eb159a0e1440d80890b9e20b428784e909d62b34242852d0b320f8c56880a107ee21da283c4e909d62b34314865c88cf13a42758acd0c52022432a846706f22a34258c44b066d119e5e485a908490b8609f82df8c6a0a5a0c4c15509d6062448042858a0e1fdc3a782e083130554409808909d6119c4ad881b09d22b342dc866b032a063c33285d10b9a386c56a87bb14aa12c416f8189145a141c3f887f70e721d3c14287d3045209bc1348a088a0f206c32384bd09922a341bc8a8f07ba0f0c1fe831d06150b7e33d85e5151e2824546826f09921f4416f44b189d62b5415689a688cf13ac2dc866b032a063c33285d115aa105415889a686530abc20a415582aa06bc0508329096213a443d8ad90976119c53a44bb8bc6123479e44b1865213a42588483120912c62748329096229d418d80890b7219b4274818f0332)) (q (ReplayFast.packedGroup 6 0x7dc0528f4080f709bc829404f809e2fb403d8245185501ee03d81b1036a19e40d181ab05ae1a1c1698161123230343098bd70402063a0b0cb5500f6329c0278bed11ba3214569824b171901ee0b0804f809e07a445881b10d0206d433c81a303560b5c0f58c2b00f6095c6538c0d04ba075c7bc8b550cb208140edc64112f5075e45881a3035606c40da807b181a0974343867904ae184c65381eb18561a0416b82d31936196c3218a1513da09d4461407b83d630ac45881d10d020b5433c81a303560b5c16c8b8d019209ec64d8183029e076c5eb81ff123231c432e8b5505de01441028645003e01ec49a892903ae1b3a0edc8b103620b540da81a303560b5c13f81db125509ee02781e91ef22e340f58c2b16aa052c0d181ab02fe22c40d881b505ae303412e8205122d01ee0288151074a01ea0f5c8b1036206d40d181ab04a609446538b8d181a032412e81030e3e22c416c8b2104f6328203bc275066d013e0278ca700ee05861268bec80ef01dc5eb804f194e058445881b105aa06d40d181ab05ae080413f896d03b70974606416184a630aa03bc077004224645aa4077809e329c12b807718560b6416a81ff18e22e340648919073e0bac45881d116aa0814028814b00f61b3c355802b164101de0278253194d013e0278433190a23745f68449171a110c64d85b9116206c434081b50cf2068c0d582510cb230ac03b8b55123205e45eb827f181a09744e04077809e11245c68433190a0944615864111ba2fb428c83b7040a01dc638900317ae05843868aaa80ef013c2248b8d086632141288c2b040a00841db86410d0219e42dc865911ba2fb445881b1036a068c0d582d70a8a014455f88010f9a1b4c606807704ba2c8402088c2809f146417582d505b2013c5eb81ff18e215141cf891916aa00843f080510ea61d743ac875f0dc61edc1ba8c2f03b62e343bf85451162074457782c903ba2fb446e8c850b3a032c20885c909420c4438085c701e6175c22a863d0a4e37420eec71d03a2167c06487010d56077408141db916207441258bed0b3e076a027c3ab009e2fb42cf851903d60c1c00e8b2083d7151c28c82eb116207443a981db8e021494650404f8a8e146417d82eb1162074412588dd03b22e346428021009e1f84065859d0ea61aac7af870103b607aa247c4f12099121e2d78242850704a414144858b3a032c8634481859e03fc360446d921623bc1f488f888d3069c14b44678d2a04ac2638b8688cb0a847f18129212511863178c78885318ac7ea4427840639b2212c2031ced105e26e8e7c882b07dc02f90048463167c13f8230881f174430a43f58952106a1f3c8eb12050f6e0668f4c87b31c9c3e14377978206e219bc27313ce16fc4f642ff85fe2684151898085ff0ab414f8a26831f063c48e42fd8ac6159456442f78472099a116d05502fd075e0eb86aa83d322c417b8be3189a2c446018525005609740f187070e4607a411782310192167c5bc825718a507a60f48919179a22c4626852505ee2f8c601825d162200ac0f187070e4608b413f8c1d04a6040c62941e99162313429282f717c6300c12e8b110056078c38481e903a20b5c5a290e321b20bf411686b905de202461c81e720062f32116c8b1189a0bdc5f18c03162208b40648b7904ae314c2fd851306aa057217ecb4521b2438c4588c4d0a4a0bdc5f18c0304ba2c4401581e30e12074416a867905ae1a1c40686b901922de412b8c530c2217ec4ef42f785ee300a0f4c8b105ae0b641698c0303d20bdc5f1825d137a25a414f8c1d04a22c4460182d705b22de408a88ac85ef22c416a82d7119a0764126824b187e43646298b7905e2032c21b801f162207440158115215507a660182d505ae0b6416989bb138609bc4574199803e052c03d419584de229a0c7c2db115105b60e281c7105d05862a3856c82bb149412e853b0f721c8438e81e3001a08ca06ac0d5165104263e790c281ab02d400d8109005e17dc06a8c11022a055e02386cd0f8602c2084c02b177d035601783551651034e3cd8786811313b406980d509d62aa40ab848d0bc60424044866b032a063c33288f91542255c2dc85d1156a185c20a86a5055e292a0abc4eb09da034c55480d50212255c044866d031e06643328ab3154205b40ab88f909da2a8455984eb155216e4336818f033219940748161090605745c789ff049e3e0a0b6c5b90b5623e40b68160827b04f420b40d581a60c2c06a416181d2120c5f0415d84e609bc5598a4b0bc61a9430b415789d613b455485b90cda063c0cc866508e2123455085d3156623e40748be104e609d44ff8a4b0bde3e0c7dd82c1049e28a45ba82a51345042606984ed02ba042417f836514d504260ae84ed01a613a4556815709b22a0c550881509ce058479f8a6b15620bf457581090a1218c4372410981a607a459e810882c3057427680d309d22ab40ab84d91506136c2758aa9011212342e985090b4e16a487f8fad02c105b61398f8313fd05861d983ab168d057606984ed09d22ab40ab84d91ec1055e04480d309da13a455684eb1552055c0ae866d031e0664332830b102a058428388230a1e17ac190816d08da352412a88e082db141c40a88f902c216e4238848d0ba62acc31482c5030e3f54071816d149505864118507077a020c5f38f530616) (ReplayFast.packedGroup 6 0x10dc0758c88816b002434286770c21002601780b5035a064c06a91230d1206dc33b81a5036600246058c051ef20ed45a04009816a06b412a8009036615dc00d9123022a011c36187211f0a097413f824d17d509fe05a851104fd095627883350616124412a427f819604540048577003617dc0c980d50cee069427780470d861b2436687210dbe1f0c7c280ef0a7609c40a184e30caa0ba446c41b3816a06b400481d10bee064c06a9123162a2c7c186830b05e22c6c19a85110b2e151429c824d0f722e9c58441ad801217dc89184f1004614540d68b1f0a4210d42488493066a0c120d6c515004617dc2788577069e09fc0d684930be63fbc3e086cb0eb6011c3ee8115086a302a0d6c1b7036606940d68c0d191210347f5452180462c3458f8b25159643ac3a0447588c2143a182c5f320d60c1213fc02f06ae15dc2fb84f1016a13b423a827e89e700540fe449d881a1f720e9cf7d0ea61c74064859f15da146c7be81d30eb209cc866440784ba0f6a180c1b7036606940d685a084ab311c1ab8b1481eb008c07a8fd90601074e7be8023184d064e203819303a613c42e884928327095433f81b3036e06940d68c0d09e60954290819303a619dc0d2849c8cff13c440545a1981a2c9408a8b908a43064c56244f3832623ea25fc8691541127613a86d5149d095620385d103a5064e0c984310169064e33f81d30cee12f432e84072246064c621844504a9064e203912303a6064c33f8677097a197412ac2551715064e2038193093a448c25f87f3163e13cc5a983bd18de0c2c1e7835918b913ce0db81a500d6053405b80c1107d074e0c984f303a62b1a279c4ef0eee13cc260896289e713bc3bb895c893b127426184ef09e62ab224ec4f312ad074e0c9895909de074a0c9c19304a6101e2d0854b0cee13c43428613101632ac5c88447005e127c56241938f4612f40d281ad0306449c25f90a50cee101c6148193093a26944358ac6832719dc27789ab15b60ab40c9449d89e6130455a888507e21aec570440789e213bc2798407155a127455444078f4606b425e84bf214a101c0d28185010613bc4198abd10de126c43488770c7e148243bc9a50cee3094435c2a7055a28ac3868a4e9067101c27784c110f60fc435d8ad68a4312f434484ef09e60e547b889c90a41101e27884ef15aa2b6c2038ac68f4712f433f86770cb91bfe13789f6897f12fc3d183af09de1bfc54847a3897a19fc33b908a8dff2a642608a848aef00ac01686fe898b16dc28744bf89de13144ac8955097e2572262c4ef10d613145424095812a15da0d1c1a3106609ac33887a290eb174434e8fa090d30fc4561485f8b9a143a372c6e52175121608a84849083083433490408c530cc441d44cf8c522e92037c1bf099e01ba01bc039006d18b605480168c0b2eac7ff400180020034079453fa1422cf4316453d8a7e13d429e44ed80362da2082c52b0c09034e069810485e70bcc27643fd85e60ff209ec2f3027908b6179822c905b0bcc82a481d85e639ea40dc2f31d69142e179850a8a670bcc299445185e6114240cc2f320c9205617990368f770bcc3dd47ef85e61fba409c2f3212920461798fa8901b0bcc7f6480985e6403a403c2f3200d20061798fb28c4b0bcc31247f785e63d423f4c2f31ea5005e17980168a1f0bcc28747e3838a2e4a335c1ab0cd516c624983628997084c26543f58b620fd23f0c6a50da90bde08382f68713160c1c440a785e6029a3eac2cf16d911e616d8478899715447c644c5899613123e9c0a921a11f4634c8c22825b04b483947a781421c2a3b7c76f12451e9613482670ce61e8e0cf82e88f373e0c24947938d2a3baa3c8c69f0b311e3e0d7821881a7034c3f6478d8b0a08620d1c67b0ce60acc0d182968f0f162c8144785852e0a4c3c1c55507891e06305860d0d191dfe27c86b28efb111421a8ed48ef3178429745a391aa34642d18d548eef130c2668ada8eeb40940bf476d838a36c440b47678a360c12082c5dd02091ae6351861085e70bcc35c47658d3a450a35cc6b910211d861a78e7e8e531a9435182268e4f1794136470d856a0d022f3c01d0bcd1ba62ec82710c050bd60e29152820b101c08242f385e60bd41af46e59eca3252367c6a71b651b061498295033a19c417446b985e60bd441d4467855e119a336c06d170d19ae0d6868c8ccb1794134464784ba0f6c38f87050a51190e09982928c630eac75c4469846e09a4133867b08d1181e20680308c03146410185691f121eb22f3cb49008d14a629490f08b97094c12b81868b9318442e3c67b0cb1068e0ce82e880df01bc0d145bb834e067c0c145af86863c422d5c57f07b904be09780f90305169e0e582bf0305169630686a88adb37c475e84351dad157e03283948a4f408c603450d85562102283c6710b6d140634186750c2d0e26052838889db172c28744eb8d42415a274c1fb03ee139e2aa829689b70eb4010830289a70ecc1d58db689a3178c23544c787d6292a258c02306051286050809d0721109e2cf8234882300841d2c5150a4a2bc21c4c3890e150e4e2bf909c82bb167c0ae4337869e14040184311884e368a183c63305350b2629290e4855300ac5d0427f9fea14ea13dc553095a0e4a0f5c0670aae07ea0ebcf1f084106d61508fe2834704a4154815882c3))))) (q (q (q (ReplayFast.packedGroup 6 0x5a157c2af11352d464cd88a508f6269a5a7c67d0cb9226645582a311312d2e5f889b2911303e400b42af91560abc4444b49839202140604b479a6a0d547824b45889210dc7744b4187560ecc6d24b3d88a209b259dcbb30ab12cce28c8bb70ad12b764168adc965b15ec2be885f17a92ca60f5829a964f13044d54b258a2620ca591cd2d1d4a04546fa486190c223440e48b03127e13ba25ac321064612e209ec13d09692c860d380690fed2c7e416837692770a7c155893a963b01fc16b87f7002e06e406d826a8ca74094329440b8a2a102c29a445188a244e258dc55b0ba52c5e4948492962b124c1b245eb8bd614ba589c50f145b17ac51642f385e619620e0c14904020702123c5110a4a22ea0bbc177048d2c4633c868b0b31198629286611f092be657c835506923af2586c01b10652c26339911095f334741a38d2895eb140c1994af3858e08dc14d436986d20e82578c01910652bbe26d83ad1df12bae1018e7495d30c1407d4ae790c204cc4684a8b82ca0a241634247848e2a2a56ec759058d2b6e6c082011b25291e28285d294470e5425783ca890b006c24249418692250243cc3a1079e21e22a6c54d00aa0f3c86e83a0928300ac45e49378aaa07e2469c8d3128224dc153894c943f36541018e60943315541804869801221a40dc454b90d639e42a54a17840a08046c24939840a080c72f47619272080c3b049f3848a18d24f1c20319f517be6c983b71d49043e08785ef046e09aa4a0c29f055a250217fc2ff14320a9c52448d385560ac41528a1e91a3234452082a7142d2346156829f144522e646988e7117209c446848f38bc60442469c9e304de09d44f948bba1ce012236ac8f30daa22ec46946d58daa291a4fdc119023633524f3c9fb13cd2b567de82c68517018c1454ad3822a1124567c4471a852b3608a8d5d088a351a565c5590a1d2b2603181fc8c670a6c31786328c271a0c33a8612957f18bc14d4ab18cf62ac2381c0c90b3e1fd43818426957301fc4004ab18ab217b231ac63517312aae1e383cb06fe138a553c2450eb20a6a54cc52f0a1d2a462d0808c951f016c15c81f6934300444d04a8b85360b1a544c37d0e152a1e22e849294e7370c2fd8dc48ca707240c0464d8c9a194a535c073058d24e65358939069e4532538c929037129b62f2876494d736b46db83431989299e222838e94af0e3c2248f22948b038400b448f891e17ac2874a2f9caa125a41cc83914c928b6190852e93d3130452b45c38b86011a4c0c9e91302297a513c41909251b9628985fb0dc9282686585588c6718cc28749fb9fca32ec08c8cca886b10d42248dc093f303647fd49f79ad235c42198d6a8ca7194c18049e79fca33024f2cd9d0bf2368236ac6d504e627924efc175039d27460be856a9387159483049c1a12e23220dbc01b036d26f64de8445088e3afa4decebb08923b8a19dc4431bdd0ce619c8e0b19ce0cec7074339937a0d3c19c8cde937b33741a18e028bdb17b42f4850e89730ff409e84b8848707f428482428aa7154c18049bb8be20c024d0c0150221260613988d892f70ac446f49698b0a203465c81fc91c7238c470c11b11c124ae49589691e1a17f478249698bf617fc78349538bf63bba3b0ccff12a61d84680495386720cec68346af8d5e1ef24a1c953128634e24a9c943067e3bd24a1c33d06aa34ba351c6a310be207640e8610927f03e43f7492b9d663ac42fc8eac82bb17ec289815c92530d7c22f8364850b0d7c1428364923b0a643198474922f22a433d8764922318ac454490380b61e140fb48b580b2021a41cc8b513d914362868838902320446d448e399b6046469a48e1822a37ea46ecd1b228a3ab246acd05022a376a457ca4504de27e2454c5d10d3a1962453c1f108e9222e0d481a1030521ae33d86710c212186430886b1285218615682ab12a51436156850c89eb007401584f4907320e415888608a7f016c2ab8ff10a7e0e5243fc343178d13d60228b4d0d8613d4882487997060ffa43bc44d0d8921ae1588a4090d3117c19648638a2a2bc2419c02b0a4a43a2408c5fb1b551fee05f80bd03711e8608c87a08fe7178c62547dd8aa60e523d1c64509ed1e8612e87fa8f3f0ff425c4781899e05023acc13b026e005a36ac26f04ea27ea27cc4f91f4d1aee3f780c08d6b446c2a441a3846e0acc0d14691809a01d2178c4cd05e11a364068689814e0862342c5131ea919fe1f489a2896f146c80f442d88921e7c7ec8766871f0e3c2168e1708863812216c42d085e38321c7ce091c41044e1c8838f0aa612da01bc11302a500260048036820b0024082467780121e02293c0090a4d075e00481d686ef00241bb441580121052243c009090d17de004888a8b430024811457780123c7a2adc0091de1152e0048b668a43002479544f98012218a278c009191d13be004887e893f002440840d9801203621dac0091f1d0c160048f628603002434641b9801206e2178c691182909fe0748483112506de19f81b684ab0f8483141b7879e00b42ad83fe836713e41b9400b89fa13ec1b9800b062d06b62cb8f92834b014435a419387420f3c3d0876281d71ac405840d58a36394a05ac51b127d00be2cf825d15da1c0c56e4009801213c405a854b0926202c5c8830119562c9400d802f0a26127c3fe88fd18c2) (q (ReplayFast.packedGroup 6 0x2541af81551622215c34f80650727124c494832316fe05a2032c3c715aa019455540959612088c00782a3012a0a2c1e3821f03d50a2e36e86d4812b0d7c1b2908703ca2c44111800f054608941c9821f05161a3c04a428b962208942cc828b171e3dda1c9c36507960f1c4ef81eb119212bc1088392851716642bd828b099624a43bf40619b4a080c737400f85460d94111821f001e01844678bf71272267a030c06106be0d9419a8225072e0f2c2498cb312520c8c18d845716fe07b4588834d0b1e24e441681b9037605bc1da83e70b7225d44c98b37136101861af8365210e018232ec0db04b10ed632e86b280c30d9419a858f00c21a7c37583b513a213945e049d18daa32cc24946eb844a073c1af8b0916220d9419a86eb10e200245bf839290e3069c13681ec8dd7163c1dac93916961aca030c225039e2c2458885990af60ed442b8871178230d43758b970efe018453848718daa09a411d880890af16642bd83c710ae0194511485786be2c44112877f001224a45bf81b8876b166419a858f12721acc2998b4a801f087c111835f16120d9415181eb186a0f1c007885710e2421c1da48718daa2a7c134826d049630121dac68f03d60f1c61a81e5044a025604a84c6801f0d7c1b290870546087c0f583c7186a088c1af8b09066a0ed436a8cb3153e11a40078332876b08942c783b5098e2efc4cf4857843e05545888599020a15ec5f18f7700c611d21c9cb1703710a8e11282a316d6088c42b821f162205541af839310e200242d081b90a4e022c1eb83c290e32c5c1b24393844a215c5b5835f001205f44e8808710e20054494811107261e445794b3384460d94467c85b09250a8e1b282a30926088c42dccb303d90a8e1518b149003002400b465d89de08042a38b331d7a347471785110a4a15a481c80b089df39ac7308e25087e0e92151c223043e0a8a1cfcedd1a4a38dc75c8ecd003a14941cf886285470cd4112858f06ca2c440aa835f12520c8c22b831b10e220b41518527166a30440b9885b076a197417fc2ff133d0ed67588d1b1d4a38b400e83a4854708945888871105a050c0aa839716fe020c277801710020ed4070885b018605cc126905b071e0a8c75280f51bc921c60e78c0e8eff16641af800907250c0e181877f10c518067368ebf1a5618046d146b39a363a946c986011cbd16360df882e88f714643598fce869b11c411188cf1f3a185488b85e316a211ec12985d10b1a0d34156887088f711ec51d4c1197ee325c5da4c0f8b42021a467c47106c9231646788df054e2312606cff70a71302e2bb841a898f131c521458d8b1a29ba603cd3f0fe52ed61d58bb4980b067c116489f87e2227a31bc5550c6d300e0bc808e98030c8c01d41f383e6086259cc397011510f621e8de708823afa58cc6b111db165c29e470999660cac476852d04d901c68648b190e1201c459c4baf8b162eba5ffcbff1ab20d1c6a04bff86aa0d2478e44119a4a3b7475c834f18ce38dc76e8d9d08223ae25fdcbfb040a080c7384bfb9b0608046d34baf815608620f8c1f1175d233e156829f119d2fd6235880a8be30c0408285f097e317b4134443f803a008c66c443d887a10fc6f948f191e2158447a4bef8406359256dce5b0406362249cc93915b52fb607d80e501a2033c3fd808697d706a410c4141828200225f3c05b01192f9610289e68dbb091413440f18dba03c24f2c9e51b452f8e109900897c31eec3d34bdf8c7e349a353c6a706812f66352834097af1eec1ee4bd392b2293c1508a2a8fbb1de442f44ad87960f1c25687dc95072a0c1984aab9556288a5e6c5971e092f061d58bc0978f0fdc7db44c7898e21725e0c3af076636d204ac16d01292efe1558954976f203410c4baf814e1e3255acae1110a0fc455a43818702005a5d3c9210252260a5b4c59716e12a0e7eb8104939b162c84e4867863a0dec28742e3834e2da204ac2e30e8a1c5443389cd012a2a0a0b4c17502d206e25d2c3f309fd2e4e2ac885e8c1f1a1c33c860e971305c40b281b895630b5c06b908094af1a0c55840db802e035e06b80da930328b4312457d8afa14ba1bfc37f02810e3e52b838f088e26025b8cb93158520f634e86108aa72dc441e8b888a9f153c2a94ba1a17e242a5cec4a7083920f65b8883d088a3ce25ccc69d1039196e34e865a972f40a413d830083a711240e9404b8c8a0544025461390be184a5c9c90b08ee2b425c8c86715060fc454a413780ce04dc7f84b8f8572073a5c6c6830cfa16dc3dd4137826e005a514c3f114512e2e3dd83e297133c942238f2096d3067c0bf427f837a09fa0d6c5110359121621b84848c030edc300442d804610b2374c6990dd109063178b68820f041c12046018a8e180209bc137181d19b6155866c970714947184b7fa14e02b2277d0bd03d613bc5b6c1730785299e1d78b6c9447288c1e349818862299c78d427184ea09c446141ed83da26025bdc90f04de284237fc6ff11dd2de61378a0296eb0eac7524b6d87563aea06dc0db03712da611f829494ab442c3e78f9485472b1c51582a3149d11ee46c847b14a92d9e3f4846a96c320245654a579e46295c78b838e96bb1fa422b803a83af03640eb4b57914a26c413a899296ab2d4c7a4448f891e0c0244cc8991135197634f865c96972d2c4c94b5380fe) (ReplayFast.packedGroup 6 0x146475185690f9a1d6c0188d1887532fe430383a909523a825afc3bd061106561128194930f191432f898684c711c4131880a8b8f19cc2e3460f976e089a0d8c9f90371013e34381b1009e183c5fa4ac9835204cc56449ef86aa2e02479c12b1f71148629088f2895305e457441d78952075a4bbc22509fd06564ca8225032a25da1f6c225177a08945d0826f22a20fb44f74b5197b6229236accb30da92d3e33a8b4e8073117c01c40f1803603c246cc1a911b12d2e26e865e8a0f19cc2834b3f810a2fb259cc1fb03ee155459f4b378aaa07ea599c0e509d11fbe0e4818501f21fba596c3c10cbd2c8602d906287e70fcc4cd4b1d855640f257aca3b0556253a579c08514ed2a0e54189a495030c8c5794a7783921dd21f9c3f3133d14ae22088fc88e714ac2394951947a254453b846715010fce1f989ae807300e408849c38b2e20ca478c225138608944784af38fd23b12250c09f01422bd42504adb80362c92569c493213e125a4fcc45b13f12326464829283c714940f14acd876632fa29dcb630a751fbe3f78162899313244cf4ac995920862273ce4f09ce1052264c4c913492aae0158d1a936b26d456f47319bd23b2c21b8ec28d5f0144398466b8a22165c3578ac0852319ac1488392951b3abc7498e491e1605747844a899d563acc2198ea4950726cc266892094e331443dd428d9d761df46f74243997a32fc0ae8cd081af33c469d8d1b02ba3432031c06301ae0a3412149918d6a11ba4c7c5190a22145c792497d92fa345c1a38d0e92fb0d541a48e9892e707dc0fc801115e91ade28d86b6924700ec56e43ed87da27fa425c39b124519fe4cf867f135d05b60b6884b0386217246cc1af01c202922c6c1bd0b19212e0b688d88177065c05d484790ba25cc52e4843931e25bc4c880d312f9132626489b2906f2d6407d4825908e20dc421884d10963534412443188623ada522cab50b7e12fa4ddc35907bd255e5148a32929719cc4ab4695905a29122c3c3f113fd13e627c90f8835b0ecc0d640a98152417a2a8c587129507ce34a8ed88147028c0f944eb856e13aa10bc551042d218614e886092d3072458e454ba162152a496cad3159924764b49008914f229c48e487589ae21d2179c69d05e522f61a488bc8d531aa44dd4573925a25622b8c5710ae61c0225fc4bf10dd1e3e52889de847708ec2f6826d101a1e3a530cecf1d8e39a42a68e3894a30c7c1f14a4b935e21241f889a290a32774514885080d3069c0d780688d1b08fc346491f8f1e09b2067c0cf08dd1a7e34f891e92a7254c7764a439486267a10bc2171c9d29263448226948721241fb89ae948317ec3424a2380f2124a35ac6730d691f4e08587d2943317b41364a059dc63b6c2fc8ee093fb2d1c1a883531a7127de7798efb1ce6153472443318e160f7c2c3833093eb029420949e9873a153209ad121026a262a1f1c0a507c5277e00b80a5151125ee4bd83470692357a4e8c7e902c526f640d898081e303c4023487b90de2214260887a9317400489085050f3d18b63168b90930306a40d0817e868b0d145ff497b9a8e0d54792497387e2292a436c82f11f20fc4485462d978e21b41f48880814b029431649718f76252a4abc6750a5d252e19385ea868b0d4c1a283511a89058e0b78163037101a603487e8928b115c605493b8296371a480c67d130122fe45f89051196034c480493393d22982496c96309822572120c241052620345f5468d847a1a323b8c7710a5123364af883f07e2255a35ac67b0d061a1c24744f38d6a23320c5c18b1e3238542198e0a86872ddc4998f1506863c92243c95900da21ba147c555051e13cc24348018106200221ac9f7086a2df46dc48f587560e6c773469f92762d7c4a245998d3e14cc2cc48e980561494606488d911a2d2a0a0ca830022004c0a048d78bfa17fc6e4488d911a29841588946911b0ab4155896290e3208c46b850e90c716fc50841db84ba076a42bc38509c12116011801d19b51e263128658895f1e24257888c8f130aac4bd477f8bf6144c24246ff883e0f9a375ca0504de294236ec31d064e1242359c8ab18ea2662347ca4913fa09bc47a4601931609bc4b9457b8dfe290a277ca4111d209bc4fa44cb96f6298223cc4791149131e4d98a61053e28da257c2ad1129003e007847b965a3dc223cc99304de25d222ac971113910466fe81151a6d0e7e08680a921a50cee4de8de7067637ca1c9c919143210aa1c4c06d061f11e4496888d04e6252a007c00f092e0c3a1a6c67517b90c3e187834d17fd0c3e187800f04460a8a187c00f069a163c187849708210c3e007834d061e125c7bf430f801e0d3424b82250b1e349471b8eb91dba0e7c00e852500ba2ce443142a3a09228ea145c1af1641025618f8389002d0196422884b04ea2092007cb33001e0a8c5fb400f8446003c151836516120d7c04a80650516087c8438365044a0f2c4ef835f1612055458888570d3e0e4c4388ad480cb02541af83650446003c1518065210e0c3a1dacaa7058d0c3e4cf8a1f0b1e2a5c18783350286287c122825304a22b6c30084ef085a2fba187c225098e0d7c0aa83350b1e0c3c31c8251087e13bc2a3847a861f0a740b682dd0e921e2418782c711de2a9c22a8323151901961af8365210e087c1b28223001e089415183cb13be))) (q (q (ReplayFast.packedGroup 6 0xd5435448c79fe207ac17089c091770d243d64893805600741a788330ac62d3243dc07f02be1fdc3fd420f8aea083a353c02d0d4d19fe2a2866a87d719fc11283ea90e30e5c4788225210921860088b5c906f013c45d43b9898623ca147c671051d012e1dc804a893f013c24f4829966e40ca214c2b70851028e2c280a286071444181480195ce21823b8c1c915710a3e33e828e895f013c5f642af895e0aba025c205009502663b880988f0b179440a433d867a3b2419f8d28867b0cf41aa8d1e885f10bc6704751945a124a354cce7068e33721a9c35306a234a2321c30b078d165625f8ab5098221ec55683f115ad0d2e6748e230696165470e8df30c2a17fc08d88e70b2a190c1b2434b8b2a38743218e0d0696388a2cace230c8638341d5847119d2375c015801d0a3200c41a785250ea60e945a685e7066e1c842ca81c311263e12321c64319d11a9e0288019016e06cc5b946439c4614443218d7100320d5405b85971066375a164c35705923fd415446438c86165c71146a397ba18b2321ce231be6375c7b08525072e0ef41e08e111c42144405885450f721ef439087c91f0a159c12e86450c85196e3b5836a8c871d44700453984ba055a283c02d105242ea263c3b31975118e05b8b8487c737c400f8da086e3144c29e853921c217ec5c14361816e2c9218bc03b0eb106060d481a103010a9e0c3892083671d7c356802d079e06cc18b41ab8b5227e20bcc7e9132105de33e8909118d04d641b824b04a2095c027815f02d603e40bb8135120605e4007822706821e9433886750356015c02e85a11342156415384630a0e143c516897112350a9e1b083e5123506ae00b800906c20f8c48d417986163d844008362826b087c12b817702d6013c0af881b037203e4125821b03560a9c341867d0b16203413485b7026a005c58f808308c63d841b8413582ee05e40b5815f009e43e4004810d026a0ef41b8c36112350a9e12b81770c2a05ac027815f103606e40bc8e7d0432016c21587f70fd2140c28485550d5106ae0b5815f049609440278643114e07bc14b891d093e19ec004852e82ef03e40b5815f02f2092c1288257009e05dc3c281ab0116005c004858106e21a9c70d8341211e125c249867512960cd43c7887112822ad41538a8d097e4264260886d04e6282a153cb51054e0e644364371809e057c0b580f90356005c12b84c717aa00243bc886b0116094412581771206196c1de83708cb715643518226898f092c07c81ab002e013c0af816b0b020024045839704a205dc3c2890302f2095c113800f1cfa3cec0f689a31402131c758866b1d4d1606085826686e3013c0af816b01f206ac00b800f02ee089c0048e1b06e10e6651a827313b506ae0b5804f010616847b081ab1c362c5c24b41ab82ee089c04183a282ef057c125825104ae05dc0b5804f103606e43f481ab052e03e400b8009041205e410f85811c36196c5ea82191fe2262c1f28399140f211c55a82ad149525064d18ab48caf281c1378a528733250c54684bf0732250421786571dfd25060ab88999e0239343238ef68caf10bc722815d1d211606027815f02d605dc40d81b9093b1fa42494433918a22621cccd1b1d663ac47168f430a2e2e020d5c86b092505de40d805b02ee19f410c417780b6206c10c805b002205ac027815f103606e412582570d0619d42c08db304d22c7c22d85b70c1d013e128817702f2013c0f48257116206ac60b8cb516622ecc303839918fd06ae0d58177009e07a412b82d705a610cc8588cf903da30220d5c177093a013c0f4851b02f22c4412b82d505a642c485a80af03562cac58791031615127602781e904ae22c460b8cb5093a2cc20d5cf87116105de58890b504ae1a0433c8657009e07a40d589190d020b4c0bb80af05aa2504446808507560bfa4a0c8b112822c3a027cb110496246485a82570d021a2c343830b1ec23cec2ac808513b2013c2db83591531268e5d88eb30c7e3aba4cfcb2713650fae4cf884907d6268a5b1cf9500a2431210bc3dd042e0f7a555caab1c592a5e112846d207a09d44dac9b5152d036e801806701b526663ac8ff2930f143c40680a28e1f167438748bb82f22fb230cc01503de1a22145c28b14ae09b225bc449096d14c60a5892087ff3da41ff44c98bca20f2254c0b70f5644a430c43a98ed6011a0abcea31d1a34640ab8d91076638ac3038e9b003214441858335054302dc4e141578542055c3a842a19c560a8412c8e97044a02bc74680bf017a08847518d190a2214941d4859706aa02c474d88bb0f723de43908ea10cbe3e14322826f14c50a862548987054213241138ea31c56082468c852521921c843dc80b0899309440bc865f1d423a5c0af821b1a32240c72e82010a6213224c3c56b1cba023c1508d1902ae1d4474b82010a633a5c1cb8e8d1d4638ac3038e9b1ef22cb475086450a610a8615084a99bc6055e7468d19003604547518e2b06aa1494015815687473d8400742a184a23a5c150808b011e300c59a805d0d4e39f475086431d3e0e8c17f42a184a23a5c5fc83970542057c0b5817901f2020c75080170c8a002474e800f077a3a7c2a2866b1d450a8611182511d2e15ac72e8201124222d414982511d2e08041cb84a91ef22cb47508645130e0a844cc44a99d2e08042a3858f1d36) (ReplayFast.packedGroup 6 0x105641684148dab1b5424a453b9546255222ec45d0a751bee1af842d06c91be610881f68de302f429c408984263dda013c089004d1bae0448f968d7b022435e46e381121be236ec0890df5066e044819a8cdf022433746d781121eca366c0890f611aa62e787ba8d1721244cd83f9135d1a1e2cb8ee08d0b11c430a8f9c8823104475746818a4e0b1a000c6e30d9a000427644ab895605aa33cc0210a322ff233bc3b3198106ce028839d036519760aa8fa28c9b04cc15a81828c5319f413d870a8aab155422243038b2e0c0a30bc1c91112150a309cb7911f5183676986a71d9500be65e8cd11976333c65f802f1981182e6c48d651b422eb46d14389831e0e2441345f9930a1d922fbc2270be3162410c442f9aa60d2c2178ce48b43247c113404f809e21ea0d5c04f035516460278bce8af3013c57441d7809e075a2bbc04f167d15ce02787ee89cf013c2734063809e018a2adc04f13a1058e02781628a9f013c6054141809e0502147c04f051d150e027865c8a77013c2f84169809e05a229cc04f0ee1149e0278b8889f3013c2a7448f809e123a278c04f16351346027864c8983013c54844b7809e13e2245c04f0ff500260278008820b013c0824445809e19da20ac04f0a4d0dde02783768727013c20a4317809e17da182c04f0b410c0602785768523013c2ad41fd809e13c206cc04f01b107ce02783048373013c18041b1809e06e20b5c04f0361057e027815f111205ac004414589160a441b2824d04a607f40a2805b043a02f40fb84e9034e0c5a0a2c1fd02b60a442458345028a3f7c007806b03ca15ac70d842b02da266c46881f283fb05141488fdf0916003c12685cd04a6016c1c9856b1c3610ac0fe8dd90a060cac59a8823180d0e4e02d821d017a0f140fb84e920c6140c5d587f306550a46027848b00b62f8c1268253028a19dc306860b0aaa1e0c1c9829110be406410e82e10a5e15ac59a8945088a013c36e853f16da21a2222c04f00b62f8c0a286770f060874305855510be14bc10d848b001e01ac0f2831d0889122e027805b17c60514185848b0cee0d642aa87dc89173cec1858f79028a17347ef8363091612d45e4448b828a3de47b0805b17c63dc417d824d0b9a094c24584e9167220a40d3856b08861344110888d123a2da4781448b828a016c5f18f711e7601ac0f2821b043a0f84222c16d140e07ca215c133031107ce55a8847149607cc3a58206828b016c52389c9085607ec129847502660512221c57321361ddc55e4247888a091a209c04f195e15da03dc1c500f50d3e2c2861285b32f2c37482290b72096216bc5cf0a1d0b264338412842f0cd4314415ba12e07ac10b4049877a325a001c15b1bea3d846ff815b1bea336c16b833500060d646fb802d15821ee43e086ad0d963d746fc83bd16ca359a001c59702b637d46f28cdb0a220b5c19a83971bf623842ff8f470f721f043de875f0d961e543e48049016e359c1de83c11b9a37e46fe82c90a8a000c2b3848b09820dd216bc15b061637d20adccdb02b600747e78dff1b9a10346f2424788860d2a0adc34f1bfd047608e8df519b6056c6ff411d85ae336c0578de5066a37fc6e685110b2e091c1b5811d11c21ee46b383590d5a37dc7ae8f3b1bf10b5e66d82251bfe0d542cb8a6911ca088451e8de504ea27c453f84510e4d056e6f286071b9904760158de500320d5405b80450d861b3439087c31f0a290412e834b049a377a05dc1bf02b61bc437986e70dae02ec08e42d385a643cc47d42d38dd623f206ac5fb0695013e027830b01a907a602885451f3d07662cb836a809f0b5c16981e903da2c2c0ec804f16de006c6098335116242dc05782d58a22270a0f4c0d503b21a2c33c86870c2e0d642978f3b21621a043458919172507667d890b6832b00ac25440d581aa2cac06a819503d22c2c1288afb1162094c1228b31160e112401740d5801e035485a806b1f6103560ca800f216a07a40ec82d516b62fcc609804f04a62e5465a811501a90b5605788b1005600741a782d5008a1b0c36687210eba3e14458825304a20b6429c8c1685b312dc2fd8b6e85ab00ac00e85150a4a0d3c29d41958a86003c85a80af05aa0b4c16b82d91616165c0ca42d9815e22c40f4851500560d3c1d58b4c85ab07a42bc851511620b5416c889315ee2c3c85e8201160915e628a88b1040a224c587454383d222c40078b2b216a146e01580af117903be06480ee890316a4859442d88ae28fa05ac11501690f7e05283de874f00ac21685f9074d10b61ab84ec874f3fd434242eb8892146c5cd4199874e0662105c201040a361a06ac34901a9009e28b859f00361aa425b88530c7a18ec3a9875d0eaa1b8c0134053804611243544027885a03540de871d15fa04a4576859f01920754224802305d61fe410582870a8e1c0401384810a3e1f52013c02700a61aaa105c5d9059e03fc06481d500460bac39e873f0e761cac3f2819b0f6a1bf45dc80970a3e16442a1820b0af124ee2cb89ee923b3bb41e08f088f9f165c05b8a54833308142a280511f961f3c0cc49099aba0eec6a84903869e0e92414c05b1052240c06e842091e723cc0a7814d1b5123ce49d8f0891e334d43208d5a91cf2d14806448189021fac5dc47678076005a35bc3491b6d1aa635b876686c30d541b0436d86da)) (q (ReplayFast.packedGroup 6 0x42600780890446087c017847b1ec205542c78397028607a4227876f003e042471d8cef1c7a38c428980b710fd04263b7801f021205c60b88d2a8213145c0848b6305ba07ac735836119f50b7676883611a410aa63b780ad053a052c102825912423d840c382e309b215241548bf500090aa6227887c82ab055458480ad04a609344e4892515ca07e449c81e9089e098c68982e310f9098e7168eb1018e346a0f4c609000905c60638ee4811302b410f80891b4214446608d75005e003c2c7830b1ec20cd423d839706d61ee43de87c90ace15a40b88d9903d60eec49c84ff04a6368a0b8c6ad015a0744292851105de3d743808d970b36113c2e980051b460aa42cf876f04963622044c5450a8e36640f58d80805f003c11180ad0c720e8c1cb847b0f222c24299850b08122024128824505760c342cd8269011205c423881ed0c121dbc18890210882176c0174171848a09441858335015a05c43b78005089e280413182dd1d823a1c68f8e311d920bbc0ea80c903d10b76500866b1c763b444f48e6a84c736843358d9682e32c24122826908f607b2056c3a308f605c4056859882e302b413180830d9e089409a800f00920f045848155111616ec81382dd08e2202c5b3892502e10b7640a81ed000a113c3b384970b6216cc2e9846f02e3152412c40ad84c6020c367822504a605c415c82c5001e087c58486b9102a0b74056880b03da0012056cb6b0fd2198c3408009015a3cf418542dd84c605f4112800f0092055481380831612205412986b90d9e04d40b6821f151e0b1415c817116d60a741cb806b08a6005c00485ab06160cd40f6876f0abe153416e8a0f121a27545598ad9146a1d3407f8f7a8a9b0e5c4f087470e2229843d882070afa38f4769854d1d9515f6223879c8abf29844998a4e88a7094c0078263043e2a3c1128049048a05c42278155161208942d5857d08a62d8406c85b684c7088c11288b50ad6098c2af815515a9157e1318253044a023c2af800e84c71664112808700ba023c1cb88b50ad6003c1e08b0902aa41fc14c8d1304c60c2c19a8359088627da2bfcd1b1d52397c2bf8eb084c7445c2218eaf1e06098c0f6457f8ec63a9a2afc3c10cb911de2af88c8854f01ac153424f88ee093a19fc57f13bd06ce19f81b2821b0434600475b803a240a0ebc67103ad1be602f86f880c706a4031473580262942396c25104a60d2a283c2ed0a0d148629081b889cf139c0d8436180320d820ebc67d03ad15ce2b98b02835706bc0d54063833a018a38cc23704cd1c5622285d28c4f1a8427586270cb11b7609a80028d97045c3b74685802a016c344443d887a001231fc7150e721d72197c32f091a0cca209c413084118c622980d88bb707441018e6b19f6396c73280c90b3e0bbc0f444ff8c7e367a218c76521b6103a1d3c6990d2e2652153c0e3097a05341534373919a03a4436435786f62f5a006c71d0e420974081800d03c50aa61ab83a683d3006428881e8800f046c2fe825d04f21cbc39a871d0d96001c15442eb8dba1c6410642d5830e33344aa42a189fe0fe442a885d04de20ba115c8cd14960aac42340eb892e3e7400240558d0a0012018c02305d500166928edd1c6e015476685250162031c3e08d9d0eb6001475c863100610016024800516bd01562a28054818f0064288835505410156292802b133a02c43e086cb00aa2d946ce40558736149405887c10eb600c475c85110b2e1ef43e4856700aa006c3b78f7904ae09444d140558736149407580b10f821d6c0188eb90a22165c3de87c90ace1b2c4f782090f722674330802b03a220cc02380af017203fc09a876f018e013402a808b010e399c1e08a8f0f0642f421589a2818f1d7c2ed82ef0d560dcc11580c7155e1cb2075c2ef0a2214940e880eb0f5d001616a8d9d06ca3b746928335044a02bc1108e370a4a14442cb80b110661ee4002801b0e3a1dbc1258f7904ae094474489a31dbe197c7568427136e0a7c53142d59dba349419a80af00320b5471b428d851a1df421847d587e223da293c07f0fee149a06ec0dd183500be0178d9c8f6b007c00d8cc28a9f153c1808b128f670fc455247b1933e26923cac4bf090642623bbca5704d11dd65ac856b0d111dc6361873f8e421c743ec9082850f04a40cd873f050d042608490fa8edf37c428885970ee235943b78de719b2372c1aa836b0f7a1f243ba8397077a0f046f58def0a8a159c31f86451ed51dd63b78f611bcd1dc666c8df106aa02dc00c85970a2220cc6e5476f85f637c46f383ab0b2e372c66c843f120519360e5864c8ec73d741e7876f0ec514b615d89108277344c09d84610a1e07d482544b79f060ccc296826884d70ab414f82751471093e0808bd08217042c11cc5d110d60b14454410b8ee2042c26e82c520a22a7c40980831e92061c135824f1695042e162810b0ee21664847835b1bb218b2085c771021608e425b913904cd12de0b3807f0fee122a11cc771021608e425b8775039244dc136477583920b142e3824f0ee912de0b3807f16a61fdc25b410b858a0724097905104da042c5aa4771a11e07b23aec12903ce21023a5d05d0dc51cf61c285588dfb185447e44fd8a2e18fc29b87bf0f7a1edc3e4856709fa1712305c22512622244137894882273ed4089402f8c1600ba353c33f0d4d) (ReplayFast.packedGroup 6 0x36aa164c9f3058d0aa61058424854f097439f8f5a84d70ef41ee425f81fe1af2127c4cd00da2fa2121cbd9092d08de1ce86a6846b0eb423142338cfa19c427842318252187c375422f8d4a39e210fc2051afd07ee1a885f4829f238c46e4119891a1852078c3eb163a14ea077c80b0009034e195832d0a0a2f12005cda1001635bc12b824b04a237246c78da9043e370c185844f066a36ec6be825d0a52026438383cf0e4636fc11888c71b09002e6d080e301e2363c0058dc3043e04646e4400b999e03c46c780d304a637246d0811506160cd41ac800b005a36ea005c01b08e2032402386c90dbe03cc2238f61089e371c1cb800b1b75034e23880f11b1e36846d4830b089e3d8466783351b760e5c00d8115005a41b436486df01de23cc0a7800b861a36fc2a283cf01921b0c36486ad0e3a1d7c36f831500160dbc079823501a608ca078cda1049a372410f8dc3199e35f400d8115005603c4185830d066a0d646df804706d236ea078c245049a37246678d7d0056368408a8dc711e6111c3b580f0823335bc064811908e2333c6be801b0056097439f86c30db61cbc0fd80f308fe09e210fcda10bfa11c42dc821f1ade110408c86fc843f092c6c78da1199e35f43b5800683f7370c12b84ed1add076e1648b8a80f709d407f87d10dd201ec1328adb102d064e1728226829736e46688dc91b4635fc20688ba81b718c420940ad8772199c12740898906273a03bcda30c1a34aa032c009065d00be482826f1415003e1a383ab07490036056858f0446003c10f802f0112003403b806504a2094c122830b066a036c121410382ba32fa06dc511029607ec2fd815d1ac2045400d8bad0ffa35ec2278d7880cb01dc18580ad0b1e0cd423d8065197a330c288836b0f721c7406d819319a1036e1268925197e101c6644065866a076c28880650206198406d811504e609bc1a580030c82299206dc51111d2006c1a580db0005040e6bf8d771ac217ec32081151229019619a824d03f6040c6bb8d61022a019415741fb9ae6358c08a801b11d1076e12b824b0a22052c0c981ad9aee05746c541938bf6190406d89b914ca09ac13784691429052e6bf81570207097433040db8bf6190448a4077815a163c6678d7d089600ac06d8da906160cd423d8b090206363c134825d0296095c6e48641142a01dc461414b9b52333c6b78259032604540328a471392285c09d81fa8207092c1268d6f1b92045400d85170c82011c36387c909ee159c50b854503d636fa06dc02b04a209146b78d8f022a006c064825d0e7e1b0c1d44065886632e42e94035840a14c2006c089005e087c0078223044a2c2423d803500ca003400c802b016e0d5402286c30e423e1412d8826801b036c056858f001a040c0d6858f0a220ecc0a58f60835b000c69d801f049a24946868d3304ba191c1ed8d2f0e4a113c37087411a69052e1028193049a0d2c00f814b054e2d8c484419384d2063a084c1891a25040e12b824b1a7609a4081400d8a4a17ec28985370f721ef400687c90212092c6868acd1951042628985370f7a1f243df87b70b720964084870f0a2614dc3de87c90f721d7c1d98ca9035a34cc67e85b501be07ac2108d3109321aba084c003098e32a206dc5250b1e0944129824504d2036c084872d19ae17ec2898155801a1ee429b4109815a163c0848157019209742888f610cb6055c3dc87bd0e3a1f24119822f035a166c2d1827d1a120b1c0fb902b002a2282084c52503a2163c2fd85130a6e1ee43de800d0f922b3427e8d15061a0c2c688833505de15145dd85670b7a0b4a06dc019005602dc1b083550696055c02280c904ba1dc2032c223001e087c0178089006a11ec58480ad00ca036c69c820502123cc449082e304da063a084c2570496357c13481db1a2d036e1288253048a339c6af8d17003e03242cf87a104ba3564119871f0e0a14a42278d4a80cb003c7b08223043e022401a847b044a02dc0328826812f032412e873e80cb11ec584822519660bdc1348a9f04da08dc19f8065048a067c0d7820515d6036c4b98efd1286064c77a403588f62c24112803519ea02dc04b826900ca09141028e4a812f33d405b847b012d00d623d8b09006a08940848cf7016e209c0328269040a0914726410984a609341348097016e33c4081c205031d025e1128826806b1dac1d985130bf6163c29e87b90f821efc3de871d0ebe1dec3db87c9035a32a40848cf119d62bfc128824503d6334c6768cf3003e0754064859f02060bbc0288c2f0b8a098412f86ab012e0f441e7863d0c7600d433741098766163c05b8402811300bc00782250b1e02241858f61066a0e5c084825704a2098c16e815519de0aa471e42dd9dca34a4154c2050c8202dc426415582aa031c69541558a260dac3de87c9195104262c78089001e088c10f802f0ede007c23d815502e2145c58482a904c609140848e3b19de38a405b8bad10fe00142278e308213163c044800f0446087c017830b1ec21dbc00f847b02aa05c428b8b090552098c1228397066a074416e827d058e050c0848203074634a468589e30a4a0dac2cf81eb03f21ac4690854105de1eba1d1c02b016e031c0228e6b0d8e07dc368869085bb007c16e8d291d1600ac05b80c90b3e32620b8c1711c790b761b0836b1a1603242cf83d90469)))) (q (q (q (ReplayFast.packedGroup 6 0xbec1288253048a03ca08cc2fb2272047408c8727162a0a8a08cc14b04a604620a5c613149d0476659811d06ca12340f6411da04a0fb40f69067043a178c5388253048a20f43d3886b16520b1a08cc2fb131e05a4128814b023a32cc08c82851171046608c8bd50c2a0fb422b840082d30bec1e58bc111de24b412882fb048e154c6e9860719c9052e17d898f043a44e4128811d083e099c0a58c35078e15ea0a5c41f07ea409489c81eb2196129c5ce829b0a1216b400a8a31072a40ec0508a6b02d1047617d84351b9e23040c5840d09b5040e2cb8da080470bec28c8bf707b21d5435880231a520764677402385f62fdc28c80af170a38ec6ba859715dd007617d81b3066a0474011801d17ee08142cb8cc10eb635d2011c2fb09a602bc28c82051afa2e14667401d83660cd408e801d0046081465e402383660cd408e801d0046095c125851505f60eac10281030295008e102800f004632ea00ec01d001e145417d80af07561eb41ae8755022a1ac412d8257046a17ec476425b840a358211ac2050295047617d80af09622d040a38515046a181c1ae81c1022a17ec08e82571c9908d66788cc30043008400741c18a2a1eb458c875483670bec89c822503660524258851503820a8c393859713e1070668d8d93046a38b20d9d139036624e40e981c110020a8c296897e83830bec0e041d3a04a44e42b941b3843a0bec812913903d630d41e381b312aa0724581824b09cd06ce1e38225055645220a3c2631b2503ce4be836d03a625ea073c37b17c1032e085808506a102d606482a6809f013c3fb84c080eb22247cd404980920cd441d85e5153e1c240508cb30e4e0cc489c805d12d20232024c335092e0d12007c597001d011e579893f1691010e257857700fe057c1fd402d85ee02140408451102a06c413387190ce61e045454007801a02d469c80471b52392c015802d0496001c185833506b212a422988c71ce9001e01682571e1a092c74a8d391c963ac478289fd000d00b60148d391c96011c6d480b71d62000c02186c30d5a025c74a824d1e1a00b477f80491e0a18547b64049816a113c20f8ef5128621da023c0b51a7200a4725802b00923ac409a8003022a006c065822707c218b41f783c1008e12fc78486c3088e01d478640cb816a34e47588029026a000c08a80cb0682072c33a80e701160f044368329025e1e3a073c0830d45032e05a8d390052392c01581d100923bf475881350006045400d856b010e01341d482db05de34e4758811500361b0c36486ab0e66032c06482771dfe3a5412d84f2816b3bb475881491a720eac28c80291c9600ac11a85e71b52045436e4075805204d4001824d1d2a025c725402d8a2e34e421b80cb005a3bb40a480b51d6100b67b085b9005a3ac400d84370196167408a80f30db61b843ef87f51e120eec18583c11dfa0d646d481b31de900b6758892b090900a6014844b096100a6258802d00520c2a016cf61096100a619a84b1005236a469c80af077a0f0477e8f091d6215dc72580030086045436186ad07423bd41ac8f05087623ea014ceb11a720064057802d00060a4c73a8e4b043a0744015804303d61b0c3638efd0ebe1b441778545185e01441ba807500521aac1e883d30256051c07382eb139d0a4e01680031d6234e40578e4b00861b1c36887aa805b00b40359025227212cc73a8eb1204a44e4125821d1c963a54133829304ba22dc44b81e7115912ce125821d0ae62cca016c4b100d63ac469c81150236000c782830b06b20cd477a802d0952114c73a824b118d12c669c8eed069214641d580af170a392a255c9b1134a26cc4f087490fca16fc37489748933146425840c59bba080c6b740298052031435544498892009a244cbc107962a12175c2d105d511fe3ac818888e7005c125858088cb092c5f84463802e09142c041558a4a055202ac49700a9114e6d48efd1a7208dc77a44138826347a219c85507f22832212c49301dd104e1e78d20833704a40cd44078cca1e6a1fec8e7000505a6268816909c50f6e659841f21023fea1ecc6790f5a33021dcc3b908f1037622d81b101ba142456443b992ee0ebe2b084ca874f12ac21043a38d360e9c4cb40cf81f627640678492873b3f5c38a436f8a222e0216cc1c501fe43bc16c4369844a26bc4b382ab14c50d861d983af1b3d000608b848900021e5a1a8c87111dd0d2e137893481a70d6406943438aae1e3218ec1a70352248a146c78708e508e64fd88d4813309743238099079e353a0e3c1c7109107d600881f5133106d602e808682b30a343b740f791b22e2a037c06f04720d0c563406f85ba293c561834b145621bc4ac81b50e8a1ce43a686f502522f4c0e380f7158e01bc54e8a8504520d441b083f108ce05640a98aa1157a12f4071837904b217343dd83f920f212cc537831d07f90d8624389a486a30d2c16e82c701ef0b745278ac3069628ac437895902521a6c2e889a50cda0fc425e8aa11b5e2b0c30d80f708ca273c0f28bae86970d0c2968ac686870d0c56142dd95860b7456383438ac2269219fc56115850b762e882c105b90ce615982de865b17442fc432b86360de425940d388ae034a18ac55306860ce422484470b5e0d0c567833885bb1a742e442d386360fea154c5930c7619ba02fc05f00ce0f92105c2a90416) (ReplayFast.packedGroup 6 0x30442280b504ae035a06ccd1b000e03cc05a8d0d0a22036469d85fb02aa33c206cc0d913fa03cc0038d1b1a6a17fc29e87c30e6e02d46868cf104ba095c0a7827881c3003453c40d9800e346c05a8d0d089e34bc56087b90e4233c4019c25d0066078a05ac24b016903060078cf0816b093469d8d1b000e17ec05a876b049a34ec68d80070bf602d42cb85110006030429a87b90f7e1ab43db870f1a6616d406f80d91ec2113c6978ffb084211341898319079e00941c08d3081b3346c0038d3b0bf6000c69a814f0c2a14aa060c0070a4a33c205ac0070b2e000c6968149108a0eac42984fb081502ce04290150b29027e04181cf060902761028cce8133065c05987e2810b327c15e824d0cbd01562cb8d28805b229407489a4804f0b3c12f401d843a088400e8253005a009c03982bb058a42f404c81ed084a0074128802704a601cc162821d057642f401680bf053a02f4122805514b6021404083c1130a0c2c5168a811202005c2ac80d90989021614e8027005a00741298251048a0aec1628f6100ab01cc10e90bd013201541b280850925026643585f916762e62042c35f06ca0cd41108225091a07b422b814b0edd0156110843103da015203bce57092d007601382bb048a094c1288077039a00b404e8061003a17cc30a869d0eca17e473c85df010a02640e6811c813335147058e991ca2045405a4085897a11c47b0830d061621d422783350836021404f85970182045468b8cf50132352a060cdd51bc238543238e0e813f07344bb409d84a609440138639044a008c04e86150d3a1d9440e85f91cf23d842ef8541061a0e5c43a844f0836027a04ec25304a205c43b7809d000a1104002880b089a0d4c1128b9f0b2e0004694409d8046009c039825304a218e41128f61072e0274268830d089e124c35a84590a82027e04f8d291da2002c11b8ec8813f165c3358731158502760118f61043a009c15d809d03fe0f2204ec253004605c4185844f02a501de8129139004e3efc060809f013a08841288253048a01cc15d80170df2038403b8061004605c409f830b01a6054e2498335089a062c0ca413f844a00141a981b280ef1a7440e85f910d639e41808a08805b088403b80bd0a4e02fc1298245005a2f9c04680cb80ba1dda03bd139048a099a013c027227209141338076810b22fc47d402f8ac22842013c245017a009c1108225005e09f416380850a4e04fc47788af044200bc13e82c7010a04fc05f817d017a149c013825311de18041288165034a1584065413f817a0884017827d058e149c01384790442009c12980bd017e0944017827d058e05f40b28527034a1594065c07f010a1acc34780cb03fa20ec1fd84ee819708941c782fc805f02f40138221005e0ae42938a3714360894065826f12da09bc2b089dc805f00bc03b81a7044211445f38ad50cf609a203bc02704420ee2017c221058e0944129806b004e0a742458123027e2b7403b8581005e1cb40eb8169044a06f40a986ef0e8e2a6c0ec896f0ac227aa0ecc1bd02a61bb43cc86f70dde089416780ff0dc607641618a5917aa12941b383d30f4e29320ecc693059e0aa42cb82611bc1075e11281d9037a054c377874703ae298c4f685971bc209746ea41d784de3f6c509402f805e075c0ecc34b1299075e0748656805f089401781d701d2089419f898c83af24842b08948805f00bc0b4c9210ac2182a017c467005d01de112807711b6244c4488467120d01de03b856111be225434d8c31170d01de49088a31136119c4554027804e01dc128876f04a602bc0d28a5b02d234ac7728e3d0a22165c1aa8b0c834b02147b0416980ee009c0b4824504a20884163827d1ef21dbc0d285971ec20e5c19a8225015e075c5618359088e3b1c71c88791d9d05a6013807704a21dbc122806b04420c245af8ba9010a0b1c13e901502d2069674587031dc105a6112859712a20d4c19e844f000901de01382212272094c1288245043a1dbc03b81eb02d20b1c13e8171034a076418541a58ede002c6948e8b07c638ec76881d10056032421382ef0349076619a8225015e14442cb81d706b20dc43dc871d15fa342c6c48af11c51075e0028441158505c60b88da282d3072415c839280ef009c1288253044208940b482c70ca63d84186839706160cd403b80050c2a06ce5cf8597032901de1858335015e0d6403b81950b2e0dc43e0877b080506560058d291c760654735418b844a165c4d7837120421ee43e086ad0da61b1468f8d970f56398a0b4c027048a094c81282b90c6618d41838abf053619ec33e886b0a5e138c89c8225089e00144058443135a3b8450281fa804f009c011caf90046365468e8e2f018e3af2013c245017a088405f821d04a2009c3b78253067623ac21e817d01b2075c1d38509078a0b241da88610839009e128876f044a094c57c829d004d052e1f380279586165c6948e8b1dca009c75e411d8b2e25da08cca710f4d018603081ec81e7165c0034061a27201841338cb30e320a8c12582451fce125453b8405168d025617b801680c3007489c8b57043a2864136826719661c6417b85030ce61a0c1258245049a1e2453b8d1300c2025454b40618b621e3c4b9806110160d645fd4095812a100200ec22101e600745ab91390e4e11e2079c22102320d241a38ccf075a)) (q (ReplayFast.packedGroup 6 0xca212dc00106e5071e00081c6836b00040da406f800201ba123c001149108d600082f881b7000406d41938002064a115c0010829089e0008a06844b0004219422180020a8210ec001045507fe000879483fb00043ba41fb80020e220fac001090d078e00085a083b3000434541d78002165209ac0010269074e000860e839f0004522416d800205b20e6c0010b19072600088248383000442841bd8002211a0dbc001148506ce000838a834b00041d8419b800221b20cbc00116b1065600090f883170004415418380022ad20b4c0010c59059600088cc82bf000425f4153800215aa0a5c0010a1904fe00088b48277000459a411d80021ca208cc0011495042600090fc81e700046ec40f18002209a073c00116d5036600083ee8197000448d40878002021a05fc0012131022e000808a811f000404740bd8002089a057c001039d0286000883081370004402408d8002200a040c001109101fe000885880eb00044274073800220d2032c001110501860008864809f0004439404980022202023c00110a9010e000886e805b00044174029800220fa012c001110d008e000885c803b2214000c02300020e5c112801d0ac60fca011c001072e0894110801d01c2008c5d283090091008e00083971ec22be200ec001072e00940118be7003a00b40468bdd0cfa2cbc02e8221080a3d8447a4023808e00b418d831f014200940148001044a07245a98ab10046010c30485632159010e0168047063600a406c402d805200940008397044208944da8a97009e010c01680d8808701fc021404f844a00041cb822100522a5c012801d011a03c402e839b1d51011e000839707f5010e54086f0805b00041cb822508da11f485183e9155100a601481c9004a01fc000839707f6089400e8f6106ca123401684a1051a1e14021831f105a0ddc0c18629088a185a021c3911f6a140c032402d80020e5c7b0801d004a00a403f8221044a23d45da810b023240f41f5846d055a09bc3c28a108053009400083970442089487a8fa7003a005c02e8f6111ea04640784025803a00041cb8f61004a005435d81c9005200041cb8c3515762f02012c01d004a074c014c001072e088411280f11ec22d02012c01d043a00041cb80a120ce418c01280291ec22f02014c0a1071a00041cb84e10c5200a42c1873c80530bcc2724025843a02848319067204a00041cb8221044a009449c8c8d06c226bc1d1892104f612f414c899313060ecc04d402584420182011c22103d9000600e8023008e000401282210af5009600080230216088402388ef004a29dc03f8785102a1fdc54b867b0d0616442008c93105a0bfc18f86d5029d00960e480f90d7601fc02740238442008c01280291f76010c04084050059010e011802500523eec54f891700e608840008a9711de1a7c05a811500c2000c5ee80748053008c0398029004a17b42f49051015e010c42b87a6815f009411080af005900a60128221005202be2348404805300041108023004a29b415180b506aa00a2021c0a103b5009601182210002245c0f640238086009401180010442089407982c2804b00940508023016a0884000821d0086001c1aa82a30fa602044778115000601841258b21019601d2040c451185a039c50c40438be6008c01283cd016a001c1aa8597015e0ffc29e402580460094016c0b50002001c1aa802d0bca17cc05a800706aa2cf433281c11ec223bc1258b22805b08741108a97054611442348b3d19660bdc2d8897300c2295c040848b06fe2862012c0010442008c08e80068047088444640018046088400e80011ec2011c1858359004a44e481281471d8a223400e8047122e01cc0a985eb1202101423a8297047a07d400b4025804600041858359003a3d840238221015e02041e083bd004a093412b876f005a245c82885cf093a054c2378605080a02d47a18ea9036e3a9a016c02300020c2c00e8f61008e0d641de802507820cd411081450afe344c88d844314c10096000802306160d647b083bd078200740238221165a268c4d980250886405446980071d5219fc75340259d5e1a1c1b4400180460c2c0118005005a202c226802500863de419a82570ede08945cf80550d0e10ec000402d8086008c01282570ede0934002801d044208947b089171fbe140402383bd06c605142ac8295005a217c46983211e862dc2021c025003a088489c90250ae6051c02189171fbe0422021c01d028e087481291390ae6009412680050442202c3048e59127213a409d911908090096002801d0442089430a8025227240942b981470c1224e47c08b9f09660aac02a876f022e223a012c023000a0c2c30a880b003a08941b18323063602f429c8f3b004a0f045968b9f096a04fa012c01d044208940788f431529008e57c8023044a02bc00e822102ca26bc07080bd06be08740128ebd1c5e3a9468e85111066080400d8e610ede016c59081eb02be20dc1e180f0804b146457c816501c2008c11289af017a052c05f821d040200946948cef074a010c21f4025803a02bc28d8b4d1c4a009402d8783217a127c23f854282cb01542cb8ebd0a3638ea016c02d1241055615a8f450e19054e2d884948297007405a8b751c5a001c7a1875a827f110c34340d98926001206bc2cd033503062b080e0816b036469680070292) (ReplayFast.packedGroup 6 0x1ee1de83970782016c04189a913ee034c0b281190562060a000cf6106b201ec000805b010626a404880d3877a0f045969051169e173c297810680f73d841ac83bd04a6091403d826b07be2f5c5388a27171901ee03d82c1057e0246082815e80f73d8412980e7078202f403d815303fa19f42048ad480f7039c1ac8f61077a0f0416281d705a61e7a000c087026a3d841ac83bd078211c4035888b0b7626ec01d876700020254416812f0b4e06ec05e81bd02320b4c25c81d704b639f42e88091169e27842dc82190e8e2d0c0f287110bb2081c14f81c080b3021c09a8f61077a0f0402c888b0b7626ec01d882d0b4e089c208819a80b3021c19a83c1057e091415c80bd01e6034c104825b001e38e4770868706dd015e09a8f61066a0e5c1e08f3b0022005402d805900ae020c4d4816502be060c15884cd13ee094c16a80bd03260b9c182807b01b610bc16e81cf017e2f54435852085bb3a0c79c8f290ec63cb216ac05b0022086c342867d07690b4e05e85890ef228b42d8425b837a066c13780470b0e0a32027c04f0569028626e825b02bd013e2b0804e80e701cc03680a084fb073c05f40a1912a158413e407380e6158405040c1818229f2166c8ff0ac20ad2006c00d03790b0e10480bc823f00741fc814c809f013c15a410582ca13340c140f787f20192059c11f0196095c12685cf01661924327837b0d520b5c2478105219603da08fc64f0c9202cc1dd811f020a0d7a08fc2d709f217441af8a8706c90036006811e80cf00340334001801a0002130c00d04c1097e006825e84b7003412d42bd801a169215ac00d158501be006806e848f00341234235801a08d206dc00d01b5064e0068192855b00344d74227801a089a112c00d044908860068220843b003410e41ff801a07fa0f1c00d03c5076600681d8855300344ab41d7801a075a0e9c00d03a5073e00681ce838300340e041bd801a06f20dbc00d036d06ce00681b2834b00340d2419b801a066a0c1c00d030505a6006816882cb00340b2415f801a057a153c00d05850466006811881e7003407942a3801a4542150c00d19c5036600680d881970034065429b801a3f0205fc00d017d02f600680bc814300340504297801a2b4214ac00d12bd0a4e0068ad6851b00345064287801a242a024c00d00910a160068a5c84fb00344484025801a0092134c00d146508ae00689d283bb00344104199801a207a0c8c00d15bd05460068964829b0034570404f8f66013a083c6251595034e3fb826681933f742e9824d2025015618d83230455014603f840e806f12bc0418888806b04a401b80d68043144475e401f8d6a198a007cd290b2e1444007803500a2349c1348251048a094c3b78d0b1a56167c0648bdf0fea1f5c3ed871d0f92109c2b3827d0a8a0082007ccfb006a003c128876e801f00d4028800f17be041a007c0511a4e09a40078d1d01a6348402a87cd0da6007c79d8cc0803f053400f84a280ab015401a40d3806a034c02ac055020f094c69540558a8e09a428b80550acd034e1b3803500a2349c134800f1a3a1f143e5875f0f6e212c58083cd0826126c69180d3000a094c1228d2b1a5228746854035801e347401a8d210a8a014469380b50c8a09a469485110b2e041c2b34035816a003c68e80350ede0a141de8cc11a52054412b8d2a82a3003c68e820500a2349c13485970f461f1c35887cd0f5214440a88645032200141858359066a438468f41918872135201ac0b500a2038c0078d1d04d206441de80351981064679d82d480a3003c68e8f79198234a40288191016901461298051026a066412880b4833333040078d1d032234a2028c00f1a3a06643b580508333003c68e83c1050901463b7800f1a3a34ac660801f050a0eec69082ef0a8a01440cc80b5048a342c28b8cef1a5207742928bc2850b003c7b08d1c84d3003c68e839b0cee3cec69040219fe23482007c2fb19de34a468e8021026a10fc007402199de34a466080211a39064610285110b2e3d841dd8d21156e041e3e386b1061633bc19a836a8097144400c8147040a012c0638269061a38ca025c147016e031c2cb804b1c7100d60c3803480cf1f4c2c580ab04320f840798067020e005a03fc431091a11c423d807f134a1a742e88917058211ec0db84cf135e0b1449082bb053a132419684bd10861a6c4528479032101fe48b82bb058a0b04142806f065a12f40248917053a008c014802d00fe3f8c0748c7c850b01bc48b82c102da0aec162848d053a174434e832d097a0a1449e895b128e257c1fb8fdb12aa1d3426787430fda2572142c06d122e094448b82c10ba22f5453682c5057602f40fe80f3037a096c3b78d6f0b2e4542111c22305b900c6018844884f708e47f0427985c211da0d5c19f035509a61d987ce84c70b3414341b988ba06e211dc23b17e10716152863e82d714241ab41418aaa217a030c94f00da018209ec2b305ce0b940a0412193ca235c539411f817e09d40cd40d58b120d3a03ec0d50edd01ee25c813d0a0a05aa022c72b17961b9c07f81c50d321fac2ec82cf023e048403e860300f60324015801b0a4a144c2cf80450d861c742b88701084e188433740b384c61744059849284c73d840068365034902ce00681a505a605a2000c0010165027e000809e84c300042fb425f8002))) (q (q (ReplayFast.packedGroup 6 0x2764003804b151101c6033800f016e00a2033c0bd004a02f40298051048a02140fd4025816a008400380670032018419a82090a22009404780710372037c4a982571645023e0128021000e02d4033801900a618e403083351c7e0edc1814025800e008405a806704060064029891700c20cd4104808f01be389c04f85970049027e05a80070bfe17ec7238e4d089e093472088c7046e390a047c021000e02d40338053122e045404781fa80cf018419a82091aee144402ec5971701014e446805d000e014c033808f80b2000a033c05d016a001c0108061066a02bc0f680530be6000c12b85790422082c28981b9203501761228085075e0a8c142405985ee1194051847280a702d40108061066a08243da811501be01cc6bb401380b2004a018cc5103d9004e018801300c2084c010893904a21dbc406859b0b1619541888639066a014c50f80a11ec1004e10980211272085433e868300c22b5416483b5058e094c009810d0512203420e85b68063084c10a867d00420184018880d18a23c4c02c893915aa0ed418e810d06b203ba02cc80d18a2084c2c2823b03d900c62c58021079605a2010c021011e021c03080d500020d7c02c89290436027a010c03107c2086c03080d500ba03840b98167001205f40108001026a042c03380d90666273426c8505083602c40af822707f902c628280d5049a0514120839c80bb00c4010805d01a9019e246885a80bb0004030835f0786042409d819501b2029c2f8832f10b500c601080310be6086c006c061001a019c0f6403182a20354000806106be06d401883d507ae0dec5d7838d15923fc4027c2b9114d00c602e81b500c200dc010819b017e060c3c2821b005706f41378561051900860278021077e0542010c3e1018602fc06a83e1041200040078bb5026a1dbc0108471043606f4150802a80433af47178021127500ae030800f066a082428c84990ea61d543ab87210d621f240588e3b005613d42f381df031a00c42b740b18596432471985450162165c2ea851f0092159c05c879316861d1431d86cc8187086c06a800100c2013c0708bb507c2003c09a83350be6123402c80d90286020c0b9816709b2002400b83330186141428e841b01b61dbc07a83370ad90386000835e81b73af471780210371013e06a8001009e1a0c33a858b0b12161406d8ad314ce04d40ac8a85078601740bb81b481b7217c308404f81aa000403081350d0a07f404583c3006e013c0a2833b056a1584563404f83fa04d406a8001175e086444582530676013a06cc109027606544e6868881ab01841b2813501aa0014007876f022e04e401682871e760f041f0868708761f5206ac13501b2036c07080f30c2a103c06a8f79028a07f4445821881e7086c0f640e181b63cec10d8c5705ee203405386890d0a09543c2800c81b70d9403040d984a6086c12280850c2a07b2030c061013a078a048c2a70216158406d408585ee118c0518bf080c3086c0608091034a0364030808501e6032a06cc4dd00c102460d280cb14762ebc1f0901d01c2030404880110d2e29d457a894f02562e1c2618a6e813b2e8c008c30b0376004406c8135013a094c0eb8615017a2f540fe817d00de0c544bc838e81b304f406c41e1803a1584024413d802202740eb80f30a5a0ae40d940d981b206ea008c30b0022094c04e40118436075c35286110bc208bc0dd881d042e075c70d809d05660b943f0822f10d62f5435281bb0022062c0fb87610ab204f41c2854a813b0c2c04e4149840a334204ec1bb03ae02745ec8917002a052204ec1bb03c20c2c0a48221013a081435b422182920d541028347198907860dd81e103c70c2c1a241e1892206ec0008af903ae331c11041d7837603de07b81908383158457141bb94f610c406041b9817a082429281e0836706941858fa48357020c00b415180ba022a09cc13911dd016e159805a827f0544249405b827e04cc0e5870d02aa086c338829903d60f1402d8509027604d4326823d0782005c4fa800906be032a09fc4af0316065c0a9911b0d8204fc4cc824d0532412c33d86710cfa18bc43582e9033e11d429781ab0366108c1938321019506ce235844309c6202c2128f2f1e6a386479b877f1aad06ae3a88a2e8327093464f415186f20c6c291877307b904e614383f7005904de26b819b20f60de454984cf09ae443409c832b147d04be0df8230822709343324107897606bc808410585b602f2073c2cf0bba187206fd0c90056170a06dc83904e2444a012c15100da0092069c24505ee118c1c18bf080f7425c08c4037a11e01ec059803680f7024403d841702d100de0698f3b012201ec06d803706c9036e02e8f3b02121bec08940d38b9639f2048c7ff010a3fc203dcbaf017900de2e7800106be174405e880d006e0924162864b0ca2062c25b81b8806f02f400083c306be203401b8481035610b422b8013032e037c19981371116098201bc001078602f429f803700261a2201bd05100020f0c29f81e30ba200dc0f6815902bd01660c589cd03f9015e086849280030004185401583660ac408f40019ec20f0402c801500b60004129807b06b23d844d48057023101ee20482c1048d000602c80011ec20d6419a807a80b300047b08359066a0f040438059211e042c05e800f1c723b84343820906dd) (ReplayFast.packedGroup 6 0xb5c3f38404803b008c0018253007a344c12682e1017a014c010801c804700dc0118003017a0084019803100e2093426c82bd005600fc12982e31272084c2788291088a050431b8779064a186434a40318046000c05e8021006600dc49285a9091a106c26c8030804700fc001802b001e02f4010803300460cd401d8031006e02f426c854904b205d40268baf062240840af8183016e073c2e081b91b410136108821301ba0c5a01dc03f000600ac3b7800f017a008401d806f02e210dc76b8e35018e366a01dc02b0066109400b8003005602f40108037009900ae00180bd004200c400180bd006e00ec15c82450c46101c015403b800602f4010803f05c6260401d804f0c4601a4393807c809f04cc38c8461009e1a3411e828f03de201c1928766807700fc00180bd00422604171803309b200dc12c82bd0076067402b842b0fce09040f7804f0cfa08cc2a78695064a1de202bc037000602f40348055088a173431b8218807700fc00180bd00422604171803302fe40fc11681310c4600ec034835900aa12b4222403f800602f401f803300ae022c0b7807f0496101c03e408b800602f40108031007d015e02b8003017a008401f803102f6051a02bc003017a00fc019807102de015c03fc0ab0b1607cc3c7407d800600dc01540578006015c01f4071800602f40108030807f000c12b8251007a00fc05e82510042014c125803d1a260b8400e403f8006245c2e380cf09260c6c10e403d80ce009605e8021004a364a00dc00f1b4636846ba85170035007627184431b3e0814033401b817a08240dc80df003601f200cc38f0911000e01e821b007e0474001807f146e0acc174819d0342118414d81db0305000e01f821b007a000c02889d68007006401f81cd007a000c0438071012601fc00e4087921e0a940168287027204b409b890480e3079c15280710cd215d41318101052d01c60f38129054a0834175871701fa289439d826704520a0a00cc019007a258c03f803e807b006401e806b8ac20a52032c379067100f60e6803c80bf446c0f582de807b00f401f404985ca086c0c5819700b642f404381b5060a09143bb8110807f000c249403d8436000c19a84710be6088c2b084cd05620a5c024819903ba08ac143806d049e0b4404980e90176040437686f30e9600fc01e81c50e2604ac092812704d2081c14986ab00b607943dc911b0a7a0944062402980ca245c00e40038032000c14a802907ee25540b28017863626a40b5839f0aa2143c0bc8419002d000e2468003027200b4143821b1166009c47c831b027e056c4828561121e017c46582a50259017e27582b70191009e14383f10059000e0e6848d0032017c0748003053a0a941588cb300e2009c1cc8a370ede04d412b80e50c4e24e2013c21b19660064238805b00d6275c508801d012609cc3b7802712720394125812309d101c651a806b15c5017e56282b50d2e010c0fa81cd0436273c65982d10aea024c501827301fe176402f82c105662b1c1188a2a80bf017c15282b114562b1c035c62b09d63ff40ce818880bf273c6c9805b217a44fc5154003803203a4001876f01ca094409a89391b2601b412b862703c1000e0748cb3091a0064035805f095e000a035c06b03220b040e0406b84e60b04431872c80bf123400c80b500be092c0018115005a0934447806d1022243202fc0b50436006402f800300d60454447405f816a001c226833504ae039407d80d109d2082c2fd86e500be0c6c05f406b85b6000c08a802d00da362c6bb809704ba1cbc13b40698032233a015c19b0056060a011c0230059017e0038ef71c8205747474057806e089a02acc51101900c600c8033017a018401b83c900d60154128824b00b2206c1a182791fe224e40e98031043101562e580bd030e060406982b91fe2074c10c8c5103da013613e8170806700dc14d40199c36125c6d98675057e015470d81cb006e0cd4038805700d206140bf81b10926095c125844d0ab6117c22d8155009a017c10d81f90a82006401982051aea36846c48d971b46074429286c50b3e144417690d480670cd4019827d029100ce019827d011500ce046808f21761b943b486bf0066087a047c08f02ba08146de408f840a35e2046c1570dca08146c64019816a001c00c808d02ae1b94747408d800e02d444c815d0dca390200cce851b263a9c75581d500320334283408b840a3722034c1cb034e04cc10d839280af01c470d806900ae20b2034c071057e015470d81cb030a06c42498069061a24a2038c2bf00aa386c0e58037035206bc4c089bd04ae092c07c84e7014a09f41054055843600040e5803700e2020c70d8db30ce6205402a80f7046a2be4139822480ab03041af849301061fa402a4071811636cc1a68168806f00dc84780bc806f018401b83e100e205a201ac02307e200d400682f50e921f9439586e7017a01845118471017e0aec16c8493021e27fa01ac023001a0bd43a686f50d3605b405e806108e2188c0b48099145201c40b28067006a1b62038c03709ba0f0c00083c880d7425c1ac83ca808b17b4297400d801a02f2011c049004601fc0f040238046023404d80bd00c20cd4238806504ea0bd43a4874f0e56124c6598047008a0992033c06700e201b4016406780e2019c00781f500d603a43b7825704a2)) (q (ReplayFast.packedGroup 6 0xc0028b51001a36cc15f86730f4a2054136824b05c6020c0db400d800232cc4d381010bae068c4c182ad0d2e070c049857505a224845d3800f0dd60bac4d98281058200cc12b814e801300240ec4003801a0004001809c8027002c4a783f9052900360068497001a04640db80170925003e00082ad0d2e32cc0d189a7004a260a006c1d9010200260008e1b124204640db801f14e2065c3c74007805a002c4474001800e00d400680010012004a006c001000e07a4000801d0069001e000800d16ae000601a8015001e000448b83350586006430a80051fbe095c2e6803b0036008400388c508560aba00dc2c30035006600a80350002245c1618009091a00642e6801b823206dc00d81da803300244d980010586006422780230231006600489a3134a006401c89d9111a2a2200cc6ff04b1005601a8001122e0b0c00a80090042014c30a803f04ae17340318f6103b6066c5f2814e802b005430a811308f1005601a8001058611e448b803d18ae0bdc02c801507b611a402481130f0a0d647f8886b00b600641e39100802b0bdc0158c5700ae206404a8037008a0132003c00f000e00540258d92807b015401e405380a600f2010c0210079016602c803c804f0824013405b8d0a00f202bc80d007901364c3803c80931a2401e403f937a00f201bc0a3007900ae053803c8047425c01e401b815600f200ac00f000e17bc7528aab006d000600080230002103c05e82c5048a021400a818f01e2002c1874015881e004e0308004800309441298245017a021400d800900562f544d28013000207f40be84790675004e05e801b00120ab41048245010a0cd40098479001e2fdc2cb80151c7613d475e401380360024009402b817a006c0048245010a012200dc36504a2094c30a80bd048a0214015801b00920134048803e809b07b4002817100ae1dba024c18f0091006e1298251066a016c02681ed00e6006a02dc9e703f600fe01f876e80573cec010818f001e00143b781170055015e22082cc809b0ab40c78015039100ae1f0802a8093182402e899280673ff42e390ce805700b444f8286804b175c080812e803f002c1568119036e005400f8b5104361f4c0d18161012a0df4145401f80160ab400a81b7023206fc0a1801f134a2294074805114e226cc54187350f1e086c01e8093004a1c6c00582ad0d2626944d381bf007a15d47e9820f03ca0bdc4ba825d0056039c641861b1356260c553805e804b269c08089a50f161d0c06b80ad130601944d54015801e02dc081400b80160054004814306c600cc18d802501aa04d40a980bd00ae09ec0248068806700540058143004a002406a813502a600f405e805700b609ec0f382a8804b0054004800b00da015c4f382570c2a0484128800b002a0024036802505622b8a012cda7016a046c6c9400b804a00cc05e800b002a002403680d504a2002430a833513ce003400d4025828601b400a800b006634f448b80bd001207f401281210556297a019c2c1001613ac00a8033009a0a94465404d922e0024495890c8067002c350865909d60054004833500da00cc003814f043604d41258937041606b449c403380161a8432c85c7122e13ac00a8009054a0ba410d819f126e09b41cc804c80170054004806d0286095c005821b004e279c0a9825300d209ea005c0150012095c19a806d028602f410480d513ce019c129800b004a00cc47d8d7b1ada332c07680de80cf0054031c00906c901861b1880b063607fc0cd40338ba20aac7c04031843600f200ac06d002a00440188061019606941608ffd00ee0684019812080c3032c0308031034a018c0b080110be6019c32a8257092e03ac12f823900d308040a74067834a050c18583c3036a0f2a031c05b085213ac0598642802b0304030803d012600440a183f9002a047c0338063038a187c3f882f10569019e018805b028606cc065406394420fe4134405d838e12aa013c057114a423c4478639007a021c465862b085213ac059802711f202a423f4057914a0a1c027c561121d00fe0028117001d00f6082822b138e013c4e7803d007e275c4ea84eb0d2e22cc2dc8193124e09fc0d189be809f22cc01e89d712d608ac03a804f07f2272a027c2c1138a423c49382a5000600f401f89d5045602245e6404d800a24e40078135007500fe2f989d70ba225ac00880030c2900f64b585610455007e246810706fa0c6c0b5801e8077046c3654039807a05bc07c8039211e2f6417484930cea00fc18d80a50f1e00ec1f2403f807a002408c4039817a206c0b1803d001203e402c803900f500f607c847101c60c2c1218031017a206c02c816301fa00f401c883a807b0ab44c484550eda227201dc4e509be0e1c2ad40378a22179a01ac03103b100ce32f8d3d077e1c2a018c061017900ae16785dd0dad008e0288009003b02f424980790231004e1ac807b0179002600180bd04120084011801d0012014c007801300ce02dc0a54013866a36846ba8da30a260172004c051000602f401f8023003a002414e8245010a019c0108209066a07b40078da11aea362400d8da30a2607448648b810a4a15742cf8705006a203c3d74009815e02f4009803d04b2171c202862b06b608fc11e868d100e07c403180091531007600180bd0046004c00e85d104a6124c01e8a2d049a) (ReplayFast.packedGroup 3 0xc00480070002078431c82c1005200b4002848300850016000802d058218e4014800504e6003c0234007800200240018031002a001c0308001004e002c0008005001a423c160896104e6003c497400d800a0044006801304e60a6c00b802f0519005e0008db30ce60bdc3d2826d153e092c0d582e2802707040c8401180020afc006c06b12c5001e00a8f9d0012000c000800d000e0a1c847804e801b00040028011002609cc84782bf01820fe4020828d029a003447840158002002400580511c36258c005806a80130024040400f8066003612687a4801300243048001001226c401881d9004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27639 : (runProg 6 (evenMask 217) (s27639,get4 s27639 0) p27639).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 18] [30] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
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
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h40 h48 h54 h68 h76 h82 h84 h86 h88 h90 h104 h106 h112 h116 h118
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s27639 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u54 Z1085 54),Z5629,(R u54 Z1085 54),(R u54 Z1085 54)⟩,⟨(R (R u40 Z2055 40) u48 48),(R Z6452 u92 92),(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨Z3093,Z7127,Z3093,Z3093⟩⟩,⟨⟨Z277,(R (R Z4898 u48 48) u112 112),Z277,Z277⟩,⟨Z1456,Z5787,Z1456,Z1456⟩,⟨Z2257,Z6627,Z2257,Z2257⟩,⟨(R u127 Z3256 127),(R Z7480 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1734,(R (R Z5966 u68 68) u83 83),Z1734,Z1734⟩,⟨(R u49 Z2524 49),(R Z6784 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3467,Z7722,Z3467,Z3467⟩⟩,⟨⟨Z719,(R Z5354 u86 86),Z719,Z719⟩,⟨Z1906,Z6136,Z1906,Z1906⟩,⟨(R u127 Z2841 127),(R Z6934 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4711 u48 48) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5668 u48 48) u112 112),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2134 u106 106),Z6499,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3139 63),Z7169,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1503,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1503,Z1503⟩,⟨Z2312,(R Z6678 u116 116),Z2312,Z2312⟩,⟨(R u127 Z3294 127),Z7629,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z590,(R (R (R Z5084 u48 48) u86 86) u112 112),Z590,Z590⟩,⟨Z1799,(R Z6010 u68 68),Z1799,Z1799⟩,⟨(R u49 Z2596 49),(R (R Z6821 u68 68) u92 92),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3557,(R Z7763 u116 116),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z744 79),(R Z5389 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1931,(R Z6234 u83 83),Z1931,Z1931⟩,⟨(R u49 Z2930 49),(R (R Z6979 u92 92) u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3741⟩⟩,⟨⟨⟨Z159,Z4767,Z159,Z159⟩,⟨Z1273,Z5716,Z1273,Z1273⟩,⟨Z2152,Z6547,Z2152,Z2152⟩,⟨(R u54 Z3195 54),(R Z7344 u83 83),(R u54 Z3195 54),(R u54 Z3195 54)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4988 u76 76),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u90 Z1539 90),(R Z5846 u106 106),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2354,(R (R Z6719 u68 68) u92 92),Z2354,Z2354⟩,⟨Z3349,(R Z7652 u92 92),Z3349,Z3349⟩⟩,⟨⟨Z669,Z5137,Z669,Z669⟩,⟨Z1826,(R Z6056 u92 92),Z1826,Z1826⟩,⟨Z2700,(R Z6843 u68 68),Z2700,Z2700⟩,Z3596⟩,⟨⟨(R u15 Z761 15),Z5442,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1968,(R (R Z6282 u83 83) u116 116),Z1968,Z1968⟩,⟨Z2982,Z7026,Z2982,Z2982⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4858,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1345,(R (R Z5749 u48 48) u112 112),Z1345,Z1345⟩,⟨Z2229,Z6584,Z2229,Z2229⟩,⟨(R Z3229 u118 118),(R Z7424 u92 92),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z455,(R (R Z5014 u76 76) u106 106),Z455,Z455⟩,⟨(R Z1630 u24 24),(R (R Z5870 u48 48) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6742 u68 68),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3418,(R (R Z7682 u92 92) u116 116),Z3418,Z3418⟩⟩,⟨⟨Z703,(R (R Z5188 u48 48) u112 112),Z703,Z703⟩,⟨(R (R Z1868 u68 68) u116 116),Z6099,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u54 Z2768 54),(R Z6885 u83 83),(R u54 Z2768 54),(R u54 Z2768 54)⟩,Z3644⟩,⟨⟨(R Z940 u20 20),Z5597,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2027 u104 104),Z6348,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3049 127),(R Z7104 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4263 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1129,(R (R Z5639 u48 48) u112 112),Z1129,Z1129⟩,⟨Z2095,(R Z6470 u92 92),Z2095,Z2095⟩,⟨Z3097,Z7133,Z3097,Z3097⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z4905 u76 76) u86 86),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1479,(R Z5801 u106 106),Z1479,Z1479⟩,⟨(R Z2264 u48 48),Z6656,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u127 Z3260 127),(R Z7573 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z5050 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1760 u66 66) u106 106),(R Z5980 u68 68),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,⟨(R u113 Z2534 113),(R Z6792 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3505,(R Z7727 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z723,(R Z5363 u86 86),Z723,Z723⟩,⟨Z1913,Z6147,Z1913,Z1913⟩,⟨(R u127 Z2850 127),(R Z6959 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4740 u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1235,(R (R Z5683 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2139,Z6512,Z2139,Z2139⟩,⟨(R u127 Z3153 127),(R (R Z7320 u83 83) u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4950 u76 76) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1510,(R (R Z5824 u48 48) u112 112),Z1510,Z1510⟩,⟨Z2327,Z6687,Z2327,Z2327⟩,⟨(R Z3316 u112 112),(R Z7635 u92 92),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z621 15),Z5101,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1809,(R Z6016 u68 68),Z1809,Z1809⟩,⟨(R u49 Z2610 49),(R (R (R Z6826 u68 68) u92 92) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3572,Z7793,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z748 79),(R Z5406 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1935 40),(R (R Z6248 u83 83) u92 92),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u113 Z2946 113),(R Z6989 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3747⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z4795 u48 48) u86 86) u112 112),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u90 Z1321 90),Z5724,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2156,Z6555,Z2156,Z2156⟩,⟨Z3209,(R Z7349 u83 83),Z3209,Z3209⟩⟩,⟨⟨(R u1 Z414 1),(R Z4997 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1553,(R Z5851 u106 106),Z1553,Z1553⟩,⟨Z2365,(R Z6725 u68 68),Z2365,Z2365⟩,⟨Z3355,(R (R Z7657 u92 92) u116 116),Z3355,Z3355⟩⟩,⟨⟨Z686,Z5145,Z686,Z686⟩,⟨(R u40 Z1831 40),Z6064,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2712 49),(R Z6851 u68 68),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3616⟩,⟨⟨(R u79 Z786 79),Z5463,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6304 u92 92),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R Z2990 u26 26),(R Z7035 u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3813⟩⟩,⟨⟨⟨Z244,Z4877,Z244,Z244⟩,⟨(R (R Z1389 u83 83) u92 92),Z5758,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2237,Z6599,Z2237,Z2237⟩,⟨(R u63 Z3238 63),(R Z7430 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z472,(R Z5020 u76 76),Z472,Z472⟩,⟨(R Z1655 u92 92),(R Z5907 u92 92),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6747 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3437,Z7691,Z3437,Z3437⟩⟩,⟨⟨Z707,(R Z5314 u86 86),Z707,Z707⟩,⟨Z1873,Z6110,Z1873,Z1873⟩,⟨(R u54 Z2776 54),Z6891,(R u54 Z2776 54),(R u54 Z2776 54)⟩,Z3651⟩,⟨⟨Z1038,(R (R Z5604 u48 48) u112 112),Z1038,Z1038⟩,⟨(R u40 Z2033 40),Z6420,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u127 Z3057 127),(R Z7109 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4576 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1158 88),(R (R Z5649 u48 48) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2107,(R Z6480 u92 92),Z2107,Z2107⟩,⟨(R (R Z3119 u92 92) u116 116),Z7151,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z300,(R Z4918 u76 76),Z300,Z300⟩,⟨Z1493,(R (R Z5807 u48 48) u112 112),Z1493,Z1493⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6663 u116 116),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3265 63),Z7582,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z5054 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1783,(R Z5990 u68 68),Z1783,Z1783⟩,⟨(R u54 (R u49 Z2542 49) 54),(R Z6810 u68 68),(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩,⟨Z3528,Z7737,Z3528,Z3528⟩⟩,⟨⟨(R u15 Z731 15),(R Z5368 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1920,Z6152,Z1920,Z1920⟩,⟨(R u54 Z2860 54),Z6970,(R u54 Z2860 54),(R u54 Z2860 54)⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4748 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1257 u26 26),Z5700,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2143,(R Z6524 u116 116),Z2143,Z2143⟩,⟨(R u127 Z3164 127),(R (R Z7334 u83 83) u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z354,(R Z4955 u76 76),Z354,Z354⟩,⟨Z1520,(R (R Z5832 u48 48) u112 112),Z1520,Z1520⟩,⟨Z2338,Z6699,Z2338,Z2338⟩,⟨Z3320,(R (R Z7640 u92 92) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z646 79),Z5124,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1815,(R Z6026 u68 68),Z1815,Z1815⟩,⟨Z2652,(R Z6831 u68 68),Z2652,Z2652⟩,⟨Z3582,Z7839,Z3582,Z3582⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5413 u48 48) u86 86) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z1939 40),(R Z6256 u83 83),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u113 Z2955 113),Z6995,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4826,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z5736 u106 106),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2210,(R Z6560 u116 116),Z2210,Z2210⟩,⟨Z3216,(R (R Z7359 u83 83) u116 116),Z3216,Z3216⟩⟩,⟨⟨(R u65 Z437 65),(R Z5002 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5857 u48 48) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2369 u48 48),(R Z6730 u68 68),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3375,(R (R Z7664 u92 92) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z691,Z5154,Z691,Z691⟩,⟨(R u40 Z1835 40),Z6078,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2739 113),(R Z6862 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5495 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1980 40),Z6316,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u90 Z3004 90),(R Z7062 u83 83),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3820⟩⟩,⟨⟨⟨Z263,(R Z4886 u106 106),Z263,Z263⟩,⟨Z1401,Z5774,Z1401,Z1401⟩,⟨Z2242,Z6610,Z2242,Z2242⟩,⟨(R u127 Z3248 127),Z7439,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z482 u26 26),(R Z5026 u76 76),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5942 u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6768 u68 68) u83 83),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3454,Z7700,Z3454,Z3454⟩⟩,⟨⟨Z711,(R Z5342 u86 86),Z711,Z711⟩,⟨Z1893,(R Z6124 u92 92),Z1893,Z1893⟩,⟨(R u63 Z2808 63),Z6900,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3668⟩,⟨⟨Z1064,Z5614,Z1064,Z1064⟩,⟨(R u40 Z2040 40),Z6436,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3068,(R (R Z7115 u92 92) u116 116),Z3068,Z3068⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1181 u83 83),Z5654,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2125,(R Z6491 u92 92),Z2125,Z2125⟩,⟨(R (R Z3123 u92 92) u116 116),Z7163,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4940 u76 76) u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1497,(R (R Z5813 u48 48) u112 112),Z1497,Z1497⟩,⟨Z2295,Z6672,Z2295,Z2295⟩,⟨(R u63 Z3271 63),(R Z7594 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z581,(R Z5076 u86 86),Z581,Z581⟩,⟨Z1789,(R Z5996 u68 68),Z1789,Z1789⟩,⟨(R u54 (R u49 Z2547 49) 54),(R Z6817 u68 68),(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩,⟨Z3540,(R Z7756 u116 116),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z737 15),(R Z5372 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u40 Z1925 40),(R Z6160 u116 116),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R Z6974 u92 92),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4757,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 Z1264 90),Z5707,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2148,Z6538,Z2148,Z2148⟩,⟨Z3177,(R (R Z7339 u83 83) u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u40 Z371 40),(R Z4981 u76 76),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨(R u90 Z1532 90),(R (R (R Z5839 u48 48) u106 106) u112 112),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2345,(R Z6708 u116 116),Z2345,Z2345⟩,⟨Z3325,(R Z7647 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z657 79),Z5128,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1821,Z6032,Z1821,Z1821⟩,⟨(R Z2670 u20 20),(R (R Z6836 u68 68) u116 116),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3589,(R Z7850 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z757 79),(R Z5417 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u54 Z1944 54),(R Z6272 u83 83),(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨Z2965,Z7000,Z2965,Z2965⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4845 u48 48) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5744,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2218,Z6571,Z2218,Z2218⟩,⟨(R Z3225 u118 118),(R Z7387 u83 83),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5864 u48 48) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2383,(R (R Z6736 u68 68) u92 92),Z2383,Z2383⟩,⟨Z3397,(R Z7677 u92 92),Z3397,Z3397⟩⟩,⟨⟨Z695,(R (R (R Z5174 u48 48) u106 106) u112 112),Z695,Z695⟩,⟨Z1846,Z6084,Z1846,Z1846⟩,⟨(R Z2750 u118 118),(R (R Z6875 u68 68) u116 116),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3637⟩,⟨⟨Z935,Z5587,Z935,Z935⟩,⟨Z2019,Z6331,Z2019,Z2019⟩,⟨(R u63 Z3025 63),(R Z7070 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3843⟩⟩,⟨⟨⟨Z271,Z4891,Z271,Z271⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5783 u48 48) u112 112),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2250,Z6616,Z2250,Z2250⟩,⟨(R u127 Z3252 127),Z7444,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u90 Z491 90),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5955 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2514 49),(R Z6780 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3462,Z7707,Z3462,Z3462⟩⟩,⟨⟨Z715,(R Z5350 u86 86),Z715,Z715⟩,⟨Z1899,Z6130,Z1899,Z1899⟩,⟨Z2829,(R Z6923 u83 83),Z2829,Z2829⟩,Z3692⟩,⟨⟨(R (R Z1071 u81 81) u86 86),Z5622,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u40 Z2049 40),Z6446,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z3085,Z7120,Z3085,Z3085⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4033 u48 48) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u54 Z1086 54),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R (R u40 Z2056 40) u48 48),(R Z6454 u92 92),(R (R u40 Z2056 40) u48 48),(R (R u40 Z2056 40) u48 48)⟩,⟨Z3094,Z7128,Z3094,Z3094⟩⟩,⟨⟨Z282,(R (R Z4899 u48 48) u112 112),Z282,Z282⟩,⟨Z1468,(R (R Z5792 u48 48) u112 112),Z1468,Z1468⟩,⟨Z2258,Z6628,Z2258,Z2258⟩,⟨(R u127 Z3257 127),Z7485,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z5045 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1735,(R (R Z5968 u68 68) u83 83),Z1735,Z1735⟩,⟨(R u113 Z2530 113),(R Z6785 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3498,Z7723,Z3498,Z3498⟩⟩,⟨⟨Z720,(R (R (R Z5359 u48 48) u86 86) u112 112),Z720,Z720⟩,⟨Z1907,Z6139,Z1907,Z1907⟩,⟨(R u127 Z2846 127),Z6941,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4716 u48 48) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5671,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2135,Z6500,Z2135,Z2135⟩,⟨(R u63 Z3140 63),(R Z7171 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4947 u76 76) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1504,(R Z5820 u106 106),Z1504,Z1504⟩,⟨Z2318,(R Z6679 u116 116),Z2318,Z2318⟩,⟨(R u127 Z3295 127),(R Z7631 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z618,(R Z5086 u86 86),Z618,Z618⟩,⟨Z1800,(R Z6011 u68 68),Z1800,Z1800⟩,⟨(R u49 Z2597 49),(R (R Z6823 u68 68) u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3559,Z7765,Z3559,Z3559⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5393 u48 48) u86 86) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u54 Z1932 54),(R Z6242 u83 83),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u49 Z2932 49),(R Z6981 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3743⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4786 u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1287 u81 81),(R (R Z5721 u48 48) u112 112),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2153,Z6548,Z2153,Z2153⟩,⟨Z3196,(R Z7345 u83 83),Z3196,Z3196⟩⟩,⟨⟨Z406,(R Z4990 u76 76),Z406,Z406⟩,⟨Z1542,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1542,Z1542⟩,⟨Z2355,(R Z6720 u68 68),Z2355,Z2355⟩,⟨Z3351,(R Z7654 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z671,Z5138,Z671,Z671⟩,⟨Z1828,Z6058,Z1828,Z1828⟩,⟨(R u54 (R u49 Z2701 49) 54),(R Z6844 u68 68),(R u54 (R u49 Z2701 49) 54),(R u54 (R u49 Z2701 49) 54)⟩,Z3613⟩,⟨⟨(R u15 Z763 15),Z5443,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6290 u83 83),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2986,(R Z7028 u116 116),Z2986,Z2986⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4863,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1364,Z5751,Z1364,Z1364⟩,⟨Z2230,Z6587,Z2230,Z2230⟩,⟨(R u63 Z3233 63),(R Z7425 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z459,(R (R (R Z5017 u48 48) u76 76) u112 112),Z459,Z459⟩,⟨(R Z1631 u24 24),(R (R Z5871 u48 48) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6743 u68 68),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3420,(R Z7684 u92 92),Z3420,Z3420⟩⟩,⟨⟨Z704,(R (R Z5189 u48 48) u112 112),Z704,Z704⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z6100,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u54 Z2769 54),Z6888,(R u54 Z2769 54),(R u54 Z2769 54)⟩,Z3645⟩,⟨⟨(R Z941 u20 20),Z5598,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2028 u104 104),Z6410,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3050 127),Z7106,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4305 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1148,(R (R Z5643 u48 48) u112 112),Z1148,Z1148⟩,⟨Z2096,(R Z6472 u92 92),Z2096,Z2096⟩,⟨Z3100,(R Z7134 u116 116),Z3100,Z3100⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R Z4908 u76 76),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨Z1481,Z5802,Z1481,Z1481⟩,⟨(R Z2268 u48 48),Z6659,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u127 Z3261 127),(R (R Z7575 u92 92) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1762 u66 66) u106 106) u114 114),(R (R Z5982 u68 68) u92 92),(R (R (R Z1762 u66 66) u106 106) u114 114),(R (R (R Z1762 u66 66) u106 106) u114 114)⟩,⟨(R u113 Z2535 113),(R (R Z6806 u68 68) u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3506,Z7729,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z726 15),(R Z5364 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1917,Z6148,Z1917,Z1917⟩,⟨(R u127 Z2852 127),Z6960,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4744 u76 76) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1251,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1251,Z1251⟩,⟨Z2140,Z6514,Z2140,Z2140⟩,⟨(R u127 Z3154 127),(R Z7331 u83 83),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4951 u76 76) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1514,Z5825,Z1514,Z1514⟩,⟨Z2328,Z6688,Z2328,Z2328⟩,⟨Z3317,(R Z7637 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z622 15),Z5115,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1812,(R (R Z6018 u68 68) u116 116),Z1812,Z1812⟩,⟨(R u113 Z2632 113),(R (R Z6828 u68 68) u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3575,(R Z7795 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5408 u48 48) u86 86) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u54 (R u40 Z1936 40) 54),(R Z6250 u83 83),(R u54 (R u40 Z1936 40) 54),(R u54 (R u40 Z1936 40) 54)⟩,⟨(R u113 Z2947 113),Z6991,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3756⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4797 u86 86),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5728 u48 48) u112 112),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2160,Z6556,Z2160,Z2160⟩,⟨Z3210,(R (R Z7350 u83 83) u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5852 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2366,(R Z6726 u68 68),Z2366,Z2366⟩,⟨Z3357,(R Z7659 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z688,Z5146,Z688,Z688⟩,⟨Z1832,Z6067,Z1832,Z1832⟩,⟨(R u49 Z2717 49),(R (R Z6853 u68 68) u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3617⟩,⟨⟨(R u79 Z787 79),(R (R Z5469 u48 48) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6308,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2992,(R (R Z7056 u83 83) u92 92),Z2992,Z2992⟩,Z3814⟩⟩,⟨⟨⟨Z247,Z4878,Z247,Z247⟩,⟨(R Z1390 u92 92),(R (R Z5764 u48 48) u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2238,Z6600,Z2238,Z2238⟩,⟨(R u63 Z3239 63),(R (R Z7431 u92 92) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z474,(R (R Z5022 u76 76) u106 106),Z474,Z474⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5915,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6764 u68 68) u83 83),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3439,Z7692,Z3439,Z3439⟩⟩,⟨⟨Z708,(R (R (R Z5323 u48 48) u86 86) u112 112),Z708,Z708⟩,⟨Z1885,Z6112,Z1885,Z1885⟩,⟨(R u54 Z2777 54),Z6895,(R u54 Z2777 54),(R u54 Z2777 54)⟩,Z3661⟩,⟨⟨Z1046,Z5605,Z1046,Z1046⟩,⟨(R u40 Z2034 40),Z6428,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u127 Z3061 127),(R Z7110 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4621 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1159 88),Z5651,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2109,(R (R Z6482 u92 92) u116 116),Z2109,Z2109⟩,⟨(R Z3120 u92 92),Z7159,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4919 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1494,Z5808,Z1494,Z1494⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6664 u116 116),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3266 63),Z7584,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z567,(R Z5055 u76 76),Z567,Z567⟩,⟨Z1786,(R Z5991 u68 68),Z1786,Z1786⟩,⟨(R u49 Z2543 49),(R Z6812 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3531,(R Z7738 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5369 u48 48) u86 86) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1922,Z6156,Z1922,Z1922⟩,⟨(R u54 (R u40 Z2862 40) 54),(R Z6971 u92 92),(R u54 (R u40 Z2862 40) 54),(R u54 (R u40 Z2862 40) 54)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4749 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1259 u26 26),(R (R Z5702 u48 48) u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2144,Z6531,Z2144,Z2144⟩,⟨(R u127 Z3165 127),(R (R Z7335 u83 83) u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u40 Z360 40),(R (R (R Z4962 u48 48) u76 76) u112 112),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u90 Z1527 90),(R (R Z5833 u48 48) u112 112),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2342,Z6700,Z2342,Z2342⟩,⟨Z3321,(R Z7642 u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z647 79),Z5125,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1817,(R Z6027 u68 68),Z1817,Z1817⟩,⟨Z2664,(R Z6833 u68 68),Z2664,Z2664⟩,⟨Z3585,(R Z7841 u116 116),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5414 u48 48) u86 86) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u54 (R u40 Z1940 40) 54),(R Z6258 u83 83),(R u54 (R u40 Z1940 40) 54),(R u54 (R u40 Z1940 40) 54)⟩,⟨(R u113 Z2956 113),Z6996,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4827,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z5737 u106 106),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2212,Z6566,Z2212,Z2212⟩,⟨Z3219,(R Z7361 u83 83),Z3219,Z3219⟩⟩,⟨⟨(R u65 Z440 65),(R Z5003 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5858 u48 48) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2372 u48 48),(R (R Z6732 u68 68) u83 83),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3378,(R Z7666 u92 92),Z3378,Z3378⟩⟩,⟨⟨Z692,Z5156,Z692,Z692⟩,⟨(R u40 Z1836 40),Z6080,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2743 113),(R Z6870 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3632⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5503 u48 48) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1981 40),Z6326,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R (R Z3012 u106 106) u114 114),(R Z7064 u83 83),(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩,Z3823⟩⟩,⟨⟨⟨Z267,(R Z4888 u106 106),Z267,Z267⟩,⟨Z1404,(R (R Z5775 u48 48) u112 112),Z1404,Z1404⟩,⟨Z2244,Z6611,Z2244,Z2244⟩,⟨(R u127 Z3249 127),Z7440,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z5027 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5943 u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6771 u68 68) u83 83),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3455,Z7701,Z3455,Z3455⟩⟩,⟨⟨Z712,(R Z5343 u86 86),Z712,Z712⟩,⟨Z1894,Z6126,Z1894,Z1894⟩,⟨(R u63 Z2811 63),(R Z6919 u83 83),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3689⟩,⟨⟨Z1065,Z5615,Z1065,Z1065⟩,⟨(R u40 Z2042 40),(R Z6438 u116 116),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z3071,(R Z7117 u92 92),Z3071,Z3071⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4680 u48 48) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5659 u48 48) u112 112),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2130 u106 106),(R Z6492 u92 92),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3124,(R Z7164 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4941 u76 76) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1499,Z5816,Z1499,Z1499⟩,⟨Z2300,Z6674,Z2300,Z2300⟩,⟨(R u63 Z3273 63),Z7596,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z585,(R Z5077 u86 86),Z585,Z585⟩,⟨Z1796,(R Z6000 u68 68),Z1796,Z1796⟩,⟨(R u49 Z2549 49),(R (R Z6818 u68 68) u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3542,Z7758,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5378 u48 48) u86 86) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u54 (R u40 Z1927 40) 54),Z6166,(R u54 (R u40 Z1927 40) 54),(R u54 (R u40 Z1927 40) 54)⟩,⟨Z2912,(R Z6976 u92 92),Z2912,Z2912⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z4761 u106 106),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R u90 Z1265 90),(R (R Z5713 u48 48) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2149,Z6539,Z2149,Z2149⟩,⟨(R u54 Z3182 54),(R (R (R Z7340 u83 83) u92 92) u116 116),(R u54 Z3182 54),(R u54 Z3182 54)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4982 u76 76),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 Z1533 90),(R Z5841 u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2347,(R Z6713 u68 68),Z2347,Z2347⟩,⟨Z3326,(R Z7648 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z658 79),Z5129,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1822,(R Z6038 u83 83),Z1822,Z1822⟩,⟨(R Z2671 u20 20),(R Z6838 u68 68),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3591⟩,⟨⟨Z758,Z5431,Z758,Z758⟩,⟨Z1955,(R Z6274 u83 83),Z1955,Z1955⟩,⟨Z2968,(R Z7006 u116 116),Z2968,Z2968⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4847,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1341,Z5746,Z1341,Z1341⟩,⟨Z2219,Z6579,Z2219,Z2219⟩,⟨Z3226,(R Z7411 u92 92),Z3226,Z3226⟩⟩,⟨⟨(R u65 Z449 65),(R Z5009 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1606,(R (R Z5865 u48 48) u112 112),Z1606,Z1606⟩,⟨Z2384,(R Z6737 u68 68),Z2384,Z2384⟩,⟨Z3412,(R Z7678 u92 92),Z3412,Z3412⟩⟩,⟨⟨Z696,(R (R Z5179 u48 48) u112 112),Z696,Z696⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6090 u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u54 Z2756 54),(R Z6877 u68 68),(R u54 Z2756 54),(R u54 Z2756 54)⟩,Z3639⟩,⟨⟨Z936,(R (R Z5594 u48 48) u112 112),Z936,Z936⟩,⟨Z2022,Z6332,Z2022,Z2022⟩,⟨(R u63 Z3031 63),Z7077,(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3845⟩⟩,⟨⟨⟨Z272,(R (R Z4894 u48 48) u112 112),Z272,Z272⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5784 u48 48) u112 112),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2251,(R Z6619 u116 116),Z2251,Z2251⟩,⟨(R u127 Z3253 127),Z7448,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u106 106),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R (R (R Z507 u66 66) u76 76) u106 106),(R (R (R Z507 u66 66) u76 76) u106 106)⟩,⟨Z1712,(R Z5958 u68 68),Z1712,Z1712⟩,⟨(R u49 Z2515 49),(R (R Z6781 u68 68) u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3463,Z7708,Z3463,Z3463⟩⟩,⟨⟨Z716,(R Z5351 u86 86),Z716,Z716⟩,⟨Z1900,Z6131,Z1900,Z1900⟩,⟨(R u127 Z2834 127),(R Z6927 u83 83),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3694⟩,⟨⟨(R (R Z1072 u81 81) u86 86),Z5623,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R (R u40 Z2051 40) u48 48),Z6448,(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨Z3086,Z7123,Z3086,Z3086⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4035 u48 48) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u54 Z1096 54),(R Z5636 u106 106),(R u54 Z1096 54),(R u54 Z1096 54)⟩,⟨Z2083,(R Z6456 u92 92),Z2083,Z2083⟩,⟨Z3095,Z7131,Z3095,Z3095⟩⟩,⟨⟨Z288,(R (R Z4900 u48 48) u112 112),Z288,Z288⟩,⟨Z1470,(R (R (R Z5798 u48 48) u106 106) u112 112),Z1470,Z1470⟩,⟨Z2262,Z6654,Z2262,Z2262⟩,⟨(R u127 Z3258 127),(R Z7567 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1736,(R Z5970 u68 68),Z1736,Z1736⟩,⟨(R u113 Z2531 113),(R Z6788 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3500,(R Z7724 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z721,(R Z5361 u86 86),Z721,Z721⟩,⟨Z1911,Z6140,Z1911,Z1911⟩,⟨(R u127 Z2847 127),(R Z6943 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3710⟩⟩,⟨⟨⟨Z88,(R (R Z4735 u76 76) u86 86),Z88,Z88⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5676 u48 48) u112 112),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2137,Z6504,Z2137,Z2137⟩,⟨(R u127 Z3151 127),(R (R Z7295 u83 83) u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1508,(R Z5822 u106 106),Z1508,Z1508⟩,⟨Z2319,(R Z6680 u116 116),Z2319,Z2319⟩,⟨(R u127 Z3297 127),(R Z7633 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z5087 u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1801,(R Z6012 u68 68),Z1801,Z1801⟩,⟨(R u49 Z2598 49),(R (R Z6824 u68 68) u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3560,(R Z7767 u116 116),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1933,(R Z6244 u83 83),Z1933,Z1933⟩,⟨(R u113 Z2940 113),Z6982,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3745⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4788 u86 86),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5722,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2154,Z6551,Z2154,Z2154⟩,⟨(R u54 Z3197 54),(R Z7347 u83 83),(R u54 Z3197 54),(R u54 Z3197 54)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4991 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1545 90),(R (R (R Z5848 u48 48) u106 106) u112 112),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2357,(R Z6721 u68 68),Z2357,Z2357⟩,⟨Z3352,(R Z7655 u92 92),Z3352,Z3352⟩⟩,⟨⟨Z680,Z5139,Z680,Z680⟩,⟨(R u40 Z1829 40),Z6062,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u54 (R u49 Z2706 49) 54),(R (R Z6845 u68 68) u116 116),(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩,Z3614⟩,⟨⟨(R u15 Z764 15),(R (R Z5450 u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1972 u104 104),(R Z6291 u83 83),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2987 u26 26),Z7030,(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4864 u48 48) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1366,Z5752,Z1366,Z1366⟩,⟨Z2235,(R Z6591 u116 116),Z2235,Z2235⟩,⟨(R u63 Z3235 63),(R Z7426 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z463,(R Z5018 u76 76),Z463,Z463⟩,⟨(R u88 Z1646 88),Z5882,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6744 u68 68),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3433,(R (R Z7686 u92 92) u116 116),Z3433,Z3433⟩⟩,⟨⟨Z705,Z5190,Z705,Z705⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z6106 u83 83),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u54 Z2773 54),(R Z6889 u92 92),(R u54 Z2773 54),(R u54 Z2773 54)⟩,Z3647⟩,⟨⟨Z1023,Z5599,Z1023,Z1023⟩,⟨Z2029,Z6411,Z2029,Z2029⟩,⟨(R u127 Z3051 127),(R Z7107 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4423,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1153 u24 24),(R (R Z5647 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2102,(R Z6474 u92 92),Z2102,Z2102⟩,⟨Z3109,Z7136,Z3109,Z3109⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R Z4910 u76 76),(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨Z1490,(R (R Z5803 u48 48) u112 112),Z1490,Z1490⟩,⟨Z2276,Z6660,Z2276,Z2276⟩,⟨(R u127 Z3263 127),(R Z7577 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1763 u66 66) u106 106) u114 114),(R (R Z5984 u68 68) u92 92),(R (R (R Z1763 u66 66) u106 106) u114 114),(R (R (R Z1763 u66 66) u106 106) u114 114)⟩,⟨(R u113 Z2537 113),(R Z6807 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3517,(R Z7731 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5366 u86 86) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1918,Z6150,Z1918,Z1918⟩,⟨Z2855,Z6962,Z2855,Z2855⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4746 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1254,(R (R Z5694 u48 48) u112 112),Z1254,Z1254⟩,⟨Z2141,Z6520,Z2141,Z2141⟩,⟨(R u127 Z3162 127),(R (R Z7332 u83 83) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z349,(R Z4953 u76 76),Z349,Z349⟩,⟨Z1515,(R (R Z5828 u48 48) u112 112),Z1515,Z1515⟩,⟨Z2329,(R Z6691 u116 116),Z2329,Z2329⟩,⟨Z3318,(R Z7638 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z634 15),Z5116,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1813,(R (R Z6019 u68 68) u116 116),Z1813,Z1813⟩,⟨(R u113 Z2634 113),(R Z6829 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3578,Z7814,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z750 79),(R Z5410 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1937 40),(R Z6254 u83 83),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2952 113),Z6992,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3763⟩⟩,⟨⟨⟨Z194,(R Z4798 u86 86),Z194,Z194⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5729,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2189,(R Z6558 u116 116),Z2189,Z2189⟩,⟨Z3213,(R Z7352 u83 83),Z3213,Z3213⟩⟩,⟨⟨(R u1 Z426 1),(R Z5000 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5853 u48 48) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2367,(R Z6727 u68 68),Z2367,Z2367⟩,⟨Z3359,(R Z7662 u92 92),Z3359,Z3359⟩⟩,⟨⟨Z689,Z5147,Z689,Z689⟩,⟨Z1833,Z6068,Z1833,Z1833⟩,⟨(R u49 Z2719 49),(R Z6855 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3618⟩,⟨⟨(R u79 Z792 79),(R (R Z5477 u48 48) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1977,Z6310,Z1977,Z1977⟩,⟨(R u90 Z2995 90),(R Z7057 u83 83),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3816⟩⟩,⟨⟨⟨Z261,(R (R Z4879 u48 48) u112 112),Z261,Z261⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5768 u106 106),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2240,Z6607,Z2240,Z2240⟩,⟨(R u63 Z3242 63),(R Z7433 u92 92),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z477,(R Z5024 u76 76),Z477,Z477⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5930,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6766 u68 68) u83 83),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3451,(R Z7694 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z709,(R Z5340 u86 86),Z709,Z709⟩,⟨Z1891,Z6120,Z1891,Z1891⟩,⟨(R u54 Z2778 54),Z6896,(R u54 Z2778 54),(R u54 Z2778 54)⟩,Z3663⟩,⟨⟨Z1048,Z5607,Z1048,Z1048⟩,⟨(R u40 Z2036 40),Z6430,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u127 Z3062 127),(R Z7112 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4636 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1165 88),Z5652,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2121,(R (R Z6484 u92 92) u116 116),Z2121,Z2121⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z7160 u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4920 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1495,(R (R Z5811 u48 48) u112 112),Z1495,Z1495⟩,⟨(R (R Z2293 u76 76) u112 112),Z6670,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u63 Z3268 63),(R Z7585 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z579,(R Z5056 u76 76),Z579,Z579⟩,⟨Z1787,(R Z5992 u68 68),Z1787,Z1787⟩,⟨(R u49 Z2544 49),(R Z6814 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3536,Z7740,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z734 15),(R Z5370 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1923,(R Z6158 u116 116),Z1923,Z1923⟩,⟨(R u54 Z2870 54),(R Z6972 u92 92),(R u54 Z2870 54),(R u54 Z2870 54)⟩,Z3730⟩⟩,⟨⟨⟨Z113,(R Z4750 u76 76),Z113,Z113⟩,⟨(R Z1260 u26 26),(R (R Z5703 u48 48) u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2145,Z6532,Z2145,Z2145⟩,⟨(R u127 Z3166 127),(R (R Z7337 u83 83) u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z364,(R Z4964 u76 76),Z364,Z364⟩,⟨Z1529,(R (R Z5834 u48 48) u112 112),Z1529,Z1529⟩,⟨Z2343,(R Z6706 u116 116),Z2343,Z2343⟩,⟨Z3323,(R Z7644 u92 92),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z648 79),Z5126,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1818,(R Z6028 u68 68),Z1818,Z1818⟩,⟨Z2668,(R Z6834 u68 68),Z2668,Z2668⟩,⟨Z3586,(R Z7843 u116 116),Z3586,Z3586⟩⟩,⟨⟨(R u79 Z754 79),(R Z5415 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1942,(R Z6260 u83 83),Z1942,Z1942⟩,⟨(R u113 Z2958 113),Z6997,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4834 u48 48) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1333 90),(R (R Z5739 u48 48) u112 112),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2214,Z6567,Z2214,Z2214⟩,⟨Z3222,(R Z7365 u83 83),Z3222,Z3222⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5005 u76 76) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5859 u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2374 u48 48),(R Z6733 u68 68),(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨Z3380,(R Z7674 u92 92),Z3380,Z3380⟩⟩,⟨⟨Z693,(R (R Z5161 u48 48) u112 112),Z693,Z693⟩,⟨(R u40 Z1837 40),Z6082,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2744 113),(R Z6873 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5504 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2015,Z6328,Z2015,Z2015⟩,⟨(R u63 Z3023 63),(R (R Z7065 u83 83) u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3830⟩⟩,⟨⟨⟨Z269,Z4889,Z269,Z269⟩,⟨Z1413,(R (R Z5779 u48 48) u112 112),Z1413,Z1413⟩,⟨Z2245,Z6612,Z2245,Z2245⟩,⟨(R u127 Z3250 127),(R Z7441 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z5028 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5951,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2509 49),(R (R (R Z6776 u68 68) u83 83) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3456,(R Z7702 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z713,(R (R (R Z5348 u48 48) u86 86) u112 112),Z713,Z713⟩,⟨Z1896,Z6127,Z1896,Z1896⟩,⟨(R u63 Z2815 63),(R (R Z6920 u83 83) u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3690⟩,⟨⟨Z1069,Z5616,Z1069,Z1069⟩,⟨(R u40 Z2043 40),(R Z6439 u116 116),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z3073,Z7118,Z3073,Z3073⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4696 u48 48) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5661,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2131 u106 106),Z6494,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3127 63),Z7166,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4942 u76 76) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1500,(R Z5817 u106 106),Z1500,Z1500⟩,⟨Z2303,Z6675,Z2303,Z2303⟩,⟨(R u127 Z3291 127),Z7604,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z587,(R Z5078 u86 86),Z587,Z587⟩,⟨Z1797,(R Z6007 u68 68),Z1797,Z1797⟩,⟨Z2594,(R (R Z6819 u68 68) u92 92),Z2594,Z2594⟩,⟨Z3553,(R Z7760 u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z742 79),(R Z5380 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 Z1928 40),Z6167,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u49 Z2920 49),(R Z6977 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3737⟩⟩,⟨⟨⟨Z146,Z4763,Z146,Z146⟩,⟨(R u90 Z1267 90),Z5714,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2150,Z6540,Z2150,Z2150⟩,⟨(R u54 Z3188 54),(R (R Z7342 u83 83) u92 92),(R u54 Z3188 54),(R u54 Z3188 54)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4983 u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1536,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1536,Z1536⟩,⟨Z2348,(R (R Z6715 u68 68) u83 83),Z2348,Z2348⟩,⟨Z3327,(R (R Z7649 u92 92) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5134 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u40 Z1824 40),(R Z6040 u83 83),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2672 u20 20),(R Z6839 u68 68),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3593⟩,⟨⟨(R u15 Z759 15),Z5432,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1957,(R Z6276 u83 83),Z1957,Z1957⟩,⟨Z2971,Z7008,Z2971,Z2971⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4855 u48 48) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1343,(R (R Z5747 u48 48) u112 112),Z1343,Z1343⟩,⟨Z2223,Z6580,Z2223,Z2223⟩,⟨(R Z3227 u118 118),Z7422,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u65 Z450 65),(R Z5010 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1627 u24 24),Z5868,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2394,(R Z6738 u68 68),Z2394,Z2394⟩,⟨Z3413,(R (R Z7679 u92 92) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z697,(R (R Z5183 u48 48) u112 112),Z697,Z697⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6091 u116 116),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u54 Z2757 54),(R Z6880 u68 68),(R u54 Z2757 54),(R u54 Z2757 54)⟩,Z3641⟩,⟨⟨Z937,Z5595,Z937,Z937⟩,⟨(R Z2024 u104 104),Z6336,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3037 63),(R Z7079 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3847⟩⟩,⟨⟨⟨Z273,Z4895,Z273,Z273⟩,⟨Z1447,(R (R Z5785 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2252,(R Z6620 u116 116),Z2252,Z2252⟩,⟨(R u127 Z3254 127),(R Z7450 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z512,(R (R Z5040 u76 76) u106 106),Z512,Z512⟩,⟨Z1723,(R Z5960 u68 68),Z1723,Z1723⟩,⟨(R u49 Z2518 49),(R Z6782 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3464,(R Z7709 u116 116),Z3464,Z3464⟩⟩,⟨⟨Z717,(R Z5352 u86 86),Z717,Z717⟩,⟨Z1901,Z6132,Z1901,Z1901⟩,⟨(R u127 Z2837 127),(R (R Z6929 u83 83) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3696⟩,⟨⟨(R (R Z1074 u81 81) u86 86),Z5624,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R u40 Z2052 40) u48 48),(R Z6450 u92 92),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨Z3087,Z7124,Z3087,Z3087⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4044,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z5637 u106 106),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2084,(R Z6464 u92 92),Z2084,Z2084⟩,⟨Z3096,Z7132,Z3096,Z3096⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),Z4901,(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨Z1471,(R Z5799 u106 106),Z1471,Z1471⟩,⟨(R Z2263 u48 48),Z6655,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R u127 Z3259 127),(R Z7569 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z5048 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1737,(R Z5978 u68 68),Z1737,Z1737⟩,⟨(R u113 Z2532 113),(R (R Z6790 u68 68) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3503,Z7726,Z3503,Z3503⟩⟩,⟨⟨Z722,(R Z5362 u86 86),Z722,Z722⟩,⟨Z1912,Z6146,Z1912,Z1912⟩,⟨(R u127 Z2849 127),Z6945,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4738 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5679,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2138,Z6510,Z2138,Z2138⟩,⟨(R u127 Z3152 127),(R Z7296 u83 83),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4949 u76 76) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1509,Z5823,Z1509,Z1509⟩,⟨Z2326,Z6686,Z2326,Z2326⟩,⟨(R u127 Z3299 127),(R Z7634 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5098 u48 48) u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1808,(R Z6015 u68 68),Z1808,Z1808⟩,⟨(R u49 Z2607 49),(R (R Z6825 u68 68) u92 92),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3561,(R Z7788 u116 116),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5404 u48 48) u86 86) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u54 Z1934 54),(R (R Z6246 u83 83) u92 92),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u113 Z2943 113),Z6987,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3746⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4792 u86 86) u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u90 Z1320 90),Z5723,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2155,Z6552,Z2155,Z2155⟩,⟨Z3200,(R Z7348 u83 83),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4995 u76 76) u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1550 u86 86),(R (R (R Z5849 u48 48) u106 106) u112 112),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2358,(R Z6722 u68 68),Z2358,Z2358⟩,⟨Z3353,(R Z7656 u92 92),Z3353,Z3353⟩⟩,⟨⟨Z682,(R (R Z5144 u48 48) u112 112),Z682,Z682⟩,⟨(R u40 Z1830 40),Z6063,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u54 (R u49 Z2707 49) 54),(R Z6847 u68 68),(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩,Z3615⟩,⟨⟨(R u15 Z766 15),(R (R Z5460 u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6292 u83 83),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R Z2989 u26 26),(R Z7031 u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4872 u48 48) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z5757 u48 48) u112 112),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2236,(R Z6592 u116 116),Z2236,Z2236⟩,⟨(R u63 Z3237 63),(R Z7429 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z466,(R Z5019 u76 76),Z466,Z466⟩,⟨(R u88 Z1647 88),Z5903,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2401,(R (R Z6745 u68 68) u116 116),Z2401,Z2401⟩,⟨Z3434,Z7689,Z3434,Z3434⟩⟩,⟨⟨Z706,Z5191,Z706,Z706⟩,⟨Z1871,(R Z6108 u83 83),Z1871,Z1871⟩,⟨(R u54 Z2774 54),Z6890,(R u54 Z2774 54),(R u54 Z2774 54)⟩,Z3649⟩,⟨⟨Z1025,(R Z5601 u106 106),Z1025,Z1025⟩,⟨(R u40 Z2031 40),Z6412,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u127 Z3056 127),(R Z7108 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4539 u48 48) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1154 u24 24),(R (R Z5648 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2104,(R Z6476 u92 92),Z2104,Z2104⟩,⟨(R Z3118 u116 116),(R Z7142 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R (R Z299 u66 66) u86 86),(R (R (R Z4917 u48 48) u76 76) u112 112),(R (R Z299 u66 66) u86 86),(R (R Z299 u66 66) u86 86)⟩,⟨Z1491,Z5804,Z1491,Z1491⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6662 u116 116),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3264,Z7579,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1765,(R Z5986 u68 68),Z1765,Z1765⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z6808 u68 68),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3521,Z7736,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z730 15),(R Z5367 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1919,Z6151,Z1919,Z1919⟩,⟨Z2859,(R Z6968 u116 116),Z2859,Z2859⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1256 u26 26),(R (R Z5698 u48 48) u112 112),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2142,(R Z6522 u116 116),Z2142,Z2142⟩,⟨(R u127 Z3163 127),(R (R Z7333 u83 83) u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z353,(R Z4954 u76 76),Z353,Z353⟩,⟨Z1516,Z5829,Z1516,Z1516⟩,⟨Z2330,(R Z6692 u116 116),Z2330,Z2330⟩,⟨Z3319,(R Z7639 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5123 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1814,(R (R Z6020 u68 68) u116 116),Z1814,Z1814⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6830 u68 68),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3581,Z7833,Z3581,Z3581⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5412 u48 48) u86 86) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u54 (R u40 Z1938 40) 54),(R Z6255 u83 83),(R u54 (R u40 Z1938 40) 54),(R u54 (R u40 Z1938 40) 54)⟩,⟨(R u113 Z2953 113),Z6993,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4809 u48 48) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1324 90),(R (R (R Z5734 u48 48) u106 106) u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2191,(R Z6559 u116 116),Z2191,Z2191⟩,⟨Z3215,(R Z7356 u83 83),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z434 65),(R Z5001 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5854,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2368,(R (R Z6728 u68 68) u116 116),Z2368,Z2368⟩,⟨Z3372,(R Z7663 u92 92),Z3372,Z3372⟩⟩,⟨⟨Z690,(R (R Z5153 u48 48) u112 112),Z690,Z690⟩,⟨Z1834,Z6071,Z1834,Z1834⟩,⟨(R u113 Z2738 113),(R Z6857 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3619⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R (R Z5490 u48 48) u106 106) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u40 Z1978 40),Z6312,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u90 Z2998 90),(R Z7058 u83 83),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3817⟩⟩,⟨⟨⟨Z262,(R (R (R Z4885 u48 48) u106 106) u112 112),Z262,Z262⟩,⟨Z1400,(R (R (R Z5770 u48 48) u106 106) u112 112),Z1400,Z1400⟩,⟨Z2241,Z6608,Z2241,Z2241⟩,⟨(R u63 Z3247 63),Z7434,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z480 u26 26),(R (R (R Z5025 u48 48) u76 76) u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5935,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6767 u68 68) u83 83) u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3452,Z7696,Z3452,Z3452⟩⟩,⟨⟨Z710,(R Z5341 u86 86),Z710,Z710⟩,⟨Z1892,(R Z6122 u92 92),Z1892,Z1892⟩,⟨(R u54 Z2779 54),(R Z6898 u116 116),(R u54 Z2779 54),(R u54 Z2779 54)⟩,Z3665⟩,⟨⟨Z1063,(R (R Z5613 u48 48) u112 112),Z1063,Z1063⟩,⟨(R u40 Z2037 40),Z6431,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u127 Z3063 127),(R Z7114 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4637,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1171,Z5653,Z1171,Z1171⟩,⟨Z2122,(R Z6490 u92 92),Z2122,Z2122⟩,⟨(R (R Z3122 u92 92) u116 116),Z7162,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4939 u76 76) u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1496,(R (R Z5812 u48 48) u112 112),Z1496,Z1496⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6671,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3269 63),Z7587,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z580,(R Z5075 u86 86),Z580,Z580⟩,⟨Z1788,(R Z5995 u68 68),Z1788,Z1788⟩,⟨(R u54 (R u49 Z2546 49) 54),(R (R Z6815 u68 68) u116 116),(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩,⟨Z3538,Z7755,Z3538,Z3538⟩⟩,⟨⟨(R u15 Z735 15),(R Z5371 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1924,(R Z6159 u116 116),Z1924,Z1924⟩,⟨(R u54 (R u40 Z2871 40) 54),(R Z6973 u92 92),(R u54 (R u40 Z2871 40) 54),(R u54 (R u40 Z2871 40) 54)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4752 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1262 90),(R (R Z5704 u48 48) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2146,Z6535,Z2146,Z2146⟩,⟨Z3175,(R (R Z7338 u83 83) u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u40 Z366 40),(R Z4979 u76 76),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1530,Z5837,Z1530,Z1530⟩,⟨Z2344,(R Z6707 u116 116),Z2344,Z2344⟩,⟨Z3324,(R Z7646 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z656 79),Z5127,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u40 Z1819 40),Z6030,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2669 u20 20),(R Z6835 u68 68),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3587,Z7845,Z3587,Z3587⟩⟩,⟨⟨(R u79 Z755 79),(R Z5416 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u54 Z1943 54),(R Z6264 u83 83),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2961,(R Z6998 u116 116),Z2961,Z2961⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4836,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z5743 u48 48) u112 112),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2217,Z6568,Z2217,Z2217⟩,⟨(R Z3224 u118 118),(R (R Z7374 u83 83) u116 116),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5007 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5863 u48 48) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2382,(R Z6735 u68 68),Z2382,Z2382⟩,⟨Z3395,(R (R Z7675 u92 92) u116 116),Z3395,Z3395⟩⟩,⟨⟨Z694,(R (R Z5168 u48 48) u112 112),Z694,Z694⟩,⟨Z1838,Z6083,Z1838,Z1838⟩,⟨(R u113 Z2745 113),(R Z6874 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3635⟩,⟨⟨Z934,(R (R Z5505 u48 48) u112 112),Z934,Z934⟩,⟨Z2016,Z6330,Z2016,Z2016⟩,⟨(R u63 Z3024 63),(R Z7067 u83 83),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3842⟩⟩,⟨⟨⟨Z270,(R (R Z4890 u48 48) u112 112),Z270,Z270⟩,⟨(R (R Z1415 u20 20) u26 26),Z5780,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2246,Z6615,Z2246,Z2246⟩,⟨(R u127 Z3251 127),Z7443,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z5029 u76 76) u106 106),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5954 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2510 49),(R (R Z6778 u68 68) u83 83),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3458,Z7704,Z3458,Z3458⟩⟩,⟨⟨Z714,(R Z5349 u86 86),Z714,Z714⟩,⟨Z1897,Z6128,Z1897,Z1897⟩,⟨(R u63 Z2826 63),(R Z6921 u83 83),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3691⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R (R Z5621 u48 48) u112 112),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u40 Z2046 40),(R Z6440 u116 116),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3082,Z7119,Z3082,Z3082⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4709 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5662,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2133 u106 106),Z6495,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3128 63),(R Z7167 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4944 u76 76) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1502,(R Z5818 u106 106),Z1502,Z1502⟩,⟨Z2304,Z6676,Z2304,Z2304⟩,⟨(R u127 Z3292 127),Z7611,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z588,(R Z5079 u86 86),Z588,Z588⟩,⟨Z1798,(R Z6008 u68 68),Z1798,Z1798⟩,⟨(R u49 Z2595 49),(R (R Z6820 u68 68) u92 92),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3555,Z7762,Z3555,Z3555⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5386 u48 48) u86 86) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u54 Z1930 54),Z6168,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u49 Z2921 49),(R Z6978 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3739⟩⟩,⟨⟨⟨Z152,(R (R Z4764 u48 48) u112 112),Z152,Z152⟩,⟨(R u90 Z1268 90),Z5715,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2151,Z6546,Z2151,Z2151⟩,⟨(R u54 Z3194 54),(R Z7343 u83 83),(R u54 Z3194 54),(R u54 Z3194 54)⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u90 Z1538 90),(R Z5845 u106 106),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2353,(R Z6718 u68 68),Z2353,Z2353⟩,⟨Z3328,(R Z7651 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z660 79),Z5136,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u40 Z1825 40),Z6052,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2673 u20 20),(R Z6842 u68 68),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3595⟩,⟨⟨(R u15 Z760 15),(R (R Z5439 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1959,(R Z6280 u83 83),Z1959,Z1959⟩,⟨Z2977,(R Z7013 u116 116),Z2977,Z2977⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4857,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1344,(R (R Z5748 u48 48) u112 112),Z1344,Z1344⟩,⟨Z2224,Z6583,Z2224,Z2224⟩,⟨(R Z3228 u118 118),(R Z7423 u92 92),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u65 Z452 65),(R Z5011 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1629,(R (R Z5869 u48 48) u112 112),Z1629,Z1629⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6739 u68 68),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3417,(R Z7681 u92 92),Z3417,Z3417⟩⟩,⟨⟨Z702,(R (R Z5187 u48 48) u112 112),Z702,Z702⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z6092 u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u54 Z2767 54),(R (R Z6882 u68 68) u116 116),(R u54 Z2767 54),(R u54 Z2767 54)⟩,Z3642⟩,⟨⟨(R Z938 u20 20),Z5596,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2025 u104 104),(R Z6338 u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3045 127),Z7096,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3848⟩⟩,⟨⟨⟨Z275,Z4896,Z275,Z275⟩,⟨Z1452,Z5786,Z1452,Z1452⟩,⟨Z2256,Z6626,Z2256,Z2256⟩,⟨(R u127 Z3255 127),(R Z7458 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5041 u76 76) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1733,(R (R Z5965 u68 68) u83 83),Z1733,Z1733⟩,⟨(R u49 Z2520 49),(R Z6783 u68 68),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3465,(R Z7720 u116 116),Z3465,Z3465⟩⟩,⟨⟨Z718,(R Z5353 u86 86),Z718,Z718⟩,⟨Z1905,Z6135,Z1905,Z1905⟩,⟨(R u127 Z2840 127),(R Z6931 u83 83),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3697⟩,⟨⟨(R Z1075 u81 81),(R (R Z5628 u48 48) u112 112),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u40 Z2053 40),(R Z6451 u92 92),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3091,(R Z7125 u116 116),Z3091,Z3091⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27639 ok27639)

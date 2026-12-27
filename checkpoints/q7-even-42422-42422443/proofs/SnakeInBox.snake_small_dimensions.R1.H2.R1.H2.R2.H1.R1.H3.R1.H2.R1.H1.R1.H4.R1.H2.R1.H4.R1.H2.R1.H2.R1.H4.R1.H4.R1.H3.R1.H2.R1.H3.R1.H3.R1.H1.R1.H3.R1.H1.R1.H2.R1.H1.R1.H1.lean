import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s21657 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 990896930777956364) (lf 57349) (lf 57349)) (node (lf 131954281660560) (lf 882808885621522440) (lf 131954281660560) (lf 131954281660560)) (node (lf 68725718491165) (lf 972892975212986450) (lf 68725718491165) (lf 68725718491165)) (lf 3457325)) (node (node (lf 112710479093899) (lf 972882533879054372) (lf 112710479093899) (lf 112710479093899)) (node (lf 4094124061) (lf 7453367388276404027404) (lf 4094124061) (lf 4094124061)) (lf 1925291) (lf 3219847)) (node (node (lf 5972860937) (lf 122607895380024) (lf 5972860937) (lf 5972860937)) (node (lf 113813212455051) (lf 990873288862040084) (lf 113813212455051) (lf 113813212455051)) (lf 8121147447) (lf 136351656640566)) (node (node (lf 1826967) (lf 990910678095855704) (lf 1826967) (lf 1826967)) (node (lf 5973368853) (lf 9002893906963499352106) (lf 5973368853) (lf 5973368853)) (lf 9445872513900345000124) (lf 81370235961352))) (node (node (node (lf 4630585349) (lf 1004396185324437524) (lf 4630585349) (lf 4630585349)) (node (lf 31339772796967) (lf 990907372917112840) (lf 31339772796967) (lf 31339772796967)) (lf 1827031) (lf 3350935)) (node (node (lf 13892706443) (lf 1004410480183771174) (lf 13892706443) (lf 13892706443)) (node (lf 516155) (lf 7231862348601457147924) (lf 516155) (lf 516155)) (lf 138554573144268) (lf 112159850332176)) (node (node (lf 14698373275) (lf 1004411581708681284) (lf 14698373275) (lf 14698373275)) (node (lf 51132458688525) (lf 8117396144929766834212) (lf 51132458688525) (lf 51132458688525)) (lf 70926621024313) (lf 2031736)) (node (node (lf 1368103) (lf 666609712007053320) (lf 1368103) (lf 1368103)) (node (lf 7852302357) (lf 7748479288848530505784) (lf 7852302357) (lf 7852302357)) (lf 2023647) (lf 122608700391432))) (node (node (node (lf 1543577607) (lf 1004421474092253204) (lf 1543577607) (lf 1543577607)) (node (lf 4362543159) (lf 7231862344203410636812) (lf 4362543159) (lf 4362543159)) (lf 7047258181) (lf 3293511)) (node (node (lf 10134659219) (lf 882810541734133802) (lf 10134659219) (lf 10134659219)) (node (lf 9445602264933595545760) (lf 6936804515414115024916) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 8657969257) (lf 119856431841296)) (node (node (lf 103914654638221) (lf 1098986069003329604) (lf 103914654638221) (lf 103914654638221)) (node (lf 1695823) (lf 9002956954059747770404) (lf 1695823) (lf 1695823)) (lf 1153058410180837560) (lf 117660629778496)) (node (node (lf 129205167022219) (lf 891794094777597960) (lf 129205167022219) (lf 129205167022219)) (node (lf 9076798001593970114710) (lf 7969939296925250109496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1157563659344281792) (lf 134153237331976))) (node (node (node (lf 10403029131) (lf 860288694903832612) (lf 10403029131) (lf 10403029131)) (node (lf 103916399648923) (lf 765688909446594572) (lf 103916399648923) (lf 103916399648923)) (lf 6912794663) (lf 3162467)) (node (node (lf 10470203538) (lf 882803389875388466) (lf 10470203538) (lf 10470203538)) (node (lf 127008023109831) (lf 9002857866071852417044) (lf 127008023109831) (lf 127008023109831)) (lf 16309182643) (lf 113260167282716)) (node (node (lf 221207) (lf 1004421477716131914) (lf 221207) (lf 221207)) (node (lf 184723188580368) (lf 7748515307749944885286) (lf 184723188580368) (lf 184723188580368)) (lf 2072701) (lf 119861129461846)) (node (node (lf 11745452175) (lf 990883183660941320) (lf 11745452175) (lf 11745452175)) (node (lf 138003407855771) (lf 972880880585080892) (lf 138003407855771) (lf 138003407855771)) (lf 3490073) (lf 860290892316508172)))) (node (node (node (node (lf 1161938600137375748) (lf 76972794044428) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1378164162030911539) (lf 945863679390810120) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 139103053652125) (lf 1098993765584797778) (lf 139103053652125) (lf 139103053652125)) (lf 3440943)) (node (node (lf 112710479093893) (lf 990882084351082532) (lf 112710479093893) (lf 112710479093893)) (node (lf 8389140541) (lf 9002902897670079692812) (lf 8389140541) (lf 8389140541)) (lf 16846250155) (lf 3506557)) (node (node (lf 10330573028833030750228) (lf 882808887433527356) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 129206509461643) (lf 6936723459416915230756) (lf 129206509461643) (lf 129206509461643)) (lf 16712130775) (lf 1572928)) (node (node (lf 1318945) (lf 122610042863704) (lf 1318945) (lf 1318945)) (node (lf 7852417093) (lf 8117513241818613563434) (lf 7852417093) (lf 7852417093)) (lf 974943) (lf 122606552645640))) (node (node (node (lf 2483200005) (lf 882810540257738772) (lf 2483200005) (lf 2483200005)) (node (lf 101717107957911) (lf 1098999263142838280) (lf 101717107957911) (lf 101717107957911)) (lf 942183) (lf 3473729)) (node (node (lf 1187857) (lf 1004418176765280294) (lf 1187857) (lf 1187857)) (node (lf 1564859) (lf 9002749779680795328532) (lf 1564859) (lf 1564859)) (lf 7449731119) (lf 9297978747454954586128)) (node (node (lf 33537050976269) (lf 945863680263340100) (lf 33537050976269) (lf 33537050976269)) (node (lf 51132458639373) (lf 8117414159328276348964) (lf 51132458639373) (lf 51132458639373)) (lf 136905775554777) (lf 112162400469046)) (node (node (lf 12282290311) (lf 846753699786227720) (lf 12282290311) (lf 12282290311)) (node (lf 103367511432038939215052822) (lf 9002857885863061717048) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 9445859000902036996286) (lf 111063492804616))) (node (node (node (lf 11208351879) (lf 105013293416468) (lf 11208351879) (lf 11208351879)) (node (lf 12953526455) (lf 738667311682322444) (lf 12953526455) (lf 12953526455)) (lf 6778560549) (lf 3244363)) (node (node (lf 12013723795) (lf 909832139498405930) (lf 12013723795) (lf 12013723795)) (node (lf 13758931077) (lf 7748461254658811691028) (lf 13758931077) (lf 13758931077)) (lf 7852679251) (lf 9298275985030361579536)) (node (node (lf 121506572181645) (lf 945864786217418822) (lf 121506572181645) (lf 121506572181645)) (node (lf 113813078204559) (lf 990882084955062308) (lf 113813078204559) (lf 113813078204559)) (lf 8255266875) (lf 113263388508236)) (node (node (lf 128655344099466) (lf 81370839941128) (lf 128655344099466) (lf 128655344099466)) (node (lf 8120901719) (lf 972878681561825336) (lf 8120901719) (lf 8120901719)) (lf 3219847) (lf 666609717040283660))) (node (node (node (lf 13624270987) (lf 882810541331480612) (lf 13624270987) (lf 13624270987)) (node (lf 102816351084699) (lf 7231952416195958210572) (lf 102816351084699) (lf 102816351084699)) (lf 16577781927) (lf 3342697)) (node (node (lf 450583) (lf 860290895269298232) (lf 450583) (lf 450583)) (node (lf 14497136836) (lf 9002893894868871446548) (lf 14497136836) (lf 14497136836)) (lf 8121131109) (lf 136349911810076)) (node (node (lf 86441664369572614215221262) (lf 122609103339594) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 6107619411) (lf 8117540261217354580006) (lf 6107619411) (lf 6107619411)) (lf 16980599029) (lf 136354072559706)) (node (node (lf 16040452239) (lf 990885382684229640) (lf 16040452239) (lf 16040452239)) (node (lf 9224371956933029609626) (lf 8117477227315245695044) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3522847) (lf 891817738975625228)))) (node (node (node (node (lf 1138823) (lf 1098955282677751820) (lf 1138823) (lf 1138823)) (node (lf 133603213631667) (lf 990900775847247880) (lf 133603213631667) (lf 133603213631667)) (lf 1135028616763637916) (lf 3359031)) (node (node (lf 918820095354028164) (lf 1098983323445657636) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 139101174472861) (lf 8117513225325939146764) (lf 139101174472861) (lf 139101174472861)) (lf 16980467917) (lf 3506559)) (node (node (lf 10537361555) (lf 1004418178241675324) (lf 10537361555) (lf 10537361555)) (node (lf 1053962173263995018) (lf 7969759141945038684196) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 16577781975) (lf 1671244)) (node (node (lf 4362346513) (lf 120953259155548) (lf 4362346513) (lf 4362346513)) (node (lf 7852499033) (lf 9003001993354556440618) (lf 7852499033) (lf 7852499033)) (lf 2105583) (lf 122606955347976))) (node (node (node (lf 11074117765) (lf 1004411578487455764) (lf 11074117765) (lf 11074117765)) (node (lf 135801968418983) (lf 6936642381429482881036) (lf 135801968418983) (lf 135801968418983)) (lf 1925349) (lf 3178821)) (node (node (lf 9731956877) (lf 1004423674323501094) (lf 9731956877) (lf 9731956877)) (node (lf 11806208975238779568160) (lf 7453232284685629177876) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16040943823) (lf 7600977371862391160848)) (node (node (lf 85837127663781805736280076) (lf 1004421477313478724) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14832738507) (lf 8117450188125295378468) (lf 14832738507) (lf 14832738507)) (lf 141303956283577) (lf 112162668904506)) (node (node (lf 1368229) (lf 990868890009567240) (lf 1368229) (lf 1368229)) (node (lf 135804250415303) (lf 8117450199120411656248) (lf 135804250415303) (lf 135804250415303)) (lf 8658034753) (lf 122609640030216))) (node (node (node (lf 13356032135) (lf 1098959680724262932) (lf 13356032135) (lf 13356032135)) (node (lf 136352328261814) (lf 6936723446222775697420) (lf 136352328261814) (lf 136352328261814)) (lf 16443547845) (lf 3244369)) (node (node (lf 14161436819) (lf 990885382885965866) (lf 14161436819) (lf 14161436819)) (node (lf 1468229558850871302) (lf 9002839851673342902292) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 16577896691) (lf 138548935098396)) (node (node (lf 8117288054694580748428) (lf 990900776048754758) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1071978770998050958) (lf 6936741474914936373286) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16980599003) (lf 136353133035596)) (node (node (lf 4093992973) (lf 846766893925957640) (lf 4093992973) (lf 4093992973)) (node (lf 1794139) (lf 7453367414664683094076) (lf 1794139) (lf 1794139)) (lf 3178761) (lf 1004392886252634124))) (node (node (node (lf 7453250302387237781643) (lf 891802892548751396) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9224227824150620029098) (lf 7969822179145682452492) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1621361843598311524) (lf 3252619)) (node (node (lf 14429642899) (lf 1004411580903374904) (lf 14429642899) (lf 14429642899)) (node (lf 1663051) (lf 8117477200926966628372) (lf 1663051) (lf 1663051)) (lf 1135043461982863588) (lf 105564793733166)) (node (node (lf 1564833) (lf 1004421478253002834) (lf 1564833) (lf 1564833)) (node (lf 133055538446547) (lf 7969822195638356869162) (lf 133055538446547) (lf 133055538446547)) (lf 141304224719069) (lf 138555109113976)) (node (node (lf 1581231) (lf 846777889042399240) (lf 1581231) (lf 1581231)) (node (lf 8389369947) (lf 990899677141106756) (lf 8389369947) (lf 8389369947)) (lf 3309861) (lf 909804096918732812)))) (node (node (node (node (lf 1089541) (lf 1004392886789505044) (lf 1089541) (lf 1089541)) (node (lf 133053122240658) (lf 990902974870536200) (lf 133053122240658) (lf 133053122240658)) (lf 778331) (lf 3277113)) (node (node (lf 9731956875) (lf 860290894061338662) (lf 9731956875) (lf 9731956875)) (node (lf 1135012671898730652) (lf 9003001976861882023948) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 16980418765) (lf 7895909104260166680592)) (node (node (lf 12550627475) (lf 122608163815484) (lf 12550627475) (lf 12550627475)) (node (lf 6241755211) (lf 9002812838871671652388) (lf 6241755211) (lf 6241755211)) (lf 2039929) (lf 1753174)) (node (node (lf 105563922071696) (lf 1099000919389798492) (lf 105563922071696) (lf 105563922071696)) (node (lf 7852466197) (lf 1098976173398753330) (lf 7852466197) (lf 7852466197)) (lf 2056431) (lf 105015977410568))) (node (node (node (lf 13221798021) (lf 945860935041040404) (lf 13221798021) (lf 13221798021)) (node (lf 9076653869361651925142) (lf 9002677717688710758412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1990891) (lf 3342661)) (node (node (lf 3422724115) (lf 1099000915765919782) (lf 3422724115) (lf 3422724115)) (node (lf 12953559225) (lf 6936741465019331723284) (lf 12953559225) (lf 12953559225)) (lf 16040714415) (lf 7896134284241535614992)) (node (node (lf 121506572230797) (lf 107764958167108) (lf 121506572230797) (lf 121506572230797)) (node (lf 121509793800333) (lf 7748542328248197529636) (lf 121509793800333) (lf 121509793800333)) (lf 1153058410315284664) (lf 138550948364346)) (node (node (lf 12349391012) (lf 765693303332175880) (lf 12349391012) (lf 12349391012)) (node (lf 9076798002144061571270) (lf 9002902921859335503928) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17249050817) (lf 122610311200776))) (node (node (node (lf 2885787659) (lf 860280998322323492) (lf 2885787659) (lf 2885787659)) (node (lf 67623924949035) (lf 7231889365801174908940) (lf 67623924949035) (lf 67623924949035)) (lf 7449944167) (lf 3424599)) (node (node (lf 1946329093) (lf 1098983323848310826) (lf 1946329093) (lf 1946329093)) (node (lf 13893165191) (lf 7748479269057321205780) (lf 13893165191) (lf 13893165191)) (lf 16577880275) (lf 105563585773596)) (node (node (lf 8117414157133615890572) (lf 1099000917913403462) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5302231057) (lf 7969822193439333613606) (lf 5302231057) (lf 5302231057)) (lf 16846250203) (lf 119860592590926)) (node (node (lf 11142328850567594852390) (lf 972867685371379720) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 121510733439131) (lf 8117477222917199183932) (lf 121510733439131) (lf 121510733439131)) (lf 3326217) (lf 860280996711710732))) (node (node (node (lf 5167620109) (lf 1004413778584485924) (lf 5167620109) (lf 5167620109)) (node (lf 1548349) (lf 7969840193544191967244) (lf 1548349) (lf 1548349)) (lf 7181262891) (lf 3449251)) (node (node (lf 963870385950048390) (lf 1004421476508172344) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12175328519691929477130) (lf 945837292588253204) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 138554908754148) (lf 102266795671606)) (node (node (lf 1564827) (lf 122609640210514) (lf 1564827) (lf 1564827)) (node (lf 1089990970954113170) (lf 8117414162626811232298) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 16980549853) (lf 105012755791880)) (node (node (lf 16174669969) (lf 972878680487821320) (lf 16174669969) (lf 16174669969)) (node (lf 68725718605853) (lf 9002956974950468698186) (lf 68725718605853) (lf 68725718605853)) (lf 3309863) (lf 1004418175020449804))))) (node (node (node (node (node (lf 90117) (lf 990868890211549196) (lf 90117) (lf 90117)) (node (lf 1466419) (lf 972880879511109640) (lf 1466419) (lf 1466419)) (node (lf 139103053766861) (lf 9002984000946279481426) (lf 139103053766861) (lf 139103053766861)) (lf 3522861)) (node (node (lf 86321394720901) (lf 972867685841567780) (lf 86321394720901) (lf 86321394720901)) (node (lf 8389107771) (lf 7748515293456293724172) (lf 8389107771) (lf 8389107771)) (lf 16040943819) (lf 3375485)) (node (node (lf 5973155861) (lf 1098983324787834936) (lf 5973155861) (lf 5973155861)) (node (lf 120410282221707) (lf 9003001981259928535060) (lf 120410282221707) (lf 120410282221707)) (lf 7986667575) (lf 112162668904506)) (node (node (lf 1564815) (lf 990910671653404760) (lf 1564815) (lf 1564815)) (node (lf 6241804357) (lf 8117459198623085019178) (lf 6241804357) (lf 6241804357)) (lf 1056879) (lf 122605478772744))) (node (node (node (lf 1409392645) (lf 860285395295158292) (lf 1409392645) (lf 1409392645)) (node (lf 93696104730989123407855638) (lf 115455700910088) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1827023) (lf 3375425)) (node (node (lf 13892706439) (lf 1004411579695415334) (lf 13892706439) (lf 13892706439)) (node (lf 516151) (lf 7453223277486374420500) (lf 516151) (lf 516151)) (lf 138554170441932) (lf 1179664)) (node (node (lf 8043618171440365453450) (lf 909834883244310596) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 6241755205) (lf 9002839860469435924516) (lf 6241755205) (lf 6241755205)) (lf 66527500640313) (lf 2064508)) (node (node (lf 1324114368627269638) (lf 738667307118723080) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1761367) (lf 7969840217733447778360) (lf 1761367) (lf 1761367)) (lf 2023615) (lf 108864469516296))) (node (node (node (lf 2617319431) (lf 990896931314827284) (lf 2617319431) (lf 2617319431)) (node (lf 8120639543) (lf 7748371178268217606156) (lf 8120639543) (lf 8120639543)) (lf 7047258149) (lf 3342663)) (node (node (lf 10403094675) (lf 882798991828877354) (lf 10403094675) (lf 10403094675)) (node (lf 1613893) (lf 7231952420594004721684) (lf 1613893) (lf 1613893)) (lf 1974511) (lf 131951059927056)) (node (node (lf 121506840682637) (lf 1099000917779185732) (lf 121506840682637) (lf 121506840682637)) (node (lf 5302214727) (lf 8117540260117842952228) (lf 5302214727) (lf 5302214727)) (lf 2056315) (lf 119859653066816)) (node (node (lf 102266259726474) (lf 909808493555515400) (lf 102266259726474) (lf 102266259726474)) (node (lf 1777753) (lf 8117513249515194957880) (lf 1777753) (lf 1777753)) (lf 3162371) (lf 134148203995144))) (node (node (node (lf 11476770955) (lf 1004403882979688484) (lf 11476770955) (lf 11476770955)) (node (lf 138001394393267) (lf 9002776796880513089548) (lf 138001394393267) (lf 138001394393267)) (lf 16040911047) (lf 3178857)) (node (node (lf 10000416900) (lf 990896933328093234) (lf 10000416900) (lf 10000416900)) (node (lf 1035945575865442438) (lf 7748515297854340235284) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 9224480056519836713138) (lf 117658213859356)) (node (node (lf 221199) (lf 990902975072010314) (lf 221199) (lf 221199)) (node (lf 184725470298128) (lf 9002893904764476096550) (lf 184725470298128) (lf 184725470298128)) (lf 14020102025499227619420) (lf 131955757547606)) (node (node (lf 16040452267) (lf 1098969576328445960) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956933029675210) (lf 9002983988851651575868) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490077) (lf 882810539720867852)))) (node (node (node (node (lf 1106053) (lf 122604942589964) (lf 1106053) (lf 1106053)) (node (lf 1378164161762451474) (lf 990899676335603720) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 138553297944780) (lf 990910672257384536) (lf 138553297944780) (lf 138553297944780)) (lf 3457327)) (node (node (lf 702640716170477700) (lf 1004423674189283364) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 68723839311901) (lf 7748542315054057996300) (lf 68723839311901) (lf 68723839311901)) (lf 15772246187) (lf 3539325)) (node (node (lf 1269787) (lf 1004410481660166204) (lf 1269787) (lf 1269787)) (node (lf 1053962173398221003) (lf 7969741127546529169444) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 16712130743) (lf 136352327729216)) (node (node (lf 270365) (lf 1098997064119607384) (lf 270365) (lf 270365)) (node (lf 5570600981) (lf 8117540263416377835562) (lf 5570600981) (lf 5570600981)) (lf 115457138689183988937637950) (lf 105014500835336))) (node (node (node (lf 4630683653) (lf 882786897200971796) (lf 4630683653) (lf 4630683653)) (node (lf 135802102669491) (lf 134148204068872) (lf 135802102669491) (lf 135802102669491)) (lf 942187) (lf 3506497)) (node (node (lf 1140973577) (lf 972882534013272102) (lf 1140973577) (lf 1140973577)) (node (lf 1564855) (lf 6789149498030877360148) (lf 1564855) (lf 1564855)) (lf 16175194347) (lf 105562780467216)) (node (node (lf 51129237020685) (lf 1004418178778546244) (lf 51129237020685) (lf 51129237020685)) (node (lf 121509793849541) (lf 846766896878944292) (lf 121509793849541) (lf 121509793849541)) (lf 136905775554745) (lf 119858981978166)) (node (node (lf 15503646887) (lf 891789696731021320) (lf 15503646887) (lf 15503646887)) (node (lf 119311441748167) (lf 7453367412465659838520) (lf 119311441748167) (lf 119311441748167)) (lf 8658067569) (lf 111057050353672))) (node (node (node (lf 13355835527) (lf 81370840555540) (lf 13355835527) (lf 13355835527)) (node (lf 136902151184567) (lf 9002749775282748817420) (lf 136902151184567) (lf 136902151184567)) (lf 2007269) (lf 3342667)) (node (node (lf 14161207443) (lf 945860936517435434) (lf 14161207443) (lf 14161207443)) (node (lf 125358017388676) (lf 7969822183543728963604) (lf 125358017388676) (lf 125358017388676)) (lf 7852679219) (lf 102265050841116)) (node (node (lf 121508719730837) (lf 945864779774967878) (lf 121508719730837) (lf 121508719730837)) (node (lf 131405532684431) (lf 9003001990056021557284) (lf 131405532684431) (lf 131405532684431)) (lf 8255135803) (lf 117661435084876)) (node (node (lf 1053944579064422538) (lf 1098959680723648520) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 991321) (lf 9002983986652628320312) (lf 991321) (lf 991321)) (lf 3293443) (lf 1004384090159480844))) (node (node (node (lf 11476885643) (lf 882795693293994020) (lf 11476885643) (lf 11476885643)) (node (lf 138001260109995) (lf 7305739392490930634764) (lf 138001260109995) (lf 138001260109995)) (lf 15503777959) (lf 3285391)) (node (node (lf 712727) (lf 882810542673657912) (lf 712727) (lf 712727)) (node (lf 1622212) (lf 8117459186528457113620) (lf 1622212) (lf 1622212)) (lf 13724936103172250681444) (lf 138548935098396)) (node (node (lf 1319067) (lf 1098989372571549770) (lf 1319067) (lf 1319067)) (node (lf 12470512453668972421138) (lf 9002812842170206535722) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 16980599005) (lf 138553095848026)) (node (node (lf 131403384971431) (lf 1098971775351734280) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956382669815962) (lf 8117513256112264724548) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178789) (lf 891789698409218060)))) (node (node (node (node (lf 1204359) (lf 1099000914021089292) (lf 1204359) (lf 1204359)) (node (lf 133602945163411) (lf 108858631045128) (lf 133602945163411) (lf 133602945163411)) (lf 1135028616763637916) (lf 3424567)) (node (node (lf 918820095555379332) (lf 1098968476817285156) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 105565801365660) (lf 945832894541742092) (lf 105565801365660) (lf 105565801365660)) (lf 16980517093) (lf 3539327)) (node (node (lf 10537361547) (lf 990896933999181884) (lf 10537361547) (lf 10537361547)) (node (lf 1053962173398212746) (lf 8117333094534983532580) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16577781943) (lf 138552156323916)) (node (node (lf 10805813393) (lf 122610311299164) (lf 10805813393) (lf 10805813393)) (node (lf 6241853461) (lf 9002839868166017318962) (lf 6241853461) (lf 6241853461)) (lf 2105567) (lf 105015306240008))) (node (node (node (lf 13221601413) (lf 909832138022010900) (lf 13221601413) (lf 13221601413)) (node (lf 135801968418967) (lf 7231790286609372577804) (lf 135801968418967) (lf 135801968418967)) (lf 1990885) (lf 3195205)) (node (node (lf 10805715085) (lf 105014501376038) (lf 10805715085) (lf 10805715085)) (node (lf 96718788228421268288241696) (lf 7748380189865518874644) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16040943791) (lf 7896125277042280857616)) (node (node (lf 86322065875085) (lf 990899682979577924) (lf 86322065875085) (lf 86322065875085)) (node (lf 121509793849485) (lf 882795693897973796) (lf 121509793849485) (lf 121509793849485)) (lf 136905641107641) (lf 9298077849736501100602)) (node (node (lf 12416508069) (lf 76972793364488) (lf 12416508069) (lf 12416508069)) (node (lf 119311441649815) (lf 9002893914660080746552) (lf 119311441649815) (lf 119311441649815)) (lf 8657969217) (lf 118753631862792))) (node (node (node (lf 891803995751956615) (lf 1099000914557960212) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1531963) (lf 7969741114352389636108) (lf 1531963) (lf 1531963)) (lf 16443547813) (lf 3293521)) (node (node (lf 7748434236364146507923) (lf 1004423674591936554) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1468229559387742214) (lf 7231970434992514236436) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 16846332147) (lf 7527109337371195686940)) (node (node (lf 8117414157133615939732) (lf 1004423676470984774) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1071978770998018190) (lf 9002776811174164250662) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16980598971) (lf 138552156323916)) (node (node (lf 4093943821) (lf 891802890870751240) (lf 4093943821) (lf 4093943821)) (node (lf 51133398278219) (lf 8117450201319434911804) (lf 51133398278219) (lf 51133398278219)) (lf 3211529) (lf 860278797688422412))) (node (node (node (lf 1155085) (lf 1004411579561197604) (lf 1155085) (lf 1155085)) (node (lf 9224227824150620029082) (lf 828739304229896204) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1621361844068098150) (lf 3375481)) (node (node (lf 12282159239) (lf 945860937456959544) (lf 12282159239) (lf 12282159239)) (node (lf 12175328519692063703115) (lf 9002920916466635718676) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 1135043461982863588) (lf 112161863598126)) (node (node (lf 1826977) (lf 990907373118521426) (lf 1826977) (lf 1826977)) (node (lf 119861130453138) (lf 828755796904312874) (lf 119861130453138) (lf 119861130453138)) (lf 17249050845) (lf 9298276037806919712880)) (node (node (lf 1433745) (lf 891813885987192840) (lf 1433745) (lf 1433745)) (node (lf 6241869853) (lf 9003002007648207601732) (lf 6241869853) (lf 6241869853)) (lf 3326245) (lf 1004413776973873164)))) (node (node (node (node (lf 872488965) (lf 860278798225293332) (lf 872488965) (lf 872488965)) (node (lf 133053390676114) (lf 111057654333448) (lf 133053390676114) (lf 133053390676114)) (lf 778327) (lf 3359035)) (node (node (lf 9731956871) (lf 1004406082137194534) (lf 9731956871) (lf 9731956871)) (node (lf 138551150198940) (lf 1098955282677825548) (lf 138551150198940) (lf 138551150198940)) (lf 1135039063198040268) (lf 8043483056850111528976)) (node (node (lf 14698111123) (lf 1098983325056270396) (lf 14698111123) (lf 14698111123)) (node (lf 5167996941) (lf 6936804524210208047140) (lf 5167996941) (lf 5167996941)) (lf 66528306077785) (lf 138552827412566)) (node (node (lf 1351717) (lf 134153237332072) (lf 1351717) (lf 1351717)) (node (lf 7852499013) (lf 7231970454783723536440) (lf 7852499013) (lf 7852499013)) (lf 2056415) (lf 103360468844552))) (node (node (node (lf 882795696851353733) (lf 945837291984273428) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 9076653869361651826838) (lf 6125057699778824273932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 133056612319460) (lf 3162439)) (node (node (lf 5570207763) (lf 860288695306485802) (lf 5570207763) (lf 5570207763)) (node (lf 141300197728441) (lf 9002776801278559600660) (lf 141300197728441) (lf 141300197728441)) (lf 8855513644349823500462) (lf 8043708236831480463376)) (node (node (lf 121508719730843) (lf 107759119622212) (lf 121508719730843) (lf 121508719730843)) (node (lf 13758931085) (lf 8117477209723059650596) (lf 13758931085) (lf 13758931085)) (lf 9445854497302812229816) (lf 112163071557696)) (node (node (lf 1400875) (lf 828743699054886920) (lf 1400875) (lf 1400875)) (node (lf 8191327264458147414166) (lf 7969903268128231079992) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17249018097) (lf 12818645000))) (node (node (node (lf 5033271307) (lf 765702102982148132) (lf 5033271307) (lf 5033271307)) (node (lf 94905178124558541550665754) (lf 7748398199865981878284) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7986815079) (lf 3490139)) (node (node (lf 237589) (lf 860288695843356722) (lf 237589) (lf 237589)) (node (lf 15503909063) (lf 7969840197942238478356) (lf 15503909063) (lf 15503909063)) (lf 16577880243) (lf 7600977378459460927516)) (node (node (lf 270363) (lf 945866978798223434) (lf 270363) (lf 270363)) (node (lf 7583948817) (lf 7231970444888118886438) (lf 7583948817) (lf 7583948817)) (lf 16846250171) (lf 131955220676686)) (node (node (lf 11142328850567594852366) (lf 990882084149297160) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 138003542139083) (lf 9002920938456868274236) (lf 138003542139083) (lf 138003542139083)) (lf 3244301) (lf 765688908842614796))) (node (node (node (lf 81000833945388945089052676) (lf 945860936114782244) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4362575931) (lf 8117414146134136815628) (lf 4362575931) (lf 4362575931)) (lf 1958123) (lf 3506553)) (node (node (lf 5972877333) (lf 990896933730746424) (lf 5972877333) (lf 5972877333)) (node (lf 12175328519692063694858) (lf 9002956945263654748180) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 138555110105316) (lf 105565330604086)) (node (node (lf 1826971) (lf 1098993770618060882) (lf 1826971) (lf 1826971)) (node (lf 6241853523) (lf 846770195413827626) (lf 6241853523) (lf 6241853523)) (lf 16980549821) (lf 76972189384712)) (node (node (lf 1581201) (lf 990893079265738760) (lf 1581201) (lf 1581201)) (node (lf 8389369933) (lf 9002983996548232970314) (lf 8389369933) (lf 8389369933)) (lf 3326247) (lf 972882532268441612))))) (node (node (node (node (node (lf 90119) (lf 1004423672578670604) (lf 90119) (lf 90119)) (node (lf 63225878470707) (lf 990895278289027080) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733389981) (lf 990907373722501202) (lf 121510733389981) (lf 121510733389981)) (lf 3359023)) (node (node (lf 112709673787525) (lf 1004421475165995044) (lf 112709673787525) (lf 112709673787525)) (node (lf 68723570860061) (lf 8117450174931155845132) (lf 68723570860061) (lf 68723570860061)) (lf 16040943787) (lf 3391869)) (node (node (lf 3825475593) (lf 1098979471933562936) (lf 3825475593) (lf 3825475593)) (node (lf 129207314800843) (lf 1098959680724336660) (lf 129207314800843) (lf 129207314800843)) (lf 16712130803) (lf 1523770)) (node (node (lf 1826959) (lf 1004423677678944344) (lf 1826959) (lf 1826959)) (node (lf 7852499027) (lf 9002902914162754109482) (lf 7852499027) (lf 7852499027)) (lf 1056863) (lf 105014366601224))) (node (node (node (lf 2483134469) (lf 860288693830090772) (lf 2483134469) (lf 2483134469)) (node (lf 93696104730989123407757334) (lf 1098993765584617480) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 843877) (lf 3408193)) (node (node (lf 13892968591) (lf 1004413778718703654) (lf 13892968591) (lf 13892968591)) (node (lf 516143) (lf 7748371182666264117268) (lf 516143) (lf 516143)) (lf 138554573095116) (lf 7084369458605781860368)) (node (node (lf 1286173) (lf 1004413780731969604) (lf 1286173) (lf 1286173)) (node (lf 5167947789) (lf 7231970443788607258660) (lf 5167947789) (lf 5167947789)) (lf 113643749955258445950812216) (lf 7084387493895012302902)) (node (node (lf 1324114369164140550) (lf 765688905285599240) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 48934106587207) (lf 8117414170323392626744) (lf 48934106587207) (lf 48934106587207)) (lf 1958111) (lf 108858027065352))) (node (node (node (lf 4764803079) (lf 990873288258060308) (lf 4764803079) (lf 4764803079)) (node (lf 8120705081) (lf 7969732107153134878732) (lf 8120705081) (lf 8120705081)) (lf 7852564549) (lf 3162443)) (node (node (lf 12013707411) (lf 1004410480452206634) (lf 12013707411) (lf 12013707411)) (node (lf 1459221259950268420) (lf 7305739396888977145876) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 2105585) (lf 136349106503696)) (node (node (lf 121508719763613) (lf 909835982755938374) (lf 121508719763613) (lf 121508719763613)) (node (lf 5302214671) (lf 972867686445547556) (lf 5302214671) (lf 5302214671)) (lf 8389615707) (lf 131954281152576)) (node (node (lf 128655344124075) (lf 945837291111350280) (lf 128655344124075) (lf 128655344124075)) (node (lf 8120901719) (lf 9002956965054864048184) (lf 8120901719) (lf 8120901719)) (lf 3187075) (lf 134155384815624))) (node (node (node (lf 13624254603) (lf 860290893927120932) (lf 13624254603) (lf 13624254603)) (node (lf 103916399583387) (lf 9002812825677532119052) (lf 103916399583387) (lf 103916399583387)) (lf 16040911015) (lf 3211625)) (node (node (lf 85771907383428) (lf 1004423675128807474) (lf 85771907383428) (lf 85771907383428)) (node (lf 14564253893) (lf 8117450179329202356244) (lf 14564253893) (lf 14564253893)) (lf 2007157) (lf 119857237147676)) (node (node (lf 778267) (lf 1004423676739420234) (lf 778267) (lf 778267)) (node (lf 184725470281744) (lf 7969903258232626429990) (lf 184725470281744) (lf 184725470281744)) (lf 114852675792889672658288700) (lf 136353804124246)) (node (node (lf 11745419407) (lf 828755793682972680) (lf 11745419407) (lf 11745419407)) (node (lf 8191345281055680184474) (lf 9003002003250161090620) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3522845) (lf 882782499154460684)))) (node (node (node (node (lf 1138821) (lf 1098955282677489676) (lf 1138821) (lf 1138821)) (node (lf 1378164162030886930) (lf 1098986069003108360) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 121510666272924) (lf 9003002018643323879512) (lf 121510666272924) (lf 121510666272924)) (lf 3162419)) (node (node (lf 918813498284261508) (lf 105014367158308) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 139101174472891) (lf 8117477196528920117260) (lf 139101174472891) (lf 139101174472891)) (lf 16980517099) (lf 3383707)) (node (node (lf 6107144219) (lf 909832140706365500) (lf 6107144219) (lf 6107144219)) (node (lf 981897982156300426) (lf 7231889378995314442276) (lf 981897982156300426) (lf 981897982156300426)) (lf 16577880279) (lf 138551351017536)) (node (node (lf 4362346525) (lf 1099000919121363032) (lf 4362346525) (lf 4362346525)) (node (lf 7852417045) (lf 9002983978956046925866) (lf 7852417045) (lf 7852417045)) (lf 2105595) (lf 122606686879752))) (node (node (node (lf 4630814725) (lf 1004410478975811604) (lf 4630814725) (lf 4630814725)) (node (lf 101717107859607) (lf 6051198665889813790732) (lf 101717107859607) (lf 101717107859607)) (lf 1594336947366314084) (lf 3522881)) (node (node (lf 1140957193) (lf 1004421475300212774) (lf 1140957193) (lf 1140957193)) (node (lf 1564847) (lf 6936723450620822208532) (lf 1564847) (lf 1564847)) (lf 16175194343) (lf 9150449830861283524624)) (node (node (lf 51131384569869) (lf 972885284470063172) (lf 51131384569869) (lf 51131384569869)) (node (lf 13758980293) (lf 9002857874867945439268) (lf 13758980293) (lf 13758980293)) (lf 136905775325369) (lf 7527136375461634375738)) (node (node (lf 127005875298439) (lf 909804095508938760) (lf 127005875298439) (lf 127005875298439)) (node (lf 135804250415315) (lf 7748515317645549535288) (lf 135804250415315) (lf 135804250415315)) (lf 8658067521) (lf 122609103093768))) (node (node (node (lf 11208417415) (lf 122605479460884) (lf 11208417415) (lf 11208417415)) (node (lf 16711622839) (lf 6272640659568023879692) (lf 16711622839) (lf 16711622839)) (lf 1876165) (lf 3178833)) (node (node (lf 12013756563) (lf 1004418177033715754) (lf 12013756563) (lf 12013756563)) (node (lf 1630279) (lf 8117396136133673811988) (lf 1630279) (lf 1630279)) (lf 7986896947) (lf 105563585773596)) (node (node (lf 121508719730829) (lf 1004418178912763974) (lf 121508719730829) (lf 121508719730829)) (node (lf 1071978770998051014) (lf 1098968476817358884) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16980599027) (lf 119860458373196)) (node (node (lf 4093992997) (lf 765702099425329160) (lf 4093992997) (lf 4093992997)) (node (lf 16711885015) (lf 990893080071340088) (lf 16711885015) (lf 16711885015)) (lf 3318163) (lf 860277698176778252))) (node (node (node (lf 13624369291) (lf 1004410480049553444) (lf 13624369291) (lf 13624369291)) (node (lf 138001260109979) (lf 7453313345080875483148) (lf 138001260109979) (lf 138001260109979)) (lf 1108016365720617126) (lf 3482023)) (node (node (lf 5838921751) (lf 1004410481391730744) (lf 5838921751) (lf 5838921751)) (node (lf 1769670) (lf 9002902902068126203924) (lf 1769670) (lf 1769670)) (lf 139104933028083) (lf 112161863598126)) (node (node (lf 1319063) (lf 1098989367538212938) (lf 1319063) (lf 1319063)) (node (lf 133605361377491) (lf 6936804527508742930474) (lf 133605361377491) (lf 133605361377491)) (lf 16980598973) (lf 136355548954736)) (node (node (lf 131403384971407) (lf 990889780730806280) (lf 131403384971407) (lf 131403384971407)) (node (lf 1810525) (lf 945863680867319876) (lf 1810525) (lf 1810525)) (lf 3195173) (lf 1004411577950584844)))) (node (node (node (node (lf 1204363) (lf 860277698713649172) (lf 1204363) (lf 1204363)) (node (lf 102266796662930) (lf 1098987168514752520) (lf 102266796662930) (lf 102266796662930)) (lf 138553297830044) (lf 3473719)) (node (node (lf 3154255887) (lf 1099000915631702052) (lf 3154255887) (lf 3154255887)) (node (lf 138551351550138) (lf 9002956940865608237068) (lf 138551351550138) (lf 138551351550138)) (lf 16175112397) (lf 85771570872336)) (node (node (lf 12550643867) (lf 1004423675799896124) (lf 12550643867) (lf 12550643867)) (node (lf 1679437) (lf 765702103586127908) (lf 1679437) (lf 1679437)) (lf 16577650871) (lf 119860592590926)) (node (node (lf 12953329821) (lf 1098999268176199772) (lf 12953329821) (lf 12953329821)) (node (lf 7852466245) (lf 9002857882564526833714) (lf 7852466245) (lf 7852466245)) (lf 2105535) (lf 105015708942344))) (node (node (node (lf 11074183301) (lf 909808494965243924) (lf 11074183301) (lf 11074183301)) (node (lf 135801968320663) (lf 7748299120674179547148) (lf 135801968320663) (lf 135801968320663)) (lf 1925351) (lf 3227973)) (node (node (lf 87970662170764) (lf 1098983323579875366) (lf 87970662170764) (lf 87970662170764)) (node (lf 11806492703664705601568) (lf 9002758786880050085908) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16040911055) (lf 8043699229632225706000)) (node (node (lf 103914386186389) (lf 990899676537126980) (lf 103914386186389) (lf 103914386186389)) (node (lf 13758980237) (lf 9002893903664964468772) (lf 13758980237) (lf 13758980237)) (lf 141303956054201) (lf 113262180548666)) (node (node (lf 1515687) (lf 1098955282677071880) (lf 1515687) (lf 1515687)) (node (lf 135804116164807) (lf 7748524324844804292664) (lf 135804116164807) (lf 135804116164807)) (lf 17249050873) (lf 122610042732552))) (node (node (node (lf 1188959098322862084) (lf 860278799299035172) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 33539064487979) (lf 9002758782482003574796) (lf 33539064487979) (lf 33539064487979)) (lf 15369543845) (lf 3342673)) (node (node (lf 1220629) (lf 105014769811498) (lf 1220629) (lf 1220629)) (node (lf 14430101703) (lf 7305757411287486660628) (lf 14430101703) (lf 14430101703)) (lf 16443662547) (lf 102265050841116)) (node (node (lf 8117414157133615939724) (lf 122608834904134) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8781650092016033906830) (lf 9002812839971183280166) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16846315739) (lf 8043744299713359953998)) (node (node (lf 164930771042316) (lf 909817289648668680) (lf 164930771042316) (lf 164930771042316)) (node (lf 104576584825608357357895706) (lf 882808888037507132) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3227913) (lf 747674510333100044))) (node (node (node (lf 1946296333) (lf 909832139095752740) (lf 1946296333) (lf 1946296333)) (node (lf 9224227824150619963546) (lf 9002839847275296391180) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1621361844068098148) (lf 3408249)) (node (node (lf 14429642887) (lf 1004418177973239864) (lf 14429642887) (lf 14429642887)) (node (lf 12175256455500821782538) (lf 7969939277134040809492) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 138555110105330) (lf 8043744282121173909550)) (node (node (lf 1269911) (lf 1004423677276291154) (lf 1269911) (lf 1269911)) (node (lf 133055269986450) (lf 9002839863767970807850) (lf 133055269986450) (lf 133055269986450)) (lf 17249050813) (lf 105012756471820)) (node (node (lf 1974447) (lf 909828284765110280) (lf 1974447) (lf 1974447)) (node (lf 68725718605901) (lf 1098986069003403332) (lf 68725718605901) (lf 68725718605901)) (lf 3162407) (lf 945860934504169484)))) (node (node (node (node (lf 1409359877) (lf 1004393986301149204) (lf 1409359877) (lf 1409359877)) (node (lf 1089973376620322962) (lf 1098989367538040840) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 778319) (lf 3391803)) (node (node (lf 11745239183) (lf 882810541465698342) (lf 11745239183) (lf 11745239183)) (node (lf 138551351550108) (lf 6789140490831622602772) (lf 138551351550108) (lf 138551351550108)) (lf 138554573144292) (lf 85771570872336)) (node (node (lf 12550627467) (lf 1099000917242314812) (lf 12550627467) (lf 12550627467)) (node (lf 51132458688581) (lf 7453313358275015016484) (lf 51132458688581) (lf 51132458688581)) (lf 66528306077753) (lf 1785946)) (node (node (lf 160535408844804) (lf 134148204068959) (lf 160535408844804) (lf 160535408844804)) (node (lf 6241689621) (lf 7305757431078695960632) (lf 6241689621) (lf 6241689621)) (lf 2056383) (lf 107764957872136))) (node (node (node (lf 1105927) (lf 1004418175557320724) (lf 1105927) (lf 1105927)) (node (lf 9076653868811560468630) (lf 6789140486433576091660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1876069) (lf 3211591)) (node (node (lf 3422773267) (lf 860290894329774122) (lf 3422773267) (lf 3422773267)) (node (lf 12953526433) (lf 7231925398996240449556) (lf 12953526433) (lf 12953526433)) (lf 1974385) (lf 113259361976336)) (node (node (lf 88521223348365) (lf 122608700686404) (lf 88521223348365) (lf 88521223348365)) (node (lf 14832738445) (lf 9002920925262728740900) (lf 14832738445) (lf 14832738445)) (lf 1121531563521802424) (lf 9298077853035035983936)) (node (node (lf 3959808043) (lf 846758097832804360) (lf 3959808043) (lf 3959808043)) (node (lf 9076798002144061571222) (lf 8117477220718175928376) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17249018049) (lf 6980100104))) (node (node (node (lf 5033517067) (lf 1004396186398179364) (lf 5033517067) (lf 5033517067)) (node (lf 94905178124558541550600218) (lf 7969759128750899150860) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7047274567) (lf 3318163)) (node (node (lf 85771907383428) (lf 860290894866645042) (lf 85771907383428) (lf 85771907383428)) (node (lf 14430036103) (lf 8117414150532183326740) (lf 14430036103) (lf 14430036103)) (lf 16846315731) (lf 7896125283639350624284)) (node (node (lf 270351) (lf 1004418179181199434) (lf 270351) (lf 270351)) (node (lf 7583932433) (lf 7969840207837843128358) (lf 7583932433) (lf 7583932433)) (lf 16846119099) (lf 136353267253326)) (node (node (lf 11142328850567594819598) (lf 90166933094408) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510733373595) (lf 8117513251714218213436) (lf 121510733373595) (lf 121510733373595)) (lf 3326221) (lf 860285394758287372))) (node (node (node (lf 86321394720907) (lf 945846088077295652) (lf 86321394720907) (lf 86321394720907)) (node (lf 35738222026781) (lf 846753702739410956) (lf 35738222026781) (lf 35738222026781)) (lf 2056427) (lf 3539321)) (node (node (lf 3825393673) (lf 1004423675531460664) (lf 3825393673) (lf 3825393673)) (node (lf 120410416455883) (lf 8117540251321749930004) (lf 120410416455883) (lf 120410416455883)) (lf 2023543) (lf 112162400469046)) (node (node (lf 1237135) (lf 1098993765584724050) (lf 1237135) (lf 1237135)) (node (lf 5973368901) (lf 9002857878166480322602) (lf 5973368901) (lf 5973368901)) (lf 139104664395965) (lf 122604941836296)) (node (node (lf 1974465) (lf 101162049536008) (lf 1974465) (lf 1974465)) (node (lf 6241755165) (lf 1098989367538286666) (lf 6241755165) (lf 6241755165)) (lf 3375405) (lf 972854491702034444))))) (node (node (node (node (node (lf 155655) (lf 105012756545548) (lf 155655) (lf 155655)) (node (lf 1378133375436873746) (lf 1098981670956531720) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 139103053766813) (lf 9003002015344788996178) (lf 139103053766813) (lf 139103053766813)) (lf 3408175)) (node (node (lf 112710479126669) (lf 990896932388569124) (lf 112710479126669) (lf 112710479126669)) (node (lf 4362575901) (lf 9002893890470824935436) (lf 4362575901) (lf 4362575901)) (lf 16846250187) (lf 3416479)) (node (node (lf 5973155849) (lf 882810542942093372) (lf 5973155849) (lf 5973155849)) (node (lf 120410416439435) (lf 6272640672762163413028) (lf 120410416439435) (lf 120410416439435)) (lf 16712130791) (lf 112163071557696)) (node (node (lf 8191210140627507527822) (lf 118754235899992) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6241804309) (lf 8117477213021594533930) (lf 6241804309) (lf 6241804309)) (lf 1007711) (lf 90166329114632))) (node (node (node (lf 4630618117) (lf 860290892853379092) (lf 4630618117) (lf 4630618117)) (node (lf 101717107957927) (lf 120953259130888) (lf 101717107957927) (lf 101717107957927)) (lf 876647) (lf 3440961)) (node (node (lf 7600842263877932630150) (lf 945860936248999974) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1581247) (lf 8117306064141126238228) (lf 1581247) (lf 1581247)) (lf 7584210991) (lf 9150404794865009737744)) (node (node (lf 51129237069845) (lf 945863686705791044) (lf 51129237069845) (lf 51129237069845)) (node (lf 6241755149) (lf 7969840206738331500580) (lf 6241755149) (lf 6241755149)) (lf 113643749955258445145505848) (lf 9297996782744185028662)) (node (node (lf 12282355879) (lf 828739301008310280) (lf 12282355879) (lf 12282355879)) (node (lf 103367511432038939215151126) (lf 846777891995222072) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1958079) (lf 122608834625544))) (node (node (node (lf 4765048839) (lf 1004423673115541524) (lf 4765048839) (lf 4765048839)) (node (lf 1405189058732695606) (lf 8117306059743079727116) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 7852564517) (lf 3195211)) (node (node (lf 14161191059) (lf 891817740988891178) (lf 14161191059) (lf 14161191059)) (node (lf 15369609413) (lf 7453313349478921994260) (lf 15369609413) (lf 15369609413)) (lf 1990771) (lf 138548129792016)) (node (node (lf 103914386137229) (lf 1004413780866187334) (lf 103914386137229) (lf 103914386137229)) (node (lf 131405532717255) (lf 9002983975657512042532) (lf 131405532717255) (lf 131405532717255)) (lf 8389615675) (lf 138551351017536)) (node (node (lf 128654538793098) (lf 990873288056143880) (lf 128654538793098) (lf 128654538793098)) (node (lf 729175) (lf 8117540271112959230008) (lf 729175) (lf 729175)) (lf 3195139) (lf 860268902083624972))) (node (node (node (lf 11476787339) (lf 1004406082002976804) (lf 11476787339) (lf 11476787339)) (node (lf 138001394393259) (lf 6936804511016068513804) (lf 138001394393259) (lf 138001394393259)) (lf 16577781959) (lf 3309929)) (node (node (lf 10470203524) (lf 1098983324385181746) (lf 10470203524) (lf 10470203524)) (node (lf 14497136836) (lf 882786897804951572) (lf 14497136836) (lf 14497136836)) (lf 8389599349) (lf 131951865233436)) (node (node (lf 516111) (lf 111057654505546) (lf 516111) (lf 516111)) (node (lf 1728595) (lf 9002956955159259398182) (lf 1728595) (lf 1728595)) (lf 14020102025499227422780) (lf 138552827412566)) (node (node (lf 16040452263) (lf 846770192460890120) (lf 16040452263) (lf 16040452263)) (node (lf 9224371956933029675162) (lf 1098981670956892220) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3490079) (lf 1004410478438940684)))) (node (node (node (node (lf 1204357) (lf 1098983321835044876) (lf 1204357) (lf 1204357)) (node (lf 102816619585683) (lf 909835981346619400) (lf 102816619585683) (lf 102816619585683)) (node (lf 138553297944732) (lf 1098999263142936668) (lf 138553297944732) (lf 138553297944732)) (lf 3326259)) (node (node (lf 918820095555379338) (lf 122606553202724) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 139100906021021) (lf 9002920912068589207564) (lf 139100906021021) (lf 139100906021021)) (lf 16175161549) (lf 3441023)) (node (node (lf 6107389979) (lf 945860937725395004) (lf 6107389979) (lf 6107389979)) (node (lf 1053955576194228362) (lf 7748398213060121411620) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 16577880247) (lf 117661435084876)) (node (node (lf 532513) (lf 120959097700444) (lf 532513) (lf 532513)) (node (lf 6241853509) (lf 990885383489945642) (lf 6241853509) (lf 6241853509)) (lf 2105591) (lf 105014769303560))) (node (node (node (lf 10000375941) (lf 891794096455729172) (lf 10000375941) (lf 10000375941)) (node (lf 135802102669463) (lf 6789068428839538032652) (lf 135802102669463) (lf 135802102669463)) (lf 1892581) (lf 3547567)) (node (node (lf 2214731785) (lf 990896932522786854) (lf 2214731785) (lf 2214731785)) (node (lf 1581121) (lf 7231871355800711905300) (lf 1581121) (lf 1581121)) (lf 16175194319) (lf 9298023783451228373008)) (node (node (lf 85837127663781805736280084) (lf 972885278027612228) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 112713566560397) (lf 7748515306650433257508) (lf 112713566560397) (lf 112713566560397)) (lf 141303956283609) (lf 105565599039546)) (node (node (lf 1035927981531652230) (lf 972854491231649800) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119311441748119) (lf 7969876246530466807864) (lf 119311441748119) (lf 119311441748119)) (lf 8658034801) (lf 115455096930312))) (node (node (node (lf 13355901063) (lf 1098983322371915796) (lf 13355901063) (lf 13355901063)) (node (lf 16711688377) (lf 6789149493632830849036) (lf 16711688377) (lf 16711688377)) (lf 1876133) (lf 3211601)) (node (node (lf 14161240211) (lf 990896932791222314) (lf 14161240211) (lf 14161240211)) (node (lf 1468229559387799623) (lf 828743702276407316) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 8255332403) (lf 1277980)) (node (node (lf 6936696433977169445004) (lf 1004421477447696454) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 999912930287337614) (lf 6789167522324991524902) (lf 999912930287337614) (lf 999912930287337614)) (lf 16980599019) (lf 131955086458956)) (node (node (lf 2885984269) (lf 828752495148040200) (lf 2885984269) (lf 2885984269)) (node (lf 16644776150) (lf 9003002001051137835064) (lf 16644776150) (lf 16644776150)) (lf 3350935) (lf 738667311078342668))) (node (node (node (lf 13624500363) (lf 891817740586237988) (lf 13624500363) (lf 13624500363)) (node (lf 7010609527555859234970) (lf 7748461250260765179916) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1621357445551800420) (lf 3277173)) (node (node (lf 12282159251) (lf 891817741928415288) (lf 12282159251) (lf 12282159251)) (node (lf 1769668) (lf 7748542319452104507412) (lf 1769668) (lf 1769668)) (lf 139104933028069) (lf 1425454)) (node (node (lf 1319055) (lf 1099000918181838922) (lf 1319055) (lf 1319055)) (node (lf 133605092909203) (lf 7231952432688632627242) (lf 133605092909203) (lf 133605092909203)) (lf 17249050869) (lf 138554572243056)) (node (node (lf 8781505959233624260750) (lf 1098976173398310920) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241869901) (lf 9002956971651933814852) (lf 6241869901) (lf 6241869901)) (lf 3260709) (lf 909832137485139980)))) (node (node (node (node (lf 80273610948740) (lf 738671709124853780) (lf 80273610948740) (lf 80273610948740)) (node (lf 133053390700723) (lf 945866977925742600) (lf 133053390700723) (lf 133053390700723)) (lf 1826911) (lf 3522871)) (node (node (lf 5301985295) (lf 1004403883113906214) (lf 5301985295) (lf 5301985295)) (node (lf 1135012671898730652) (lf 9002983962463372509196) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 16980517069) (lf 7600761199080276983824)) (node (node (lf 14698127515) (lf 105015977771068) (lf 14698127515) (lf 14698127515)) (node (lf 5167996997) (lf 9002776810074652622884) (lf 5167996997) (lf 5167996997)) (lf 9150697582724241866934) (lf 1687630)) (node (node (lf 12953329809) (lf 1098999263142862940) (lf 12953329809) (lf 12953329809)) (node (lf 5973254165) (lf 9002893911361545863218) (lf 5973254165) (lf 5973254165)) (lf 2056439) (lf 122607894986760))) (node (node (node (lf 13221666949) (lf 1004413777510744084) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651925158) (lf 8117234002149041668108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1990887) (lf 3293509)) (node (node (lf 1204243) (lf 1098969576328912934) (lf 1204243) (lf 1204243)) (node (lf 11806492703664705568800) (lf 6789167512429386874900) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16040911023) (lf 112159850332176)) (node (node (lf 103914386186381) (lf 1004423676336767044) (lf 103914386186381) (lf 103914386186381)) (node (lf 14832738501) (lf 8117459195324550135844) (lf 14832738501) (lf 14832738501)) (lf 1153058410315284696) (lf 117660227125306)) (node (node (lf 1515685) (lf 738671705165299720) (lf 1515685) (lf 1515685)) (node (lf 135804116066455) (lf 8117459206319666413624) (lf 135804116066455) (lf 135804116066455)) (lf 17249050865) (lf 120952655151112))) (node (node (node (lf 1138699) (lf 1004393987374891044) (lf 1138699) (lf 1138699)) (node (lf 32439015923739) (lf 6789167508031340363788) (lf 32439015923739) (lf 32439015923739)) (lf 1892455) (lf 3162451)) (node (node (lf 172051) (lf 122606955855914) (lf 172051) (lf 172051)) (node (lf 15503843527) (lf 7453331363877431509012) (lf 15503843527) (lf 15503843527)) (lf 16443662515) (lf 7527136358968959959068)) (node (node (lf 8117414155484147122316) (lf 1098987168514957382) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7583948877) (lf 6936804525309719674918) (lf 7583948877) (lf 7583948877)) (lf 16846315707) (lf 117661569302606)) (node (node (lf 1433647) (lf 945846087204503560) (lf 1433647) (lf 1433647)) (node (lf 121510733439179) (lf 9002893916859104002108) (lf 121510733439179) (lf 121510733439179)) (lf 3293449) (lf 1004393985764278284))) (node (node (node (lf 5167521805) (lf 909817291058266148) (lf 5167521805) (lf 5167521805)) (node (lf 9224227823600260169882) (lf 7231970430594467725324) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1925227) (lf 3424633)) (node (node (lf 14429905047) (lf 972882535221231672) (lf 14429905047) (lf 14429905047)) (node (lf 12175328513094859710474) (lf 8117513229723985657876) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 136355885498596) (lf 138550143057966)) (node (node (lf 1269903) (lf 115455701016658) (lf 1269903) (lf 1269903)) (node (lf 133055538421906) (lf 7969840210036866383914) (lf 133055538421906) (lf 133055538421906)) (lf 141304224522429) (lf 107764958093380)) (node (node (lf 12953444497) (lf 945857082320945160) (lf 12953444497) (lf 12953444497)) (node (lf 51133398229021) (lf 945866979402203210) (lf 51133398229021) (lf 51133398229021)) (lf 3211559) (lf 945832893937762316)))) (node (node (node (node (lf 2483101701) (lf 860280997248581652) (lf 2483101701) (lf 2483101701)) (node (lf 1499191) (lf 972892974139195400) (lf 1499191) (lf 1499191)) (lf 1827035) (lf 3522875)) (node (node (lf 13892722831) (lf 882796792805621798) (lf 13892722831) (lf 13892722831)) (node (lf 532543) (lf 6936714443421567451156) (lf 532543) (lf 532543)) (lf 131957100675276) (lf 105562780467216)) (node (node (lf 14698111115) (lf 891820484734795844) (lf 14698111115) (lf 14698111115)) (node (lf 42336231399437) (lf 7969822192339821985828) (lf 42336231399437) (lf 42336231399437)) (lf 66528305946681) (lf 1966192)) (node (node (lf 15302172804) (lf 134155384815720) (lf 15302172804) (lf 15302172804)) (node (lf 7852498965) (lf 7453331383668640809016) (lf 7852498965) (lf 7852498965)) (lf 2023663) (lf 107758515421192))) (node (node (node (lf 1006706695) (lf 972882532805312532) (lf 1006706695) (lf 1006706695)) (node (lf 1515577) (lf 6936714439023520940044) (lf 1515577) (lf 1515577)) (lf 7852597349) (lf 3227975)) (node (node (lf 5570453523) (lf 1004406082405629994) (lf 5570453523) (lf 5570453523)) (node (lf 17248559289) (lf 9002812830075578630164) (lf 17248559289) (lf 17248559289)) (lf 7584211049) (lf 117657408552976)) (node (node (lf 103914654638229) (lf 1098986074036666436) (lf 103914654638229) (lf 103914654638229)) (node (lf 990904631520952460) (lf 8117513238520078680100) (lf 990904631520952460) (lf 990904631520952460)) (lf 1153058410315055288) (lf 113262583201856)) (node (node (lf 3154468875) (lf 882786895388639240) (lf 3154468875) (lf 3154468875)) (node (lf 9076798002144061472918) (lf 9002920936257845018680) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17248952513) (lf 14966128648))) (node (node (node (lf 9597722763) (lf 860285396368900132) (lf 9597722763) (lf 9597722763)) (node (lf 103916399648939) (lf 8117333081340843999244) (lf 103916399648939) (lf 103916399648939)) (lf 7047274535) (lf 3514795)) (node (node (lf 85771907383428) (lf 882810542271004722) (lf 85771907383428) (lf 85771907383428)) (node (lf 15503777927) (lf 846758100785922068) (lf 15503777927) (lf 15503777927)) (lf 16846315699) (lf 112160655638556)) (node (node (lf 778273) (lf 972888576562495562) (lf 778273) (lf 778273)) (node (lf 184725470298188) (lf 9002857875967457067046) (lf 184725470298188) (lf 184725470298188)) (lf 9298289549712696230074) (lf 138552290541646)) (node (node (lf 11745452199) (lf 1098968476816801800) (lf 11745452199) (lf 11745452199)) (node (lf 138003407855819) (lf 8117540273311982485564) (lf 138003407855819) (lf 138003407855819)) (lf 3424537) (lf 860288693293219852))) (node (node (node (lf 112709673787531) (lf 1004418176631062564) (lf 112709673787531) (lf 112709673787531)) (node (lf 68723839311931) (lf 9002857861673805905932) (lf 68723839311931) (lf 68723839311931)) (lf 1925323) (lf 3187075)) (node (node (lf 3825377289) (lf 105015709335608) (lf 3825377289) (lf 3825377289)) (node (lf 129206509478091) (lf 972858890352525332) (lf 129206509478091) (lf 129206509478091)) (lf 8121147479) (lf 1490998)) (node (node (lf 1564823) (lf 1099000918718709842) (lf 1564823) (lf 1564823)) (node (lf 7852466259) (lf 8117450191423830261802) (lf 7852466259) (lf 7852466259)) (lf 16980353213) (lf 105013292728328)) (node (node (lf 1974417) (lf 1098979471933243400) (lf 1974417) (lf 1974417)) (node (lf 8389369885) (lf 8117540285406610391122) (lf 8389369885) (lf 8389369885)) (lf 3391789) (lf 1004421473555382284))))))
set_option maxRecDepth 524288 in
private def p21657 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32ee2ab82731973136c2d444a98952076a65bc035033d32d62388cb38b9217b2658c55b04e932be24081c4995b16b4655c2b51953159c3358624994f045c3464ca58326021c6284ca38be618e2650c55d07d5327e20a83e89877140c07683a88d1704841f445e58bca1a2a087c10f0a960972349c2d708751a4608b83e88d1f05dc05a468d85fa0fa2343c30100e11a0e17e835082cf151c2b381670d0618140ed468585fa1a06090855d07d119fe06d812e8cf316cc15a467180ca0242337c55107d119b604381508cbf019c03785fa8bd305a42f4465d85aa0efa32dc0d109c2086a317c00b002603922a7c4451879084e1558212856f153c61d42a5853e0ada0edc2a503b50896151822483bb0a940ee41d9854a0762159c29f05650ac614f82b087ab10641ea45cb8c5e172a316c62f0c59187e317861e8c2f18bc30b46038c5e180a0b4c65f02d1178e32f85e28c43197c32d45f38c4217ca2eec6210bb9176631085d88c1f188430740098cba0022329c65d0ca5182e336860a8c0319b430046598cf21962335c6870d091876343861c8bff1a1c2ff461b8d1a186a308c68d0c211986335866e8c3319ac30c46518ce21942324c6710c91176e33885da8c9f1a04327442d8cfe10b22e1c67f0b85195e33f86568b171a4c2c545e98d22162a2f3c68f0b1510b6330842c82d3179c0b445cb8bd205a2004c5cb0011171e2e380088b87170c0044c9d806e0b2a12dc2a104b50976150825c874f106c1d343a988360ea2011c3970045324620f8c9099130aa464440e7883e039a638c2a718e131ce1548c7298d7021c6354c4f89c2313a618c2a9186130662038c1883df0ab40f7435588460d521f1c41f07c50d3e211834e869b108c1a6435388460d4a11bc2ab046d08ee155823a847b0aac11e4277855209da138c2a904e109be154826e878310841e043bf88420efa1dec421077908e61558238877310841dc43bb88420eea160c2a705810fae20f83ea87cf107c1f343e5883e0f921f4c41f07d119ee210867a98730aac61c4c25806e309264dc33709452d8e0a580e08bbf19e42ef46138cf2184a559cab316c507860f08c9980ce071a64bc4690a713256226866499271234249843a9923047c0734c8f80a211ac1714b618aa2101c2c04ab3991e2acc1d08b60991f0e341c48aae991b0e345f54c8b87420e345f645e58c5e1792644c55304e1321e25684ab087519de33c8676990b077c0e24bf396062fcc1c58c06990713846414b678842144416d83be96c72ad45b3838b16c5320e0688374867300cc19c4273855209ca640c32b059531fe01c82ca98fb031c1bb4c7b88420f3a63cc41f08420dc263bc46908ca16a263ac0c706e931ce2a98272987716dc61d4c718b720b02637c6670baf19742eb4c6b83260a3c2048c6a84eb0aa413a4c6d8552154c13a4c6b822a0552634c48b00de0722633c453033d2fa62208470896712dc259843a93cb0c9c192831b17d11c2e4f28ab702022dc2380c70b0df60914380470b8482090c3854c658552134c26b82708c6f197431b4c638062067a630c44b0af613ca62fc57d09e931765108a290712282a62dcc5b073e0e1c5124c5b94420e345144c59886210cc2af4c57815a1ada62ac54d0b6a16a2629c42308420b8a306c67f0c19314604f80b4989f03441bc42238546088a2e9c5d30c65313601082c49897012c05282e28427005c60d821304713126032830c8c0b1a343024c4782e2060c05a454d8a9e120e2a6843a8127120c25d408f811e00340494c4580ca0c3a1a8c423014a0d42621c0650621310623f849e987f0aa42ad8c3b895616a261bc41f055215742d44bcb89c2034410c415989a210ec28384f682af055c0b581589783110c0ce4acb80aa17b42e9c6810ba5173622689f9089e2c7c61d843d033a27e45d7844b187630dc5dd8bcb087a17c42e68637058a0c7c18e83a114e22f1c565802f02922f0406f4c3d8bd606722a0c5530b5114f62a0858f0a7930ee010801f187a2eba61bcc37089a2eba61bcc3708962f2c61d86370b9a17c4227843d033a2c7a61dc43d08620b1418a839b071230ec1884c3780ca29c40378c3716e12f062258bcb018e0e245e04c3d88aa2c7a61dcbc707ae2f0261cc51501ee08e261bc1cf089e2c7a322c6450cfe18c219cc339059530d626f855d043519ee28a80f7077917862f0865f0cf5039e2a883e681c3039c00780e081bb30ac06e4c33891601bc1874c318ab609c2616c06303be071a615c0c30182061a2facc2d0be9000622e8c2b00010d4625c83508bf7108c1a845cf8b9e17ea320c65d0c8118ee33f86448b8b171431d4c2f8c7630b633f86629857190423885cd0ccd30a631e864680030004613c45d05a1199619b82ca8b931724332463d8b9218f22fbc6810bed309622882ca984703140724c218cfe17d260fc45f08e1307606380e4894b03c407a80168943129421884a0983703cc07780169833154408b83e682cf059c0b1854704ba159c30d868d0d050ad614f82b489f7031410c44f589f610cc27a4c1782da05d40aa4c158226045c1884c1382de05dc0aa4c1187360e0c5e24227844e0942026c437042206ba024c049009a061a4d0c02f01c9008e1be838f15ed007600e80230036007c5164023803a26dc01289a0803b007401180291345) (q (ReplayFast.packedGroup 6 0x341c15482ab118e20e41c48d19109d249e00488c9834206e2463c86f0742341c15482ab071634644bd486f9a0e249c10182a90556338c69d838d10511fbe19a8d2c8da301146a840099a7e21bc00486d11a66169c0c18d2f1aba355c3f781cf118e0cb41a98c47119221d605683430d791fbe3688d2f184e002418a8d330fd21f6443a832d0fde0d0c02e8d529aaf355c69f4d5f80aa31bc2374d5d8012357419d87789abb1b44697886f1ab7073c3c74d598fc6073c4604d57867600226a8c34305a1309e3688d330012309c19d82ea984f201c43786d1039e34bc46a486f9aa221bc613878500361f326a8cc2710de00246a28d5690df21bc6a88009184e355e19d88689aab1174237486f8da221bc6138d2f10b1309e0d886d090df1b440d8886e90eb1de402287e890df354400483150da234cc446886f10d21f34196805910ea0d0c23c82f70c8e18f461380450f09354e23c8c27185330a417b4d518da235440d8888c9aa3110400483150da234cc16286330b9218e42ec86310b8a06c443787851a6b011422e8d349a9f13541ba4ca3833a328c1624d45805a3512412c0b91049353631985c904862fa26a5c435094534be15482ab055a071469781c2927324e4221844110d124e649c8449111900260048d3f9a7e1b426a4c42f086a127a2f0c5e10211351e23f8c449a8b00843c24d438872128a6a0c44b0af213c269fcd3305d513ce21c84f29a7b002c00980e29a770aa4155893f1a32237a69bc5c908dd34d6613805519670d6c2374009889a00224a4c01f178123be659846e8d6b1ad43a5400980121b4469b87bb1a661e8c0c185a706a60aa415582ad18fe0b2c3c2800b001a006401981af17821de421a85eb061e072c31d87a90f1e0d0c02d870f88f20bda35ac3c90ea100263688d330b4e060c15582ad06a60024165800b001a06bc21a830e80131b4469981830b4e0d4c38783a31a6e1674154817905560ab463f82cb001600340078019006e00cc0d78c47086a10dc0e5821d06ea00241f58d351a7a252405683690d691c3e3878d370da234cc15485a703060aac15682a718fe0b2c005800d001e006401b8033035e0d4c6238435086e0c3c0e5821d001234d469d83cd036a1c040c185a706a623bc69ec0ad06861ac269dc0ad0d651c3e69b85a30da234cc0bf83bf0e1d34de69b86d0996b110c65a8bc09a730f2435f4d379a660aa42d3818305560ab41a98c7f0596002c006800f003200dc01981af086a10dc0e5830f043a002418d8d359192073c43a4009900e1f1c3f487dd0fde1de43e687d90172011402e8bc1001217c2699c2ab055a34c62358051035d34be21a8011035d34b623f8c429a5711341654d2988ba0b3a693c3d7188534962bf8d23829a0a62690c14d05520a9c68fc57d0531347622883389a3717bc33084ea9a270cec1654d0785520aac06884e10439226623f849a90ab00cc165481b85520ab468947d385520ab4657478b828e0a4a368cd0705520a9c44c829511321e2c42a8d170fa6206c154817102f20a9c3684d1989ae085a44cc78b10aa345c3e9881b1a322264094817102f2053c1538d1b0d99346668b82a902e205e41538d189a371e2c42a8d17055205c40bc8899050e053c365c27b0d95345e2278c629a0f1e2c42a8d01806a3312633c2a9054e0a4a459c03518cd229e15482a71a0122762fd82e28f17341c45984430f1622740168bc10be217bc2f686370cc2172445348b585560a9c457c53304a122ae0a489a0914f227415582a704a20b1418a88b30a3211c423a8429097a229c29988b509d6158425048a78b2a168c455853706fa0e3c22588a7115e345626a857909f11e2e3c58037006634523c5c78b089a0b2c19d87d3188e02b43514d15855205c40bc82a71a2a345c44c8d198afe05441494d1783a61f4a68ac81b0fa60aa40b88179054e3454368c899029e04a436686cb04fe1b4268ac2a9054e0a52689c0630385344628c825085a7117402282d29a1f11745f44d0d855a0a9c1004d0b875631d2684c0c701c5341e0cd81b89a0b1c04681c5950b4614e2680c57b05290e9e1e483a699ff18443114cb986de0f0226fc4df197133f62fd8353060a1a4a67dc0870326055267cc1210aba0f9a281c0990136005a112c513047903b628180ed04490e9e07584ff074d33de12180e90a02089267ac0f70781033e27f85248197033c0658186995716b42a283f5195533ce1548115030d188605184af0c4133c608a827499df064c043809b016933b63b686c506b61d72675c4b9014a0d4a343c0a10d0d330601b80e28c53097415a861d0c49180603185fd8902071a147c28f1981160e0de827b03aa17f430086050c52076c2c182b499d3135c27b468b99ba0484345827499cf112c2794ce5808606922b3c5450acd096e0b1825a99c7031410a4ce181ee0efa66fc6170b15059e0de816699bb0c0c08f83e899b70bf466cc58d0b2217961f481770bf515962f2856499af00bc0454cd58b9218ca669c19318a133460198c9499770aa465d4ccf85aa0d32346c5510d19333616c834e999718140ec4cc9886210e427b468b838e070c245868a998f07fc2504cc5889e067a310c2d906a50f5631083d482630ad409885e30c55136e26d8516998704440898016998304546364cbf88a213da65ec50d0b51) (ReplayFast.packedGroup 6 0x25743d687bf015a1084447c3690d7d2136039818502e602d41728d15109a25d443ac7b90d32254a426c073030a05cc05a82e51a2a108c3df83d310171ec443a894c8f7f107c38e469b9a2a01cc0c2817302f6107c423883702a220f41e987bf0f0602d4056869a8f7f20dc4238d15107a0f4c03980750d7706140b9841f016a1b02333c0c5043504b61988c1c80b304b44c486bb1a2a25e402c837b1325016602c86bb0cce24f419b86b99a3a05cc0bd841f184a343a096c6bb0cce24f42288d1512f206140b982e5111e1efc4aa884d006e04b44c98d1d1902202c05a89690d3302b41a186b8825b199c49e8d1307da1aec3df8059123234544bc8185084205cc0bd841f1016055405a80ad025a1a641b4869a80b3199c49e8901109a00dc07180e1016e051c40587bf0036307c4c482e512aa02b402280550ba2170c02d805911ad307e60f89930d7634541bd8978983f1aec20f857d081e052c4268901911e262408087be911f1aec21083cf0f7e14cc07f89008ccf359444786bb1a2a25e41c189930cce21346b08c1f1015359635d8667116621326b1c47f0625235e46b89689a4f011c23082d09a2700cc2268d12861b0cb418646bb9a4e1aec49e4d518842107c1b98c79002610dc629499f883e1b0235dc99f0d7621341cf8d5113251aee4cf8d2312f20e146a989928d73108420f84230d720da435d4d279a4e267a690c5930b4208fc69048d79a76235a693c3a10712349c4264d4b885e352a6b0c41f0af20cf42054d5d867630926abc0ad06861aea6a9c3371a3d26062068981029d3546210841f07420e3449e89791a87325400783729a7f00e40cf4d3b883e108c037848b062534e626b821a9a5b0cac1864d279a4625e2186c41f08460c34185800d08620b2a631c45318c5313e210841f189d349611e8250895303140714097812e12a260fc41f03a624642bc8c1e9a3f113464e466787420e2c4cf8d1512f10ca619487ff0cce0df469187f8927f0f2438c43298652199e68f87ca8653202c692844b065200b465b87d086530ca4220842102e605ec20f80e1079e055428c8579127e102c33383150c6e0b12692cd230ff20e244094d238842107c67a4d218a7231ea68fc3a10716204c3fc8d1589aa31e2687c14f081933d6063837298cf14cc1e74c5f8afe307e0a5840e86530ca460f8441058a18cc2e4893f0a3231ea613c2b904a11f5e3f68c8f0fad307e016802b0fa234043e54329862a307419489811009307620f8423137311fc1854981883e15fc205493f888210842118d0f0fda323c60f87d686530c7419487f29267128424e847f067d24b62ae812104e9244e2dd853e8a8316dc2a0468f99aa11ba0b5c16b0d1d243669c86c491bf094c0e44367859200dc1b389cb007200dc4db844d070a271c46f89b9119e074c4de48df806e00e40e789b6919f15fc42f4367871a0d9a457c55107c5217e24084a29087120424f483983be17f21b3c44d00720d9c4ef8c5b039e20e424089ea907f144421d430f88fe0c3a41cc1d3094615fc503483389160c42413c40b082a208e08b83ea903f117c02181a29003117402282d08da3117436847fb88be33923fac45d08e11fa628a8cf48f8f00bc61380e48bef1f7460e87e10f8e2004224802d00120e0c3fa84d5071e1fec45a8d0b0fbe1fa41108461008e06740d285f70bd91f1e15482a70296347a1cbc0870941063637c886f104e063446f8829005202e41cb87c7103e17ac49c819c903f0024610860d041610a40d280430f391f1e496886f11be002411088eb0fc60aa415388b5127e0e7c6928932872f1f8c41482a9054e0e641c9893f10be24ca0c6c8270df221bc004802d089206343ee87c701720e5c40f87de872f0e741cb83a110021fec407853318bd207e110819d0bd63084306820b085206940218778831b0aa4153818d10460e741d088e310be239a0c6c81f031a20cc1ce88489067207c0c68849131e0e84690899a831b002422f818d107e210c4198d21109d20ce224802d09960e240ce88390bd610b423b84790e4e20ca41fc39b071e213c41f88b5124d063615582a7073a0e5c1d08c67029a26544c088af124d04c60c68130903f206c15482a7103e0e741d088cf11b2217e0a68d1e904f1be4437885f120e1f84413802d0892237405c819d0bd61e6440d88bd0012010c2e1805d121a11fc1c5839d121e1c9c489485f8df2217c60ec1cd0fa61f6242fc6f910be073440d88c09197112c19a888788fe128a440c57910f7112c27c485f839a217c1c583a1073a206c46c88cb119e21862258d1490bf206c40f48158c5a19f237cc86f05560a9c43486f910c2217c40a83a1072e2244457888090bf21bc43487cd0df2218417788b5112200bc69647278666349a37dc5b105491be63e686fb0df20aa41538727102a0e74691472785520a9c0a382988df71be442f800904420aa415582a710ca206c42c82550e4a0a2439346f990be21ec432800904420aa415582a70df209ec37d487b9a7621ec15482a7183a34944434c1d873a20540178c1c9a770e241c188910afa221a699c43109e530760a38c1c9a5f031c4554d2d87120e6c43d888702923072691cd23110d346600780150119341e008808c99c7003c613c015012125ee15482ab1a31231e2198d4290df0aa41558ce310de))) (q (ReplayFast.packedGroup 6 0x25741a180ad02561a5a405c421084620723ebc42d18791e3640581250fae1f2c21084231a461e344508c8f10e621341c2838912a6334449048a18f96348c3c688a310e621341bf8389114221d2405c4210846202c43a88ad0f1a0e341c58387109a231464788a185ca2282462c92112a622fe19b869a915b108420f8d1506e631e4426800f002610dc1cf83a118a6254c64a892090170e641c0880a915315ec14e489791de0672418c57b09390c76306842d041a11dc46f410388ba117c18e88751062233417288a3036a040a418c45d08be20c41d0838b1017202c426483188ba117c18e887502061f2c69187ed0f1a0e24426480b9a2a1e3235dc14901c10c7622e845f0d76213468a831d0f1a0df446646bb88ba117c1bf839910161e3218ec45d08be34543c6838106f6049435d8d1d0fad040e22e845f063a21d408181250fae20c43c6837b06fa0dfc35d88cd1a3a2132418c1031017348c3e54103863a117422f88750206225a3c6c421084622a4647894c863b117c22e8897063a202c07f878c8f4f00e464a478d8842108c3d38c8f0f190c7606a831f10620c74452c5930842168444dc539079d225e210842311e2323c44b47d78842108c3eb47e798421742194c7cb018a049444d832919821f9a44dc0c5110300bc07148318842108c41848738f960c7c0928d23063a21fc3e88d5d1ac221b41c1888a906f018c0e34821890230b23f6c53318f50e962ec8642863b1f2c691812500b20e9418e883710421f9c3fc8805184a0cb43f983d30e2a0d0c44d87ec906f14646ae88cd088611c433485f3033a007c3d04715883e108c38a431d874a14640928059083e0ca43f7802d088606742f885ed0c6e17241628471062a2294440831d0d750e9602c84430f96348c092841f074a00b4194819d0fde17c431b82c5062a22044398383062e25921d2c7cb1a4604941d288371aa6357440287f911370b941bd87fe906f31ec3908931084224fa1d2c7cb1a46108441b8921125631ec49883a50e3121ce4ba831d12b920de3e58125083e108c6918d53184a0cb46ae87f9100a1fcc3f683d306861c5240cc44b09ed1f2e09287cb00b20c7c40c88371a2620b241bc41f0fde20dc221802d062e328a42bc5f3033920861948d530fcd0c7e0928d011a2e1f2a092c41f08460c7c0928c1d08fe0cb4189800d1042240442b8d010f11215e0568c1d08460cb418a805908422464680886d058a18c431c86330b8a17642e48d3500aa21cc0218c8f10ad208666288188f2333545f445dd840206d40f74125804a0164221831f1a76107c2118c1d08fe0c54196831300ae073c41088c5058a18e42ee889b024a01ec05687909137107c211847f0626039600a800d01c9219e1a18d268d8300dc2e3c455033d0c7e18f85c71aa62404680841f18be22b444d8d2310fe219c0e8885d0d820e2444a46c18902166c0bd857908961b0424e827303ea071244dc8ad00b2354c48c859b02f6107c0e781d3121615e422586c11102103c18a814b058a22fc1398633090232142e4849d113612f448ec45f08dd242e0e988ad083e242c62f891c927b052c2bf82b90539242e691890b07122442485c41f18bd22b66a9841f115a21b40e98c5f121522b60cd88ac9233110c220843f10da22cc4a14901804e006c3d048d789020722440c41f10a715e4205483188be117440ec857191e21ca360c4d711011ae60b9817b083e260234dc41f0d7215f4205431f906e171c039818502e60c7c4168783066e02d4056831b0d6d0c7e2e3883700b6016418f802708820b1431c85dd083e1a6c207812500f602b43c1469b8882009c16286330b92202c23885190af2214c28d8c7b1081171e34d86c1108e20dc42985c7073620b2405c4210846117c22e881d191e20c22e3c85300b2171c1c888408b8f171c41e83d300e606140b9841f08460b944188783016a355a2e3c05b0842107c63c8373086e02dc0098c530f0620c400d8343008a171c31e88008d831a6c039818502e6108c36088d71a46240448c82e5016a202c34d86c111ae240448c838500e606140b982e512b202d434c87c49233348c48c837b072225fa48cc98d070a25c2480cd2312ba0e144b748a58842108c22f845d114a323c4a348d78d821a6c46b8d2312020e6c4bf49018d821a6c1c188d79a46250c1c2892a919b1084211845f08ba22846478920915b340443648758842108c4568c8f129d213621084231172323c4ac46c18d36266469189750d82347c1c489368d832664691897512ca01cc0c281730d8224dc1bf898505ca02d443a46c180e60b0c19f46bb8842108c22f845d1162323c4a9469b80e61a6c35d86c1067e2132447c57b12292136459888b039e074c46989150896235a360c6c11a2a21344478383089622cc43f81cf03a6233448888d78af6217a447c3211a2a107c49583d30e992136039833e8f7f120424e46c19a2a25744b2838312491aee68a87bf109a1aec4ba8073030a10840b9841f016a1ee4056888f0d811aee61283151a2a1aec02d8073030a10840b9842311ae0d0c4a68c8f115202d43d88043003602b402a899f0baa0fcc2ed807a91af05cc0bd841f08461d641f983f10dc21d7c2bd81548d770f4c1bd86bb015a1ed235dc0730d7521364ae896106f625923dfc0731a2a06140b980b5109a) (q (ReplayFast.packedGroup 6 0xa120f5c48503d516be2d78d8e8447090c1114ca38a2a35aa4c0c48513012dee2a88d2682c314540b0495581e22552338c46308750cce1998670961f35ec33d48df85aa237a583cb2b14fa073c5bd4a5b8b32167c1e0817507cd29065208a5b161e074452183891495296e0e981cd14b60e245314a83889200b46514a59871a2a0a51dca3b03a22c1a520ca59148136ce604838b160929660e681d314b1301e6038db31551301e1c483a115492dde0328335012107ae23281ea8ebb0d5c3ae42818d960a0258bcd871ad91c3e02e870e961b111c5654af787020e4c603437f87320e441bf8af694832c340e88a40949b074c0e68a4c94f329e459381cf16ed26960e689a4961f2c5c5868389161d3246648830e9b730e6c1c18a24939b07444e64db7889a35b26dacb3f154e0e345a54b4d888a2d32564cac315a20e245644bc59b6a0e841c58bc49b6b2ecc1c68bac937f36d44df89c50712272a6dacdb507420e2c5124db5941a0e345044db387162d02550cb2f15420e3459a4acb80861b6600f8acb0339024e1a380928d5b1384356428185021b620c5c18f03150a06140872e9b1b36343734db185021cb22d2c5a70b4a36be06583729b5b2bdc1c48ae49b5711246294da98b660a92365c2870d95369e19e80b49b4b117c65a4da398fe0baa6bac07f010a306a639cc891aea31ca6bccd79181536860b6817d01691b5636a832306322f4236acbd9062e2f4a13ec27d04fe0a2c36a427d8e7209f43754c7f88c631fa411c82308152d9e02381a48cff0ffc33f461596ce10ea305c60b0c291d6e1ac875a902b17846c384f6819f20540674d9f88f6126a63ccc79002d35a625882d51ad11ab606883768d4f1c84122869e8d4b1a9c12282430d491a9e35682410d4d367616c8052983f169c2d2859f047a061c60f8c798b4e16940648c78850b1b6439782850e8d366e22682ea9b330eac1754d9788c60b8a6cac2d5079d364e26b82189b23027c1a74d8f8b621d126c6c3570dc1362e04d80529b0f10bc6c341a98352084a0c5c18b0db136263a2873f06ae1cea6c3c4310975100620083f90e99017e030805f030d361624281c69b0701ac0c34d81826602426bfc21b047935f60058011012135ee07b8d67047935e628e8c0c82130a1c06d83fd021135de14380db07e604222e7c5cf103d178e2cc8591067a16022f0c437087212ea084c18b0566189c31585df0bc60422074c0e90a0217826bac11d038d35ce11e817504ed35c616a83b89adf11ec24e412f890a20da084c12f021135b623d849e8d1312d43444d6b81ee1fa4270823c9ad31fa46b3c4e10875359609c80909ac312941df4d5d89aa13da6abc00b035d350e20183e89a5b0dd41f54d27880e1a422f0c5e10a49347612f81c49a1f03dc11e424b849614e267fc04505a60e961d2805499c30a3410d48ad802a044c456422381d2088a66ac3e907c6046c1ba43a989fe0ea265ccc8f05d5329e22e8cb4990301143398d5498ff0b5425d4c79819a061a630c12102320dda0b0c0f7047504be0b0812e98bf048413b4c538086174a624c45f103e17d62fa846e932716c40c78992983f098410d4c198ba201525f4c5f50349267e03081370121264e67b8cff056505360a6808e8ce731bc02a45d3804201542e98c4c83d707ac25d46118c2219ca3f3c0210086207c3f380549313064c0a74985899602e4106468f8d1e0b12339c6730a4926060f581c487ab16b41ea48f18a1a23c22fbc86f0bed1a2e2ae868a8ecb0f2c3b2497980520672418c44b10611506154854092d3102468f493f889224fa0d4c0f3035125562868cb88d1b100c3464953880a329a4a7c0d5063d251e20f8c18927f00b41624921852a0a7408a827692331104626490b80660cbc338490187ae0c42478c4a5002e0b741df48df8a2a3382111c5010445233608b83e6918b05d40b6815081eb169c2cf842101ea0efc45cc04b030d06a60d4823a915b038c0a848a98326026c0c348a588be068a2fbc5f70fc5228e26f821a9143063c084489b88d615323b2c3c70ec92256245806f0812101c1884689896210ea2b3c06d07ba0c422a2c06303910f561fa85450ace32ac344815b07a921fe0ca82c088ab115463f481d81aa21ca35cc2b911511a6662489608d2f112c240883081af035c4394339889631842bd843909390c4e19b86b883670e8444a40d781ae1e3416682ea81af11343c68421083e06cc18983391a86035c3d8838d117e1f1206bc0d5003a34b40c2817301ae1f4443c869910fd035e02284430206040406b819d0bd617b42e185c908e2146463d896100b61ffa189c6970626226c40e83870f6203fc3f688f4903b1a5c44d87ed1039226e44d8999071a25d244dc39f070e25fa189c421083e108c68a837318f2005421c831311420e7c44a87c5113625ba450c88b0f72259444dc34312922004320c6410be11a5e34b8d15113626641cc898491370e7c1c9898c8d2f1a5c426c393070e25c234bc975070226120d9cc7f0f1a1a5c0d9481d91fa03fc3dc41b3903a21341cc87a7116226140d988a4909b00e464a8998903b164c21085a1073e0e4c45c898d0366226a34bc0391a2a1a5c64a818502e61ee44ba8d13065a20144b28699816a1a6234bcd1501aa06140b9817b08460fb41c387b11a260cb405a87f902a2) (ReplayFast.packedGroup 6 0x17ac31d8431087a107420c8acb0db2227c0028c2d0f860bea441c8110c6a00d4218843d089e21ac441890913161f9419e898311ee073404788c3015230b43cf8acb113d262e4418909089e074c4354983889e21ac49d8431087a0cf40e684a1118612f43008c2d03ae227c624879e92fb0e345b1882a910715fc227886b083a220c4918331094212f41af864d0cae02dc3f281cf118630cc0fa865e816f10c405b48838afe113c4358431087a107420c888311560bcc17a87e508f2015c19e88c3038e05340fc84a0910715fc20e864b0c8e17cc327835f097a128419e87e5004a067205bc727016e24a2408c635127618d449a8035087a2044227886b110624bc4be891f116e190c2e285d90cc61e7c00f804500aa0d746aa497d886624fe1c2839f1252342c41548838c6a24d41c88034902324d44088391125d204649a8811070a24a2320c641116d216e31e88b7123d204621989350862107420c839f105631f4685891f116e18fc328864906c22044491868111560bd43f2805d0a8a230a408c811066a216a408c0a91022216e3f28817815a1e7a408c065005e02323aac33500ca023231ac035102218d42278755064622242a7839513060e244b984331a160e84422454f805a254445b85c50a9d1d56227841d083224fc31885c50c7622dc40b82f105ea015c02e8a83083a113c49f86310b8a22dc1ca84310832106c44188711ad6216c1d581c9038e1a041a88754927f24fc1cd8888902f205c1cd8950902f0e54227898b132e224c40b838912f9205e21e844f0866107440b83ab189a18e431985f30c9e0d84054899d066a34641ba499d92921f3a4cbca8310ed262e21e841d004e0b14319864f06c202b440b497d873625ca449c39b1305205e1cd87b68c6b204401a8433087a18d440b8325004e0e541c482c50c62171431d88b71156113c43e887110ee220c1eb83ab06e1205e01a8389006a204431a8893086610c421e841d0832113c43e872710ee0c5c1ca8883102e21c445b896d8c7e1714324863105ea000c16248179a160e8440b4893889e1f3a3d7c38910a118d640880350c6a2a0c18b8315071210c44be84a10f5e25b404781490742224a4b6c389086610c43fb87f112020f5c00a83768f5f12f41c48433083a02a41b1864d0caa17142f988b7072a0e844288389086225244b687270f5d25f65418317062a0e24219896d12fa1fdc1eb8c7d07421f224bec38908621c9c6218407066600bc41dc3a1107525b61c487f112cf256c1d089419a5e20d247bc419080e1d3231ac43d005a0c94162863511ee18c405684bd0c76074c455879b8f361eac2bf8331094122ae20e84191b8d20464088034912720d4393883a90a31fdc3e487eb1a161ff2408c7bd10220e6c4c84811887a0e244bb8433101231f41d0884a9013107420c83d712ce0c5c62686310c6618ec32782f506c20d7c02d80a9097a202419e808f080e12823e1c479118502de264841908360dac05b80bb115620aa01ac893006a21443e18941064a0c8c18b8811132e25b423f8727071625f24abc1ff01191f0e3e1899d11260c5401a88510202262c1728dc912ae190c22680450bb20b2c0198811015a370a6e2c47f120234a600682ca920b11fc4804893920a1f0c4498941083a0d840568dca920b267432685c5116e255c01a88510f86224c4a0810105ca262a45bc41d083634a2449c03510a200ac6e288b7120a18e42f9899d036e224c4a487c2916f00d4428802b133a110416286390be625e444988b70f85371e02d82f49b8b0b14220899c806b00d44a08dc51b8e25b46e6864d083a344c4088361015a1f0a6e7c33b011d373620e84190c760bd402d8dcb9a2620426e4c41b05ca1f0c16989568c2b0b1c30a4dc7806a250401b844d065a0b2a6e2c315006a347c4a04035806a224c3e18dc50c6a02a40568dc7102118d620e86349b8b0c5c4b68325064620444cb802f1b9118d649f863506c123de20e88f6806b1f0c20e8dc5006a20441928dca806b371420e80351b970d8432786331232267201ac03506460c5c4cb896d1b9305241994dc5815202b440881b71b8a26744828919116f35340d888b69b8f2a0c6e2c3150646023c0a489969b87006c02a4d4d88be18c46a68c2119c9171e01c85c68cbf12bc32f85fc9b830d6c38b4dbf89da13bc3444dbd8556142c2d4483380de20ca6ddc5090a71012602481ae9b67139c3904d8f89ba13642d44d7b8a1a16a426e83c0965f0e145974d6b87362a9e1c48b3e91f30e6c1d08aa68beb117c2fa48f7927e18d41af436586ca18d632886349143134c26885a8819f06442d880cf0549114e22984f88cef154c13b465d85120ad22efc8f911ee061a27fc5070a0a10ea279c5bb192614142768538879314241d3c2d50cba05f41a940eb81d613fc2d882a50c4e177c32c867711420e9c1c68524875303ac1e483a886ab080405284b909e50c1e18383549313064c4c48d278afe054215bc5b7056e16a42a88c4298d31f7c19288ea98130544039818c8c5314241df454b88ce16a20adc54b02b518761c1839b181113ce1a88c6903dd10be22584f309390a1626a837083b736cc5fa4163885e10d424e415d88fa12720adc27b037a16cc253815b03b605740b1862882b7181c302861d0c4609740ad867881af035c02c427d84fa)))) (q (q (ReplayFast.packedGroup 6 0xc0fc83d7018d07e600181f9065624ea0fcc3d70006001401a893b193a25dc1c6884a818f0e244bb40bf8832106c3b0405787560f5c480843906e1000e05f8003067a015c16981f9126a0cd44918315006a107420c80c708ee10e4179893f10b6191a063c057017e0b4c00181f9006a0cf449a838512520e7c41580c7062a0cd44918005083a151446182fb0c8e18f432788b706c20d7c48f80a9097a24fc1d5849d09ba0dcc5bd8cdd19ad07e619a833d062a00d421f839b07420e244b1884512e607e445b89511a1610e42a287b711a2313432282fa83f3107420c896c80070b4c02b80bf062a00d421f841d08320d8c19f81f9056e0e5445b863f0b8a192431882c50006009c17a87f0856f00d421f83150712153c1e1841d059a0eac15b84bd06be193c31982c5189a009c3bd42b7806a10fc18a83890a9e0e84002836b056e1f2442880c708720dcc201849c86d700d41d0800506d620d424e80c708060dca2a7c7f7056e256a1cac7eb056e25121b1c2d300ae02fc01a831506620d8c49a838512520e7c41580c70fca107420d881706c219342e288b7123e0eac1b982fd0ead0d8e21f839b1006009c16286330c9e1942169c057017e00d42a782d306620d8a169c315087e0b4c1ca81f98fca248c45586470c9e07e43cf454f867a0d8e1b18395072224d21b1c893125d0b4e49787fd056e257a02bc0bf062a0d8c19d832d00ae1ff44af88ab0c8e193c0fc87b280af015c32685c50c760b4c455854e85a7106c3d582d305ca251202bc0570c8e18f42a781f905ca22dc3d2454f88361dec16982e50fd5015e20e84190a9e1fc43bd82f505f6015c3ed82e50fd622dc2fe88390c86075c2e787d48ca3200c0fc87b68a9f07e445587aa83f310740fc4545883a10642a288370d020d443ac4363817e0c5419d8337065a00d420e83911006258c45586470c9e0d8405687b6817f00d405f83630a9e344c68f87fd07321f222a7c0bf1a3e02fc1b1854f000a00d416586510636003432980ad0caa0c3c4af839910691956039841b05aa1afc628819300f21b8a329c7b307321e02328c41b0e96107416a87488c8311fc21d454f85da0d8e0028035059611546898d1f00320b942a78655071a0e7c1b1454f8ef61fac3e7864112910d8e1728005059600346898455083a0d8c2a7878710e202b445b83610ca218fa2a7c41d0cae22dc2a78949015a17c432983608caf1074321863f0be6194432481d312920d7c45586930f6d195620d8781105e02b467f43638caa195c45b86430c7e17cc328841d12921edc3bd807703a60c6c1b18693897a1e6a32bc7cf10fa222418d890510ed19564a887eb12960c6c48289448a9f0b943d241f9815a0d8205fc1f9017d0ade01388ab0c8a0b120fcc035000a07e41928323062e195415b854f12c50dae1ca83a107120daa2a7c38912cd0ade20b847f188a127c25184af0b6e195c018802f0712063415b883b0e4e363c444843b08ce153a32ac4170fe21dd4401847f093e128c2db856b0caa10ec34986b3898616a2349c4d90d2519562db8775082e12b42d484670a2219541a9806912021a4e1c487f68cab107420d875683f3001401a841d083607e432a836106be02a425e849f1ada11dc21c847f0d66023c34980750db6333c36e46b388322dec3a64693872a107420c87f105e6191c31e88b707421eba32ac43f072a107420c864d0c9e171431d8633116e0b1462683a10032000c013839b07120bd41b5849f0caa1dec32bc06512ad19563f889631282256a1b5c43908fe256c4a2895f1a1620d20fcc035072a001420e84190946128423b843908fe12f41af864d0b8a18ec45b82f3074225144af88350712342c4ad40bf8caa1f943bb8005006a106420b841b06d619342e2863b0cae22dc48f869310d61e7c05681f906360c9c491893508fe127c25184c3098a15ac2d48467017e10ea0fcc777082e106c455892308fe127c251873512120744461883318661f0c32f81f90d651cd6680857f10560e7c49a469386d619342e288b7123e1ddc0028035082e074c0e7890911861204421885f119e130c262856d126a16a4233843b070a363c494436b800a205c20e836306c212f418d849f08fe248a05fc4c709be363c4708929017e0daa32ac777000a105c39a849f094616dc32a8811095e1cdc3f789471b1e1a4c175473796f61cdc1a64811883a10646228b7b0eb1195625e841d011e02a41b1864d0caa18ec2f981f90c02230c17d892316ee00c43cf894910d50bee20e841900ba11e417d47358eee107420c841708ee10d423e847b08fe120449188c300ba0bec323863d0c9e22dc48f8735011e35f4054836306c212f418c84a1126a02c42b982ef0bf616a41d882e28e6b1cdc4918b7b0e691cde20e841908361d8416a87588e6b107425084bd06be0d8c18c80a9126a05344848cf10e6e0b543af82830e691cde20d873705061d9a3e1c49f094612bc2db85510b5218d6286883e800b1134002443d8b76142429b40b7806e308a002c0350c6a2044441844f10d600143f280b703a6242205bc44f10d600143f2831b12460c5421881cf118601bc480897d125100163cf844f10d624ec218843d083a10644a485eb0bda18ec32b85c9016e248c002835d08de109c22f82fb113e017461688c2800b24ec227886b1292) (q (ReplayFast.packedGroup 6 0x127a3bbc1cf13cd1dd61c48aee8ed3151c656452f84e609bc24488368a5314a429785a88ec7167c2c885368ec3141c236475787e60ffc3b5474387d60f942a884148e8305ac0a747378af2128a39ac5bb0a711cce2cc85808e5716f42dd82008e27142c11d46dd864a0e2454746db97a60e245ee43df8b2e1602086c10d07ee0a1c1ef46bf949a28ea349ca8515220e2454c467f85722b8233acce118e10e061c08bea8cd70dec571465796462dd40e78a748cab05ec2d446538a1608da328cd4d123111862308b6682cf0a0c0b34291832a0a44638464f935226944d1464d895e0d32323c1f5038d191626e8370887b0f3421e46418896127a31ec5730ad616a2307c3310bf517de23d847d0b51173e28a8b0e8b1316d429f458781a219ea2c2c0f10ab50c2605083088ae313b4277843a8acb071c0e1848904e5158e233850905c5009e19280270589156e28483bc8ab30cd46a3455586b21cfa1b7c2db01e20dba2a7c4a308fe0b4a1b7c3bd06de10ea292c02709f3110422f868e86130c242fd44cb8cb630e206bc4cb01ad139628a8d0e89931e4448c44b78ab609da245c46b036a30e40d74487890e0f6c188406f80de122c0e3449b9b1e0dda222c5c5100110765f283a117a5106e218843909f11066154817102f20a9c1498d270529105e2108cbc843b137c10e43df80f204c21e4c0f70a2a069c11e43b7876e0b8a1d7cc2b01c50e9e130821c872b070c0338d8286db2f14564436b9b661c4a1a5c6ad0fd10ca61228720863b183c334430588fe0c42173c5f70f990b4e1698a69062e29b2169c32506362eaa15bcd63067d0596144827b0e65057e2208b4c823f047c0af81650319057e15482a702be0594483878b0fc5059608f886900e61f4c6ac415f823e21a40e687d31181047e0db8d010f3a23ac07f882881af117c11084710cc6308430681a5000e082a05dc7b90176222c18f81b701fe23f205dc0d712ca02ec12f893681af057c69d88d3039e047c46588048177057c6898805004a073c0e988d3122a34ec240883112ca12f402c80d7024a016c221810308de02ec33183050b85057e0b288d3039e2014469841f0fde259423c899902be111c3dc801f05cd097e18b8a8282cb266469d896502ca0adc169880500b6120401480bb02be111c61e860d0b86097c64288b1060b010c3dc425f84a6097c10688e485a7266415b80bb02ca057c2238063060a239419482d306390ca6014844718790c16031802902be111c12f81c908ee0b9e3eb82d38206016215bc165108e04944028063005e051c048831506762a0c49b41659332166c0bd891503a620140318481039209cc6278975071a0ca208fc1cd111d02ee05d80b9023d057e26584c9023f2394627897481d3113444c40c7855a12dc2d44003883a000c38b40bf823e111201ac57b094500161b0854507d1000e06380e9000a02fc17380e90b1a000c272858702ca057c2c2841b006a0adc66d89530ae21b8c27887670b7a0b4c3a042b7806a106c05f82e701d21644001874b056e1d8c1ae86bf013e33f215bc5bb0b6e13c2063c0bf01d216442c680030a5e031c17e834d05e60eac1e740c7800603a429782e7018e16dc67340c7800603a429782e7018e15c401a84f0818f02fc074800319b2112c2b78898817f03a405f83050832106c3b0823f0b22163c16a80c70d5a0ada182c0bf0a320b9c074800309ca162420c815f0b0a106c3b082d5000a0f0c29283a70cfa13c431682a50b721d0a05fc0e9017e164400184190ed214bc1e442e785ce000c26a80e90b22163c20c841b0ec20b5406342e781d216342c8800309aa0bcc17e84390ade131417342f3869a0db42fd40c7818e0d4a173c44b09350b861b0843b060a0fa2074c0e908361c62169c28b0a9d03a616980e905c20bcc1b583ad06960d34182851100060e5422882e686d70b8407482f30a12165c0c18417000622840bb8d4107cd0d2e2cb83b506d90bce0c1817d082e16a416a83c107be0d32170c59f01d205f41a583c10006135425884b5075e000a074c00309ca16242c3815f0b0a0dac1e182e105a60bcc1e682d5069e0d4c17e83050ea203a426a83af874e10ea074c7e914b61ca41f6824301d2149406d86750dbe19ac4a385630ea50bce2aa82d306d60b8416a834f06a6000c1d782f309aa15121d7c551000605d41d7857907cd155618a82d300061554182844b094515562fd8035095e367a2a7c3ff0aca19fa1d3c45105d50b8625a82e106a50dae00183a70a9e135416a836a8a9f000c22586888a8b112c32043a785aa0d4a1cac4d5087500d62258002800b16442c783a68007000c0028395006a261c1c883991322354c42544458236005a1cac00505dd0db60bb834907d50dae1dd83b902fa167c1a942b399520aca17dc2ff0875001620c80050e3907e61a6834f0b3e031e0be83c0800b07e4001803505f60014063834d069e16640bb83ea800b0bec0fc836b000a0d321b5c003006a0b9449d87bd088a0e6c4048990800b0bec002841b0e320db43444363824232821b0c5550ab210ea1afc4af0bf507e60fc8003006a26441af839b12750d7e0fc800313220d7c002803505960e7c01b884a86bf0b4c17e82fb883a1c5a063c2e5018e24ea179c59f068e0f020fcc1f905a7106438e42b7848630e439541f9806a) (ReplayFast.packedGroup 6 0x5c40a843e386c20f8a34dc0c901f11a662ce83e88c7b120468e4633830e08621f0c3e10ca917de1b083e8860702fc1818070823b047408c801680db01b418845df81de034a2d4c503016916860c981848b3702b4503426984d20352078c3bd01e2038a2c9c5930b362bec1cd8ae28b370e0c1c28ae88b2736b4581454b8aa60a342c0454180d60352125c50b0495106e225887b08361344269849b093914a6384828d0e0900a601487c889bf00a42a5449b80521aca224c0290a51108e01485f6884300a424d441f805218f21d7c029075d0e560148394843b00a410e40c78052031a1bdc0291b5d0da60148d7a863f00a4451405f8052017a189c0291b1d0c3601488a0809300a402442e9805236f206ec02901b90b1601488a8836700a42a041878052137a0c2c02919e5032e01480ca82f700a465d4173805231da0a9c02918a904b60148c3e824b00a46154103805216a206ac029030d02ee01485690ade124463b843a80b3109c17b4029830a00a402c80d51a41016602c81530176040c18a85df15060cdc49841038b4200a411f859301aa14ec0a980bb0842107c3b2840b081a263418681530176348c4b48971071224c206ac81d02a602ec45f81530176016420f80d515060c5442940d5805203fc4164059863e1e2401480ff06f500a618f812d00b21f44014886d024a03541744029825a0c7c02c87d1005205ec081853303660492081cc7b005101660c2801f00520164081817318f5061609682c501aa06143d082e982a60c4c05d4185830a0b16096859a830b0e841c587c51a2a1ec20b9c519196904b63f481530176334418f812d0f5a249443c844900b2040c3c6894915061b642f6835d1a6d04b60a980bb19a20164081831f02e61e244368021025a0c5c22082c50c6218cc2e28c210c761724659831f0f122004387880b10ba207c03181d70bf905ce12f84430206054c05d84230f4205cc4a485ed0b9211bc1ad835d067a1d220b9c31f0f4221b43c686d8825b110418b878d0ba500a60a980bb030a05cc01482e9126204b466880b4825b0ba449887b5063e22140a980bb0d321ffc1b4812d12c10da6056836902a602ec21183370d361ac44c68343088e2b2c43a469985d224c40a98cd101750da60a980bb06d233443ff436982a602ec20f842306361edc4b042e98f6a0c7c44282c308920ba4166887515962a0c05687ff083e108c18a83170d3100a62ef8369063e1e2428c8059020632d4014802d0f061e840a98d530175177e1b4851900b2040c0c0810106f5060600f8cb482f70c7c4318797030a0604210817302f61aec2ef83cf0a32007c02c810319691aee2c984210b420f0c29f8764861b041c186431f836e108418f894f079e1d94186431f863e16840db85930a710c7e0db831f0d76054c05d86e3117e23b2371c31f01fe06dc18f86bb02a602ec3d387a08d77345435d838b0f611aee07f838b11e9166e092877c871f00540e4437b82a602ec18f87cb024a1aec3e8430d830a06040b9817b06190da62108764861b177c3da80ff1081054e0a9837b061a34543fe8369071e24ac19d832d0ff225741a1894d024a0b94426438f861a34541b48153073a20f41c789a110090e3e2c981730dc60c342bd8d1506d20e7441e838f12e21fb4160891102a6166c0bd80c504e60a021b4c38710e60c36210841f08460da46b1830d002a0dcc38a897f0706250a38ac385102d1b8e0a9841f0eae1b8c1f886ea8dc7107c3ab86e486f7204c1f9871486d3107c211836907e61d64371834310520e141bd838312b2263417289428dc71ff44b787f307360cec492436982a6108420f88130dc61b941b48829068625bc4ae8d23102120a64148391073620446918971129a0b94495482992fe35444ac481388461b82408c39f0f951fce3f9812b02491fa6211855882a7107c40487fd07da05ec0b9815302a2021c21186a30e2e1ff439184970fd100a60148cb48ecf003400a80e282a7348c0a9814701aa1d9c09287f9070a15ec40947679a46054c0a380d510221d9c4024817873624aa408c41f10130fc438e4805824a1fe20a9c3ed02e605ec0a98d2301aa055440287fd067624ac1cd887312fd20160bd83ed02e605540a980d50ffa0e141c1833b10e6250a3b3c421083e1d9c1b4876a8ffb1ff4388472984821ca2194c3290e0d200e21c8433093d1ff660e83190ffa0c8c49247fd864e344c3f9478d808601143c643f987f21c8a3fbc00b1a0d1afe35f8b5114a2073c58446b3898a1aca3f8c48f092a10ea3f5c491093213fa3f4c35b0e3d0fe636783f90e391f9627282508fc72bf40118ae48fb70ae410047d789ca0b8a3eac1fd05391f3e0bc8171181119b620281170cd91f2602788b88f87330c0a8466d832619b23dec0a3002d1ee60308d8088eb167c2c8853888e700dc684442588ea1094239454b88c6152a3dbc33113710a5e07382968f670f9c15b47af8986131432ac1790ca91eae1e782ec8f4b0644152460f813e183a20ccd170831122e028848a876f119c1db43a7819a0e9a3cfc5511a85057e224815e8963110c4bc40e9865a03a20a6c33d02990c2625883088353143c0d4479d896a35a2109c50f04250e661cc8af68f37028c6ce47918482264a3c5ccfb010e05aa3c3c09f0bf51926324870e8f0319dc149477b83fe))) (q (ReplayFast.packedGroup 6 0x1a3c53948cf80d20c42169c2d312da0bba292c17d119d0b4e17582ef12ea06e4227819f001a149418a82d31b2a0c3a292c1b9097a25d4292844f196e0bbc1e782eb05de130c1d5897908360db24bcc2db082d1a3e4d38a6900421a3c527497780d20352347c45f14e61a3c53449759a2e06e2292c009023e23fc29287de92e707d4037482388da20d234dc3ad104509a634d826892e3125c14e496f8e420914384496d879e07f40b0870092d32dcc5b78b4f005700ac27c4967974e27c45cd8b57004213e24b2c2cb001e10824b1c31306e115562aa873a92c30f2c390495f8192086211dc5130475029625c80a503dd2576658843a92b7040c26f85168057008401589ba92b3268407280c301821aec66b4817902e29d24abc1470f8d254643187f290f7249443d487f83c636123f1c6890f0d19ae2848912813b027464c45bf8b7e21fa10dc0c904350e4e1ae86a287031a241a6427f8e0a09fc391402d80121f340168da5100d008e0118381072619aa1c0c02307021f8a492c43912491d6e1ae875a8aab1554355494f980e2a8244bc4430ebf117c44b46c78ede1b1c1ad875e8c530f34314494d86ae1c5a4a5ca3106362b5a3a5c22904c203521e3c3c70e95241e5e8831b14ed0bee16b82fa828b0d44647413b828a04ec06a4141828204dc06a434b86960f3a064c0c9120d20f648f84a0907720c42a6453f8b46165429f45939076164c1cf883c928b142c29b48e18896108c2b4849c87c30f84470473d819a032439e8216928716d429c43d787ae0dca4a0c71f1b821a8a49fc59f0f0e158a49dc489090a14c249bc2ab0a16108a49ac4a10b6a247c29b49318b6a1fa2497c5b50b01212e155884a925716d443946b78d6e1d241ad874e839704540e549298b2e163429b44e38b3e1664271868891fb16d447e492588661272491c68906a5247e225856f0846127a05dc499017503ae0c780ea8a9716e42a544199a0210621dbc04f076d1b761eb832b08620c4400a843306ed05ce0d08172878b0c5c36e40eb878a03aa48acbaf062e2eea438ca7106362eea145c7230e120a2c3674319863221c241ec387107a2fba488c30f1372005461a49098e12090437f453b8ae214ea483c0cd01a9241626b827285671c243918705031e09fc2d682b292030c4c1f141cb80d6072a41dcbf3107632342c948e181961082438c8e113ca21c22c4c5090b11105e24985b71926153420b488f8b6e0684004888e906720cc08148fd89fe21cc2b4810291ef098c18f45a1853a168414a48f58326021c05a47818f020a72478c51308d923b667c8c8310d105ce004817291d704dc35d4887865a221a472c43f0f0523864f28a8490230b6c16e88108d3305e434c48d7948e074458948d383a6073452f48d197462c7c0e98a70919f05d40388c1a91731f4c45c46d384f60a1c36948cb94ce2c6c0e78b6c9187124c24684c509fe1fa42b4849a823309d408c863304e123065bc8a7b039e2ca2173c2e7031922fe1558c1b002e0354066823c917b29e445e8a5d039a291245ec1d103a62c4245cc8650fc2073c45e48b7802a0c3a458c08710a705ac42948ab88361fa23a6c44b114e22242984319864e0c641918a8087e71d341f986de8abf157c14c48a99aea3682451c65f0bfa228600882e2913f0f3c17748998a2211b2449c43b10631444418473d85520352396c4430f050d96013832506c911e6221801f19010e5605986bb00520eda02ec47900ba0d0c61488668387070c3fe8394850730e4380416582ca1cb4141873c911f06ac445c48d0926153442548898ada11f425148858a1203e2098c1310d9d220e23f85fa90fb144c11c4879827e035243bc51304790dbe478836f12a921d641b82768f7300bc3dc45878b0e30e241ac2a9020604b609688348ff31fe41ca487389fe14da438c317151921b6211849c90d7325c29c850b035d099e244826690d3157462f48638932124428947fd80221ff2133c26703892176189837486030c042fd44cb899619ea42dc3b1079d157e336855e849716f4125485383260542024c1730091214666a8370909b12342db84930ada212e2898102908f165c1318238908b0bac17783cd1b2d21062da82e8907f0e741d08b4a907b0e742c9483b8b260e845f9483788fa20d62ab843a9067105c41f424384861bfa418c2db08d920be226885e905b15c423a482b87160e8454a482981960dd240eca3314720e2451a481794e2146c539481385260a742ba86330ced144e289850f087520461b0880b817e0fa2402c3b1191d14c6295853102051ffe240843a8ffb005407c426584ca01ac46b47f984ca03523f9c56d0aea040a3e8c52d0a6a040a28fc7d10fe62f9c28f8be08fe714742918be28fdb14745eb44838906128a3f4c4ff0a711f465d48ba70a362e8a06bc51d087e035a3e5c5810b2e11b42a647c98846107c25147c585d60ecc177452f80c614bc0e147b7889e1efa3bec77d14f91ed60d08009030e08c4211843a8f6301846b247ad87561d0c20647a18b2e163429c4797828604e406a478d836630dc205473788961cda0a9c4ff02a51e262b7830c811b00cc19d808c8d1f110434747838086117c6af477d8a3a29fa3acc05f01191d5e0b981ae8e2b244c29e844b09fd1b8e06280168d7702cc05880d48d67036c34a46b182f2) (q (ReplayFast.packedGroup 6 0x7f425e82510eb60f3c0c7821f0556145416a83ab0936244438683fb0bea13744bd86930632315a386c3ed0f1a1da22facab303b617d4386455585de0bac0fe83cf05aa15523afc15f0ebd18ce45b86328ea70f3c3a98250827b023c017813c8913108c244461d82be0e0c26e801f0c3a06724f3c2b910ed1d7e4a781db0ebe2aca169c47d05a6108a2a3c31312b50ace15987230a8e1c12363c4e70d8d260e21187608dd70d6438b40c78ae213fc06346e582e606ba1fbc50b13050fd61fb86df0dd60fd4372498d81c634244c643fb8e460fec38846db89fe1cd230ec5ed0b92109430e86da924703842c9406980d2248a47bca9f1572073c5184809941602b4542476b90121c8a1f7c3ef07f61daa3b4c7230e121c1413f876891170aac44540238786008a32ec58d11ed028e0518ccc877314441dc44858b5a19720f6c48503d90dbe219836e911716dc44540058896001247bc59911ed0e562d18394939b279c53f426b90fe09aa43bca030b8e0e4c501833b089a273443b8a0503e228244b088bc941332bc2a587be940b0e4c5018201065a264a501c87705dd279e5be81cf165927966c389a4939b21dc1c989b9866e0bba292c525047526be41b8cf091bb2acc4a78acb137d235e16c88dc91a70cfc172834c9183234c46b88c08e7b05d40be873c9353144c4c149a58e6635ba1ffc54f07fe1b1a4ceca3715320e345484999939a27424cbc1f91281264e1a88940814b06d4052820090ef0e4c43b833705ca0cb44c98733069a25024c9c39310ee0cb4172844d124a0e044a04877879e21dc175499183e2368a4c6c0c10781262e6088bb2930f30e41e749838a4a08e23f6c7ed17a925fe2408c73195d09ae135810283df07bc100497d87620baa036c06d0ffa0c12066c219042e033463641a7834e0802086c5b3021925de03b869483db07b464c406d80da25dc182497b805e346407148d391a623024bcc51d165525d622682ee92db20dc13a44dd89ba3172366c2450d9910061758d3103710856064821487ef10041fb43b985b60ee24b4ca1f06ce26ba480ca7b015a28120f7cc4b191e07ba25ac2d7096a0d32089c11300e11a6621b86991201259e23e82a9186204644aec2ab0456108a2cdc59b14fd241e27080d1120d245e16581731aad241e3de88f98d1217ea1f2cb2717c62d745868a0280bb0c6c02e43e397f60c6c54b41ad95fa30341c68bfe817f0f8c1f281ad017d1f9628680f08e270e7c3f2415f8e26057c59a843f166523763de835291870f1448348b785520852455c0bf07d50c0600b87bd0601136e23384da9143101c3f74753854e1b8215dc2bb0b81030e061815681d71c846d980ea87ef1d4c1fb876a90ef0b544a0483b879e328c128434b84a20d2c3ad47d78c5e199c3eb477191f22aa2374c6e907fe1dc2370c6e1106505160a282ea8187038c0618154905712042358d31106e212a40ec3ab19051ade1d58c8e86af0d5c35b47fb849a1d6a3f2c39b15a50e76570839d17ad1d6e3f283ce85bf0b7c00b473f90ee0942361c17702de053a32ac069061d09b6114822b04da195406a46bd86b61cfa1abc75b0d7a0d5c36147618ec2040a3dec0a10f791cce2c88732843b032410e43df8b1e0f7a3fccc9113711c6e1b88375116e33521e2c325062e0f12386c9bf03b61fec55940eb8e1a03ac38d476182e612ea39ec07109490f161e28a8a84db0354136821a847b306c11e47298756258a322c5510c891c4e0af844708862fd2370c59910750e0e37083830e251b9e1898c748c3b18743734713965e2cd2373cbed070a2fd2370cb4b154e2cc236dcc0f17e20e2460246d78db62f9234ec0e5062113766dc8a09070a283220ec69d0e2109fe13f870884df24b4356827104de137463043fd883a2b721f9c3f307de0ff437246d3822e0f92365c0c90c651a761f7871c8cb71ab4496865a87070e6c1c18b408d1f0dc42f089628ca7146c524454f8dce1a741ad86e080db11fc03645418e7a0862244c4df08750e4e38883930e3d0e3e1878318827b04f43ac41db83b6322c57c838915cd09ae244826b071e08721f5c36107d5148e40e882b14b22a1a25bc6d31b621b5a256c5231535019e03385408957047c54186f882f705ec4ae445399321fe218fc0c5063d102e22781b88613003c42e42d38762256a079c309114103be205845305a616ec32987130a1603cc0778539095634e2229c40b05a616ec25b440b85a6114c0dc84ad05a614640ff84bd0986345c68081fd0816230c279849702f205c41548d0312f623743b0814f05ae1b2c2aa440b8372113c0cf800f001607f46808d17098612b416985bb0a9e36ec29c8d030f421fa4283848f08fe0bac42e82e30e520bcc20583188a9f0b4c28c84bd1b26106c0bc8171055223740a7827c895b0b4c22984ac8957098c17484af1089114e28586530b7614e438980ef1a7212ac26b8453037112ae25581b2895b0b4c2dd84ad096f06e42618419089e230c0cf81f503fa0a7414a800d001e04542fe8633096e22aa256c2d3095a06e42a788c31a2e31a22a7c1b9095a0c542278d170a9d12b625e896703ea06e42278d171a02067c347800d0bfa07444b444ab895612b441648658012245c6d2886491bb00243cc891711ba010c212845f04422fa220ac13b08291ca6394873a8d1f) (ReplayFast.packedGroup 6 0x138406882eb0ce219ca07cc1ff0e3e16cc04dcd770e39017e01981fb00be00ea048c49f08fe1f8a02fc23f03fe0fec669871101220f0c02f82ef0ec61134620878681231b3c149825303fe14a438f85b3021100ee01981b70076331c18a81fb0e820a2c0da816b03fe02a40b18063066e03a422685f70f7e02163b588c080c7057c031812115062c2402189d080bf094446f8764807700cc0f981b503f636840db85a1053a026c04f803b198e017c0af866d01520bbc175884511ba14d4394405f853a214c19b8cc680770a744298da10b42027c0b7829502d607fc1288cc70cda0aec02f85a9066e00ea02fc20f0bbe13943474033836e00cc0c9805f03f606d40588085012209442da8b611a2603e409c83df0e660f842c940f982be064c058807d010602a435d84a506f62372064c78707f50246058807d0106021c0c981ff18361aec3cb818502220f7c4018d7e810b02c40da81fb006601f404181b711d60184126808502be064c05487c505d61dc406588dc810b020c0438d2a80c3306c128405f806607fc1cb4033836e02a410a803300be07ec12685b5036a07cc05880b300c20c542f1807f010a0cec30086cb02be024438d8017007a0482048c0cb02be2372030c0b3016207fc03088030a8101866898ce3012201840648601191103260af80a90246154449783d911b902466718d7d0d761f1407c405f806606dc0fd81b503e602c40598251025e0324114822b0d76017c0488085002e1c3419d82ef05ba0f3a090c0630ba62a0c4e84091825e01cc085821b02420fcc0988090843707fc401821a82631554384412f84a202a4272875b0eca0f94300871a80c71f3c5924033842a089c0fd824d0b6a0a4c0f980b1016600cc13080c90a8218cc031807f010a0cec63c802905d5018e0ff8802806702cc0588033105204c2019c2930aa61f44097886900660cec2bf83cd0b4a164a019c2930aa61f44097886900c600cc2bf83cd06f6164a113c21503f606d40f980b101660a4c12885530e9618046b9875b10c604c6149806300660bba048c1ff0e4216bc098870880c7267c04880630ced08560fd82151052331a10ac58d0ff607fc663807f010a089c12685350a5a06d40f980b1016609ac2a080c9042a17d42ab801704ea05d43cd4227998e16343fd81f3016202cc12882270456021403f8229117e07fc19e826d0f3627923fdc1fb036e16343fd81b5102620a619d82ee902702a414583e5102609342728764902707fc128876307f61e1c48582ee8ff706dc0ff84a1124a07ec0da80b101661fec19d815f015209441e6882911b920260b187bf12d91f3e5ad8acb14011d060c987408f5f15d42b684911065118e0b1844d0f7e21d2049c46301251dc602780f884db24942e0826c8edb1e7c0b185f68e8736641e7427384e6165c4948d248ce70a744a888128ac7107c20683ad0e8514de3b185370c66004c2b145778ce611c2112c4e5044a0b8a15dc57705751d763ae876c8ed32b145dc838d17691d7e02881b88e371c6c145475997422ea41c48b9a8ea7014400b471b99120a02386cd8b117d1af62ba81a10012108c2ba856d0fe6079c3b046ab8a9a24ba329c635078117d606485f48c8b17f43c0461d92fe1efa2fac95f0bc218ca2c6c1fb0539155614386ce89bb165c2c688e089732f34567812b14e50a5e67c829687f71c444a6871e8633113442141e982fa034c3de4143811e050c3ac40f789261234478888a805b00b407b824f05de14b40f48d0d04020c6416687f2863303dc177852d0a6a00b40f481b50a66093c18c85810aa60d561aa89408633093c1008d0d083e0b3625c894083d300b407b82eb05de0f34296853503d2058c25089250a66093c1008319062a0fec69e82e306a21a0c19a82cd0ed6202435143fb8b260dc4341894086330cc44c941e982c6113c0cf849d1ade21b4005847f0306227207bc2ef01ee00b421785690ade112c1e784f719d210e426884d503d2094411683c918fe212a0f4c02d01ee112c1e784f7087210bc15389910f1104ee38d87f881ef0bbc09d802d10ee15fc17589e70402343412883cf0a2a03dc1d587f303d2164c070813510f104ee177802d124a0c642e083fb052a0a740da820105d60aa41e782510eb6145407b83ab04c6040c0f48c1f027604fc2c943fb805a21da18cc02d13cd0b36541883f070631d43b8422d90760f3c128822d07810ace16a8380854b194c525414f8d561af43a2402d83fa130c17782eb054a00b41e682db11160942016c2ef09ba0a9417784c303ea06dc0da81fd059a14b40d98caf098614b42998519091a125c262814f01c21d9c4bd82b30fe6047c01683250e210ace5b08cf506220acc388414f898614b40d985330a3212f418c86450fa21ebc08f8d45031a01cc0a7857f07f5053e0b8814f0502219226ec24d079d0fee3e78292859b0bbc1528493091a131426181b50ea50ace52088c2854b0bac16682ef056609341e683fb031e1c8c1e1823f0b5a0a9431386590dfe30ec38c43fb83fa1c22159c2b305d60bbc26284c3036a07f444f82db0eb609443f882ab030d0c664a789bf003e1d7a159c2eb05de131426181f5036e07f46a588c706320f3445183fb0a6614b428c823f097a0acc3c688ed06e2187218cc555036e231c673815f05de0bac26284c3036a))))) (q (q (q (ReplayFast.packedGroup 6 0x83400481a1042b344c077420d83fe083419d802c841b07fc105cd1f005905e645981788413344c0164179924e22d40c180e102f2343447a8c2505dd05e63b381ff011a0bba0a3c81b02f20a9c0a38780840b0f1454141ed8e3e07fc35141d9869a07b41a741c383be06e2099c5b9026506063f68b9a82cf07fc6c4824502cd02460ff809082cf1d743a84133832e0b0208ec2a51489043e0e180bd023a09a42b2410b88fe0f82083c0d504ea086c0814105894e059a07ec57d128502f63fe8066815f163c11586328157112c01f844880830c24165403f88fa120a01ec44b02ba35bc298842e800f25242f585c50be2175c221801f0bda172469a85ef0c321834001813303b20f0c1ef803f08ae10a422c845b000e015405480ad015e02ac1008223036a203454482af14ea34c407e821f048e0824105852104a602f465785e904b2298a003c007007a082c106821f04a606bc6578b53039e295201fc1d907860f7c4a485eb0b8a17c42eb8443003e17b42e48d350c6e18340018133030211bc08384c1097e085436c8007007e010415182a104a632bc102820b098e133426785e70b16196430f83a9020a073c0138b8516a6043c12e8b8108d6122c37a810b072e11341708c8e820b180c1508a5503aa06d412b8657020a172a102c2a1040a33dc280842d0c2e15242c542a3840e08341518cf70a02133c66f41d984f2074c0e68a63195e17f4037897f00d62a3c231825f05b9041e1e183df03b2110c00f8133129206042f585f10bda17142eb86370b9234d423784bf042a0fa40de8a63170a2d4c01381b517022dd408382e5171908564a485eb0b8a17c42eb8443003e17b42e48d35015202b41ae8223036a08545448a8305ca2a1a1f4c9490bd6183422186d9000e00fc10381dd0c1633da0ecc3c3088604cc0dd8caf04a625240c085eb0be217b430685d70b9211bc25f81d90c12181c30985ff03aa02b46e1800719ee081a1efc9cd0c3a01bc2268bdb04be2f5a1e1c4430786166c56543c38342110c11180a91595088e10082b9037104ce1e18b1902662d545cc844307be27bc00f8043044629940568dc3077e1e0c2e88b97039e074c25e8c2116d62e5440f8397089a075c1ecca090401088e5cc89ef07862c640998b550086088c0eb88a5184217ac4a4422384462afc1e18b1907b22e5430083e884470f0c58c8b9902662d544f7844301fe117c4a481810bd617b40808c210b92339423782230a02130430843e1889a0cb424f43df973204cc5aa80a907862c642218acb13dd0efe19280ad1b5504ce09981df16d60f0c58c83bf039e29921dfc133036a2e4c4f781df16d60f0c58c80ff157e07341ec8b94826727bc1ef813314ca0f0c58c81cf16d61d9c41c413391ce04cc4ac83e082670f0c58c83bf172a0f84099852f07d307345b543e58a16250a1f0c9ef07bf2afc07f81b517250efe0da8b9313de0efc1ecc14711ce25621e1c9ef036e2e4c68083bf81fe2afa091c1b702450ef60d883bb88aa03ba0a6c14d067a15fc66343978afe0cdc250437b90ae190a16ec1cd03a62e043008a86858b040c2248cc902b10aee63e83bc8563003c0098d190f850a5e10081e5037109b62cf85a7123e1cca119c201049e0a42114c4471a360672113c5bb031d08761df83bb0b1e165c1f48420843708cc10e4215902e12b454b420f8516147a0f4c2e91109063e29c85050a0e1fc20c2c47f0c81057e0e3878082b7311c0194155831e1cea098c5b50fd6124429d412f8cfe2b42091c1b101dd04861d98770822310240ab410d866e2692084c17703d103e651083671361025e35486af0f221b22031c64f00c326640e987768067025c18a803303fe02a468080f903e6018404388f50f1602646a98405081206d42fe892518fa290403140f98066025c01d824d03f603e40f98061194a33bc08487eb108a1fca084cc6b08e6251c38e870903fe1c7c382815b0ddd03e60ff8925053a0a5427d8087194a052c09a81f311ea118c19f80991ac601bc4344097807600cc0ff809701f205ac0f98cc71a920424070819319a6055458b856b0fa20bba07cc03301f21f1a04bc24d03f607fc4ab8da102d607cc663880309f604340c98cd3058a02d458b86550fe624fc04b410d81ca1912084cd53089a1aaa07cc19301620494440409b80aa31bc3fa403b80c203e401d878b080a00cc0ff8409124a31f404d81f30ece17f46a981b7036a0c5452080a900c503e60fd8251006606d404d803b01c21d9c69e8b63194a04d46d080f9018a1b8c32e80370f660bbc40e82ea81f3139411287aa81a3021c4ac409b8076021c4ac8032807700ec01981ff1b4205ac0fd81b503e60944250880300c2064c66982c5016a02642fe828f0cce089404bcd1f05d501860708032807700cc01787c70f7201f40fd80610d7500ce019803b03f606d40db874101521b3c09880db15c22b7c55689bd153e10fc565405f8e221c7c38486cf021a1c7201dc03b0066017c04b840910a5025e04b83c303f6017c0da803b05de0bb416383c30526154c2ba849109be026c3b1815281370f0c12885cf0ec9025e01d803303f6017c0f9816b047e0a4c12981ff0a521c7c37786cf0b66025c346809a812f062c13c829304a614a415886230c0a1b3c24c84910afe1c5c04b81bb0f0203e43cf8297065a) (q (ReplayFast.packedGroup 6 0x1e4c017822104aa1dfc39280b9048a081c18e8470837f047c0db81231a1a02a43e980090042010c15188ff117623a43f381d1037e015443787df0ba2236c01788250b850a8e08f81b70246343405482a305560a9c38042a38012146468188b3054a0a8c47f42a580860084220845f0aed0a8e07f8848804f110401342a1877e223213ac2e7005e0632139c19b03a622e2134c44b0e2a321c224425d8f7a0d3a02bc3ab07ae005402b406580ca0e641cf83871805096619684548137011404d41438f621aec0a1425794622b7c10d8aac83bb129c0ee4059808a0162123c6dd1b8908ae21c836e83c715ec0f1413d805e04f2057c59f015d07de050830683c312040f0403b83fe00ea0e5c5970d35071e23d896682330aa408c419780220c0a0c4c00b11ad04c60ff803b1862322424e40e585fa1e1a05ac57b0af22b72034c31100d20c2a04ec99d013a001c1c38a94813b0e141cf8a3480cf0e144e2405f9b6a017c55483871681017e1c2839f154900ee0f980670902027401d805f093223d42c6405f8c02368401d84811a3a32bc3df87d3045600cc0e3800d002221f4123403b83e6120404e805f007608ac30081c7195e0034008801500d63314072892502c608640d780b51b4209cc0dc40e58902071c00a800d0c02027402f87d300ce00ec115849912fe086407281971b4e2822072c437198a00cc098870112c2234202fc0670456039424c88a90fa612040f981c7195e25fc00880150066017c11d40e5807625d43df40b583ee065c30080b480cf00ec4ba8842807707cc01d84a100de18043df844d067e00ec25087b70c02072c11581bb04ae06240cb815b03720684145871f0e1219e43778623094e332a02fc04d087606ac10c403b80ce017c01d80e5195e08ac2a9892f0902071c00887d3001a091a01dc05f0456019c24081c700221f4c12c88431a92113c0d7803b0371096624081c700d601bc3378caf002200343e986010932368419f82e500760f3c32982470d5a25fa123c5530aea1d5c090ccc50371017e1158067195e152c24081c700d6072c07283e5001a33140dc81ab00de19bc090849900bd0486240843b0422261a072c22b0fa600ca033c48100ce071c2bf897f00d632bc1088015001a01bc15581cb192a0bac2b9856b0902137c21d8499081a1eb469640678afe18040e5822b0902071c657806f12fe00340338c9519060d8c2068499033e056c20040678fa612040e38015001a15fc4bf806f039608ac0728c95048e107c10c8bcb0bc236440908067032e00cc484836c848f01ac2b984810b3e144410a85628397120412381f30c02072c0e387671311091e0f9824684af12040f08da6848f18040c98481094217f43e98c99001a00446d383af0f8508de24087d308a5078e3e9878909ae078c4bf422b83e61a5c22587bf045633a430e422b889616d42408569018e15c40b9861d038e003400a819f1b2609340dc421f91721be40e88858820b16ac082421d94922c540e88b06842b12642a68832834b11ec25d412f889a221a083c44b093901961cc81ac800f001c57481a500ca113c4e581b1036e2c1455a8ad10ca20c5418b849f08fe2bca032c00715d22aa40328a83000e2ba40d28315064a0c5c19184a114722bcc58188a1011d0196554812f000e2ba40dc82eb00ca0c545414065955211ac1238a39104202cc05881f303f6001c5748cc71506001c574884f062e0c8c5798b030ab201943f7847f068e15fc243857307ba101c5708107043904be4e582151609001e4e58b050b8e2aa40978d13147206940e781d315762b8424081df1a3a001a02cc05b003602b402c8c18842b06dc0da812f155106960d28a3913962c1410f812f155206dc10a421f83ea07f458281b1036a2aa4221821f15da01440a4896f15a1087e58289cb034a28e425e8d550cc617144008341068608aa0d2c25715522c144e5801b03fe12f40568237156a010c22f80550ba217646108669034a10940db81fd043e14643528ad0846f08dc12bcb05139612f409780ad08f22bb4235824780e6066c0e781d315762b840ef8b050c7a272c24588a3000d068e221837b10cd04be00f8ab508be110c0cd8043025e28e4056878300aa12f40e985d11842068c0eb83c2825f2ad40978d1315d104be22f8043048e0efc0d281a31472087c0eb82570ca21324568851904a204bc30081cd1575095e021845f048e068c0eb83bf14720c8c5818601029a2aec0e68ae0848f010c221801f0bf230842eb86370cc60154626835d123908de0d88aa884571564579421d98e60a0210dc0ad11c905460bb816f02a1083661c87b502c1016631d85c5008a0d0c02c82d082f3129432940f5991e08da014c0170052129407a821c829316ec4354147828e262c5e74147828e2f0c1c48bb0828f30441c28bac805f051c5b181471a26047c0bc802f04360e24697890f028e0524106421b80e61be448d881b039a2362106c2a9054e0a02017c1470292344c08f8179001200bc10681b71206266c3e083330ca20c5c4b5420d828e344c08f817905560a9c1c481b71a0634bc38088f2828f344c437811f02f200240a381b7041a265447188fb01ae263a106c009041a0e6c3e0899b06461942106c39b1205051e1068d0d1a2621bc0a381791a2601cc2ce85950b02331c18a84aa841b) (ReplayFast.packedGroup 6 0x2062bc857b0102304c0ab85690ade039c0818273089635b447a8111040206541608125198200b2088c5690ade039c0818273059902062b4856f01ce040c139844b1ada021c19d808110fe0a3c016829107320d52073c4d1089613dc011c4ef0ad2008c24684ff04e5008e2bd85690af213b427785b501ce0aac08182c50b12141c3f587ff0a8a2dec1428117004604444598c6302ad008e20e81350045045e6898d1f02ad008e0118d01022d04d61e382c30046340436a837d1712073459f411797a62cc40e68b7e822310745ef8b43039a2e2a073c57b0af213b427784b31b7e08cc0c98d6d010e044467d80c301aa045c01b82b681ab00344564003800605a2024c4910aea04d409f856d0666218c024406f909613fc1284057853a0a2c02b87130739015e14e828b07f900d60ff812f005a11fc6a588c7006a0bac17780ef00a207f403780e701aa015c09d827307b6104c0a5836d06521a9c03b8522827703bc1d888050a2e0d24117832a81cf07d40a440d5825e0bbc3a1812f08fe035401a859281ab04bc17588c703fa0bbc68580e7027604fc1e787c505aa195406a413b88fe0a6467c869c81cf11fc60a829c80df04bc17582ef031e36542ac40698986124c23f82dd09fe15b415783470afe07f40fa83a700de01a41ae8d3101ce21a4466829281cf11fc0ff8311001a0b2c1e2406985ba15fc23f806909b21fe41a9817701ce233a034c1ff08fe124c2b6857f068e0b741d381f503fa0abc034813b03ee0d4c0bb816f01ce0d0418682b102bd0e9e27f82af030e136c64183a707ce01a201ac44b0069063e0c783dd078613b424682698ad209a21efc4d304e50f760c783c307af16ec29582550a66112c2768c8705590f0e150818f9a260f0c0fa85bb03fe06d4435818f0fed0f0e09181ff07850f1601680ee878700b40dc43bf88fe1d5419a877a875f112c2b7849104ea10ea1d5cd6f04ae10ba11ac16b00e108be11a822f01dd0e966758200808b0d0c0224153905a054a022c801008a0e921d4c201096617721ccc1e704010dfe5628059158d06b65df8059177101960d6806506fe001a10ac84b066611940f584b3042221d2033cc5b000e019c4e341ad80ca06b4003838515e900260048214828700240a14269801209a2087c009021d00a60048028817b002405e404180120102162c009058902ae00480aa81a30024068439180121eba1c4c00912c90dee004898286df00242b1436980121222169c00905a50d760048546868f0024426426b801209aa036c00900d90d0600486e6866700243b0432b8012105218fc0090dc10c76004831e862700244b1430f8012256a186c00910b90c2e004886c8613002426e4307801224ea0a0c00902810c0e004893485cf002441e42e18012105a16ec0090fe50abe0048832855b002447e404980120122155c0090a610aa600487d0854f00243c441538012054a152c0090f910a8e00486ba8543002420d40bb801202ea13ac00909bd09ce004849a84af002422442558012108a123c009084108de004841e844700241d7421f80120da2103c00906250766004830c81bb002406e41878012061a065c0090195049600481248207002408140d580120352053c0091a7a029c1d7412d8b2e04b20e8c009122602ac39a403d801200f20dfc2fb11f1063601d808e830734c433d8c8e823f33ac03781d8816b26f405a8a311a262b4c56f811f03062a0c54f411f95a602d4518831506460c5c56e8ad708fe1cdc393800707122b6205acadf016a2a7c08f8ad3064a060e0db81b115821944556411f816a171c54f40b5833601cc47b80b5000e047c00d807303060c544a5831900de12f40ef8256830702d4003811f089a060c56b805915aa0634421833715ba0b941c88ada831b078400d8073097a1314261835f04ae323c0ef846b036a0834698418392e6042a05ac0ad15be047c22684430336006c03980b511ee060c56a8c8100b212f40858ad6816b01cc193894b016a04ba0c1c00915be05fc5568783097a13743df81e30ade137c3ff417f890220e42358c8500d610ec41b8904823f2b4c07ec325150501761ad870e80670024019402f8b0e1d4a004c0091a2600ba004c00900ba311c07e8d0d097a201c08f87cd003e225a0b8c5f31781047e2e3802e81fb311c6868009005e068422680fd1a7e06e207ec05d097a06dc3e980ad0036002407e872d039e235207ec7d30036002444688590436224445381d111710176017805d0ef20b9415582a70fa61e3c0e78785036e14fc380879480bb1de43e987a30f1e060c2d38353001201743d4802f089a0cb4694830e81730cac123402f805e03f408f80b902fe05c41568785046e356a017c0fd023e0634017877881fb047c05c82ab054e06dc3ca81bf0e0203f46318d0281fb0aa415585a3054e0a4c380829501fa1ac20dfc2ab054e22cc682411f8172106408f802100120aac15381bf10de09d437c818d005e201c40787dd01ae369468887de837f002408f81a105560a9c0df820701520a9428c82510371081e08f8939017206fc103800903420ab411142078012008425e84f900ee1e0a0dfc2a1001102e605c87d3037e1be40c6802f0fc207343ec41bf80e609cc10f40b9823e002415482ab054e1f4c0db81bf0f761e643ca878f0882117c0e8886f0ef2))) (q (ReplayFast.packedGroup 6 0x30e3df892506160afc1d440c180da00b403e808300e600dc22680c1091e18d44c640c1805a0a8401b844d025e1efc39e862904d6030c185408380da00b403e8073006e113409782e50542020c40882db018210f428487bf124a1cf415d40c18182131413540c1805a0a8401b844d0182123c12a80c38a2a030a064c2b91241030e61388768183127421d84c3040e1f92041c08300da00b403e84c5089a00dc172848f03fa06d415084a901c621cc060873e810701b40168073006e11343df81631ade020c15c82bd01860382041c0a503dd01f6036820a80e70824036c1ff094203440ff887b02b5017617581451a6101062bf84970932124400485730af21fa443b400983fe00242bf8133004e15e429e8975008226e46b6404192ea08dc38088630a1e02440b3400983fe15cc2b585790082124424c833712620bac1e78275001207cc63f404183fe009c0768573081a352402e8d13089a042c6db816b07d60dbc020405d8afe009c099857905d601740b5806d02d20f3a036c1ff004e03b41d887ad046e07cc049405d85d607fc401805d00d703241fd405d804e03b46718d7d0ad615cc2bc83cf08ea250c49f81e908fe159c151405585ca04a2018c54f050e053a013c5790ae6009c24884990fd2102419b82ef01c204a2013c579004e14f40108031100615cc2b583930eca0bbc1768975019211541078368804f009c0358055079e01b4041807d00b901b62bf8031100601ac0138055079e03240f98b170e8208dc6a9897c80ab009c035803b0326101c02a857f0ae615e423a894307ca36ec189806d0f0e01cc53a8a6714de295c0e68a3d071a0962039cd1302720e54175406b80620e4a013c57f00aa01cc5338031004e113422a8843147a073452b40278af20154039806b004d01ce01888030ae615e46898ce300e60dd46dd874280e715e467189a11a260db2035ca75074229a202ac579006215cc02a8dbb00d60e4c070807302d604a40858db706dd04a63a1836c8193024416a8d9a80f7042c175406b8af215cc02a8dbb00e600c42bf806b032607cc3a08d5318a20bac58b83b1046d01ae018857f0af221da02ac0550af20f3c1f28475080e00c438880770d46064c03680c880ab15e4018857f01c200ac039805502521b3a02ac05506321154465405597520e845cd404d8d6a01dc4864043892e0ef201cc9770dbd00c6018848d092615ac139863502be0f3a018c021091a124c2b582730c6a057c3b2402781c200aa010c9f9179200845ac802714e20bbc176803116e2073c0d88b1e806305fc23585cd0ffe120402881b103be20e40f08c8511a234c4035804d01ea21f461c865f0bf605b424f83970eda1a5c2d284e2804f344c177402180620bc401380210086344c5d7891509f224641ad8631184218ec40f870f03ae18045b84021804200e2021c031004e0bc42e68043062a215448a40438086015401385d90c72246401ccd13175d009e464803105e2010c2e68a7110e2006c056805b00aa17542ec85db0c7201ec0138baf00720ac43328bc6856304ac12ccd01005500c60d081b91776010c2e6803114e2006c05680550bb218e40138259175d00c601883be853316c4293867d0c5a1e92146c5b10b5a1dca06cc0c5198102a60858db7069901160548167005612e406c8045025601e45de8bb700b227ea022ca6d14d601144d34285943a0d0c50a426b857e1702134c0330371096e184856f03b20eba107c1b903e6070a106c20f0e4107761b183b5186d070e64783b5030506ae2cb8cd4831b0094396414d906218d441a41438626081c44940fd87f2230202ec4a5028500ae02e8a2f0056083202ec9bb159e02b40158ac3089a017454e81b9029a11e4562817f158e0c6c0e780fd156e07d426184c5105632ba0bfc46b089a11fc0d581dd0a2634c20a6c02b158612f407e831b02162b1a07ec05d153a06e40158ac3089a073c55b803b1086070c65787bf0402042c19b828d0a9605fc1bf405d8056171c561402b93762b3c22080fd031a00ac51780ad04b500ae56784411376063462686310c76308407e844f005600c40a683bf04b62adc02e8ac684b706c46298aaa831b03f4192826b145d03f601584bd05862a7407e8a2f031a0c5418b8323158e2b3423f81850e4e0db20c6ca83153905364dd86011042075c40f8aaa8057053455b825b145e0b0c41080ef00560c5418b8323031a12845638895159900ae12d8a2f029a2adc4108aab00562b3a0a6c25b145e09a454e81cd158205345668323150509a613489ba84d700c4135426984b628bc018826904d70c5c563844f077d09a6567802109f206c4555425b959e26ec22080ad06c9091e2b781028467359c43e4069898a01a2117c6d10686192431f420d9a262b0a0fbc8c719cd0776196844d021600fc13941ab83ea042a0cac1610356083207acc3905c6119c07a416987ca2422076c0ed004608fc1f282911211048e2e3812281db08fc148896e808f03b461d845f123a011c61782d082bf13cc2468493086e09a4498414b84aa128a0a4c4ff046d04ee5c88a99039e2d2a09ac2e905521b940dc412d877606e208bc247061a0eb408b4125852a04b4490411786c2040a088c6050c36096c0ee40cd819a135c40c40cd8af6135c29585b5049a0864066801504d5039e0dc81f50dc9) (q (ReplayFast.packedGroup 6 0x6e43378377030501160ff84a100660024401806b0b6a11d46dd87a1016210c423f809110a203cc07a804503fe12842da862f01b50116019800903fe164c00180451b1903d60ff84a1100602c4019806b0f4200242da8dbb08fe214407681471a26347c42940f383fe128440180b1006601ac3d080090b6a36ec23f88511a0211542c940b1806607fc250806b0f4211d46a48153089e113417585b5016205cc06dc1f3026902c6019875f027d01ae0ff880300d60f3a019c0b10065032e0ff844d1a26042c19b816b0ed902c6058857b0af2020401d81ff01e6352440180cb036e344c0b58005019b0fcc46040cb816215ec0ff80f3030a15e4136878703f60b9c401844b093e35240658533007603342b48271010215bc1758155100a1f5c14080b50daa036c36f40f3819614cc05880cd03fe124407982eb04b60f3c63f81fb036503ce22580b10a6612441728cbf02fe05640fd822c819702c406685690ade112c01d81ff05da0bbc13a810b0196124419d82c90ae205640fd804703760942065c2ef036e07fc08582ed016215e42bd826d0f0e15ec0fd81ff05ce0edc2bc826d03e606242b482ab00760334040817f04a219ec1128d7d01671d9445e40b183fe00f2050c765004101d60058120807300e40318074810b0bac00bc44d02160d441a7834d01520e04050859f0b2202c416487db0146005c4aa82130a721d941e78085004102c6058844d021a36da058c02d08ea21da04cc44f061501fe21a80f2805f0bbc17682c705920144235802f00fe0cbc3a981f3016202cc06581af0306084c3f1402f85da11ac02882ef05920b1c6d081f3035e027c07a820f191e060c01784cb0d5a08cc04c81c10321027e0b58da100a2027c0df8439042621f400a86870422260418041bb836a08f20d9c3c904a106b653a81ad13fd063653f859b16be281c596818d17cd065e4f88b9f16da2e9c1178b9c8327038435980b50d3e0a1c34a40c78b6a031a041c56f0105010e0db8042832300340cb418f8a1a08aa0c4c805038505fe2288d5c82e7004c0c441698e661f2a0b3c2790e3505964a2853682ab10e4169414b89320e4209cc481038d04662198698815f13441ef40ab91de12c204ac44b1a96128c0558d3280f30eb4139407580ea1a82031c0790071000e04a8003098a1134031815f094624dc23e82cb08aa002c0734063812a000c262844d00c614ac1eb814a80c70254001843d036e063c05781ff097a1314261844d1a3e0b2c00e800d001e0c340fa81b50bfa1a8403181290d7e02b444b8166812b02bc00181ff098a11340fe81f5012a0b2c42a800d0bfa04e408c84a3038e0dac0b2859b0d4104660fa844d059600342fe8855036a06dc0fe84bd098a130c246811902a9059e5258a2d071a290a0aac01900c604a435f88970e0e1c0c13d89cd043628fa09cc003089a131426181d909ed04c644b8a50812b115400184c5098602540ec84f5192615a40b981b8812b000c0fa81fd015e07fc26284c3089a347c16588550016003435087070dda17f40dc809500c6064405685830e0609bc04e82a50b2e1b941188270824f07fc10440fb898609cc236803e8193257406440af800603ec226885f019e222413982cb08aa003c05781b881f7000c0fe80cf089a22241398069098a130c246857f0af60abc27f8d1f0596003c18680fb05ca019207dc455037222bc1a582ec819f11344448273098a130c0fe81f5019e0d1c48b40cf88d21134444885f0596002c0d78231124102be05780c880070e4c22688031ada127c23e8003019e00cc15484f6819f000c68f8cc71a2605ac4c486df089a127c23e810b1ada0024022c2e51a261e1c0f981fb05961154022800b0b6a04d2001c44d093e11f40858d6d0f0e331c0f981fb0632055406780091a3e362414f8131004200ac38580fb020227d44fd87490e9e1bcc1a28da9037a18ac3988003051e049c36f41318272090442086fc819f331c22681fb00660334040857b184a04c436f84b700ef036c05a4047802a00342818234806b12f40f6871100ee130c26281fd0e1206440238723090a0a243128cab0bfe1c740ea81bb0dd607d437781bd006a1c141a6886906c60774641404783fa13142618711092612340fa84bd03da1c240c880770dde02542c187050aa606cc157884b09fa13fc38c87650dfe1c8438080cf05321bec274862706b2196430980468233154c4258118806b0bc425e81ed0e2201dc2b080950322160c1ea87050e3a00d4496415b9aa601b20a7c2b50cf20a32063c4ef018d05162cb8847063a08e2020c33f0082103a034c47f094601a424f413f879a0b8a017c161005e358209cc1ff0ea209140fd8d8882670c1c2b84129960e08740e681d314c103161a6825d018a138a061c4970595030606d854e817714f428f8720814f1474653407b99d6080403d8499049e13dc03d84d5014e07e43d540a7821600b203dc57b074a31c40b7807b069d021612187208107076405d407d8a66339a039c569048d01b6041806d0182021426182ed00fa165c0394085805a11346b7815d05da01f615483ce80e701b4016807d010601cc3608037089a04bc0708d0909521d9c36980c3091e130c262864d0252021415c813f04460a5405381e5104504a626284c31072208c0e440c38f7e057406180c91825) (ReplayFast.packedGroup 6 0xf40568060808b06d4011849703fe011c17284c301ee1234022800d0c8e00c46e78041036e13140078019000607f425e863300c6059c01e4047808e008c2468045001a191c22681ff036a1314261831f008200c46e781b70165011e011848d008211340da84c3098a0f5c02382ad05ca05a2020c02303fe00c422681f5036a130c2628041090217f40e28267029a212c02f80bc808b113406180228083011401886b900810116011893d00e90106011803103fa01044b88d2a8083008c0ff80311b9e06dc22681b50986131400782c9000601a4020848d063e15fc18680550139010601180310fa900f651f813114f900c622681b50046130c26281b703fe12f40188497091a020418f8209008a000c006800f061a251c182803d05ca03ec27f83ce807b3274495801d0e4201240298041023a013401e405392d2013428d89b280830f2c0208aff071a3002020c89700820c6c529404987960f8a020cb6502022ac2018c0310082008c19b8d4b089a00fc42f84c509860a944638059025e06d40fe81b7097a08fc02482ed00fa072c1548517019204e413f80eb031901260188023066e352c226803f098a130c152812f008a209c00783b50619010609380228063008c0ff82090046056c097844d03ea130c26281fd097a055c0a8835f0062352c4638003105e128c01f804101920954348804905ca014c18781650249014e1da8064809323140a881b5036e0bb402981350a2e0eb41f780568063008c0ad812f089a123c1648030807b2c2c4ec8b4504362d1a018c02303fa055c462815103ea06d426184c5052a045434081430062165c1338263106e208c08980d305bd00c601184c3098a07f40378272805305640394023805a042c2268023005200c419b8049124a057401e815b10a20192024c031005200b4004844d092201b4127892b00920802036c00900da2502038c07b002d01b6016800902160d44100802d006212442268009021612d421d82090052008c0db8765057221dc0f188bc8063008c0168009089a200c6a48db706ae210c01f80a9014a0afc1278249061d00a601682e5001200a404289408053319c011c02d0012042c011802905ca265a014c023005a0024226802900ee0d5c19b82c900ca01b407884910c6900a6011867b005200b422684f5199213dc0ac82a71ae209440f888148053008c016810b089a0f342c285090ab60ee4181817502da05f419b82c9067600a406a80dd00e2019409987be804700b4004810b089a11cc049824f010e00f426a80230af600c2043c009010d024e016800902fe021e4a0807785aa0212018c2b3006201dc2a74075805a347c24b806c80bf0af40cc4059889a326a02bc05f00ce02740e780ad171e11e45c1405586360c9c5c381cf167501262b480c6808f124c2468148808b34ac01640418af6128c23d857b0e9a07da01dc431087211fc1c04033862a0e3a017c31b00b100b6016800983f6011400481ff008e10bc0178d130082021c0688056805f010400481ff008e10bc4928045006600ec6d081fb03e6012401782ef05d60cfc23f8093079e1d0c2e0849d0762113c081840100aa1e2c13e86d70dd206041cd89cc80ab05142af402f80920114020800903fe011c217803300761134196815d0b8e0b240fd831504d2015413f802f0f161c8417280e1032e1df436680b502562302024c04503f605ac020800903fe00ec024844d0592057402a880880930114020800903fe011c21782ef05d60f3c3a182d519f20adc006801501c6164a020c00903fe011c2178163008a00cc01d83ed06620cdc19e82ef05d636840fd81f3079e1d0c2e082d5076202640d2830b04d2100408181a10916080c020840518b2211c4b78a410eb101062a181ff0082062c2ae827d0092053c65686230ede1bdc088873880931d1c3788745020a1cba023c009008a00cc01d81fb008e11d40358049089e11341348cb9194a183c3c380e507f20cd414e88c0809300cc02387a103f60024022803b00920bac19b833b0592032c66280550f1603f202ac29d124212a4458404983fe0024492849d08fe1f8c01980470a7a01ac0b1813f191e01d2023c1ff10f60026022803303fe126424880090b6a1fac4988153061201cc13a846505d60b240904009801207ec02340098066002402281ff01023294458878b03e634040248268808f01142488499006600ec02a82ef05da0cb419d82c91b42011c058876500421c0411d809f191d02c6164818f0c2901561e780b1019a0114380814b016215b42bd8033079e011401d859f0526038402a82eb067636840b583c101e609da066c56d0aea01142488499006607fc28a8c3902c20b743ce829304c20852058c03300120f3c05880db01ea0334172892281eb0f3c019828301e701143a180cb0d59036e01980450076036c3a1826f0676171c14088ca81b700cc00483cf016203341728146819b0114248849905d6194c19d8da0816300cc00483cf008a126401d80e109ee135426b8c65050230e405a8701174a0e1c5d04045808a07fc05882ef05d6112c18482e71ada095c42d40b1808a00cc01d81ff094235244018009010215ec689816b000a1154066409194f60c6c5ec406b879a14f2022c1ff006612840048803008a25d4176849f01220bbc23f81f31a260b2c22a816b001e)))) (q (q (ReplayFast.packedGroup 6 0x8c0d68027012e139c362402f804606e400a844d002e0b2c2478d13004b1314261802500460bb423581f5087606bc0c38c39114626a200bc01500460b2400b402b802a008c24b802988aa005e06781b8802b00dc014804700e20b94011802f089a00a401b804700e206e408582d500560cdc16480410b32028c40586890352069c00a829101be0dcc00b84d700c9011e01780410b3216442cf80230372079c1bd402f805e00da020c037059211340cf8029006e008c024801b01b200a401b8491066e1134011801700820b940268931008d01360118049810606e2023c87702961eaa020c49100460bb40dc825b08d6359c0324037821600a4226802306ae35b440182cb08aa32742fd800f002e05bc33a8296805f1134164819e8053113425082c9033e21ec074844d09420cdc014833b1ade25042fd8151006e12a400d402989420cdc226815d1ade03a401483f90bca0ffa014c44d0f7e128419b833b003602dc09d82c909420cec19b8925089a05746b780e9004600a4469890700c900a63638ced0a7a01ac17288510182019c575809d005e2bc2013c0ad14e629ac536822f14ad006e00b8473001200dc226802300360034172832d018a250424782270ece009a00dc017089a327400b80230a7a11cc0048d53065a00a44a080770eca008407080ed003500a61968017004614f42398d53092e006e39080e112c21b4c010876b1af1005e02080090036008c014844d008e00341728491002e24c443b80490c6a1af40dc40498036011c0148023001a11342488931079d011e020810b0012006c0118029089a0e4c4a0833706761244164808500ee0d4401583d91351010600d8035892e00d200dc01b004600a422684c5005a0bb429e81b908d607f40fa848b1146049405d820d135e09fa016c12f0046003417283150676089c00087231b66001c07f81ac8037128419b844d124a0574074802900120b244a0807710a2006a014c0470082042c004844d00460d44016857b010225fc6e783930592124403d82e5005226a463f802a805b0c24085844d0046041c21784a11ade1efc01d802d04ae0cec16483f70055011e020804580122502020c44d09860a842468028807b008c0af82a10db500e601c83a10ee900e6003838b17f100c622684f1015e10ba015c1b9004a11ac6478351035d009e0bc83ce804b0144176401f843218cc2dd8924803b002443b401b821223e200cc30908960eaa000c2e50036003419d8019003a000419b832d089a007c5148a15000e28741c381d3144a281c0e789eb0902047c1328a2b0886117405581a3097a278c24e81eb0eda15d40a58312803f006c006833b003200740008337065a007c50c839f1385007e0338023088e06742f5863b0c1a0c5402d8025073e284400f83430e1e0bdc17a89e908ee0f4464286ad04a626144f6402580b6008c223819d0bd618ec18a802b138e27041a182f705ea10ac1f882290a3a272200fc63b184227ec4f0834308c20bd411083d10d5a27b200dc00d0032277c19b89db073e26da00cc001001a0cdc196831500460b9400c89cf13ba274c4ea89df13b6147421f845d00b60d0c23886630b8a18ec16782f507460f441e98cf513ad00661728001001a0cdc19683150046009400c89f313fa27ec4fa845d00b60d0c5e085eb0b8a18ec16782f507460f441e98cf513ed0066000802505ca003419b832d062a00645158a1d00b6006c0b8864a803700341968a1d05ca0a1419b8a29062a0bd41e98473144900660128447033a17ac2f7863b0cc200645098a11141e147402d8cb5084e10a417c83f109d500660128447033a17ac31d85c5014e286c513805b06860bdc17a842707a20f4c1678a23074633d2000c00d065a0cec01189b51346269c4d6844713660b9428e89ab06860004053400d8046344c172801b003e32543d380190082009c006800300720c6c1b38a16803f006c68f800305ca344c0118455003a007c1938027936a268c4d389b3014e26aa00fcd13089a0b2c00d804101f1006e22a801f1a3e000c6898027007a00c41938b4900362d2a018cd131a3e007c0018027006200f607f8a2c8063000c00f844d0596003468f831b007201040184039801202e40978305128e00e2013c023147a0c9c18d8b21163a009c097401f8082007c68f8d13089a0b2c006819b0006008c0dc8839008a00f409480cf072d0116011844d059600340dc883900d204a200fc0411a3e000c17280230012007c25e8017001212f41ab401f8886007c0228769003e2f042f685c9084a147407f8006808b3554640866306b21112020c44d0596003c0208045118e352c1ba803f00f10116020844d0596003c2db848d09860e241868551055d0106004844d0596003c2508d49100636dc1ba8117079a15d443b403d807a2f3407f8b00807b00f41908a93070a2a6a01ecbfd070a2fda018cb3d16720e34551401b9a26291c00d82e5166e10fc28e80ad013500b621c82ff0565008e016803d008e12040da844d004607fc26184c5008a217c020805903ea0714345814d0062373c0db815b003a12f41e7876507f2302c5b488971685011e226802303fe120426184c5036a07d40e2814d0bfa004400681e1008200c40fe824d0332043a01ec045004607fc0188dcf036e056c00e8041036a07f425e828b0326) (q (ReplayFast.packedGroup 5 0x128400482e500520b6416a8925004611d43d080270d060d441b883310b25009e01381348053000c01880010942002417282d50046340401a887b037200a402e833100021284001803100123404011803501c206e417282d510f600a402e8335124a1d9c41c87a112a6342c18a80368053092c01440378ed60e0c34981cf15062dfa01ac003000200ce0188d95001100c60008044805f00042b785750b6a0072001c00305dd006600080188013002401d8106805b000424e8d6f110500ae00084ed0ad20ebc015400980120212015c00900f500a600481a6804f002439540258012022a010c0090401006e2258ce70d1201ca00bc00100120e4a00ac001089e24ca006c2eb0007002400a8001806a0034261800100060254176400d8002000c176800d05d5000e091800305ca008c07780270036005c00181ff004611ac0288805191e1adc09f80010766231c0fa84c3098a07f41398d310916009448880290e42008413f878d0b2500a60ff8023027a199c3b3878d00660ca40a34027802e0a8200dc4c5003500860c0802104be00e409e8204804b211c14a401b895e000400d859705ae008c00181d11b29008659689791635006e011800305ca03bc0fa84af0362188409a8d950005005e001802305ca006c25780ef111e005a00dc00305ca008c07780030926201444d82728007008c01080030036057c01180ed0141006e01380030042000400d81ff12ea0bbc251812f00fe0d7c04686c31aa6304a001c0210002008c01280010052352c0ff808f0986006c262897505de07f442f803f025e000c1af817702f6327c13e841107ea0242014c4c30926009c31082d7111615342db80230086039a013c0210002008c012cc8f0259008616d802109860b82010c0230cd6000400d88c719ce00840fe820c8043006c01185bf0cd625844b780208037000417780230051005e0fa8d308003123c24a803d00020bbc00b82ea8003125c01182a1044e00040fe802680030b2419d8337092e04bc247849503fe1a0426184c5006204643f8802503ea0b946578001036222640d5846c80031a0401180010036085c292865b017d009e0138497006207d426284c3004a0b94164833b066e04bc24784950f560abc01582670e7a194c10f814318fa06c4016402b82ae305c329821f18f9009e24b833b066e07fc1fc8027051624043514027892e04bc0ff8000804b125c09782c90046125419d848f004a048200bc495004603bc1e781f51a62130c26281948003171c68980150056113401180170596123c01782e50542089c26184c503fa07d400080230372068418a82790f560654157870104ce) (ReplayFast.packedGroup 3 0x72008c013000a005c005800102c62494184854519a9002e2a88031005e0bf43468581115e046c6a740058026005c01a80370072002c17e8685067e0a6c0008163124a005c0448137198a0014013400b8002058c0118c8f05c606e40058011009e012c00a8141004900e6009803505d600de000892501d211340ae8cd4806b005c011857b092212644988019879e000a009c019001e33140094007800e2af406b8aae8027005c20180190026218401340198006005c2018001124a0dd41988023079e006423a87a105e600c2009c0170662100c0008163001e004c45580338896113c013c003000200cc00180310002))) (q (ReplayFast.packedGroup 2 0x8401180031ade0b940148005062a009c0d88cc5001e0de400c824b003e26fc1b68ab303b6194407f8006802700c400080230582163c2de801b00390046019800b8062006400b84990922008c0158930800b004c00b80010046001400580370022005423f82fd093a32e42054015800224940118cd50f42) (q (ReplayFast.packedGroup 1 0x32000c0170002002c0188925001200446b7815d05f600b41a8816f0042004c00280030002095c19c40058016000449280170062004400482fb06a2) (ReplayFast.packedGroup 0 0x803105aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21657 : (runProg 6 (evenMask 217) (s21657,get4 s21657 0) p21657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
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
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 57] [30] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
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
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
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
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h36 h40 h48 h68 h76 h84 h86 h88 h90 h104 h106 h112 h116 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4405 u26 26) u48 48) u90 90) u112 112)
  have u81 := (R (R (R (R Z4406 u26 26) u48 48) u90 90) u112 112)
  have u33 := (R (R (R (R Z4407 u26 26) u48 48) u90 90) u112 112)
  have u97 := (R (R (R (R Z4408 u26 26) u48 48) u90 90) u112 112)
  have u12 := (R (R (R (R (R Z4975 u26 26) u48 48) u76 76) u90 90) u112 112)
  have u22 := (R (R (R (R (R Z5336 u26 26) u48 48) u86 86) u90 90) u112 112)
  have u100 := (R (R (R (R (R Z5547 u26 26) u36 36) u48 48) u90 90) u112 112)
  have u42 := (R (R (R (R (R Z5568 u26 26) u48 48) u90 90) u106 106) u112 112)
  have good : Claims4 f s21657 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6086,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z6829 u68 68),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2368,(R Z7834 u116 116),Z2368,Z2368⟩,Z3531⟩,⟨⟨Z282,Z6214,Z282,Z282⟩,⟨(R u22 Z1508 22),Z6993,(R u22 Z1508 22),(R u22 Z1508 22)⟩,(R u118 (R u113 Z2733 113) 118),Z3868⟩,⟨⟨(R u12 Z580 12),(R Z6484 u116 116),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1901,(R Z7167 u116 116),Z1901,Z1901⟩,(R u63 Z3025 63),(R (R Z5519 u26 26) u90 90)⟩,⟨⟨(R u79 Z753 79),Z6674,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u42 Z2140 42),Z7452,(R u42 Z2140 42),(R u42 Z2140 42)⟩,Z3226,(R Z5959 u68 68)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6112,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1343,(R Z6870 u68 68),Z1343,Z1343⟩,(R u127 (R u79 Z2446 79) 127),Z3613⟩,⟨⟨(R u79 Z341 79),Z6256,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7043,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u118 (R Z2803 u86 86) 118),(R (R Z4817 u26 26) u90 90)⟩,⟨⟨(R u79 Z660 79),Z6536,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1933,Z7234,Z1933,Z1933⟩,Z3089,(R (R (R (R Z5582 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨Z917,(R Z6713 u68 68),Z917,Z917⟩,⟨(R u42 Z2156 42),Z7637,(R u42 Z2156 42),(R u42 Z2156 42)⟩,(R u127 Z3258 127),(R Z5992 u68 68)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6152,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u12 Z1400 12),Z6907,(R u12 Z1400 12),(R u12 Z1400 12)⟩,(R u49 Z2544 49),Z3649⟩,⟨⟨(R u65 Z434 65),Z6310,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1655,Z7107,Z1655,Z1655⟩,(R u40 Z2876 40),(R (R Z4894 u48 48) u112 112)⟩,⟨⟨Z711,Z6567,Z711,Z711⟩,⟨Z1977,Z7282,Z1977,Z1977⟩,(R Z3123 u116 116),(R (R Z5739 u48 48) u112 112)⟩,⟨⟨Z1069,(R Z6739 u68 68),Z1069,Z1069⟩,⟨Z2241,Z7673,Z2241,Z2241⟩,(R Z3316 u112 112),(R Z6026 u68 68)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6186,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1479,(R Z6943 u116 116),Z1479,Z1479⟩,(R u49 Z2610 49),Z3765⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z6411,(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1808,Z7127,Z1808,Z1808⟩,(R u113 Z2958 113),(R (R Z5168 u48 48) u112 112)⟩,⟨⟨(R u15 Z731 15),Z6612,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u40 (R Z2052 u36 36) 40) u48 48),Z7356,(R (R u40 (R Z2052 u36 36) 40) u48 48),(R (R u40 (R Z2052 u36 36) 40) u48 48)⟩,Z3177,(R (R Z5853 u48 48) u112 112)⟩,⟨⟨(R u88 Z1158 88),(R Z6775 u68 68),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2340,(R Z7724 u116 116),Z2340,Z2340⟩,Z3437,Z6058⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z6091 u116 116),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z1257 u17 17) u26 26),(R Z6842 u68 68),(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨Z2394,(R Z7841 u116 116),Z2394,Z2394⟩,Z3539⟩,⟨⟨Z291,Z6219,Z291,Z291⟩,⟨(R u22 Z1515 22),Z7008,(R u22 Z1515 22),(R u22 Z1515 22)⟩,(R u113 Z2744 113),Z3878⟩,⟨⟨(R u12 Z588 12),Z6495,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨Z1913,Z7177,Z1913,Z1913⟩,(R u127 Z3050 127),(R (R (R (R Z5538 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨Z758,(R Z6680 u116 116),Z758,Z758⟩,⟨(R u42 Z2144 42),Z7475,(R u42 Z2144 42),(R u42 Z2144 42)⟩,(R u63 Z3242 63),(R Z5964 u68 68)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6130,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1370,(R Z6880 u68 68),Z1370,Z1370⟩,(R u49 Z2515 49),Z3617⟩,⟨⟨Z353,Z6272,Z353,Z353⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7052,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u63 Z2826 63),Z4837⟩,⟨⟨Z688,Z6547,Z688,Z688⟩,⟨Z1942,Z7244,Z1942,Z1942⟩,Z3100,(R (R Z5621 u48 48) u112 112)⟩,⟨⟨(R u84 Z951 84),(R Z6720 u68 68),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2214,Z7642,Z2214,Z2214⟩,(R u127 Z3263 127),(R Z5998 u68 68)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6158 u116 116),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1425 84),(R Z6914 u116 116),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u49 Z2551 49),Z3665⟩,⟨⟨(R u65 Z446 65),Z6318,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u100 Z1751 100),Z7112,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u49 Z2920 49),Z4903⟩,⟨⟨Z715,Z6578,Z715,Z715⟩,⟨Z2016,(R Z7287 u116 116),Z2016,Z2016⟩,(R u63 Z3139 63),(R (R Z5792 u48 48) u112 112)⟩,⟨⟨(R (R Z1074 u81 81) u86 86),(R (R Z6745 u68 68) u116 116),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u12 Z2252 12),(R Z7679 u116 116),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3320,Z6031⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6194,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1490,Z6972,Z1490,Z1490⟩,(R u113 Z2635 113),Z3800⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z6450,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R (R u100 (R Z1866 u68 68) 100) u104 104),Z7136,(R (R u100 (R Z1866 u68 68) 100) u104 104),(R (R u100 (R Z1866 u68 68) 100) u104 104)⟩,(R u42 Z2979 42),(R (R Z5188 u48 48) u112 112)⟩,⟨⟨(R u15 Z741 15),(R Z6620 u116 116),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u42 Z2084 42),Z7388,(R u42 Z2084 42),(R u42 Z2084 42)⟩,(R u118 Z3208 118),(R (R Z5864 u48 48) u112 112)⟩,⟨⟨(R u88 Z1165 88),(R Z6789 u68 68),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2345,Z7744,Z2345,Z2345⟩,Z3467,Z6066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6099,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1274,(R Z6852 u68 68),Z1274,Z1274⟩,(R Z2398 u112 112),Z3572⟩,⟨⟨(R Z298 u86 86),Z6230,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1542,Z7023,Z1542,Z1542⟩,(R u118 Z2787 118),Z3885⟩,⟨⟨(R u79 Z645 79),Z6512,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1922 u97 97),Z7197,(R Z1922 u97 97),(R Z1922 u97 97)⟩,(R u127 Z3061 127),(R (R (R (R Z5555 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨(R u15 Z766 15),(R Z6691 u116 116),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u42 Z2148 42),Z7485,(R u42 Z2148 42),(R u42 Z2148 42)⟩,(R u127 Z3250 127),(R Z5972 u68 68)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6136,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1382,Z6890,Z1382,Z1382⟩,(R u113 Z2526 113),Z3632⟩,⟨⟨(R u88 Z382 88),Z6280,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1627 u24 24),Z7060,(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u127 Z2846 127),Z4868⟩,⟨⟨Z695,Z6552,Z695,Z695⟩,⟨(R u118 Z1958 118),Z7253,(R u118 Z1958 118),(R u118 Z1958 118)⟩,Z3110,(R (R Z5676 u48 48) u112 112)⟩,⟨⟨(R u88 (R u84 Z997 84) 88),(R Z6727 u68 68),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2223,Z7648,Z2223,Z2223⟩,(R u63 Z3271 63),(R Z6008 u68 68)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6167,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6921,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u113 Z2575 113),Z3691⟩,⟨⟨(R u65 Z452 65),Z6335,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1788 u33 33) u36 36),Z7117,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R u113 Z2940 113),(R (R Z5114 u26 26) u90 90)⟩,⟨⟨Z719,Z6587,Z719,Z719⟩,⟨(R Z2027 u104 104),Z7296,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3153 127),(R (R Z5812 u48 48) u112 112)⟩,⟨⟨(R u22 Z1084 22),(R Z6753 u68 68),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2295,Z7689,Z2295,Z2295⟩,Z3351,Z6036⟩⟩,⟨⟨⟨Z244,Z6199,Z244,Z244⟩,⟨Z1495,Z6977,Z1495,Z1495⟩,(R (R Z2671 u20 20) u36 36),Z3854⟩,⟨⟨(R u79 Z551 79),Z6460,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1871,Z7148,Z1871,Z1871⟩,(R Z3012 u106 106),(R (R Z5460 u48 48) u112 112)⟩,⟨⟨(R u79 Z745 79),Z6656,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z2130 u97 97) u106 106),Z7429,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,Z3215,(R (R Z5871 u48 48) u112 112)⟩,⟨⟨(R u88 (R u84 Z1213 84) 88),(R Z6818 u68 68),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u42 Z2354 42),(R Z7763 u116 116),(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3495,Z6071⟩⟩⟩,⟨⟨⟨⟨Z35,Z6104,Z35,Z35⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6859 u68 68),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u63 (R u15 Z2417 15) 63),Z3585⟩,⟨⟨(R u79 Z328 79),Z6250,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1550 u86 86),Z7033,(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u118 Z2796 118),Z4762⟩,⟨⟨(R u79 Z656 79),(R Z6524 u116 116),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u40 Z1926 40),Z7226,(R u40 Z1926 40),(R u40 Z1926 40)⟩,Z3071,(R (R (R (R Z5573 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z6700,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u42 Z2152 42),(R Z7631 u116 116),(R u42 Z2152 42),(R u42 Z2152 42)⟩,(R u127 Z3254 127),(R Z5986 u68 68)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6146,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1390,Z6900,Z1390,Z1390⟩,(R u113 Z2534 113),Z3641⟩,⟨⟨(R u1 Z414 1),Z6292,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u88 Z1643 88),Z7071,(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u127 Z2852 127),Z4877⟩,⟨⟨Z706,(R Z6558 u116 116),Z706,Z706⟩,⟨Z1968,Z7266,Z1968,Z1968⟩,(R Z3119 u116 116),(R (R Z5704 u48 48) u112 112)⟩,⟨⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z6733 u68 68),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z2236,Z7659,Z2236,Z2236⟩,(R u127 Z3294 127),(R Z6016 u68 68)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6174,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1465,Z6936,Z1465,Z1465⟩,(R u49 Z2595 49),Z3719⟩,⟨⟨(R u12 Z470 12),Z6346,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u100 Z1798 100),Z7122,(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u113 Z2952 113),(R (R Z5144 u48 48) u112 112)⟩,⟨⟨Z723,Z6600,Z723,Z723⟩,⟨(R u40 Z2034 40),Z7338,(R u40 Z2034 40),(R u40 Z2034 40)⟩,(R u127 Z3164 127),(R (R Z5828 u48 48) u112 112)⟩,⟨⟨(R Z1151 u24 24),(R Z6759 u68 68),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2328,Z7708,Z2328,Z2328⟩,Z3359,Z6042⟩⟩,⟨⟨⟨(R u22 Z267 22),Z6204,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1500,Z6987,Z1500,Z1500⟩,(R u49 Z2719 49),Z3861⟩,⟨⟨(R Z562 u76 76),Z6476,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1896 u33 33),(R Z7160 u116 116),(R Z1896 u33 33),(R Z1896 u33 33)⟩,(R (R Z3016 u90 90) u106 106),(R (R Z5509 u26 26) u90 90)⟩,⟨⟨(R u79 Z749 79),(R Z6664 u116 116),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2135 u97 97),Z7440,(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u118 Z3220 118),(R Z5954 u68 68)⟩,⟨⟨(R u88 Z1218 88),(R Z6824 u68 68),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2358,Z7807,Z2358,Z2358⟩,Z3505,Z6080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6087,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1235,(R Z6834 u68 68),Z1235,Z1235⟩,⟨Z2382,Z7836,Z2382,Z2382⟩,Z3534⟩,⟨⟨Z284,Z6215,Z284,Z284⟩,⟨(R u22 Z1509 22),Z6995,(R u22 Z1509 22),(R u22 Z1509 22)⟩,(R u113 Z2738 113),Z3873⟩,⟨⟨(R u12 Z581 12),Z6490,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1906,Z7169,Z1906,Z1906⟩,(R u63 Z3037 63),(R (R Z5523 u26 26) u90 90)⟩,⟨⟨(R u79 Z754 79),Z6675,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u42 Z2141 42),Z7457,(R u42 Z2141 42),(R u42 Z2141 42)⟩,(R u63 Z3234 63),(R Z5960 u68 68)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6118,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1364,(R (R Z6871 u68 68) u116 116),Z1364,Z1364⟩,(R u127 (R u79 Z2447 79) 127),Z3614⟩,⟨⟨(R u79 Z344 79),Z6260,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7045,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u118 (R Z2804 u86 86) 118),(R (R (R (R Z4822 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨Z669,Z6539,Z669,Z669⟩,⟨(R u40 Z1935 40),Z7237,(R u40 Z1935 40),(R u40 Z1935 40)⟩,Z3091,(R (R (R (R Z5583 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R Z6714 u68 68),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2189,Z7638,Z2189,Z2189⟩,(R u127 Z3259 127),(R Z5994 u68 68)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6154,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u12 Z1404 12),Z6911,(R u12 Z1404 12),(R u12 Z1404 12)⟩,(R u49 Z2545 49),Z3651⟩,⟨⟨(R u65 Z437 65),Z6311,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1712,Z7108,Z1712,Z1712⟩,(R u118 (R u88 Z2889 88) 118),(R (R Z4898 u48 48) u112 112)⟩,⟨⟨Z712,Z6568,Z712,Z712⟩,⟨(R u40 Z1978 40),Z7283,(R u40 Z1978 40),(R u40 Z1978 40)⟩,Z3124,(R (R Z5743 u48 48) u112 112)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R Z6740 u68 68),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2242,Z7674,Z2242,Z2242⟩,Z3317,(R Z6027 u68 68)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6188,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1480,Z6945,Z1480,Z1480⟩,(R u113 Z2632 113),Z3793⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z6434,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R Z1817 u97 97),Z7131,(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2961,(R (R Z5179 u48 48) u112 112)⟩,⟨⟨(R u15 Z732 15),Z6615,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u40 (R Z2055 u36 36) 40) u48 48),Z7361,(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R u40 (R Z2055 u36 36) 40) u48 48)⟩,(R Z3198 u54 54),(R (R Z5857 u48 48) u112 112)⟩,⟨⟨(R u88 Z1159 88),(R Z6778 u68 68),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2342,Z7726,Z2342,Z2342⟩,Z3456,Z6062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6092 u116 116),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z6844 u68 68),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7843 u116 116),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3540⟩,⟨⟨(R Z294 u86 86),Z6220,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1516,Z7010,Z1516,Z1516⟩,(R u113 Z2745 113),Z3879⟩,⟨⟨Z618,Z6496,Z618,Z618⟩,⟨(R Z1918 u97 97),Z7183,(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u127 Z3051 127),(R (R Z5540 u26 26) u90 90)⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z6687,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u42 Z2145 42),Z7479,(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u63 Z3247 63),(R Z5966 u68 68)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6131,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1371,(R (R Z6882 u68 68) u116 116),Z1371,Z1371⟩,(R u49 Z2518 49),Z3618⟩,⟨⟨(R u40 Z360 40),Z6274,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7056,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z2834 127),(R (R Z4855 u48 48) u112 112)⟩,⟨⟨Z689,Z6548,Z689,Z689⟩,⟨Z1955,(R Z7245 u116 116),Z1955,Z1955⟩,Z3101,(R (R Z5643 u48 48) u112 112)⟩,⟨⟨(R u84 Z952 84),(R Z6722 u68 68),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2217,Z7644,Z2217,Z2217⟩,(R u63 Z3266 63),(R Z5999 u68 68)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6159 u116 116),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1427,Z6916,Z1427,Z1427⟩,(R u118 (R u113 Z2572 113) 118),Z3670⟩,⟨⟨(R u65 Z447 65),Z6326,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1763 u97 97) u106 106),Z7113,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,(R u49 Z2921 49),(R (R Z5103 u26 26) u90 90)⟩,⟨⟨Z716,Z6579,Z716,Z716⟩,⟨Z2022,Z7289,Z2022,Z2022⟩,(R u63 Z3140 63),(R (R Z5803 u48 48) u112 112)⟩,⟨⟨(R Z1075 u81 81),(R Z6747 u68 68),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u42 (R u12 Z2258 12) 42),Z7681,(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,Z3325,Z6032⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6195,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1491,Z6973,Z1491,Z1491⟩,(R u113 Z2636 113),Z3823⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z6454,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116),Z7141,(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116)⟩,(R Z2987 u26 26),(R (R Z5189 u48 48) u112 112)⟩,⟨⟨(R u79 Z742 79),Z6626,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2109 u33 33),Z7422,(R Z2109 u33 33),(R Z2109 u33 33)⟩,(R u118 Z3211 118),(R (R Z5865 u48 48) u112 112)⟩,⟨⟨Z1168,(R Z6792 u68 68),Z1168,Z1168⟩,⟨Z2347,Z7755,Z2347,Z2347⟩,Z3488,Z6067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6100,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1277,(R (R Z6853 u68 68) u116 116),Z1277,Z1277⟩,(R Z2399 u106 106),Z3575⟩,⟨⟨(R Z299 u86 86),Z6231,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z7024 u116 116),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,(R u118 Z2790 118),Z3886⟩,⟨⟨(R u79 Z646 79),Z6518,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1923 u97 97),Z7198,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u127 Z3062 127),(R (R Z5558 u26 26) u90 90)⟩,⟨⟨(R u79 Z786 79),(R Z6692 u116 116),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u42 Z2149 42),Z7577,(R u42 Z2149 42),(R u42 Z2149 42)⟩,(R u127 Z3251 127),(R Z5978 u68 68)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6138,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1383,Z6891,Z1383,Z1383⟩,(R u113 Z2527 113),Z3633⟩,⟨⟨(R u88 Z393 88),(R Z6282 u116 116),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1629,Z7062,Z1629,Z1629⟩,(R u127 Z2847 127),Z4870⟩,⟨⟨Z702,Z6554,Z702,Z702⟩,⟨Z1959,(R Z7254 u116 116),Z1959,Z1959⟩,Z3113,Z5679⟩,⟨⟨(R u84 Z998 84),(R (R Z6728 u68 68) u116 116),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2224,Z7651,Z2224,Z2224⟩,(R u63 Z3273 63),(R Z6011 u68 68)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z6168,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1447,Z6927,Z1447,Z1447⟩,(R u113 Z2576 113),Z3694⟩,⟨⟨Z455,Z6336,Z455,Z455⟩,⟨(R (R Z1789 u33 33) u36 36),Z7118,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R u113 Z2943 113),Z5129⟩,⟨⟨Z720,Z6588,Z720,Z720⟩,⟨(R Z2028 u104 104),Z7306,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3154 127),(R (R Z5813 u48 48) u112 112)⟩,⟨⟨(R u22 Z1093 22),(R Z6755 u68 68),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2300,Z7693,Z2300,Z2300⟩,Z3352,Z6038⟩⟩,⟨⟨⟨Z247,Z6200,Z247,Z247⟩,⟨Z1496,(R Z6979 u116 116),Z1496,Z1496⟩,(R (R Z2672 u20 20) u36 36),Z3858⟩,⟨⟨(R u79 Z555 79),Z6470,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1892 u33 33),Z7151,(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R Z3013 u90 90),(R (R Z5477 u48 48) u112 112)⟩,⟨⟨(R u79 Z746 79),Z6659,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z7431 u116 116),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R u118 Z3217 118),Z5872⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),(R Z6820 u68 68),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u42 Z2355 42),Z7765,(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3496,Z6072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6106,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z6860 u68 68) u116 116),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R u63 (R u15 Z2420 15) 63),Z3589⟩,⟨⟨(R u79 Z331 79),Z6252,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z7035 u116 116),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,(R u118 Z2800 118),Z4763⟩,⟨⟨(R u79 Z657 79),Z6530,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u40 Z1928 40),Z7227,(R u40 Z1928 40),(R u40 Z1928 40)⟩,Z3085,(R (R Z5576 u26 26) u90 90)⟩,⟨⟨Z864,(R Z6706 u116 116),Z864,Z864⟩,⟨(R u42 Z2153 42),Z7633,(R u42 Z2153 42),(R u42 Z2153 42)⟩,(R u127 Z3255 127),(R Z5987 u68 68)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z6147,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1392,Z6901,Z1392,Z1392⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3642⟩,⟨⟨(R u1 Z415 1),Z6302,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1645,Z7081,Z1645,Z1645⟩,Z2855,Z4878⟩,⟨⟨Z707,(R Z6559 u116 116),Z707,Z707⟩,⟨(R u118 Z1969 118),Z7268,(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z3120,(R (R Z5721 u48 48) u112 112)⟩,⟨⟨Z1023,(R Z6736 u68 68),Z1023,Z1023⟩,⟨Z2237,Z7662,Z2237,Z2237⟩,(R u127 Z3295 127),(R (R Z6018 u68 68) u116 116)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6175,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1470,Z6940,Z1470,Z1470⟩,(R u49 Z2596 49),Z3739⟩,⟨⟨(R u42 (R u12 Z472 12) 42),Z6402,(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,⟨(R u100 Z1799 100),Z7123,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u113 Z2953 113),Z5157⟩,⟨⟨(R u15 Z726 15),Z6607,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u40 Z2040 40),Z7343,(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R u127 Z3165 127),(R (R Z5832 u48 48) u112 112)⟩,⟨⟨(R Z1153 u24 24),(R Z6760 u68 68),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2329,Z7711,Z2329,Z2329⟩,Z3375,Z6043⟩⟩,⟨⟨⟨Z269,Z6210,Z269,Z269⟩,⟨(R u22 Z1502 22),Z6988,(R u22 Z1502 22),(R u22 Z1502 22)⟩,(R u118 (R u113 Z2727 113) 118),Z3863⟩,⟨⟨(R u12 Z569 12),Z6478,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R Z1897 u33 33),Z7162,(R Z1897 u33 33),(R Z1897 u33 33)⟩,(R (R Z3017 u90 90) u106 106),(R (R Z5510 u26 26) u90 90)⟩,⟨⟨(R u79 Z750 79),Z6670,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u42 Z2137 42),(R Z7441 u116 116),(R u42 Z2137 42),(R u42 Z2137 42)⟩,(R u118 Z3221 118),(R Z5955 u68 68)⟩,⟨⟨(R u88 (R u84 Z1225 84) 88),(R Z6825 u68 68),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u42 Z2365 42),Z7811,(R u42 Z2365 42),(R u42 Z2365 42)⟩,Z3506,Z6082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6088,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1248,(R Z6835 u68 68),Z1248,Z1248⟩,⟨Z2383,(R Z7837 u116 116),Z2383,Z2383⟩,Z3536⟩,⟨⟨Z286,Z6216,Z286,Z286⟩,⟨Z1510,Z6997,Z1510,Z1510⟩,(R u113 Z2739 113),Z3874⟩,⟨⟨(R u12 Z582 12),Z6491,(R u12 Z582 12),(R u12 Z582 12)⟩,⟨Z1911,(R Z7171 u116 116),Z1911,Z1911⟩,(R u127 Z3045 127),(R (R (R (R Z5528 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨(R u79 Z755 79),Z6676,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u42 Z2142 42),Z7460,(R u42 Z2142 42),(R u42 Z2142 42)⟩,(R u63 Z3235 63),(R Z5962 u68 68)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6122,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1366,(R Z6873 u68 68),Z1366,Z1366⟩,(R u49 Z2509 49),Z3615⟩,⟨⟨(R u79 Z346 79),Z6264,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7047,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u118 (R Z2805 u86 86) 118),Z4827⟩,⟨⟨Z671,Z6540,Z671,Z671⟩,⟨(R u40 Z1937 40),Z7238,(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z3094,Z5587⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R Z6716 u68 68),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2191,Z7639,Z2191,Z2191⟩,(R u127 Z3260 127),(R Z5995 u68 68)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6155,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u12 Z1413 12),Z6912,(R u12 Z1413 12),(R u12 Z1413 12)⟩,(R u49 Z2549 49),Z3661⟩,⟨⟨(R u65 Z440 65),Z6312,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1735 u33 33) u36 36),Z7109,(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,(R u118 (R u88 Z2900 88) 118),(R (R Z4899 u48 48) u112 112)⟩,⟨⟨Z713,Z6571,Z713,Z713⟩,⟨(R u40 Z1981 40),(R Z7284 u116 116),(R u40 Z1981 40),(R u40 Z1981 40)⟩,(R u63 Z3127 63),(R (R Z5747 u48 48) u112 112)⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R Z6742 u68 68),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u42 Z2245 42),Z7677,(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3318,(R Z6028 u68 68)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6190,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1481,Z6970,Z1481,Z1481⟩,(R u113 Z2633 113),Z3794⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z6436,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u100 Z1846 100),Z7133,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2965,(R (R Z5183 u48 48) u112 112)⟩,⟨⟨(R u15 Z734 15),Z6616,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R u40 (R Z2056 u36 36) 40) u48 48),Z7372,(R (R u40 (R Z2056 u36 36) 40) u48 48),(R (R u40 (R Z2056 u36 36) 40) u48 48)⟩,Z3200,(R (R Z5858 u48 48) u112 112)⟩,⟨⟨(R u88 Z1161 88),(R Z6781 u68 68),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2343,Z7729,Z2343,Z2343⟩,Z3458,Z6063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6097,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z6847 u68 68),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R (R Z2396 u106 106) u112 112),Z7845,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3553⟩,⟨⟨(R Z296 u86 86),(R Z6222 u116 116),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1530,Z7012,Z1530,Z1530⟩,(R u118 Z2781 118),Z3881⟩,⟨⟨(R u15 Z622 15),Z6502,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1919 u97 97),Z7192,(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R u127 Z3056 127),(R (R Z5541 u26 26) u90 90)⟩,⟨⟨(R u15 Z761 15),Z6688,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u42 Z2146 42),Z7482,(R u42 Z2146 42),(R u42 Z2146 42)⟩,(R u127 Z3248 127),(R Z5968 u68 68)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6132,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1375,Z6884,Z1375,Z1375⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3619⟩,⟨⟨(R u40 Z366 40),Z6276,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7057,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z2837 127),Z4857⟩,⟨⟨Z691,Z6550,Z691,Z691⟩,⟨(R u118 Z1956 118),Z7247,(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z3107,Z5654⟩,⟨⟨Z963,(R Z6723 u68 68),Z963,Z963⟩,⟨Z2218,Z7646,Z2218,Z2218⟩,(R u63 Z3268 63),(R Z6000 u68 68)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6160 u116 116),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1429 84),Z6917,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u118 (R u113 Z2573 113) 118),Z3689⟩,⟨⟨(R u65 Z449 65),Z6328,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1765,Z7114,Z1765,Z1765⟩,(R u49 Z2927 49),(R (R Z5104 u26 26) u90 90)⟩,⟨⟨Z717,Z6580,Z717,Z717⟩,⟨(R Z2024 u104 104),(R Z7291 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3151 127),(R (R Z5807 u48 48) u112 112)⟩,⟨⟨(R u22 Z1081 22),(R Z6749 u68 68),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u100 Z2276 100),(R Z7682 u116 116),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3326,Z6034⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6196,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1492,Z6974,Z1492,Z1492⟩,(R Z2645 u116 116),Z3830⟩,⟨⟨(R u15 Z531 15),Z6456,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u116 116),Z7144,(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u116 116),(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u116 116)⟩,Z2992,(R (R Z5422 u26 26) u90 90)⟩,⟨⟨(R u79 Z743 79),Z6627,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2121,Z7423,Z2121,Z2121⟩,(R u118 Z3212 118),(R (R Z5869 u48 48) u112 112)⟩,⟨⟨Z1171,(R Z6814 u68 68),Z1171,Z1171⟩,⟨Z2348,(R Z7756 u116 116),Z2348,Z2348⟩,Z3489,Z6068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6102,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z6855 u68 68),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R (R Z2400 u106 106) u112 112),Z3577⟩,⟨⟨(R u15 Z308 15),Z6232,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1548 u86 86) u90 90),Z7026,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,(R u118 Z2791 118),(R (R Z4754 u26 26) u90 90)⟩,⟨⟨(R u79 Z647 79),Z6520,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1924,(R Z7199 u116 116),Z1924,Z1924⟩,(R u127 Z3063 127),(R (R Z5561 u26 26) u90 90)⟩,⟨⟨(R u79 Z787 79),Z6698,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u42 Z2150 42),Z7587,(R u42 Z2150 42),(R u42 Z2150 42)⟩,(R u127 Z3252 127),(R Z5982 u68 68)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6139,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1387,Z6895,Z1387,Z1387⟩,(R u113 Z2530 113),Z3635⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z6290,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R Z1630 u24 24),Z7067,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u127 Z2849 127),Z4871⟩,⟨⟨Z703,Z6555,Z703,Z703⟩,⟨(R u118 Z1960 118),Z7256,(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3116,(R (R Z5683 u48 48) u112 112)⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R Z6730 u68 68),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2229,Z7654,Z2229,Z2229⟩,(R u127 Z3291 127),(R Z6012 u68 68)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z6170,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1452,Z6931,Z1452,Z1452⟩,(R u113 Z2577 113),Z3696⟩,⟨⟨Z459,(R Z6338 u116 116),Z459,Z459⟩,⟨(R u100 Z1796 100),Z7119,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u113 Z2946 113),(R (R Z5134 u48 48) u112 112)⟩,⟨⟨Z721,(R Z6592 u116 116),Z721,Z721⟩,⟨Z2029,Z7331,Z2029,Z2029⟩,(R u127 Z3162 127),Z5823⟩,⟨⟨(R (R (R u22 Z1100 22) u24 24) u54 54),(R Z6756 u68 68),(R (R (R u22 Z1100 22) u24 24) u54 54),(R (R (R u22 Z1100 22) u24 24) u54 54)⟩,⟨Z2319,(R Z7694 u116 116),Z2319,Z2319⟩,Z3353,Z6039⟩⟩,⟨⟨⟨(R u22 Z261 22),Z6202,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1497,Z6981,Z1497,Z1497⟩,(R (R Z2673 u20 20) u36 36),Z3859⟩,⟨⟨(R u79 Z556 79),Z6472,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1893 u33 33),Z7158,(R Z1893 u33 33),(R Z1893 u33 33)⟩,(R (R Z3014 u90 90) u106 106),Z5494⟩,⟨⟨(R u79 Z747 79),Z6660,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z2133 u97 97) u106 106),Z7433,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u118 Z3218 118),Z5879⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),(R Z6821 u68 68),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2356,(R Z7767 u116 116),Z2356,Z2356⟩,Z3498,Z6078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6108,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1287 u81 81),(R Z6862 u68 68),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u63 (R u15 Z2421 15) 63),Z3591⟩,⟨⟨(R u79 Z334 79),Z6254,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1552 u86 86) u90 90),Z7041,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,(R u118 (R Z2801 u86 86) 118),(R (R Z4764 u48 48) u112 112)⟩,⟨⟨(R u79 Z658 79),Z6532,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1929,Z7230,Z1929,Z1929⟩,Z3086,(R (R (R (R Z5577 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨(R (R (R Z888 u17 17) u20 20) u26 26),(R Z6707 u116 116),(R (R (R Z888 u17 17) u20 20) u26 26),(R (R (R Z888 u17 17) u20 20) u26 26)⟩,⟨(R u42 Z2154 42),Z7634,(R u42 Z2154 42),(R u42 Z2154 42)⟩,(R u127 Z3256 127),(R Z5990 u68 68)⟩⟩,⟨⟨⟨Z88,Z6148,Z88,Z88⟩,⟨Z1393,Z6905,Z1393,Z1393⟩,Z2541,Z3644⟩,⟨⟨(R u1 Z423 1),Z6306,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u88 Z1649 88),Z7097,(R u88 Z1649 88),(R u88 Z1649 88)⟩,Z2859,(R (R Z4879 u48 48) u112 112)⟩,⟨⟨Z708,(R Z6560 u116 116),Z708,Z708⟩,⟨(R u118 Z1970 118),Z7271,(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R Z3121 u116 116),Z5724⟩,⟨⟨(R u22 Z1025 22),(R Z6737 u68 68),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2238,Z7663,Z2238,Z2238⟩,(R u127 Z3297 127),(R (R Z6019 u68 68) u116 116)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6176,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1471,Z6941,Z1471,Z1471⟩,(R u49 Z2597 49),Z3756⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z6406,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u100 Z1800 100),Z7124,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u113 Z2955 113),Z5159⟩,⟨⟨(R u15 Z728 15),Z6608,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u40 Z2046 40),Z7348,(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R u127 Z3166 127),(R (R Z5833 u48 48) u112 112)⟩,⟨⟨(R Z1154 u24 24),(R (R Z6761 u68 68) u116 116),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2330,Z7719,Z2330,Z2330⟩,Z3380,Z6050⟩⟩,⟨⟨⟨Z275,Z6211,Z275,Z275⟩,⟨Z1503,(R Z6989 u116 116),Z1503,Z1503⟩,(R u118 (R u113 Z2731 113) 118),Z3864⟩,⟨⟨(R u12 Z573 12),Z6480,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1899,Z7163,Z1899,Z1899⟩,Z3018,(R (R Z5512 u26 26) u90 90)⟩,⟨⟨(R u79 Z751 79),Z6671,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u42 Z2138 42),Z7443,(R u42 Z2138 42),(R u42 Z2138 42)⟩,Z3222,(R Z5956 u68 68)⟩,⟨⟨(R u88 (R u84 Z1226 84) 88),(R (R Z6826 u68 68) u116 116),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u42 Z2366 42),(R Z7816 u116 116),(R u42 Z2366 42),(R u42 Z2366 42)⟩,Z3527,Z6083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6090 u116 116),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1256 u17 17) u26 26),(R Z6838 u68 68),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2384,Z7839,Z2384,Z2384⟩,Z3538⟩,⟨⟨Z288,Z6218,Z288,Z288⟩,⟨(R u22 Z1514 22),Z7000,(R u22 Z1514 22),(R u22 Z1514 22)⟩,(R u113 Z2743 113),Z3875⟩,⟨⟨(R u12 Z585 12),Z6494,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1912,Z7173,Z1912,Z1912⟩,(R u127 Z3049 127),(R (R Z5533 u26 26) u90 90)⟩,⟨⟨(R u79 Z757 79),(R Z6679 u116 116),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u42 Z2143 42),Z7464,(R u42 Z2143 42),(R u42 Z2143 42)⟩,(R u63 Z3239 63),(R Z5963 u68 68)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6126,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1369,(R (R Z6878 u68 68) u116 116),Z1369,Z1369⟩,(R u49 Z2514 49),Z3616⟩,⟨⟨Z349,Z6270,Z349,Z349⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7049,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u63 Z2815 63),Z4836⟩,⟨⟨Z678,Z6546,Z678,Z678⟩,⟨(R u40 Z1939 40),Z7243,(R u40 Z1939 40),(R u40 Z1939 40)⟩,Z3096,Z5597⟩,⟨⟨(R u84 Z948 84),(R Z6719 u68 68),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2212,(R Z7640 u116 116),Z2212,Z2212⟩,(R u127 Z3261 127),(R Z5996 u68 68)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6156,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1416 u20 20) u26 26),Z6913,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,(R u49 Z2550 49),Z3663⟩,⟨⟨(R u65 Z441 65),Z6314,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u100 Z1750 100),Z7110,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2912,(R (R Z4900 u48 48) u112 112)⟩,⟨⟨Z714,Z6572,Z714,Z714⟩,⟨Z2015,Z7286,Z2015,Z2015⟩,(R u63 Z3128 63),(R (R Z5749 u48 48) u112 112)⟩,⟨⟨(R (R Z1072 u81 81) u86 86),(R Z6744 u68 68),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u42 (R u12 Z2246 12) 42),Z7678,(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,Z3319,Z6030⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6192,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1482,Z6971,Z1482,Z1482⟩,(R u113 Z2634 113),Z3799⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z6446,(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z7134 u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,(R u42 Z2977 42),(R (R Z5187 u48 48) u112 112)⟩,⟨⟨(R u15 Z738 15),(R Z6619 u116 116),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2083,Z7387,Z2083,Z2083⟩,(R Z3201 u54 54),(R (R Z5859 u48 48) u112 112)⟩,⟨⟨(R u88 Z1162 88),(R Z6782 u68 68),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2344,(R Z7731 u116 116),Z2344,Z2344⟩,Z3465,Z6064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6098,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1273,(R Z6848 u68 68),Z1273,Z1273⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7850 u116 116),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3561⟩,⟨⟨(R Z297 u86 86),(R Z6224 u116 116),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1536,Z7015,Z1536,Z1536⟩,(R u118 Z2782 118),Z3883⟩,⟨⟨(R u15 Z634 15),Z6510,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1920 u97 97),Z7196,(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u127 Z3057 127),(R (R Z5553 u26 26) u90 90)⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z6690 u116 116),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u42 Z2147 42),(R Z7483 u116 116),(R u42 Z2147 42),(R u42 Z2147 42)⟩,(R u127 Z3249 127),(R Z5970 u68 68)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6135,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1377,Z6889,Z1377,Z1377⟩,(R u113 Z2525 113),Z3620⟩,⟨⟨(R u40 Z371 40),Z6278,(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1606,Z7058,Z1606,Z1606⟩,(R u127 Z2840 127),Z4858⟩,⟨⟨Z694,Z6551,Z694,Z694⟩,⟨Z1957,Z7251,Z1957,Z1957⟩,Z3109,(R (R Z5659 u48 48) u112 112)⟩,⟨⟨(R Z969 u81 81),(R Z6726 u68 68),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2219,Z7647,Z2219,Z2219⟩,(R u63 Z3269 63),(R Z6007 u68 68)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6166,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1438 84),Z6920,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u118 (R u113 Z2574 113) 118),Z3690⟩,⟨⟨(R u65 Z450 65),Z6334,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z7115 u116 116),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R u49 Z2930 49),(R (R (R (R Z5111 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨Z718,Z6584,Z718,Z718⟩,⟨(R Z2025 u104 104),Z7295,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3152 127),(R (R Z5811 u48 48) u112 112)⟩,⟨⟨(R u22 Z1082 22),(R Z6752 u68 68),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z7684,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,Z3328,Z6035⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6198,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1494,Z6976,Z1494,Z1494⟩,(R (R Z2670 u20 20) u36 36),Z3847⟩,⟨⟨(R u79 Z550 79),Z6458,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u116 116),Z7146,(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u116 116),(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u116 116)⟩,Z3002,(R (R (R (R Z5427 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨(R u79 Z744 79),Z6628,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2125,Z7424,Z2125,Z2125⟩,(R u118 Z3214 118),(R (R Z5870 u48 48) u112 112)⟩,⟨⟨Z1181,(R Z6817 u68 68),Z1181,Z1181⟩,⟨(R u42 Z2353 42),Z7758,(R u42 Z2353 42),(R u42 Z2353 42)⟩,Z3493,Z6070⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6103,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6857 u68 68),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,Z2401,Z3579⟩,⟨⟨(R u15 Z320 15),Z6248,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1549 u90 90),Z7030,(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R u118 Z2793 118),Z4760⟩,⟨⟨(R u79 Z648 79),(R Z6522 u116 116),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u40 Z1925 40),Z7201,(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z3068,(R (R (R (R Z5562 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨(R u79 Z792 79),Z6699,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u42 Z2151 42),Z7596,(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u127 Z3253 127),(R Z5984 u68 68)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6140,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1389,Z6897,Z1389,Z1389⟩,(R u113 Z2531 113),Z3639⟩,⟨⟨Z406,Z6291,Z406,Z406⟩,⟨(R Z1631 u24 24),Z7070,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u127 Z2850 127),(R (R Z4872 u48 48) u112 112)⟩,⟨⟨Z705,Z6556,Z705,Z705⟩,⟨(R u118 Z1967 118),Z7261,(R u118 Z1967 118),(R u118 Z1967 118)⟩,(R Z3118 u116 116),(R (R Z5694 u48 48) u112 112)⟩,⟨⟨(R u88 (R u84 Z1007 84) 88),(R Z6731 u68 68),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2235,Z7656,Z2235,Z2235⟩,(R u127 Z3292 127),(R Z6015 u68 68)⟩⟩,⟨⟨⟨Z194,Z6172,Z194,Z194⟩,⟨Z1464,Z6934,Z1464,Z1464⟩,Z2594,Z3697⟩,⟨⟨(R u42 (R u12 Z463 12) 42),(R Z6340 u116 116),(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,⟨(R u100 Z1797 100),Z7120,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u113 Z2947 113),Z5139⟩,⟨⟨Z722,Z6599,Z722,Z722⟩,⟨(R u40 Z2033 40),Z7332,(R u40 Z2033 40),(R u40 Z2033 40)⟩,(R u127 Z3163 127),(R (R Z5824 u48 48) u112 112)⟩,⟨⟨Z1129,(R Z6758 u68 68),Z1129,Z1129⟩,⟨Z2326,Z7696,Z2326,Z2326⟩,Z3357,Z6040⟩⟩,⟨⟨⟨(R u22 Z263 22),Z6203,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1499,Z6982,Z1499,Z1499⟩,Z2700,Z3860⟩,⟨⟨(R u79 Z557 79),Z6474,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1894 u33 33),Z7159,(R Z1894 u33 33),(R Z1894 u33 33)⟩,(R (R Z3015 u90 90) u106 106),(R (R Z5505 u48 48) u112 112)⟩,⟨⟨(R u79 Z748 79),(R Z6663 u116 116),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2134 u97 97) u106 106),Z7439,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,Z3219,Z5915⟩,⟨⟨(R u88 Z1216 88),(R Z6823 u68 68),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2357,(R Z7805 u116 116),Z2357,Z2357⟩,Z3500,Z6079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6110,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1341,(R Z6869 u68 68),Z1341,Z1341⟩,(R u127 (R u79 Z2443 79) 127),Z3596⟩,⟨⟨(R u79 Z335 79),Z6255,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7042,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u118 (R Z2802 u86 86) 118),(R (R Z4815 u26 26) u90 90)⟩,⟨⟨(R u79 Z659 79),Z6535,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1931,Z7233,Z1931,Z1931⟩,Z3087,(R (R (R (R Z5581 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨(R (R (R Z915 u81 81) u86 86) u90 90),(R Z6708 u116 116),(R (R (R Z915 u81 81) u86 86) u90 90),(R (R (R Z915 u81 81) u86 86) u90 90)⟩,⟨(R u42 Z2155 42),Z7635,(R u42 Z2155 42),(R u42 Z2155 42)⟩,(R u127 Z3257 127),(R Z5991 u68 68)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6150,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1394,Z6906,Z1394,Z1394⟩,(R u49 Z2543 49),Z3645⟩,⟨⟨(R u1 Z426 1),Z6308,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u88 Z1650 88),Z7106,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u40 Z2865 40),(R (R Z4890 u48 48) u112 112)⟩,⟨⟨Z709,Z6566,Z709,Z709⟩,⟨(R Z1972 u104 104),Z7279,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R Z3122 u116 116),(R (R Z5728 u48 48) u112 112)⟩,⟨⟨(R u22 Z1026 22),(R Z6738 u68 68),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2240,Z7666,Z2240,Z2240⟩,(R u127 Z3299 127),(R (R Z6020 u68 68) u116 116)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6182,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1478,Z6942,Z1478,Z1478⟩,(R u49 Z2598 49),Z3763⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z6410,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u100 Z1801 100),(R Z7125 u116 116),(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R u113 Z2956 113),(R (R Z5161 u48 48) u112 112)⟩,⟨⟨(R u15 Z730 15),Z6611,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R u40 (R Z2051 u36 36) 40) u48 48),Z7352,(R (R u40 (R Z2051 u36 36) 40) u48 48),(R (R u40 (R Z2051 u36 36) 40) u48 48)⟩,Z3175,(R (R Z5834 u48 48) u112 112)⟩,⟨⟨(R u88 Z1156 88),(R Z6763 u68 68),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2338,Z7723,Z2338,Z2338⟩,Z3434,Z6054⟩⟩,⟨⟨⟨Z277,Z6212,Z277,Z277⟩,⟨Z1504,Z6991,Z1504,Z1504⟩,(R u118 (R u113 Z2732 113) 118),Z3866⟩,⟨⟨(R u12 Z579 12),(R Z6482 u116 116),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1900,(R Z7164 u116 116),Z1900,Z1900⟩,(R u63 Z3024 63),(R (R (R (R Z5517 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨(R u79 Z752 79),Z6672,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u42 Z2139 42),Z7449,(R u42 Z2139 42),(R u42 Z2139 42)⟩,(R u118 Z3223 118),(R Z5958 u68 68)⟩,⟨⟨(R u88 (R u84 Z1227 84) 88),(R Z6828 u68 68),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u42 Z2367 42),Z7833,(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3528,Z6084⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21657 ok21657)

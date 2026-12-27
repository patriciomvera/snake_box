import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s35442 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 8560172056890246201400) (lf 57349)) (node (lf 221199) (lf 8264898028930557345808) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 94566321913900) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 81373255860236) (lf 7852564549) (lf 7852564549))) (node (node (lf 756683911430455428) (lf 3408225) (lf 9002956971651933814852) (lf 756683911430455428)) (node (lf 128105521160329) (lf 1008900880973791256) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249124504285802479684) (lf 954876376337989684) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 8389533805) (lf 6936777493816350752788) (lf 8389533805) (lf 8389533805))) (node (node (lf 44531361882121) (lf 1008895936393117712) (lf 44531361882121) (lf 44531361882121)) (node (lf 11289920813158069854226) (lf 7600833263271384809500) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 8043744303020015894674) (lf 123152819290184) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147479) (lf 8560118003799113007142) (lf 8121147479) (lf 8121147479))) (node (node (lf 13745439023113) (lf 13087244340) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416630952) (lf 783718701655769128) (lf 12416630952) (lf 12416630952)) (node (lf 53332555817045) (lf 7453250292487068925960) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007727) (lf 129755660517446) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1335443) (lf 3162419) (lf 8707854095871248138296) (lf 1335443)) (node (lf 270361) (lf 9150404794865009737744) (lf 270361) (lf 270361)) (node (lf 127008023109831) (lf 927836088755142700) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577798375) (lf 6936804511016068513804) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 3211631) (lf 129755660517446) (lf 11476787339)) (node (lf 102816082649227) (lf 7516618776) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071971074416656526) (lf 1117015860944044084) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 110620845065368920025317422) (lf 9002857866071852417044) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 936828446616682632) (lf 756694358065217564) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7852171315) (lf 981870486713958428) (lf 7852171315) (lf 7852171315)) (node (lf 134705007206611) (lf 963886876006727764) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528306077753) (lf 129753781469226) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537361547) (lf 123156241842248) (lf 10537361547) (lf 10537361547)) (node (lf 103916399648939) (lf 837761897989619752) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718556701) (lf 129751499767816) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034785) (lf 1900648) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 111063291478076) (lf 13221601413)) (node (lf 1315106070263595012) (lf 1008885488885170192) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 57729796874249) (lf 1116988373152989230) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 8117450174931155845132) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 134154378182736) (lf 80999653353768227677749252)) (node (lf 4094009357) (lf 954876376337989656) (lf 4094009357) (lf 4094009357)) (node (lf 5436416017) (lf 9150539923744552026166) (lf 5436416017) (lf 5436416017)) (node (lf 7852679251) (lf 114359142055956) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013756563) (lf 783720904101576748) (lf 12013756563) (lf 12013756563)) (node (lf 11437512781245968597014) (lf 981870486714122268) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1540278906820018198) (lf 136347764326512) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 1121531563521933496) (lf 103366441533496) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51131384569869) (lf 119857707090010) (lf 51131384569869) (lf 51131384569869)) (node (lf 4094124085) (lf 9150539916047970631720) (lf 4094124085) (lf 4094124085)) (node (lf 141302345474257) (lf 9002857859474782650376) (lf 141302345474257) (lf 141302345474257)) (node (lf 3457287) (lf 103366038880306) (lf 3457287) (lf 3457287)))) (node (node (node (lf 11208417415) (lf 3408207) (lf 8707908141265799938108) (lf 11208417415)) (node (lf 8486285992611741450374) (lf 92362466721816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6241738821) (lf 1116992771199516724) (lf 6241738821) (lf 6241738821)) (node (lf 16040960235) (lf 91269397528596) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301739535) (lf 3506559) (lf 9003074078436385194076) (lf 5301739535)) (node (lf 25841409253391) (lf 136347764326424) (lf 25841409253391) (lf 25841409253391)) (node (lf 63228026183699) (lf 963883575726948424) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727597867093) (lf 101166210285606) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 116558232961156) (lf 1008901984982138926) (lf 116558232961156) (lf 116558232961156)) (node (lf 3825655861) (lf 1116978477548830748) (lf 3825655861) (lf 3825655861)) (node (lf 67626072694811) (lf 81372987424776) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732019261) (lf 127555966140476) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 121506840682637) (lf 963849490866044944) (lf 121506840682637) (lf 121506840682637)) (node (lf 103916332482716) (lf 6715398563727063498796) (lf 103916332482716) (lf 103916332482716)) (node (lf 1990887) (lf 8117504215927661133832) (lf 1990887) (lf 1990887)) (node (lf 3473689) (lf 8560235103986494619698) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 7674755362948341383224) (lf 1106053)) (node (lf 1319063) (lf 774698304234946576) (lf 1319063) (lf 1319063)) (node (lf 97926681115941660810297348) (lf 8264961094718503436332) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 97865930522636) (lf 16443580645) (lf 16443580645))) (node (node (lf 92368641532038) (lf 3514795) (lf 134153572876356) (lf 92368641532038)) (node (lf 1044936279962468488) (lf 95661001654296) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535523139655) (lf 981901273039798324) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906717924) (lf 97866467393556) (lf 15906717924) (lf 15906717924))) (node (node (lf 10035389081661512728588) (lf 107212048400400) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 133602945163411) (lf 8264916049926136627228) (lf 133602945163411) (lf 133602945163411)) (node (lf 1744981) (lf 8322416712) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 9002920926362240368678) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330320810210796666888) (lf 1008906383028650038) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 136351858475176) (lf 927833887449972776) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718605909) (lf 8707628889501600137224) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105591) (lf 120959835799626) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 7748515319844572790844) (lf 1409359877)) (node (lf 794657) (lf 79172353982480) (lf 794657) (lf 794657)) (node (lf 1035941177349128326) (lf 954857687324721196) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911015) (lf 8117396131735627300876) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 3457393) (lf 114362765934666) (lf 13624500363)) (node (lf 6862972516324592599178) (lf 954863182198259736) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465225) (lf 136347764326452) (lf 5436465225) (lf 5436465225)) (node (lf 16040911023) (lf 8117450179329202356244) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 819744752848519196) (lf 1204243) (lf 1204243)) (node (lf 7852204085) (lf 85770228891676) (lf 7852204085) (lf 7852204085)) (node (lf 134704470319253) (lf 9150593983432754987092) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872528070710259417144) (lf 129753781469226) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14698111123) (lf 10939760712) (lf 14698111123) (lf 14698111123)) (node (lf 138001394393259) (lf 981877083783888936) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733455517) (lf 9002812823478508863496) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056865) (lf 129757136912476) (lf 1056865) (lf 1056865)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 8117504244514963456060) (lf 1006706695)) (node (lf 56628003266567) (lf 756690501989793816) (lf 56628003266567) (lf 56628003266567)) (node (lf 129207314800843) (lf 95665833705518) (lf 129207314800843) (lf 129207314800843)) (node (lf 136904835899561) (lf 111060070252556) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 86321394720901) (lf 3187075) (lf 120960372670546) (lf 86321394720901)) (node (lf 11068532865973856059404) (lf 981901273039798296) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 62128917192777) (lf 1116992771468492854) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577896691) (lf 8117513229723985657876) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 927836092177694764) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 85770229055516) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 7453115184498247565320) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615731) (lf 114361557975096) (lf 8389615731) (lf 8389615731))) (node (node (lf 85837127663780156267462668) (lf 136350381572208) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570860085) (lf 963862687556223016) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709823778976) (lf 8560172030501967134728) (lf 123709823778976) (lf 123709823778976)) (node (lf 3375377) (lf 107764085456946) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1122313) (lf 3539279) (lf 8560181070686570725444) (lf 1122313)) (node (lf 3825541159) (lf 954855485616750616) (lf 3825541159) (lf 3825541159)) (node (lf 6241738765) (lf 1008908577555300404) (lf 6241738765) (lf 6241738765)) (node (lf 16040943819) (lf 101165002326036) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301985295) (lf 756694357259911184) (lf 5301985295) (lf 5301985295)) (node (lf 1360147563759845390) (lf 7600815248872875294748) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 102158438020456222074355730) (lf 1117005965339246664) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434528969722038816768052) (lf 111061815083046) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1677910035) (lf 100066497314868) (lf 1677910035) (lf 1677910035)) (node (lf 3825655833) (lf 774711499716657192) (lf 3825655833) (lf 3825655833)) (node (lf 138003542139091) (lf 9002677715489687502856) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329235005) (lf 111063828348996) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121508719730837) (lf 1116971880478343184) (lf 121508719730837) (lf 121508719730837)) (node (lf 12684984476) (lf 8264925065921484406828) (lf 12684984476) (lf 12684984476)) (node (lf 1925315) (lf 120955406614536) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 134152364916786) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597573) (lf 3195179) (lf 8117504242315940200504) (lf 1597573)) (node (lf 1237135) (lf 819734300642934800) (lf 1237135) (lf 1237135)) (node (lf 125357547602052) (lf 954857684640268332) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443547845) (lf 111060070252556) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033271307) (lf 3228003) (lf 9003056050843736145988) (lf 5033271307)) (node (lf 10994736874783114616842) (lf 95665833492504) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 131405666967755) (lf 116556554731572) (lf 131405666967755) (lf 131405666967755)) (node (lf 130307833233580) (lf 6936804515414115024916) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 114908697059469) (lf 95668450738200) (lf 114908697059469) (lf 114908697059469)) (node (lf 1089971177395601554) (lf 783712100559470620) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135158341) (lf 954876379022393422) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130743) (lf 107763548586026) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330428900450345582600) (lf 927843788759089210) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33539064422427) (lf 1008898681950601256) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510321749) (lf 103363220307976) (lf 6510321749) (lf 6510321749)) (node (lf 2023663) (lf 127557308317776) (lf 2023663) (lf 2023663)))) (node (node (node (lf 106501) (lf 3440955) (lf 8707746011679214305340) (lf 106501)) (node (lf 1368227) (lf 8265069165716397735952) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 9150593961442522431532) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 7674692288364302270476) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1140957195) (lf 3178869) (lf 127556905664586) (lf 1140957195)) (node (lf 8633913991695749628042) (lf 100063880069144) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412361) (lf 100063074910262) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722695761) (lf 108861583835156) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570453523) (lf 92369915904040) (lf 5570453523) (lf 5570453523)) (node (lf 64325524299797) (lf 7822257242551085383708) (lf 64325524299797) (lf 64325524299797)) (node (lf 134704470204565) (lf 1117010363386036310) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775456441) (lf 111062620389426) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8043618171440365453450) (lf 113260637323342) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001260109979) (lf 92367298822184) (lf 138001260109979) (lf 138001260109979)) (node (lf 1008927827197329564) (lf 8707691939896383438856) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3187075) (lf 134156257230956) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3162439) (lf 9002956967253887303740) (lf 4765048839)) (node (lf 96218610196615) (lf 819740897712504856) (lf 96218610196615) (lf 96218610196615)) (node (lf 981897982089117834) (lf 954858786031042606) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1117020816129425576) (lf 8117504218126684389388) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 6346382602072256233604) (lf 3416479) (lf 9003002015344788996178) (lf 6346382602072256233604)) (node (lf 130304812884109) (lf 116556554731544) (lf 130304812884109) (lf 130304812884109)) (node (lf 123709085573265) (lf 1116994970222919738) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577880275) (lf 129752305074196) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801155093) (lf 1008913530458210348) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968418983) (lf 8265096193911231774748) (lf 135801968418983) (lf 135801968418983)) (node (lf 118211594469526) (lf 6272559592575707807752) (lf 118211594469526) (lf 118211594469526)) (node (lf 8255135803) (lf 129754720993336) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572230805) (lf 774698303697911824) (lf 121506572230805) (lf 121506572230805)) (node (lf 8389107765) (lf 981877086065737768) (lf 8389107765) (lf 8389107765)) (node (lf 876611) (lf 108860778528776) (lf 876611) (lf 876611)) (node (lf 3522833) (lf 8707755013380910923826) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40133852274697) (lf 3359063) (lf 8117477227315245695044) (lf 40133852274697)) (node (lf 57727112241161) (lf 1116985074618007576) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436383245) (lf 113254932742196) (lf 5436383245) (lf 5436383245)) (node (lf 15772246187) (lf 111060607123476) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892722831) (lf 819744752043212816) (lf 13892722831) (lf 13892722831)) (node (lf 96218677297294) (lf 8264898035527627112476) (lf 96218677297294) (lf 96218677297294)) (node (lf 133605361361107) (lf 1117009263874179144) (lf 133605361361107) (lf 133605361361107)) (node (lf 1117027414004498644) (lf 127554489745446) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 5838659591) (lf 116559171977268) (lf 5838659591) (lf 5838659591)) (node (lf 3825639449) (lf 774711503206318120) (lf 3825639449) (lf 3825639449)) (node (lf 138003542139035) (lf 6936723444023752441864) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672658288700) (lf 120959433146436) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615939732) (lf 702640710196887568) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1441222253529727008) (lf 94562832252972) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 8929278100447367282850) (lf 8707854069482969071624) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 103366441533496) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597575) (lf 3326251) (lf 120958627840056) (lf 1597575)) (node (lf 2214830097) (lf 1008885487811067920) (lf 2214830097) (lf 2214830097)) (node (lf 47834058006599) (lf 1116987273641525292) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274535) (lf 129751768203276) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 3178857) (lf 8560226107782356140102) (lf 9597722763)) (node (lf 129204361732267) (lf 113254932578328) (lf 129204361732267) (lf 129204361732267)) (node (lf 131405666967695) (lf 119854284357684) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584210991) (lf 7674692292762348781588) (lf 7584210991) (lf 7584210991))) (node (node (lf 114909770817677) (lf 13086818328) (lf 114909770817677) (lf 114909770817677)) (node (lf 31339638579221) (lf 837755296490618908) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132995510293) (lf 1008919574550937678) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 115460130095146) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107127827) (lf 117658683621448) (lf 6107127827) (lf 6107127827)) (node (lf 11584825526706189451290) (lf 819747495990444072) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510321693) (lf 115457848393736) (lf 6510321693) (lf 6510321693)) (node (lf 8658067569) (lf 127557442535506) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9463472261) (lf 3375425) (lf 8117459208518689669180) (lf 9463472261)) (node (lf 1315079681447624708) (lf 954842293356625936) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 57729259986953) (lf 95662343880750) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642341) (lf 9002857861673805905932) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 24740957921293) (lf 3252619) (lf 115462680232016) (lf 24740957921293)) (node (lf 7315234859) (lf 123151745351704) (lf 7315234859) (lf 7315234859)) (node (lf 53331750412305) (lf 8265069186607118663734) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577380161132323242064) (lf 111060607123476) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 12013707411) (lf 981877088682983464) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 837755300919853084) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098995421161226388) (lf 1117012562409291866) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303956185273) (lf 120958225186866) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18143888187405) (lf 1117009268907638868) (lf 18143888187405) (lf 18143888187405)) (node (lf 1126003273486450842) (lf 9150512894450206359592) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1843297) (lf 103363220307976) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 9002839868166017318962) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208302727) (lf 3490121) (lf 134153036005436) (lf 11208302727)) (node (lf 100617059360903) (lf 85769423388696) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436432453) (lf 100060390408244) (lf 5436432453) (lf 5436432453)) (node (lf 7449976939) (lf 129751768203276) (lf 7449976939) (lf 7449976939))) (node (node (lf 774704907278172292) (lf 3359103) (lf 129757942218856) (lf 774704907278172292)) (node (lf 1062952877763674252) (lf 1117015860944044056) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 123159329751184) (lf 1008908579434659898) (lf 123159329751184) (lf 123159329751184)) (node (lf 16309182643) (lf 9003056024455457079316) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108525670547) (lf 819750800632234030) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107986675685277846) (lf 981870488995971100) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1794139) (lf 6936642379230459625480) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 111063291478076) (lf 16846250171) (lf 16846250171))) (node (node (lf 88521223348365) (lf 837748699420622864) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570810925) (lf 1116985074618597416) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990885) (lf 8560199052099731406856) (lf 1990885) (lf 1990885)) (node (lf 3293461) (lf 9002920932959310135346) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79791760605864921497911300) (lf 3391835) (lf 8560226106682844512324) (lf 79791760605864921497911300)) (node (lf 10920940896786378440712) (lf 94562832187416) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7315628101) (lf 123151745351732) (lf 7315628101) (lf 7315628101)) (node (lf 7584194667) (lf 127553281785876) (lf 7584194667) (lf 7584194667))) (node (node (lf 13892706439) (lf 954852740864573456) (lf 13892706439) (lf 13892706439)) (node (lf 1071952929991475342) (lf 6420241642551826022428) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 120410953375891) (lf 1008926169741606984) (lf 120410953375891) (lf 120410953375891)) (node (lf 136355885383892) (lf 97867675353126) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 12282159239) (lf 10939662388) (lf 12282159239) (lf 12282159239)) (node (lf 8120639529) (lf 7600842277067709333544) (lf 8120639529) (lf 8120639529)) (node (lf 1126020867820241050) (lf 93467615510536) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1056891) (lf 114362497499206) (lf 1056891) (lf 1056891))) (node (node (lf 270363) (lf 756683907067609104) (lf 270363) (lf 270363)) (node (lf 581699) (lf 981879282806980652) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 81373255860236) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 7453367412465659838520) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90119) (lf 3162407) (lf 8707746009480191049784) (lf 90119)) (node (lf 188431) (lf 756683909751963664) (lf 188431) (lf 188431)) (node (lf 1728707) (lf 819749695013699628) (lf 1728707) (lf 1728707)) (node (lf 958565) (lf 8707529812508821061644) (lf 958565) (lf 958565))) (node (node (lf 79174032212100) (lf 3440993) (lf 120959433146436) (lf 79174032212100)) (node (lf 101166412513416) (lf 94565516541976) (lf 101166412513416) (lf 101166412513416)) (node (lf 12249052440094292082700) (lf 1008919572671742004) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 68727060930605) (lf 7231925398996240449556) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10035172900632860393480) (lf 89619862257680) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11289920815357093109778) (lf 7822194192156302082076) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 8929188018558074372242) (lf 1117015860944044104) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147447) (lf 8560136018197622521894) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619751945) (lf 107214598111286) (lf 18143619751945) (lf 18143619751945)) (node (lf 136351858475176) (lf 9150368779262130241576) (lf 136351858475176) (lf 136351858475176)) (node (lf 6510321755) (lf 93467615510536) (lf 6510321755) (lf 6510321755)) (node (lf 974959) (lf 134153707094086) (lf 974959) (lf 974959)))) (node (node (node (lf 1597587) (lf 3195187) (lf 7305793462074738245692) (lf 1597587)) (node (lf 6509830169) (lf 819734305340571664) (lf 6509830169) (lf 6509830169)) (node (lf 118211393151111) (lf 8265096202707324796972) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257863) (lf 7231952416195958210572) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624270987) (lf 3285391) (lf 134153707094086) (lf 13624270987)) (node (lf 129205167055019) (lf 136347495333912) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071971074416623758) (lf 123153624596532) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16040943823) (lf 7453367392674450538516) (lf 16040943823) (lf 16040943823))) (node (node (lf 936836693155233932) (lf 774708756574732316) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 64324987412501) (lf 1008892084880834588) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510330785941) (lf 8265123246295321624660) (lf 121510330785941) (lf 121510330785941)) (node (lf 113643749955258445950943288) (lf 7453367404769078444074) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550643867) (lf 7516782659) (lf 12550643867) (lf 12550643867)) (node (lf 103916399648923) (lf 927833887450136616) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389369885) (lf 134149546344456) (lf 8389369885) (lf 8389369885)) (node (lf 1056889) (lf 1933420) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 8117477222917199183932) (lf 13221666949)) (node (lf 1368103) (lf 1008885489690476560) (lf 1368103) (lf 1368103)) (node (lf 12101532530700077023240) (lf 95665833541678) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 108807456308923179341512744) (lf 8707745985290935238668) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 86321394720907) (lf 3473785) (lf 8560280156475442823248) (lf 86321394720907)) (node (lf 7315365933) (lf 1008919572671741976) (lf 7315365933) (lf 7315365933)) (node (lf 7584096337) (lf 1008906379606097974) (lf 7584096337) (lf 7584096337)) (node (lf 7852679219) (lf 8707800032884510294036) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161240211) (lf 94568939159596) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 1008892084880998428) (lf 101717107957927) (lf 101717107957927)) (node (lf 1540295949585891350) (lf 5460866824533992112136) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 1153058410315186360) (lf 107764488110136) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 85835946946058649289785356) (lf 119859854671962) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094124077) (lf 954855488301465640) (lf 4094124077) (lf 4094124077)) (node (lf 123709890896033) (lf 7305793433487435923464) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211529) (lf 8117414167024857743410) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3440975) (lf 9003074060844199149628) (lf 13355901063)) (node (lf 8486322021408760414342) (lf 819747494782369816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7315480645) (lf 100063880069172) (lf 7315480645) (lf 7315480645)) (node (lf 16846266603) (lf 93468420816916) (lf 16846266603) (lf 16846266603))) (node (node (lf 5301723147) (lf 3539327) (lf 5301723147) (lf 5301723147)) (node (lf 61026049810471) (lf 6346436651858344083484) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438020456222141603906) (lf 981897974504865864) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867061) (lf 103365233573926) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 954848892909928580) (lf 95668451278894) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772813337) (lf 1116978477817331740) (lf 31339772813337) (lf 31339772813337)) (node (lf 12765696388745191374874) (lf 8117233999950018412552) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 70926889558125) (lf 129754989428796) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121508719763613) (lf 981863889643962384) (lf 121508719763613) (lf 121508719763613)) (node (lf 12685099180) (lf 6862972516317008347180) (lf 12685099180) (lf 12685099180)) (node (lf 1892547) (lf 8560226073697495678984) (lf 1892547) (lf 1892547)) (node (lf 3490073) (lf 120958225186866) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 8117477220718175928376) (lf 1138821)) (node (lf 1319055) (lf 8264916043329066860560) (lf 1319055) (lf 1319055)) (node (lf 125908377182341) (lf 819749697698054188) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241477) (lf 101164465455116) (lf 15638241477) (lf 15638241477))) (node (node (lf 92368641532036) (lf 3539297) (lf 8707854102468317904964) (lf 92368641532036)) (node (lf 1044936279962468488) (lf 954858784151683096) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12322920481182758551566) (lf 1008922871206674484) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 130307833233580) (lf 8560090972305744085012) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10035389081661512728584) (lf 92369915805720) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 133603213598867) (lf 774704905331245084) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995625029) (lf 136347764326472) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130803) (lf 9003056034351061729318) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330428900450345598996) (lf 100066497790006) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16644513960) (lf 954855485616848936) (lf 16644513960) (lf 16644513960)) (node (lf 8389369947) (lf 9002776794681489833992) (lf 8389369947) (lf 8389369947)) (node (lf 2105583) (lf 129755928952906) (lf 2105583) (lf 2105583)))) (node (node (node (lf 73733) (lf 3506487) (lf 107764756545596) (lf 73733)) (node (lf 10805813393) (lf 1116971880478736400) (lf 10805813393) (lf 10805813393)) (node (lf 1035945575395639430) (lf 963864885774172204) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 8707691942095406694412) (lf 16577781959) (lf 16577781959))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 8117504252211544850506) (lf 7453250302387237781643)) (node (lf 8633913991695816810658) (lf 1008906378532012056) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 6510223439) (lf 927841584031531062) (lf 6510223439) (lf 6510223439)) (node (lf 16040714415) (lf 8707745989688981749780) (lf 16040714415) (lf 16040714415))) (node (node (lf 3422724115) (lf 89620667236380) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864341) (lf 819740898920677404) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206597) (lf 1008922873085821012) (lf 134705007206597) (lf 134705007206597)) (node (lf 13872528070710125199416) (lf 101167015591986) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12550627467) (lf 8322089027) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393243) (lf 1008898681950765096) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890928797) (lf 7231952413996934955016) (lf 123709890928797) (lf 123709890928797)) (node (lf 17249018081) (lf 134155183489116) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2617319431) (lf 3260741) (lf 8560226102284798001212) (lf 2617319431)) (node (lf 10847144907794660253702) (lf 774704900767711256) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 120410416439435) (lf 7822347324439237607470) (lf 120410416439435) (lf 120410416439435)) (node (lf 136355080093924) (lf 8117477196528920117260) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 95117487743109) (lf 3219847) (lf 127557442535506) (lf 95117487743109)) (node (lf 103915460059277) (lf 1008922871206674456) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750363153) (lf 954865381221662778) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846332147) (lf 9002956945263654748180) (lf 16846332147) (lf 16846332147))) (node (node (lf 29138736029715) (lf 981879287706239020) (lf 29138736029715) (lf 29138736029715)) (node (lf 135802102669479) (lf 7822347314543632957468) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164759) (lf 8117197971152999383048) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389615723) (lf 1507384) (lf 8389615723) (lf 8389615723))) (node (node (lf 85837127663781805736230924) (lf 10939760752) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860061) (lf 8265123222106065813544) (lf 68723570860061) (lf 68723570860061)) (node (lf 140752589652128) (lf 8707745983091911983112) (lf 140752589652128) (lf 140752589652128)) (node (lf 3440913) (lf 9002893911361545863218) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13745036271623) (lf 3162451) (lf 8707755023276515573828) (lf 13745036271623)) (node (lf 2751782921) (lf 981877083783626776) (lf 2751782921) (lf 2751782921)) (node (lf 7315480589) (lf 102262098051124) (lf 7315480589) (lf 7315480589)) (node (lf 16040943787) (lf 103364025614356) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956875) (lf 774708755769425936) (lf 9731956875) (lf 9731956875)) (node (lf 96218744414351) (lf 7822176177757792567324) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953392339) (lf 113258019799112) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676543674628493180980) (lf 114360350015526) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1677910023) (lf 10939334708) (lf 1677910023) (lf 1677910023)) (node (lf 8120639543) (lf 7822194198753371848744) (lf 8120639543) (lf 8120639543)) (node (lf 121510733439131) (lf 6272640657369000624136) (lf 121510733439131) (lf 121510733439131)) (node (lf 68726792364093) (lf 114362363281476) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121508719730829) (lf 79173158895632) (lf 121508719730829) (lf 121508719730829)) (node (lf 4094107681) (lf 783720901484331052) (lf 4094107681) (lf 4094107681)) (node (lf 1925283) (lf 127552476479496) (lf 1925283) (lf 1925283)) (node (lf 3490077) (lf 9003001997752602951730) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3244331) (lf 8707800052675719594040) (lf 1138823)) (node (lf 87971266216078) (lf 79169669464080) (lf 87971266216078) (lf 87971266216078)) (node (lf 1026937276495052932) (lf 981879282807144492) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1099008067021611204) (lf 114358605185036) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 2885804043) (lf 3260771) (lf 9003074065242245660740) (lf 2885804043)) (node (lf 10994736881380184383498) (lf 100059182432280) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 114912858300559) (lf 1008923970718318644) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906668716) (lf 7674674278363839266836) (lf 15906668716) (lf 15906668716))) (node (node (lf 114908697059465) (lf 10939170840) (lf 114908697059465) (lf 114908697059465)) (node (lf 1089973376418857106) (lf 783712101901647900) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 46734814781461) (lf 8265123242996786741326) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 108863060230186) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269787) (lf 1008908582051905594) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 92366493351976) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057749) (lf 107761266884616) (lf 68725987057749) (lf 68725987057749)) (node (lf 140754267586798) (lf 129756331606096) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 172037) (lf 3506491) (lf 9002893916859104002108) (lf 172037)) (node (lf 1400995) (lf 927820696397660176) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 1008900882853265452) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 103363488743436) (lf 1908841) (lf 1908841))) (node (node (lf 24740957888523) (lf 3277173) (lf 129755928952906) (lf 24740957888523)) (node (lf 1417261) (lf 102262903357464) (lf 1417261) (lf 1417261)) (node (lf 62127843434569) (lf 1116992771199664182) (lf 62127843434569) (lf 62127843434569)) (node (lf 111225898279995991999184976) (lf 8117459186528457113620) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 82814444134824463330082835) (lf 819747502097350696) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7852171285) (lf 8264979100320919928860) (lf 7852171285) (lf 7852171285)) (node (lf 1098999269653364932) (lf 1117010363654537302) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303956283625) (lf 114361155321906) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1286173) (lf 113260637421646) (lf 1286173) (lf 1286173)) (node (lf 138001260044443) (lf 7822347321140702724136) (lf 138001260044443) (lf 138001260044443)) (node (lf 123160135155868) (lf 9002839845076273135624) (lf 123160135155868) (lf 123160135155868)) (node (lf 3195139) (lf 6936804531906789441586) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79187223900077411688054791) (lf 3211591) (lf 120958896275516) (lf 79187223900077411688054791)) (node (lf 127005338443943) (lf 85766739034136) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053955576127045770) (lf 9150539919346505515054) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136355080093864) (lf 8707800028486463782924) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 702640716170477700) (lf 3441021) (lf 127558113624156) (lf 702640716170477700)) (node (lf 103365704237196) (lf 1008926169741606936) (lf 103365704237196) (lf 103365704237196)) (node (lf 15034097870) (lf 102262903472186) (lf 15034097870) (lf 15034097870)) (node (lf 16577880243) (lf 134150351650836) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801187861) (lf 94568939651116) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968418967) (lf 954848890426392604) (lf 135801968418967) (lf 135801968418967)) (node (lf 135254360342678) (lf 81372987424776) (lf 135254360342678) (lf 135254360342678)) (node (lf 16846315739) (lf 134152767569976) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914386186381) (lf 783705503086870544) (lf 103914386186381) (lf 103914386186381)) (node (lf 4094009373) (lf 1008898683024703528) (lf 4094009373) (lf 4094009373)) (node (lf 13060808272824844976194) (lf 8560181037701221892104) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3391763) (lf 9002902918560800620594) (lf 3391763) (lf 3391763)))) (node (node (node (lf 40134926016521) (lf 3424599) (lf 8707773037675025088580) (lf 40134926016521)) (node (lf 3825541129) (lf 92367298560024) (lf 3825541129) (lf 3825541129)) (node (lf 7315628113) (lf 116553870278708) (lf 7315628113) (lf 7315628113)) (node (lf 9224444023324234301610) (lf 114359142055956) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745222795) (lf 837759150552727568) (lf 11745222795) (lf 11745222795)) (node (lf 130853629149350) (lf 756690506821730332) (lf 130853629149350) (lf 130853629149350)) (node (lf 120410819158163) (lf 116556554731592) (lf 120410819158163) (lf 120410819158163)) (node (lf 136355885498596) (lf 129753513033766) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5838921751) (lf 119857706909748) (lf 5838921751) (lf 5838921751)) (node (lf 8120639541) (lf 783718697629237288) (lf 8120639541) (lf 8120639541)) (node (lf 120410684874907) (lf 91268592222216) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672121417788) (lf 127556503011396) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117414157133615939724) (lf 702640711539064848) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 175930450870304) (lf 927836086473228332) (lf 175930450870304) (lf 175930450870304)) (node (lf 1876069) (lf 9003001974662858768392) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 8117414170323392626744) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204363) (lf 3391789) (lf 127555697705016) (lf 1204363)) (node (lf 270365) (lf 79172353818640) (lf 270365) (lf 270365)) (node (lf 56630687883271) (lf 94566322077740) (lf 56630687883271) (lf 56630687883271)) (node (lf 7449927719) (lf 134149814779916) (lf 7449927719) (lf 7449927719))) (node (node (lf 10403029131) (lf 3211625) (lf 8707800060372300988486) (lf 10403029131)) (node (lf 102815948431499) (lf 116553870114840) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405532717255) (lf 1117012562409111604) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449960527) (lf 103364025614356) (lf 7449960527) (lf 7449960527))) (node (node (lf 114909770817673) (lf 123156241842200) (lf 114909770817673) (lf 114909770817673)) (node (lf 64325255864371) (lf 85766739230748) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045589) (lf 113258020077646) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 1392682) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107389979) (lf 117660831105096) (lf 6107389979) (lf 6107389979)) (node (lf 11585104750433446281258) (lf 819747498674798632) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 68725987057693) (lf 1114120) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067553) (lf 129756465823826) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 8560181066288524214332) (lf 10000343173)) (node (lf 1315106070263595048) (lf 954842294161932304) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 57729796874309) (lf 954858784151732270) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 7453367388276404027404) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1946296333) (lf 3375481) (lf 120960238452816) (lf 1946296333)) (node (lf 33538124898317) (lf 7516782616) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843434513) (lf 927841586313281590) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132323209296) (lf 8117477200926966628372) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14161191059) (lf 1008898686447255592) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258023) (lf 927827290380369948) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002017000365523092) (lf 1117015860944175200) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153058410315284712) (lf 127555295051826) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 33537050976269) (lf 116561319788628) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126003273486385306) (lf 8043735271623384268840) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1585337444088905760) (lf 8117414143935113560072) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 3293443) (lf 7231970451485188653106) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3391821) (lf 8560280145480326545468) (lf 13355786375)) (node (lf 127005875364007) (lf 1116978477548142616) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241787979) (lf 954863182198259764) (lf 6241787979) (lf 6241787979)) (node (lf 7315742795) (lf 134149814779916) (lf 7315742795) (lf 7315742795))) (node (node (lf 774704907479523460) (lf 3383707) (lf 134155988795496) (lf 774704907479523460)) (node (lf 1062952877763674252) (lf 123153624596504) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15034097808) (lf 1116994970223247418) (lf 15034097808) (lf 15034097808)) (node (lf 9224480056519836713138) (lf 9003074038853966594068) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525670533) (lf 837765199141748782) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107986675685179542) (lf 1008892085954936860) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 51133398278219) (lf 7231790284410349322248) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 114361826410556) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914654638229) (lf 79169669234704) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570810909) (lf 92367299149864) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876163) (lf 8707773004689676255240) (lf 1876163) (lf 1876163)) (node (lf 3326229) (lf 114361155321906) (lf 3326229) (lf 3326229)))) (node (node (node (lf 79791760605869319544422404) (lf 3490139) (lf 8707800059272789360708) (lf 79791760605869319544422404)) (node (lf 101716168335497) (lf 927836086473162776) (lf 101716168335497) (lf 101716168335497)) (node (lf 6241689613) (lf 7516782644) (lf 6241689613) (lf 6241689613)) (node (lf 8389501035) (lf 129752305074196) (lf 8389501035) (lf 8389501035))) (node (node (lf 13892968591) (lf 963859940119330832) (lf 13892968591) (lf 13892968591)) (node (lf 1466419) (lf 774704901304713244) (lf 1466419) (lf 1466419)) (node (lf 133605092909203) (lf 119854284357704) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023543) (lf 8707664934791293583398) (lf 2023543) (lf 2023543))) (node (node (lf 14429642887) (lf 136350381572148) (lf 14429642887) (lf 14429642887)) (node (lf 8120639513) (lf 7822203205952626606120) (lf 8120639513) (lf 8120639513)) (node (lf 1126020867820175514) (lf 6567806576947399835656) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1056887) (lf 115462009143366) (lf 1056887) (lf 1056887))) (node (node (lf 270359) (lf 7822176171160722800656) (lf 270359) (lf 270359)) (node (lf 680003) (lf 1008900880973856812) (lf 680003) (lf 680003)) (node (lf 860261) (lf 6789068428839538032652) (lf 860261) (lf 860261)) (node (lf 3227941) (lf 7674728341350577111096) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155655) (lf 3211559) (lf 108863999754296) (lf 155655)) (node (lf 1288047087359016974) (lf 9150341744470226436112) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 1613893) (lf 7600878308063751618604) (lf 1613893) (lf 1613893)) (node (lf 827461) (lf 6567788564747913576460) (lf 827461) (lf 827461))) (node (node (lf 756683911430455428) (lf 3473761) (lf 127556503011396) (lf 756683911430455428)) (node (lf 127555698237606) (lf 1116987273641295896) (lf 127555698237606) (lf 127555698237606)) (node (lf 12249124504285399777292) (lf 113257214492724) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 7584194605) (lf 7305712375291212873748) (lf 7584194605) (lf 7584194605))) (node (node (lf 82209907356971112272592904) (lf 1116982327450206224) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 102816619585683) (lf 7895981168451274506268) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206032956583854226) (lf 123153624596552) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986896951) (lf 8707709970787567370278) (lf 7986896951) (lf 7986896951))) (node (node (lf 31337759285257) (lf 927841589735833654) (lf 31337759285257) (lf 31337759285257)) (node (lf 16644513974) (lf 819747494782468136) (lf 16644513974) (lf 16644513974)) (node (lf 68725987057755) (lf 8117333079141820743688) (lf 68725987057755) (lf 68725987057755)) (node (lf 1720445434587955310) (lf 114362765934666) (lf 1720445434587955310) (lf 1720445434587955310)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 7453367414664683094076) (lf 7158066364012550996100)) (node (lf 270353) (lf 954842291477479440) (lf 270353) (lf 270353)) (node (lf 1035945575865442498) (lf 954857686519414828) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638257831) (lf 7453313345080875483148) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476885643) (lf 3375473) (lf 8707854103567829532742) (lf 11476885643)) (node (lf 129204361715851) (lf 8321925144) (lf 129204361715851) (lf 129204361715851)) (node (lf 1071970524325265550) (lf 136347495825460) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040943791) (lf 7748515297854340235284) (lf 16040943791) (lf 16040943791))) (node (node (lf 936836693155233928) (lf 783715955829489692) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 4094107701) (lf 85769423585308) (lf 4094107701) (lf 4094107701)) (node (lf 134704470319301) (lf 981901274516242516) (lf 134704470319301) (lf 134704470319301)) (node (lf 13872528070710259515448) (lf 7674755355251759988778) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698127515) (lf 136350381572168) (lf 14698127515) (lf 14698127515)) (node (lf 138001394393267) (lf 954855485617012776) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709890978005) (lf 6936777487219280986120) (lf 123709890978005) (lf 123709890978005)) (node (lf 8657969249) (lf 1998964) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 882786900221427845) (lf 3547567) (lf 8707773033276978577468) (lf 882786900221427845)) (node (lf 30239724216359) (lf 79173159616528) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 954858784151896110) (lf 1663051) (lf 1663051)) (node (lf 108807751456828358694338600) (lf 108861046964236) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 95117487743115) (lf 3506553) (lf 8707854109065387671632) (lf 95117487743115)) (node (lf 7315234829) (lf 113257214492696) (lf 7315234829) (lf 7315234829)) (node (lf 6510223377) (lf 9150593966940080570422) (lf 6510223377) (lf 6510223377)) (node (lf 8255332403) (lf 9002947938064399990804) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161436819) (lf 819749701120606252) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957911) (lf 85769423749148) (lf 101717107957911) (lf 101717107957911)) (node (lf 1540295949585793046) (lf 76974940848136) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 1153058410180968632) (lf 108863999754296) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 85837127663781805736280084) (lf 123156241973344) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094124061) (lf 8265105207707556298792) (lf 4094124061) (lf 4094124061)) (node (lf 141302345375905) (lf 7674728314962298044424) (lf 141302345375905) (lf 141302345375905)) (node (lf 3293449) (lf 9002857882564526833714) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3457359) (lf 7674737355146901635140) (lf 13356032135)) (node (lf 8486322024707295297670) (lf 92363808899096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5033730061) (lf 102259413696564) (lf 5033730061) (lf 5033730061)) (node (lf 15906726091) (lf 8707628896098669903892) (lf 15906726091) (lf 15906726091))) (node (node (lf 3154239495) (lf 89619861536784) (lf 3154239495) (lf 3154239495)) (node (lf 61026049777679) (lf 756690502795198492) (lf 61026049777679) (lf 61026049777679)) (node (lf 102158438002440724053245970) (lf 1008919572671742024) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528305913909) (lf 107763280150566) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 116558702747780) (lf 1116988376039227438) (lf 116558702747780) (lf 116558702747780)) (node (lf 66524279136309) (lf 774711498374479912) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765696388745191309338) (lf 8559955857719852957704) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 68727329366109) (lf 134153036005436) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103914386137229) (lf 1008885487810838544) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685099164) (lf 783720897994670124) (lf 12685099164) (lf 12685099164)) (node (lf 1892515) (lf 8707800026287440527368) (lf 1892515) (lf 1892515)) (node (lf 3244315) (lf 127555295051826) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1204357) (lf 3424553) (lf 8707773031077955321912) (lf 1204357)) (node (lf 1269911) (lf 774698308261478416) (lf 1269911) (lf 1269911)) (node (lf 125358554259650) (lf 837764097012875308) (lf 125358554259650) (lf 125358554259650)) (node (lf 16443613413) (lf 103363488743436) (lf 16443613413) (lf 16443613413))) (node (node (lf 1138699) (lf 3162467) (lf 9003002007648207601732) (lf 1138699)) (node (lf 127555698237576) (lf 1008901980485435416) (lf 127555698237576) (lf 127555698237576)) (node (lf 12322920481182758518798) (lf 116555749425204) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 130307833233580) (lf 8707664924895688933396) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10035389081661512712200) (lf 94568939094040) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 837769598262853778) (lf 9150359765465805717532) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327672045651) (lf 8265096221399022469198) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130791) (lf 97867943788586) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330428896601853558792) (lf 100066497888310) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1531963) (lf 963862685005807656) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 97865662087176) (lf 6241869853) (lf 6241869853)) (node (lf 2056439) (lf 134153975529546) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 8117450201319434911804) (lf 4630585349)) (node (lf 15100813469) (lf 79173159288848) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 981879284283686956) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781927) (lf 7231970430594467725324) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 3506545) (lf 8707800062571324244042) (lf 1155085)) (node (lf 8633859947400709554314) (lf 100063074762776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7583965263) (lf 954863182198407222) (lf 7583965263) (lf 7583965263)) (node (lf 1076488969238724782) (lf 9002893894868871446548) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5570207763) (lf 89620667662364) (lf 5570207763) (lf 5570207763)) (node (lf 4094074901) (lf 9150404801462079504412) (lf 4094074901) (lf 4094074901)) (node (lf 121510330671253) (lf 1117009263874408532) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775554793) (lf 103366038880306) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698111115) (lf 981897979403911246) (lf 14698111115) (lf 14698111115)) (node (lf 102816351084699) (lf 92366493515816) (lf 102816351084699) (lf 102816351084699)) (node (lf 123160135155924) (lf 7305739390291907379208) (lf 123160135155924) (lf 123160135155924)) (node (lf 17249009888) (lf 129757942218856) (lf 17249009888) (lf 17249009888)))) (node (node (node (lf 4764803079) (lf 3293509) (lf 9002947960054632546364) (lf 4764803079)) (node (lf 10847144912192706764806) (lf 783712100156669976) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 129206509461643) (lf 8043735274921919152174) (lf 129206509461643) (lf 129206509461643)) (node (lf 1117020816129425576) (lf 8707773006888699510796) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 95118293082253) (lf 3375485) (lf 129756465823826) (lf 95118293082253)) (node (lf 130304812884139) (lf 116555749425176) (lf 130304812884139) (lf 130304812884139)) (node (lf 62127843385361) (lf 1008908577555415098) (lf 62127843385361) (lf 62127843385361)) (node (lf 16443662547) (lf 120956211920916) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004497941) (lf 981891932693938220) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669463) (lf 927827292662120476) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 8707493781512778776584) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615707) (lf 120958627840056) (lf 8389615707) (lf 8389615707))) (node (node (lf 86322065875085) (lf 702640708586242064) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094074925) (lf 981877085260431400) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214430625952) (lf 7453376393276635529224) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3457297) (lf 108863597101106) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13745036271621) (lf 3277139) (lf 7674755369545411149892) (lf 13745036271621)) (node (lf 7046766631) (lf 1008898681950502936) (lf 7046766631) (lf 7046766631)) (node (lf 6241787973) (lf 1116994970222805044) (lf 6241787973) (lf 6241787973)) (node (lf 16846250187) (lf 107762072190996) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956871) (lf 783715955024183312) (lf 9731956871) (lf 9731956871)) (node (lf 131403384971431) (lf 7895963154052764991516) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092925651) (lf 1008922871206674504) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905641320661) (lf 115459861659686) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3691192343) (lf 4832387124) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136281) (lf 8264916056523206393896) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139083) (lf 91268592222216) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658419804) (lf 115461874925636) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6936696433977169445004) (lf 6198808649475800924176) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 175925887434784) (lf 819749693805723692) (lf 175925887434784) (lf 175925887434784)) (node (lf 1990851) (lf 129751499767816) (lf 1990851) (lf 1990851)) (node (lf 3522845) (lf 9003056040948131495986) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3260715) (lf 9002947957855609290808) (lf 1204359)) (node (lf 1318945) (lf 927820693310439440) (lf 1318945) (lf 1318945)) (node (lf 1026937276495052932) (lf 1008900880974020652) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449944167) (lf 1146892) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885902347) (lf 3309923) (lf 114362497499206) (lf 2885902347)) (node (lf 102816082665643) (lf 102258474123288) (lf 102816082665643) (lf 102816082665643)) (node (lf 131405666967751) (lf 117655261069364) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 101165002326036) (lf 1957999) (lf 1957999))) (node (node (lf 88520417976457) (lf 100066497314840) (lf 88520417976457) (lf 88520417976457)) (node (lf 8929061901273685835922) (lf 7822203199355556839452) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135158293) (lf 981897975981359182) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 111062083518506) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959660571) (lf 102265521045562) (lf 3959660571) (lf 3959660571)) (node (lf 67623924949035) (lf 1116985074618105896) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555767837) (lf 111059801817096) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105473) (lf 134154378182736) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630683653) (lf 3277117) (lf 7674737350748855124028) (lf 4630683653)) (node (lf 1466531) (lf 8043735258429244735504) (lf 1466531) (lf 1466531)) (node (lf 57729796874311) (lf 1116987273641852972) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642343) (lf 8117414146134136815628) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1946263563) (lf 3309941) (lf 134153975529546) (lf 1946263563)) (node (lf 4094009387) (lf 113254932742168) (lf 4094009387) (lf 4094009387)) (node (lf 44535523123217) (lf 100063880216630) (lf 44535523123217) (lf 44535523123217)) (node (lf 13577380161132323242088) (lf 8707754996888236507156) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10134659219) (lf 837761900606865448) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 837755300114546716) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 990909030104334484) (lf 1008926170815397978) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303956283577) (lf 115460666966066) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 15944730714125) (lf 963886881576763476) (lf 15944730714125) (lf 15944730714125)) (node (lf 846779546229620890) (lf 8265069178910537269288) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 121510666338460) (lf 7305757404690416893960) (lf 121510666338460) (lf 121510666338460)) (node (lf 3219847) (lf 7674674294856513683506) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597689991) (lf 3293511) (lf 127555966140476) (lf 9597689991)) (node (lf 100616656707719) (lf 954848888546885656) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053962173196812426) (lf 954858786836348974) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136355080077480) (lf 120955675049996) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 774698310208405636) (lf 3506557) (lf 129757136912476) (lf 774698310208405636)) (node (lf 129754989961386) (lf 119855089664024) (lf 129754989961386) (lf 129754989961386)) (node (lf 14027440272) (lf 954865383100809274) (lf 14027440272) (lf 14027440272)) (node (lf 16846315731) (lf 8707854076080038838292) (lf 16846315731) (lf 16846315731))) (node (node (lf 83418980840614172431630340) (lf 94568939749420) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 828762948696850582) (lf 954848891231698972) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 135254360244374) (lf 6567707497755597504520) (lf 135254360244374) (lf 135254360244374)) (node (lf 16846315707) (lf 107764756545596) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506572230797) (lf 79168327057424) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389107757) (lf 9150593959243499175976) (lf 8389107757) (lf 8389107757)) (node (lf 1892581) (lf 8707754990291166740488) (lf 1892581) (lf 1892581)) (node (lf 3178773) (lf 111062620389426) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40134926082057) (lf 3473751) (lf 114362363281476) (lf 40134926082057)) (node (lf 7046897705) (lf 783720896249823256) (lf 7046897705) (lf 7046897705)) (node (lf 6241787917) (lf 117653516124212) (lf 6241787917) (lf 6241787917)) (node (lf 1941613) (lf 1212436) (lf 1941613) (lf 1941613))) (node (node (lf 13892706443) (lf 89619861930000) (lf 13892706443) (lf 13892706443)) (node (lf 130853629149326) (lf 9150341751067296202780) (lf 130853629149326) (lf 130853629149326)) (node (lf 133604958691475) (lf 117655261069384) (lf 133604958691475) (lf 133604958691475)) (node (lf 136355885498580) (lf 134151559610406) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 12282159251) (lf 119859854393396) (lf 12282159251) (lf 12282159251)) (node (lf 66524279119897) (lf 6715398561528040243240) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003407855771) (lf 8560036922513145774088) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852565098911132447113276) (lf 129755526299716) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8117414155484147122316) (lf 702640715028725776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 175930450837536) (lf 954857684640104492) (lf 175930450837536) (lf 175930450837536)) (node (lf 7315726437) (lf 8707908112678497615880) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 9002857885863061717048) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335435) (lf 3359023) (lf 129754720993336) (lf 1335435)) (node (lf 6509830173) (lf 1116971880478572560) (lf 6509830173) (lf 6509830173)) (node (lf 98531217785703672605851654) (lf 7822347323339725979692) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 6936777489418304241676) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 3309929) (lf 120959567364166) (lf 11476770955)) (node (lf 129205167038635) (lf 117653515960344) (lf 129205167038635) (lf 129205167038635)) (node (lf 1071971074416656582) (lf 119855089664052) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7449927727) (lf 8117414150532183326740) (lf 7449927727) (lf 7449927727))) (node (node (lf 720655664502898824) (lf 10939662360) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4094074931) (lf 927827290380206108) (lf 4094074931) (lf 4094074931)) (node (lf 64327135043605) (lf 1117005965608026190) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150697582724241866934) (lf 120957688315946) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85232590957988797898440714) (lf 119857706909768) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11585104750433446281242) (lf 9150404808059149271080) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 8389369941) (lf 120955406614536) (lf 8389369941) (lf 8389369941)) (node (lf 1056893) (lf 134154512400466) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 8707755018878469062716) (lf 13221568645)) (node (lf 1315106069726691332) (lf 8265123208911926280208) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 44535120437257) (lf 1008901980485484590) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642281) (lf 7674728317161321299980) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3020038157) (lf 3408249) (lf 127557308317776) (lf 3020038157)) (node (lf 59927477723179) (lf 136347495497752) (lf 59927477723179) (lf 59927477723179)) (node (lf 6510223433) (lf 8265096208204882935862) (lf 6510223433) (lf 6510223433)) (node (lf 13577380161132188991568) (lf 8707773011286746021908) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 12013723795) (lf 1116985077504344104) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258007) (lf 954848888547246108) (lf 65424633258007) (lf 65424633258007)) (node (lf 1098999269653250196) (lf 123153624727648) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9445854497302812360888) (lf 129754318340146) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129237020685) (lf 117658683834454) (lf 51129237020685) (lf 51129237020685)) (node (lf 1126002723126591642) (lf 8265096200508301541416) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12987084341976316379168) (lf 8560136001704948105224) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 3326211) (lf 7305757427780161077298) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208351879) (lf 3490125) (lf 8707854098070271393852) (lf 11208351879)) (node (lf 6715398561535624495238) (lf 774711497837576216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7315529803) (lf 1008906378532012084) (lf 7315529803) (lf 7315529803)) (node (lf 7315742763) (lf 8707854071681992327180) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171471) (lf 3408255) (lf 134156257230956) (lf 1171471)) (node (lf 129754989961356) (lf 136347495825432) (lf 129754989961356) (lf 129754989961356)) (node (lf 1728595) (lf 1116994970491748410) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 6936741474914936373286) (lf 2007157) (lf 2007157))) (node (node (lf 85771907383428) (lf 954858789453594670) (lf 85771907383428) (lf 85771907383428)) (node (lf 1107986125593821334) (lf 9150593952646429409308) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 67626206978123) (lf 7305577260705321746440) (lf 67626206978123) (lf 67626206978123)) (node (lf 1130536563082215610) (lf 1540156) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 121506840682645) (lf 927820693310210064) (lf 121506840682645) (lf 121506840682645)) (node (lf 95509714816837451367415836) (lf 1116985074887098408) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1876131) (lf 9002920909869565952008) (lf 1876131) (lf 1876131)) (node (lf 3375385) (lf 9002947954557074407474) (lf 3375385) (lf 3375385)))) (node (node (node (lf 92918464454791) (lf 3318163) (lf 115461874925636) (lf 92918464454791)) (node (lf 128105521160359) (lf 954857684640038936) (lf 128105521160359) (lf 128105521160359)) (node (lf 7315431437) (lf 136347495497780) (lf 7315431437) (lf 7315431437)) (node (lf 68726792478765) (lf 134150351650836) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7600842263877932630150) (lf 981874338628845584) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 32439284441139) (lf 6715389547731715719196) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605361344659) (lf 1117012562409111624) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147507) (lf 7231952430489609371686) (lf 8121147507) (lf 8121147507))) (node (node (lf 14429905047) (lf 136352529055796) (lf 14429905047) (lf 14429905047)) (node (lf 66524279021593) (lf 7895990182247599030312) (lf 66524279021593) (lf 66524279021593)) (node (lf 1126020317460381850) (lf 6789167505832317108232) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1056879) (lf 1622086) (lf 1056879) (lf 1056879))) (node (node (lf 270351) (lf 7895963147455695224848) (lf 270351) (lf 270351)) (node (lf 1614019) (lf 94565516607532) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 7231790286609372577804) (lf 7852630117) (lf 7852630117)) (node (lf 3260709) (lf 107764488110136) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 3227943) (lf 8560181064089500958776) (lf 9518817189505810874372)) (node (lf 1319067) (lf 756683910557270032) (lf 1319067) (lf 1319067)) (node (lf 5704851525) (lf 7822239236948668891180) (lf 5704851525) (lf 5704851525)) (node (lf 15906709733) (lf 93467883945996) (lf 15906709733) (lf 15906709733))) (node (node (lf 92368171745412) (lf 3490145) (lf 129755526299716) (lf 92368171745412)) (node (lf 127554691580040) (lf 94566321848344) (lf 127554691580040) (lf 127554691580040)) (node (lf 1695823) (lf 1117005965339246644) (lf 1695823) (lf 1695823)) (node (lf 8389500973) (lf 7674647256766074994708) (lf 8389500973) (lf 8389500973))) (node (node (lf 10035389073414974177288) (lf 89619862355984) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 133603213631667) (lf 8043555121041219354652) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929206034056095482002) (lf 136347495825480) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986798679) (lf 108862791794726) (lf 7986798679) (lf 7986798679))) (node (node (lf 84626873552489231146975240) (lf 981884785264377910) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136351858475176) (lf 92363808997416) (lf 136351858475176) (lf 136351858475176)) (node (lf 6241869909) (lf 8560054936911655288840) (lf 6241869909) (lf 6241869909)) (node (lf 2105595) (lf 1654858) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1089541) (lf 3359031) (lf 7674728343549600366652) (lf 1089541)) (node (lf 6509830161) (lf 1008885487811231760) (lf 6509830161) (lf 6509830161)) (node (lf 963883583311200390) (lf 9150539918246993887276) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911047) (lf 7674674273965792755724) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624369291) (lf 3408241) (lf 9003002008747719229510) (lf 13624369291)) (node (lf 129205167022219) (lf 100060390408216) (lf 129205167022219) (lf 129205167022219)) (node (lf 1712209) (lf 8322416692) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 107762072190996) (lf 16040911055) (lf 16040911055))) (node (node (lf 936836693155217544) (lf 89620667072540) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 3825639445) (lf 1116978477548339228) (lf 3825639445) (lf 3825639445)) (node (lf 117112149942421) (lf 1008922872280514644) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872496543863466164280) (lf 114360618450986) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550627475) (lf 136352529055816) (lf 12550627475) (lf 12550627475)) (node (lf 103916399583387) (lf 963862685005971496) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890977949) (lf 97865662087176) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056881) (lf 127558113624156) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1105927) (lf 3178821) (lf 114361826410556) (lf 1105927)) (node (lf 56627600613383) (lf 1116971880747565072) (lf 56627600613383) (lf 56627600613383)) (node (lf 6107553867) (lf 1008901980485648430) (lf 6107553867) (lf 6107553867)) (node (lf 136904835915945) (lf 7674755338759085572108) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 95118293049483) (lf 3539321) (lf 8707908152260916215888) (lf 95118293049483)) (node (lf 59927477723149) (lf 113258019799064) (lf 59927477723149) (lf 59927477723149)) (node (lf 7583965201) (lf 1116992771199991862) (lf 7583965201) (lf 7583965201)) (node (lf 7718199347) (lf 115458653700116) (lf 7718199347) (lf 7718199347))) (node (node (lf 7748434236364146507923) (lf 837764099630121004) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 1116978477548503068) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164807) (lf 7305541231908302716936) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 111063023042616) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280076) (lf 123158389555296) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107771) (lf 963862686750916648) (lf 8389107771) (lf 8389107771)) (node (lf 140752589652176) (lf 107761266884616) (lf 140752589652176) (lf 140752589652176)) (node (lf 3244301) (lf 7305793456577180106802) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7305658333200028598407) (lf 3490127) (lf 108864805060676) (lf 7305658333200028598407)) (node (lf 1384489) (lf 927833887449874456) (lf 1384489) (lf 1384489)) (node (lf 7315628107) (lf 954865381221548084) (lf 7315628107) (lf 7315628107)) (node (lf 15906726059) (lf 97866467393556) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301723143) (lf 734172510832263184) (lf 5301723143) (lf 5301723143)) (node (lf 1360147563759878158) (lf 756690504137375772) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 102158438020455122562727954) (lf 113257214492744) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329169461) (lf 108862791794726) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 95668451377198) (lf 1237015) (lf 1237015)) (node (lf 3825655849) (lf 6862963506918730334248) (lf 3825655849) (lf 3825655849)) (node (lf 121510733439179) (lf 8707529810309797806088) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366077) (lf 108864805060676) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506572181645) (lf 79172353589264) (lf 121506572181645) (lf 121506572181645)) (node (lf 103916332482716) (lf 7822203208151649861676) (lf 103916332482716) (lf 103916332482716)) (node (lf 1990891) (lf 9002947931467330224136) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 129754318340146) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 114361557975096) (lf 1335429)) (node (lf 1269903) (lf 7822203192758487072784) (lf 1269903) (lf 1269903)) (node (lf 116561454579844) (lf 927836086473392172) (lf 116561454579844) (lf 116561454579844)) (node (lf 15906676933) (lf 107761535320076) (lf 15906676933) (lf 15906676933))) (node (node (lf 2885787659) (lf 3195235) (lf 8707908145663846449220) (lf 2885787659)) (node (lf 1400875) (lf 1116988373152940056) (lf 1400875) (lf 1400875)) (node (lf 114912858300615) (lf 1117009263874179124) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906717868) (lf 9002812830075578630164) (lf 15906717868) (lf 15906717868))) (node (node (lf 79724190736521) (lf 107213926793240) (lf 79724190736521) (lf 79724190736521)) (node (lf 1089973376620322978) (lf 774704906136551452) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51132995624981) (lf 954876378217087054) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130775) (lf 103365502009386) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330428900450345598984) (lf 107214866546746) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33539064487979) (lf 981877083783725096) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 101164197019656) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 1704016) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 8560172059089269456956) (lf 1409392645)) (node (lf 15100813457) (lf 7822347307946563190800) (lf 15100813457) (lf 15100813457)) (node (lf 44535120453701) (lf 1008900882047959084) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 7453331359479384997900) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944059559947) (lf 3539313) (lf 120959835799626) (lf 15944059559947)) (node (lf 8633913990596238000266) (lf 1116992771199516696) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465169) (lf 1008906378532159542) (lf 5436465169) (lf 5436465169)) (node (lf 62129856946281) (lf 7453376399873705295892) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570256915) (lf 774711505823563816) (lf 5570256915) (lf 5570256915)) (node (lf 7852236853) (lf 837755297430192156) (lf 7852236853) (lf 7852236853)) (node (lf 134705007206549) (lf 116556554960980) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905775554745) (lf 107764085456946) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698373275) (lf 1008919577168183374) (lf 14698373275) (lf 14698373275)) (node (lf 138001260109995) (lf 1116985074618269736) (lf 138001260109995) (lf 138001260109995)) (node (lf 1008927827197329564) (lf 8560117987306438590472) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3162371) (lf 134155988795496) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764852231) (lf 3342661) (lf 115461338054716) (lf 4764852231)) (node (lf 100617059377319) (lf 85765396856856) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173398212802) (lf 8265096203806836424750) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 128108541542568) (lf 114358605185036) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 95118293049477) (lf 3391869) (lf 134154512400466) (lf 95118293049477)) (node (lf 130303739125901) (lf 1117009263874179096) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192721) (lf 102262098165818) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662515) (lf 127553281785876) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190542357) (lf 1008900885470511148) (lf 46731190542357) (lf 46731190542357)) (node (lf 100617327796375) (lf 8043735265026314502172) (lf 100617327796375) (lf 100617327796375)) (node (lf 135254360342726) (lf 6124985639985762959368) (lf 135254360342726) (lf 135254360342726)) (node (lf 8389615675) (lf 127555697705016) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186389) (lf 756683904919994384) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094074909) (lf 9150566937645734903848) (lf 4094074909) (lf 4094074909)) (node (lf 140752589553824) (lf 7674737322161552801800) (lf 140752589553824) (lf 140752589553824)) (node (lf 3490065) (lf 8117459203021131530290) (lf 3490065) (lf 3490065)))) (node (node (node (lf 22541666230281) (lf 3342675) (lf 111063828348996) (lf 22541666230281)) (node (lf 57728185999399) (lf 92366493253656) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315529797) (lf 102262903357492) (lf 7315529797) (lf 7315529797)) (node (lf 16846250155) (lf 108861583835156) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745239183) (lf 89619861766160) (lf 11745239183) (lf 11745239183)) (node (lf 131403384971407) (lf 8043537106642709839900) (lf 131403384971407) (lf 131403384971407)) (node (lf 118211795902611) (lf 116555749425224) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641205973) (lf 1359910) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5838675991) (lf 13086818356) (lf 5838675991) (lf 5838675991)) (node (lf 3825639465) (lf 774711502401011752) (lf 3825639465) (lf 3825639465)) (node (lf 121510733373595) (lf 6789149491433807593480) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419772) (lf 1605700) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8117288054694580748428) (lf 6346382602065745772560) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 175930450870328) (lf 837764092583641132) (lf 175930450870328) (lf 175930450870328)) (node (lf 1990819) (lf 134149546344456) (lf 1990819) (lf 1990819)) (node (lf 3359007) (lf 7674692312553558081592) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335431) (lf 3309867) (lf 115461069619256) (lf 1335431)) (node (lf 2214830105) (lf 954842291477315600) (lf 2214830105) (lf 2214830105)) (node (lf 1630279) (lf 94565516771372) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 120955675049996) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033517067) (lf 3342691) (lf 8117504250012521594950) (lf 5033517067)) (node (lf 96218878664843) (lf 4832264216) (lf 96218878664843) (lf 96218878664843)) (node (lf 114912858267791) (lf 1008926169741606964) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211023) (lf 8117396136133673811988) (lf 7584211023) (lf 7584211023))) (node (node (lf 114908697043081) (lf 10939334680) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825639475) (lf 819740897712701468) (lf 3825639475) (lf 3825639475)) (node (lf 64327672045637) (lf 1008919573745631310) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 114360618450986) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107144219) (lf 116561319460936) (lf 6107144219) (lf 6107144219)) (node (lf 67623924883483) (lf 92367298658344) (lf 67623924883483) (lf 67623924883483)) (node (lf 8389402717) (lf 114358336749576) (lf 8389402717) (lf 8389402717)) (node (lf 8658067577) (lf 1720402) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 565253) (lf 3350935) (lf 108864268189756) (lf 565253)) (node (lf 3557138473) (lf 8265096187314162008080) (lf 3557138473) (lf 3557138473)) (node (lf 44535120453641) (lf 94566322405420) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500754985) (lf 8707709956493916209164) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1140957189) (lf 3342709) (lf 8707854105766852788298) (lf 1140957189)) (node (lf 3020251149) (lf 116553870278680) (lf 3020251149) (lf 3020251149)) (node (lf 62128917192783) (lf 7822347328837284118582) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992464) (lf 9002902902068126203924) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403094675) (lf 107213658587176) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 9150422815860589019164) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 1008926171620704346) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641238713) (lf 1458226) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 33537051025429) (lf 116559172206676) (lf 33537051025429) (lf 33537051025429)) (node (lf 1126003273486450858) (lf 927833889731887144) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123160135106716) (lf 7674692286165279014920) (lf 123160135106716) (lf 123160135106716)) (node (lf 3227907) (lf 101167015591986) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134560903) (lf 3424585) (lf 129754989428796) (lf 10134560903)) (node (lf 127005875314855) (lf 1008892084880637976) (lf 127005875314855) (lf 127005875314855)) (node (lf 8634058124478159274122) (lf 1116988373421981742) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925227) (lf 127552744914956) (lf 1925227) (lf 1925227))) (node (node (lf 774704907479523466) (lf 3539325) (lf 134155183489116) (lf 774704907479523466)) (node (lf 129753983303820) (lf 123152819290136) (lf 129753983303820) (lf 129753983303820)) (node (lf 123159329751184) (lf 954865383906115642) (lf 123159329751184) (lf 123159329751184)) (node (lf 16846315699) (lf 9003001981259928535060) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980840616371454885892) (lf 95668450787374) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1107986675685277862) (lf 8265123215508996046876) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1108003719927611542) (lf 6789068426640514777096) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16846250203) (lf 108864268189756) (lf 16846250203) (lf 16846250203))) (node (node (lf 121508719730843) (lf 819734300642705424) (lf 121508719730843) (lf 121508719730843)) (node (lf 8389107741) (lf 1008898683830009896) (lf 8389107741) (lf 8389107741)) (node (lf 1925349) (lf 111059801817096) (lf 1925349) (lf 1925349)) (node (lf 3277077) (lf 8117477217419641045042) (lf 3277077) (lf 3277077)))) (node (node (node (lf 79790579942186610048679940) (lf 3490135) (lf 8117504248913009967172) (lf 79790579942186610048679940)) (node (lf 7046766601) (lf 94561490010136) (lf 7046766601) (lf 7046766601)) (node (lf 7315529741) (lf 119852807815220) (lf 7315529741) (lf 7315529741)) (node (lf 68727060930667) (lf 120956211920916) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11745222791) (lf 927831143100301328) (lf 11745222791) (lf 11745222791)) (node (lf 130853629116558) (lf 756690507627036700) (lf 130853629116558) (lf 130853629116558)) (node (lf 133605361377491) (lf 117656066375752) (lf 133605361377491) (lf 133605361377491)) (node (lf 134706416615636) (lf 6936777503711955402790) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 14429642899) (lf 123156241842228) (lf 14429642899) (lf 14429642899)) (node (lf 3825541145) (lf 783718698971414568) (lf 3825541145) (lf 3825541145)) (node (lf 990912328639266970) (lf 9002758780282980319240) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 114852675792886373586534460) (lf 134153572876356) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8117414157133615890572) (lf 756683905725431824) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 565315) (lf 963864884029063212) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 9003056017858387312648) (lf 7852597349) (lf 7852597349)) (node (lf 3178789) (lf 7305793459875714990136) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597579) (lf 3457327) (lf 134152767569976) (lf 1597579)) (node (lf 2214797329) (lf 79173159125008) (lf 2214797329) (lf 2214797329)) (node (lf 98531217821732469624815622) (lf 8265069181109560524844) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 7305712370893166362636) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 3342697) (lf 127556637229126) (lf 13624254603)) (node (lf 129204227498123) (lf 123151745187864) (lf 129204227498123) (lf 129204227498123)) (node (lf 936862535504150670) (lf 123152819290164) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7449731119) (lf 8707709960891962720276) (lf 7449731119) (lf 7449731119))) (node (node (lf 7674566190327676371080) (lf 136350381572120) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3557187605) (lf 954848888547082268) (lf 3557187605) (lf 3557187605)) (node (lf 121510330785989) (lf 8265105231896812109908) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 127554758180906) (lf 2039929) (lf 2039929))) (node (node (lf 10537361555) (lf 119859854393416) (lf 10537361555) (lf 10537361555)) (node (lf 11585104750433446215706) (lf 837761894499958824) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 6241820701) (lf 127552476479496) (lf 6241820701) (lf 6241820701)) (node (lf 8658034801) (lf 1802332) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10000375941) (lf 3473729) (lf 9002902924058358759484) (lf 10000375941)) (node (lf 1315106070263562244) (lf 981863891926204432) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 57729259970569) (lf 95665028235310) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 107761535320076) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3020136461) (lf 3424633) (lf 129756331606096) (lf 3020136461)) (node (lf 59926403964941) (lf 8322088984) (lf 59926403964941) (lf 59926403964941)) (node (lf 7583965257) (lf 954863184077553718) (lf 7583965257) (lf 7583965257)) (node (lf 1990771) (lf 9002920916466635718676) (lf 1990771) (lf 1990771))) (node (node (lf 14161207443) (lf 92369916493864) (lf 14161207443) (lf 14161207443)) (node (lf 11437512781245968695318) (lf 963856087936204828) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1761367) (lf 1117015861212676192) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 134152364916786) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51131384569877) (lf 1008926176385433690) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548349) (lf 954855487496159272) (lf 1548349) (lf 1548349)) (node (lf 1585337444088807456) (lf 8707709954294892953608) (lf 1585337444088807456) (lf 1585337444088807456)) (node (lf 3350935) (lf 7674692309255023198258) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 9003002003250161090620) (lf 13355835527)) (node (lf 8486322024707362447522) (lf 783718697226534936) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5436432397) (lf 100063074762804) (lf 5436432397) (lf 5436432397)) (node (lf 7181262891) (lf 91269397528596) (lf 7181262891) (lf 7181262891))) (node (node (lf 3154255887) (lf 3473791) (lf 8707908158857985982556) (lf 3154255887)) (node (lf 1433647) (lf 8322416664) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 954876376337989704) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867123) (lf 97867675353126) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 116558702747794) (lf 981880387217866798) (lf 116558702747794) (lf 116558702747794)) (node (lf 1515577) (lf 1008892086760243228) (lf 1515577) (lf 1515577)) (node (lf 51133398212635) (lf 7453151213295266594824) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727732084845) (lf 120958896275516) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103914654638221) (lf 954842291477086224) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916399599773) (lf 783720896652492844) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925351) (lf 114358336749576) (lf 1925351) (lf 1925351)) (node (lf 3424537) (lf 115460666966066) (lf 3424537) (lf 3424537)))) (node (node (node (lf 92918464454789) (lf 3375457) (lf 8117513256112264724548) (lf 92918464454789)) (node (lf 128104447402121) (lf 981879282806915096) (lf 128104447402121) (lf 128104447402121)) (node (lf 7315628045) (lf 8322089012) (lf 7315628045) (lf 7315628045)) (node (lf 7584194661) (lf 6789203541226405904404) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187857) (lf 981891930814890000) (lf 1187857) (lf 1187857)) (node (lf 11289668611578937106450) (lf 774704902646890524) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 8929206034056162730178) (lf 119855089664072) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147495) (lf 101166210285606) (lf 8121147495) (lf 8121147495))) (node (node (lf 963870385950048390) (lf 10939760692) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136901614297257) (lf 8264925063722461151272) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810525) (lf 6936741458422261956616) (lf 1810525) (lf 1810525)) (node (lf 1007735) (lf 127556637229126) (lf 1007735) (lf 1007735))) (node (node (lf 221207) (lf 8043537100045640073232) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 1116987273641361452) (lf 1630403) (lf 1630403)) (node (lf 893029) (lf 7453151215494289850380) (lf 893029) (lf 893029)) (node (lf 3309861) (lf 8117450199120411656248) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p35442 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ea42dd52259cee3d7c0dd8e16a1f706ac87d4ec79d8e14542888ea69d8f3b1c28e907ca3ff47fc5328369173147fe1bb91fe8a07100c281507f8a2a41fa911c1ad01d6084a3f6c8450fd948461149210a443066c3a884df0ac5487e15183b6882700f4209521d910622fe46088bea4370de41bd836b14c5486606681f4a42f189432650d19dae423428990d0973b0fdc01a815523a61022281c6d90a052abe5ce8aaea42b100c1fe8538a427068406381eca0a33a84828851320653e767bb8e7d0a263e72281c1450a0548463d485bb22fe0fca907c4010ce217c240cc83710312e761bb836917392abe557836714e1483609d8504a417004400c8080a4130c5401282a103560eea903c62d0c521e4a902c295076d480e201813b0a0548062018502a3ff0d9c553489d913a1f1643e87c4a3fb0d6c0bc808690a33e0c7c684891f292076428881ca3f7037c17451f9834607ca8fbc67101520aba8fac7970dc61dc28f9c22b019a048a703ce071c1a0af470c51f18bf219128f7c2f323db1aa435285f0a3d7023c14951e7a3ce421421c9066a3cf10fc219909ea3cb47948f38e4108c639728f3d1e523ce118472151e9887e17e420451e788ce47967268e4b08f238ea886c47508e2117c8384c61a21a47941b4837b18c147968868aa306d62a4a8f1c78d0f0e1d0a8f0c7990ee1477e36586cf0779477623484652115025e04b8292a3b71bd43668534909b21f442651d9825a00cc19985152292475e8a181548fb321f43ec486d8c0621b443588a311921ff4458823f06fa1ba28eac60d0de5474e42787db906e1f6a8e8c5d70bb21d7283dc62f20f5473e26891cd81e212828e5c69901be0b9a8e4c7990e9a1a042c587730d72471e46788d1114d47160778122a3871e6c11491c187aa0fca8dfc6990d061ae28dec79d07e146ee3d284cf0b7943b606680c721da017401251b98bfe19740479159052246de40787f6a36b08bc88a51b38e621ce43c951b1812e0a42410c8c91041049e342868118650486093820b0241047e078811ea127180c2ff9092a35f09ac77251ad828a141a3e1c7c3109146ae1ff805f01f610b28d4c4792175469e012911b06120d628d2c09f08a1468e0d281a108a146863498025033e084a8cfc839233b236c40e519b84d6397a3f4c8d10fd14646428885ea22b03bc09240db8cd21ab206bc0d70016036a130c23104c142b604f8452a0f708c488a4f859f26118c7c24e539ca641ec8c8906c9ca742b423284631ca542b6856847d1c8d46663368453089e00743a985f0a32f182439b864ca32b08040845193832e15928c8c46b08c638f28c7c6990d7544be07d912ea31b027c22a518b8ea613c42bc5189a31241ec23d8e52a31311e423f8e3ca18b3944862847d20ed461e30386650d1946160778120a30708a48be91818b7a45fe42088879112221a8bec22907e945ee01f9133004945e63a8819b073945de2d585caa2eb1d6c3c94411808610420fbc6d9028a0c420fac1f5040e07da8b9c3230a3a04ac0ab51718bf608fa8b7c26b22db08f48b5c07922d31fe43e1c8cb0f85459e01f815ca2cb04e43a25163836616d28b0c1b30ab216d23a2c03f03ca05723a0c7450f121d028afc87111b61f728aec2770479456e3b2851b0dd5456601882c50481455e1d38212a2ab077c08a80d0a2a70cbc8a8c7670dd51ee63dc88b30dd5453e38d817d06b14536009800b0105452e28a812d02ad452630183330481451e38d817d0aa545160ab91438ffa1f5e45187d6a2831cb43998792a27f0104208513d82de1c040c78729118b1f8c44488c482cb082c10482f70f220d6a0afc16d0e060d04394882711b622ea045c165001a057a044c08b0012022289bc401226d44ee312827d069201841315139a266057289bc6710152114a89ac5f10d5a1b2c3c95133826e04d4109513190422324458512b8c8a200e8958802a25f1aac250512d8d561292876c1cd03b2031c10981350462034c01281cd03b243b2884c2352211202e2338f688f7f1efc4054855901221f442a485191b622923d8c7b110a144ae4648898a2470ff4891480f9192203a894c4671ee1449e3dc886c9137185c20e47b58f6a226a429c60b2241208e3da8852900b20144658822a24b232c40251238c2214c420a512187fa104288fc79f0e4944764648802902722e440947cd91561f32349c17702f60092347c6930bae1a3a88dc17902ea009288cc1a50af1445e06f810aa22b01941315113905a236c466511182720c42887c07d00fe009237cc29705e91bd637c85d90de944361b9836106e22aba885ce07058a3c82884c1390d9e0c42883c209041a07ca882c1a1034a1152881d103201a11f47fc510388d61194801510188fa40920eec1d103ba084a87fc20b041e07ca87ec431087e3742879c34307090c1e11885e1060e09927dccfb921fa43ca71cce1d064238e287ec329062e3f1287dc78705360eea7dcc3251f7143d619290f4a1f31e1c0d183b8a1ef0c8479650f3a1e63ee6197831d1f7143d61978f52a1e73ecc1908ff49463339451890f19a0213145144a31897a13042548a3099cb12fc26184ad19c943be02e90ed80c2084a875c041082943a601f8162a1cf00ac01980311a850b1e16382bd1c0d43968728e5908f64352872c47d08f23952871c22907e1) (ReplayFast.packedGroup 6 0x287496591b10d2e321c26880f11f2647cc3474c8f9546323c0388c7c991f46c49658225077e3294939883d10821f3c6548681107e22843cc86b90d2e321c41d88970f021dcc2bf859d191e162c64d81a50d32310407d822d04262a8c0b387df251225f44bd810d015a02f40f78bff0292056c9688186a5db01c408552cb994a32842618ca91942165c11492caa5d7496435c52e98b7e49040c752e78082103a972c7a725594b8e17882f70d4a0aba970c20125754b7e400884ea5bb46743e452db8ea2111c2b252d980fe032c09052d781de0d7c63092d1049e01fc14152d587e24b4e92b818ea5a30d7c630824f05e20bdc14b8791259f446c1ad52cd81d21232965c3bf24d5486e93d88410f9e086c90d8c7d00e22a8a964c75b0af94b1e1688120a58b032c0628024a58715f42bd84eb0b6d4b06267926aa4d31a5c93452bf81c2123421c86baa57b037c95dc3f324e2042295bc755256d4ae60768124a56f069c18583bca56b1a6495652b381de4ac614a82f4a36346c465252af83ee0ef2941c2d11f2546c665486810f322c9c2d19283077e49ec956883b0f0246c2956d27b2557497c35c52818d021e642d181970e9a111c3b992810ac94aa60d7857a91af1dcc3f6c7ed11ad4a9e0788124a54b0c141aa52a385620b5a950c0ef23e54a7e02c8260a37f46fc2de5195a32a071a94ec62504c14a6e307840ca53349c41f9529782de063a94ac22d0b9d4a4e0d2857aa5231a5c245528f8c5e10aa946c1970b1e4a2e3a68564a5132e546528ca90d020efc9418c7d0c7e1adc943c8af108649cc942c22115454a0e93f8ca4a503216446a527f897e31f293ec697190d1af60d7875b0af51ade35e877d0d6d49ee10d9272a4f349b493bc841110e16fa93ac223154549ce3d383f2a4e31f3c420526f81de0bd2936c7a907e549ae3d4918107e549a6070848aa4cf228435d52658072498e04f80d8a4c311bc707525f908622ba92ec22f0b95496e11785cea4b3492c2df52578fc6210292ac22d0b95494e20c8442a437129c90d525185ea1aac643524f8d2e1aea926c5bd2497221c456523f8fa2042a91ac6ab05e9486e05d810c9f3b1a7c1744ec79d8e3e72904c60b081947a608587d10d7547763a68562a37f1dcc8dcc897110146c644b8772a33321044439226903320643f751939ea23d0c23e8e0aa313069464d517380aa015c10947e58f761f92447c205111d45be08486b90fa31f44457515b8c0248d28aac74d2325454e070810aa293166c2dd511781e60bc2876c1450db20c4a862c009002a058a557c8970eed238e46987df031d238611a920891bf00fc87648dd8c1a1a2246dc231247d21b6194886c91b300ac8b748d18f3246fa467c5fd22b5232e301915282bf0db40af48c9a3124312460c46b23b922e601691e89167486c55748ab858a46e2454c65f2361226e1fc889a914700cc8a448898072455243ec401233121ee01a9172908b089488b441f87f2107a272c3fb09c910761fc841c89c70fec27144e987f613a23e0c8450f81210e42288428fa321143e84205911208123f5c8890fd52176444885c90cf22244334859911221ea3e7c8890f9d20de44488588fc722243f14007906e001a400c83710011eee43e87ba80a722ac02948a1915622a2432c8ab10c9207e455881e904b23044124873918221ca42bc8c110ad04ce4688132912f2344467487991a221e242dc8d110b520be468882e9037234440d488d91b622323dec8db0f7921c646d887090bf236c42f482d91b620b2413c8db104d225645188b2906b228c41a419d917206723e3c8b90f8d1a8646586a08fe323243f847af91921eba435c8c910d51e1646f87849127238c3c2489191ba1e12447c8e10f09223646c87848d43228435045d39126174a3fac8910ba51fce44785d28fe322342e947ef912e174a3f2c8950ba508163f982048fa71fc410247c18fea08123dec7ef040906763f2819c82671f4c09940538f82014a003c7bd000d1eee3dd80068f6f1edc00347b38f66001a3d7c7af000d139e1fd84e6a45b0ff491652278452489a209c3fd082543ae1fe90eaa41f08cc907520d880648328ddc227237545f63d4917c812f197c04b51a38802468a8d2c401234946b636c91aca31b10048c651598bfe45628bbc22d22ed42b620090ac88230ff4208513f87fa44fa154c23305510ab611982ac855708cc155440f87fa103a20ac3fd082910361fe840c88af100422b445188021142227c401089d444611a911089ff100c27f42638462098a12fc23104bd09961188264855f08cc157430d846a0c32188c2350621141e20185068a03100c280425d84620972215c3ff08550c5611a8314861f08d41874313846a0c4a158c233056110b61ff842c88530ffc214442587fe1092213c3ff084d114e200845288ab100422a450588061412882c401220948ae1ff922aa3ef08cc8fb41f7846a07da924c04110a544ee118913aa247010c89152478c121bca922c12500ba0982921c18b2483220c3efc8c10fbd48fe12e82630c520bd291ec035081148ee2f086f2901b23044064877911221da414c8c1105148e60378d8ea46f068c0f652358dd2102442688b4a46704ac5ce52318fb222d2917c62d0c4a1cf2916c60f082948ae032862f085948a607b80f3004910261fb8408a44f)) (q (ReplayFast.packedGroup 6 0x31929dbc3c702e61c2417e8361067e46f49dac82710714aee3d3822525754b7e96f823ca76708cc11882f2a6271b5c98953b18e9e1dca37cc02524521be29d7c03304714eb6308913e85330bd417b829904a617c29d5c7890aa94ea634c84cd0d754e9e3c585cea74b199c344531781d24c5a9d1c70102de15129d0c07b273f45a411f539d835e1d6c2bc539b8f561cfa9ccc0eb01da00929cbc5ab272b1eac92a5393a4e20fd29c8c1950e9e0e729c7c71906b94e363d584d50b9d132e11384cb0b7d4e2e384817306814e260b787010a854e1e10b93858b46235a9c1c605081146e68dc877691af0f2c46b53819b1e09dc7a7537f8e521e0c359537d8d2615528bdc09d046645ea9bac09d01b1049e9ba8127185d4dee41692f2a6f30db40b6870306814dde1628e0aa6eb049c3438d3ca6e718ec5ee524f8c7a493a9b8cfa3058a38522abc17d0aad4dbe3a691bea16f1c043925071a3ca2304838847d216d4db60a1813f04254dae27985b2a63b42cc98e8e5896b3165c2cc858316b14da601e8086a6cf2a1c3408a82a6cb1a1c3428adea6c7129426953618b2e16642c88b54a5d3088c974535f8012004c06c535b84424d6a9aec22d0b5617229adc3d10f3a0dc41f853598f3a1d342c592caa6af068c109535583460eea9a9c07126454d462c99210a60b0c1c982521b855a1a8c90d534f8d5603ec251532982e64ca29a6c09d0cce0ab2936c22924d9195611291cb0f4e467441c83f48ca7194c2ea8654a3771e6411384cf0b2646ea8cac2190f9e1fac8ca4b278f4a089c59352f9a5f204229a5c4eb0aa54cee99d81a906194d26025824ca6571aac995534785e208441ae534580e2063a99dc1f726760c3a9a1c66f055d4d060a6821703894bee10e84c325f54cfe3a68772a67b0c846d1533b8dae15e299cc03b01054cde0ba8354a66b067c0ac81eea2f30bf48bc533382720c32998c17d0aa946fe3cd91bea65f48a417b532d880610042bb532b81f60bda994c709067d4c9e89791f724694c9600a815ca3631b9c0a98ed690c746c443153218352084a986c7ed038d235e0ca874f11ae071a981c7b50fe54b5e12782f305e21e4496b52f1849e0bdc96bc21106b54b4e14a923581f648d2956c069048618cc14552a98f3a4b4c1fa522d808248b2942c759053a0eea93fc03b22e6009293ad0591d361474815526b841e0492928c03d081d32963ef883d07e909be1378ca4a43719c425051f98c5610aa137d27f04dd46260d285a703e53e16114926a995304e40b04ca181d6048a64dcf851ed509be1378f8e991f0ab4154867125510af614d82bc990f21642b24c7d87e631060e38bff8fd621025cad2df08112c9e34b80e122dd21fe1618f9290af1e3c95842bd860a0092137d285194a323c43f82bd172a3104077826f045e32946478857164e033497b932090af32943d382bd04de13446438697261a215c9564b95994a1e9c15e826f09a2321c63e822f191e03a49288b9517fe2c9c0668c9b23f24c820d0c19f0342443a5cac0e90d2e210441f8b9510ce228408b848d0d7610e46cd4bffa5fe32a25cac0e90d2e20e441f919d11424c0c9884aa3819246824bec28f12f70654978426f994249d46528c8f04de21fe90d8bfe84df0af46528ca1264e2c9c11587a512fa25ec066887f230609bc62092d7264a2e52442c19f03420092137c7a50b7a221445088830fbe0af4066822b191e25f44bd869904de0374101811d0d7601a463e863f172a2a8c0c4814903da484c0cf910e90ff323c8c4426f8d321e9415e85bd230621fc442919d11421ae435d867504dd4c9e2cc885724d509be319835f191e0b9c174828f048609bc16c8b95022e0a2a8c4c57f0b064622978c3cb25e14c961bb8aa2a64705b40c75305869e0c4297cc7cd0fa5218643c886099371a642d38c9b19524c64340885f114a1ae28f4c63f00e647a293ec19f02b207c2920c5bf248206428ddd2f923750af615e9251994a2ffc647921b99521a3c34283d51ec531b63ce83c72575287670b8e0f08c2384215ed21b143a329411282bd264632a43d38225191e4c14340927d25ee31b41e392bb1ec603841679250a4fb037407d927d22dd4c166478e0d263e4c12991ca1d044a0af46528c8f09b6486c11680ad263e4c866368ca90f4e323c340874f078e4b2c2bf858b23114c7e14a82d2a63b11947ba531b8e261e4a98cc447262f1a7c24553158eaa0ee4989c6d30f254c4634f82e6a61f1ed43fc5309a20a129297bc1a325ed0af650e8c4101be32943d3930917fe4c3c0849301257a1f2415e919d23954c3e05e8a1ca613329462087a7143a4c24980930d8d0232a2984cc41015a4c24654530ba61611ec2348f68a6173dc42328f88a613329464787a70d32287434086b9114a46748e5828f05a54c1e3ac83baa60b0f1c6365189a31207ca981c6b9051e19d416c530181be1a648b7521b964e287490d8ca4a5ff0f5c3ce83f2a437486c42bc3d71951110e441885708854bf606f8108a5f7166c3cd85bca5f3221445087cd10fe467406f8699231e47ec138810aa5ef0a5495892f58f1e0eea979c19525e31d3c1cf52ef84521ea42df52d18f3a4b2e1f992898ee64a1e44b883a991f329493f8c8ea36321cc2a24c8f994a1e9c1df8ca90d02323c94386b8991f32946548681191e) (q (ReplayFast.packedGroup 6 0xd0c40788131a9e1fdc3fa823d0c32099c6b291b30ca136ce34485df0cc619848d994369b0b188c2144d81858236ca6aed14522b11f5643587d49a9710ac6ae47d78fae350e01e80431ac11f5e6a184e90a2a1b0409684e3007a009c1998d4b1d1a452c3ea87d710d61ff427388a305660adc34886670cca36142ad8d809d1b352c01e81bd1bd1399633382cd0d21352e0138d4b11463806159868e9a970ccc28a86c1025a352a6d9c32d037645141204d4d8cca114a6a1c03d004e13a46a18da09a971fdc3ff886b0fb2139c8b0914a9a930ab42ef82609a8f19c422a4d43866614548a848b18bea50c431bd30f047913a601e8dee89c7010401e80430c22183c205860b01620024005800d004e138c28a8fa489c73b3c6b085d90bae17cc2ea8e010c6e138c2eb85f309d23ae240cc5ad034a16da33cc5ad0b6e196e0d2857c89d3114c13b82c5047a1fdc3d88487116a3ac423b848f1d81138e76d8ebd0d8209dc271845508a61fdc3ff8559090e1ec443587c5116a3ad4215848f0a7e3b0c27484410202001403c463788d63b42271c2770cb6501c74640b1804e0034005800921b202c431b8df909c63b4232dc23d05820adc74f8e6507420c4a271c5d90bae17cc2ea865b08ee09dc162823d0fee1ec42718ec508d63afc229848f090e22d475b44e384ee0b1411e87f90f6a1fdc1fd86c109c611ac33c84dd1d5e10ac33ed1470621138e3608277058a08f43fb886b0f6211542298559090e139c27180050a7e10aca308eb08cb717cc32d87f704ee50ca32dc5d70cb519e630b84390fe219e4321465b9d1221aca24846b0ab2115475c46378bb2175c1fd8d671ad2350c360863722b21fdc3fe880f10d622544658d590cb63554a24855908aa11ac6af465b86260e341d08f091aa118de2ec85f306420cbc1948d551ab2355c188831306860e341d08d4f1aa2186432e88191e1102c62eb85f30baa009c0058009016236cc360812d07f60ccca2e8d4d0c6e1394273853f0ab210ac22a8d471a92185c32d855b0ba6352c3eb9163229518de199886f224e21ac40088b122e2228c37586e90c6e19f42e9545d9bda0ccc8a8c6c1025a45643fb87ff0ffa21ac3ec889509ce452c4678559036616d46f44db38d8204b42eb85f31b660ccc13b823f0fee1ffc43587d909ce452c2ac81b3037a11542da90d508d642ba45ac6170872013420e4331866245440dd88b50fb2452a784c65d057e47aa6d9c6c1025a0ccc13b823f0fee1ffc3fe886b0fb22254273914b0dd615640d9858f1b65379e1a182629bbb18649a44db38b6a3952058c0b11cb5362e30b84390c89055e2688428816343742ec85d70be6009c006800b0162362c09691590ffe1f640ab81bd1be606cc2358477017637746f38a170b6e13442294d8b858a0c7c1968da91b8236cc1898d77071a0e84136945d1b1536ce1938311068636ca058c477058a11ac860802704ee17cc11e87ff0f8a1fdc2ec85d5016210e485a945b214502c6435812d04ee009c006800907f6137460880b10096013485184290856123c24a84970a7e451c78484e504ca1b1c95883151fb102c605887aea8c70d0c18840b1816201e2a30c4391135517e3408ceea1b33b3c86d812d0be6009c36090d91cae0b14199945f1146139c3ff87fd0ab21f6444a914b119e06cc2da90d2a8bf0ccc437886b100222c445186870dd5517632e823d236e47aa8ebd1d722b1155e38d8556a8b7175c2ea848f085251660098452a8af00dc1205455853606ac1da5453807e058ca28c01b01b1513ea218724a89b180c361823f060220843fb544b843631f2a24c1310d8e139aa23c60d0ded51163d1872507ea510e42188c6a8831e8c1fa543f87ae3032a1ec67505a931b61128c6c8f7f1efc427543b802603529f7c03927dd50e6006801b01a550de303864aa2a314543609150a86b1a048b75433858a08f2a18c6170d6210d4321542f80f22274321542d8c2e190aa15c5e705611f0e01684090f8601e2a14c2dd05a6199c158465f8cbe206404b5427816a1eba43ac5df0d1121964328874a84b183437894238bce1a22a10c16f216e507e462818aa78319948564b85a7822e12919c51d24655076026807aa74300cc0c282732741506e2f0825ea833179c37945298d9a04ec2949200a82f002400a81608cf719ec3f85415972a08faa09c6790fe15046187830d0bc2503e00a8264a81b0274158540b83d60b52a04c67101520ac2a03c02b064245c2981d3030c89501632e87f0a807177c2295401a2d208f29e9d3d30c894ffe1ce8096a7fb03a410247b390461eca9fdc36b13ad4fe63fb87b111354fde36387f0a7eb1eec3ff53f38c5e019413253f18c1610429f7c08327db004c06953eb85aa03629f4c48f226d4f9e2b3918ca7cb016c21553e38c2214ac87553e1828a1b6418a53df8cca1a229eec60b21d548c60aa92310dd14f6e367830ea7b30f1463747fb803605823e3c7c70ff54f5e0f390e896332c641e38b28a7ab027415453d38e3e0e1220fc4390c2e013420f44138c22104a8a1c03302aa450c11f51f18862185c8f853d18c4610aa9e7c6c7026213929e6c13b02c14f2e62c8369152d4f2612086e9278f22543fe53c5807a44829e1c6c30dd14f061b3836914c14efe34c86b8a77b0f448de53bb8e9e22329dcc3d1078e) (ReplayFast.packedGroup 6 0x374a6e2cdc31b9e371421a8dc89b87370c6f190651ba5370e6e78dc2a0cb378c22090649ba7374c83c4de3887a378a7f6cfed063e0ccc7ee4fed9d8a0c847434eb79fda0c8418f8eb69fdb3a141998fd29db33b647f683331d153b66190831f1db1378e21f84332131374e220843720d1373e6e98de30862373a6e9c43b085e374a8a2d313062544f60788212a24f08840c550438436089411089cca04b409423c8463208540968168467204943661e083c516453b6e34b80e1108220fc3e7886711424afc0854ec38d4617c275fc7a923053ad634187990d713ac607084bb0d2e1232757c0a70ade1152746c09d055d321e2c5874d267e4d6446a81f9190d37d61b5836915b10c0636183009bb70b3c06a4dd98d9e518a6ebc6cf0de537560199145047d22ee43888ba9b9b343c69384b9147122a645191b7115136c62568bb49b1314246c3c61121d52e7601a8409108e2084095830126f22e726c1c037282935fe04e82ac9afb0d0c1874d7b8c1e44fa6b5c5f52809359e18883bc9ac30dc46afc18b1ab3495c1f84d578dca34ba6aac01b02b935461a1825c91b3012c46c4d4f83d2352e09c815c9a8717ec8ae4c7d8bf608f250ec2290f5246641fa455f8bf210fc13b86448abb157c2ae888e91c700ec13d88cb80b2021a45bc6cf115704e4189486f8c1a3992436c60528ad1076028861d0839212e90e8728904f05bc111879b102f490c2dd47f5a73e50723dcc7b910951fbe2f385068fcb0e341f24457815219c422b40e78d9e0c4a071c0e301ce1eba3eed2870edd1f6e1d083e08faf03a498847858dd216f23a8c12d0d821f9237fc65f07e91ba692586ba8d3b1e9c1f7465fa4ce20fa328d2870ee10e1e19b83868c370d0c1c045d3880646b2274c333047d138e332844e873b016c213437d8b46131c05d82190f320f5c9708c7c860f1c040b787a306f60fd441e87df10e622fc0c7824b8a8a10e439442498eb606bc1dd424785a2035a0dcc79d0e9a4b2a0dad30b143905c66fc8e7108ca39b2072c2310509014e032928e809f0d0c1838310800f001c27486c10fae1424013860300a6350c1998d8101ca0bec0b8804f056e228c3fb87ff0ffa203c43587d9112a139c8a586eb0dd206d40de87970e9a1dcc46a88cd10b220b49ff856482e30ccc3608509007a002c8ac87f710d6139c2ac845508d6375a027c02700a613a430187d70a12350c6c083330d820fec0b888a323b21fdc3ff87fd10d61f6444a84e709ca452c37586e902de06e40da81bd0f2e1d34380877311a6235443988590a8a159404887bb009e08120b8c0e5004e014c27486030fae14246a18d81000e00f400582b31b060abc1d08db881cb014c27487d71a86001c271803d01ca0acc16286911bd9039601386030a12360419986c1007a228c8ec87f70ffe1ff488e882110d61f6444a84e709ca452c37586e902de06e40da874d0f2e1c046d3830306020db489e818f0fba209c41688710f7a22349c592f30a8a0b8430d826d016b014412540b38c4a379a029c043007a014a003c03d0086001c029c12d1ac1001e3eb84e901ca179c32b86c10a1200f40218027001a00241fd80071abe180c04880b30fee014c6b2832f06520c4c1888d591aae0e341d083431aa2353c15b91eb047a197c40b82470f7502ce2ef865707f621ac3f887af09ca14fc20d8d4a80a745641208d67056e199c6a8400789d21f5c00383230cae1b04284802707f6180c6c080b322b235748eb87f70ffa06e4410886b0fe22254181830109ce139437586e90ea205cc1b68763031e014c9bd87dc816713a430187d7000e0c8c32b86c10a12009c1fd80b5114647643fb87ff0ffa208443587f10fb2225418084e522961bac374836d016606e43cb8617227902d601e82b71b4200f43338d78800f142401e8027016a180c6c081711002001c4518dbf056e199c6bf41718c060ccc01e80b501ca177c32b86c10a12138c01383fb10de22dc3f784e50dd21c7c0598617083605c4451823f056e099c3288df50cce361a0b8c5df0fee1ebc0488ddb286e3762059c0090bbe14fc215803d1ba1001e01386030a12360419980b50cae1b041fd87db1002452c0aa88a3047e06e40de82b70166001c0b581710ba6225489386eb0dd2139c3a6879706fa238c3b9417184ce177c271803d0012091c0b88249073a35ec6f38d6a873b39946d042499afa39946d841718d82142401e8027001221b4272853f083610ac6e840b58bfa195c36083fb02e202d43f841718fee04c616288a2816b009c07285df0d82142401e800907f621ac272853f085602d409887ae816b0ccc05a8d5c8263106c2358dcc81cb04c417d800d004e010c01e84e30a121fd433886650cae1b041fd860301ca3a34096812f0fee1ff46b38d51101e1fc444a82c5119622ac8f586eb0dd21a743a787970dfe2244417839c826300f402180e5026204b46aa40e58a12180c004800d004e010c01e84e30fea1b0433286711d1a1ff444a86e90dd61e5c32b83fb0fee1fc443585df09ce139429f874d085636246c180538e0e023c45587af0d3a05c407282490836014c3c24d899b123754047841b0f5d3a368ac8241056e36223fac7f51acb0c841998d548feb179c36083fb06260c441c686710cda19a433285df0cae0ccc30183291ace35446ab82c51e12)))) (q (q (ReplayFast.packedGroup 6 0x1c0439455558dc21dc2a8ac229079e5452aa9c883110222fc44b87252aa31dfc8fa554f86e209baa8ec5552a3a153aaa6c0a10559552e6858cf30dca31fa96dd0bd20ea10c484a4861a5b62184979554982a22baaaa3c151029e2c42431c0e902e6218aaa2c16f25a9550e373826e87371d3c1cd552b917e225ca9555418b3a1b9c3bb552b8dc654aa431c4190e12218aa9fc79726b60f443718aaeaa7b1c8485e553b86f60dcc53b5539982a12ac6075245a53e49128c0c7a90442165c8c0935aaa6f053c0e45535a83e1c92a99c17d06b954c60b98542a5c7523c971552faa6254bc5925531829a053c646552f82a22d4aa3ed52f28fa2beaa97c14d029e2fd2a96c24f050954ae3b7877f0e4954a61c58f4aaa4f081c2bc486390c61232a92c16d25a9548e115913ca2bf457c0c7552182a22ff2929c59b07ae489a41bc4b30f3e18ec359883724a5547e1c28284aa3b05dc282551b841a0d72a8cc3cd28e154562cc9514aa2f1ea4a8ad18121c5544e92b9126aa2310643808544917b225c45e550f8f4a16fa8f3c287049e0e141464dc7a3ce371aa86d1bd250e4cfa3dbc7b704254e7e9cf8076aa1744cc0bf5509a50231daa83c79106ba54161d68212aa07134492d55018e060db439454ff8b2e30a26acc221029a0f3c6ac818ca9fb05041094aaf955e20ea60fc4b30992307aa7dc37106d22fb2881d1031c56388c2318e24a9f342542199074a9ef06bc0d38504a9eb00ac6a18439009a45aaa79c17d06b553c600a8082906f20dc45654ef943612d464240b58c3a02d2a76c2090b9d3f96767831f1fc952f60a094bca9d7086c1eb91bca96f0474a5b812090f321e441d530da6da14126d4c197261a4cfa6b4cded210e10cc8504d659aca35a418f8da8a74f08bc3c585ca83f708bc9d341f98d02415a0e4c1c903f2072a0c8c033047906360c881fb031953a60ff81c4a45748ac8d582f0a9cf10a407b82f0a9cb530c03286ab1bc5538e6428a1b0972327aa70c1a7221d537e6308f4aa9bb07ac1f453fb8f464b52510ca2127f60db41ba8a1094432884137836313d1536e1ba89f6998f331c1378c5f06da2a82663ccc706ea0d945564cc7998e0d8c56e54d986e22e4aa6bcbb709562f4aa6ac06104c5529e30494a6a9a729bc1b48b9aa5ab088496a40d181360342a68c09f01a9533e876835ca99b045c9b854cb970e29940a68ae6a99306bc1de54c78082525aa62c6871a11530e0328260a93f0184a4f548f81e6523a401c8030c854ed63d182212769530611094bf87e2510c39454958dca054476950fd8dc642da6abc6e31aad371e6f590fd1b8d1ede107949505e106760ce87b6a97b0e8c18951638fbe20a445f916303160c8c39254bb8d56134aa5cc22b09a60492a5bc22f09a552d63c587910e8552ce3cb86e30e4952c60058013010d52be381816d111d52b602c805706b952ae3d094a9844616faa53c73f0ca552965f8837114f103460e980d0a9470024a4b54a18d561352a4fc34904c552763408c1aa9371e2c3c8873b0709526624a80650851525e04d81d301b11f0e02687c2a76b4de49da83f0a92b0e9c05292e290971e8442554938d023002a48c1e90115523e04e82f0a487490c2df548d88321512a44c18b03fe070a88bc491226e445aa38c2292911230ea3888c2a917084408e5227a44e45fc87154898f5249dc8715487913a01e2a42c1eb01ad520e9b68506a9031e2c3c8873a9097212c2df547f849e0d6aa3ec151160551ee2489136a8f3016c6c254778d022dc2a3ac0ef05e151ce1e88bfca8e32284359546fa8de0dcc1b88adca8df09bca36c37b154151ae5ec837b14dd51a61e88c36a8cf2ff41b88a82a8cb0bb43565461a80e30361e883c118192a16137837115092d9e5b883c716cd38be71784631c595176077945784560492a26c4651c6d50ce04e80d4a863081c107811ca22f1ab488b8452a83b04f4188541587764d540d580d8a80f30041e38beea80b045c9ffc03901a94e8611581eca7232dbc3438bdaa6f71244856536f96e20f445b2535380b610a29a6c6e717f94cc6361812b06054c66115811c860304ac18053118bb217541a18de7002a0c5246fc23111bd3b6e2668eda990f1e746434d5d8062357237cd3b30df10a668f68298a483088c920530b8cd211528d3c5ed234d4c16190944c9b0300c46c043318bfa0cc297fc58526dd4bf619393a0a5f701849824b2789762c9a97bc21f26a54ad63d392b4a57b089495e51b18b4246c2832c61f20c94bce0749318a5c30f7c97b52db83364b6a965c22525f94b0611392c09b9f05e46e74d438056350a6eec2711bb94afe1e59390a51f086c97f5189845a462290fc759243d22e61fb88b8a1c71ea48715267859e4d32931c207041e048a925c235046648761f191eb87d2068c1de51d78082498a8dcc56708a946b68998162a3331c6c99851838c3e18843c951718c164f128acc5a922b1458e381833ea2c30f7c124c2950491457604e809905e945662759118a2a31e9434091b925f5426600d800d023207840695079845a1722834c063084d419e834843d086e419a834cdd1085e371a832c6610c0e17c26f1c6270851374e02f8212948312f426084bf1481373e12a835a8203366c0808e149b930cb418e8e889b8b08ac07682129b87370c6e28de30872) (ReplayFast.packedGroup 6 0x7406c52eb89861a1497546e9aa1e18ec37456578c761aeab2ac7910c4e558caed56538452088455c4ce599ca34026fac2290442246a662cdf5198a0dec55556518442086c5294ec99d921444754564f8f4e0fd2b26ce151ede11947c3530582564c12b25c7a70d7132ae65884b7195559267cf8f6f08c23e1ab23c43508763d9a661ccc306d22b5a93bd27722f91c867a58fa10e423e92b22c7a525d5590e11492798f5249e235ac7a70d6959063d386b52c7f497c939563da0b21c8482a563b852e031416b5639828a14e22b1c74d032e163c2b14b2d8f1e296e0d3961707792206596836914b5216e42d8880abe34d2c2d94cc59bea331266ec1a92be12cde66e83c707ae2cda66ecb63078a3372b1bc5b30a79563627885b6955f0f44557958cac6b18346eb56339d2a0c7c7db51e58cd2124422750718cd60ac4b0580a104250e6617d83989183479483888c108fe11ec83956318b4e4952b17c6e328864d6a557c5a3155d510ea218726a29308cc169405180a20932889c797229125f6416897c92f7444c4bd52938b4e4a4ab16c03901a507161ed81c4ac5744fc6e355cb829a572aaa8c28d06920a1a0e5c217029a0f6c2d181cb26b542de3718797044a0dcc9de9443216d52ceaa894b29d8b0cb4762553da01e54f486056298cc21a227d9ce91063e3ecab13d617004954563d49514ac4b50e48b35623828a1412b10d62106e20dcc4f4562184de0dec4ea561f8072020a4fac9f507a20f5c4f849f593ea0f3c50f40678846019aa44c217029a5222a00c1ff2b8101eea00807aac3b04ec299561b801e007406953ed80124fb2528c36b14a158662188eb6a00b401480d84311ff95656b0c95951571586626484b31585585e09e94fcac2b0a6c05554e183565382b09c22f01e2134409156118f4e0fc2b07c3592c1b09ec1ae560b814a53e2b04c03700663a9ab03c2350282443ab02d1470709580e3d183f09fbb0c747ee4fbf9f7e0c8482656019c664104affc465205557f60458146a1c31a0487055fb8c4e10b2afcc4651d554bfe34092feabe357c42be55f78d0246faafac6cf062157ce078849ea97f1e8ca5f55f18af613cc2db55ef81da019a27ec4fd0db5554e3c782cb077253e28b6c02b22d953063d194c09e0f01340258f06a13f0dd4aa94dd1abde427c22084351ba1427e6f58437213d57be6ef9095087242f2af6d0831bd210cc84e4c7798fe31e42c28c76abd73adc6b284332bd342241908fc8abcf4154815843f1b7153e633582b0a0cf419ca7c8ddeabcb377c83a843f2179578e3049574abc3182caba55df8456033408e55dda4ba134aaedc6270849522e104948aabb303b40bc8066ab8b1754ae25583802e004c00482552236019a7facff51d220c8c7d9537d8f460884a1050d99b9e469a66cd56126f92ce61e083cf07a22ce2634c2092b052cce86c8cd916660f6c63455d785ae0b741ef82b0abab088410d822914ad357e0b78d5eaba70dec1b98a96ab4b1b3cad255d184660b5aae7d0a920ea118485d55cd8cd60b5aae5c3cf2b1a072e5ff81caab931e3c3c595c7a30655d4ae2c5d70d59570e3ce8d3eab83086c1e7958d17fe070a27ac78f0f2217b436d84f500492cd659a8b25078a31aa59ac3cf07822cd2adfc78f0f1656c2adec3bd07c956ee3348452a503086c94055b981e2134aacec09b0132084a3dbc2ed05de1eda8abd59d2a9a455aadbc14107460c3202fc05f0851556e04d955aab6b19ac15655b3814a084aad8d20704c956be19490dcab5b073406c55ab8bde1412ad4ca5702a62a7a935c20724d5569e33490acab4b557c29c55a3841e0ef2ad0c7970b2e16eaac0c2092b01092e1bd824aa7630dec3f65113a2264ec2acfc16706b907163a6858f032e0712acec66b0555566e43b8840aacf05bc38083752acd507e380816f283e1ca2accc6e12a69565e0a78b8aab2b12dc55a55698b5255a28b1c16d0e06458a9a3c233046208d49a348178f36205aac9c867108152663139498ab23187c327558f802e10a2ac6c21b079e0fc2ac5c231050556262f085e70d5947d611087a3277a16741e8944f10761dfc44b91f4831705341e7818a849705bc38082210f460f5c8de92d5107a21cc45f824a8317085c0c583f0ab0f2fcc2238bf88fdb053c11083d70b4246f40c5c83d10821f7c3f5818a838b07143f691f4aa6b05b43819534a7fb06549fe55858de63ee2ac1c211024956061088122a89f0dec9ad86e3289d55fe034818689db13b42a955538f2e554a461c79f0dc61a044618722aaa70874aa9557d81163a6a40bc22302a2164c40b557b89ba4e22abcc231046a0d5aabbc66b1afd554e1ed9552a9d343b48a3418ba9d2062aaa9c59b0dc6554c2dd55758c3e192aab9c02b22d6350aab8c6610d193b0e3538ec2aadf2c2c1eb8c36aadb1e5c3708724a89b4114a269030aad70dc46af556989e24462462c8c5224d4a062cf879f0dc21a041eb8777250e0fc253fca87250229fa6afc2211abd559e0a886e52a695596127837f29e5357e0a683cf1abd558e2a9854f02f610a2601c3691805558620183ff0a9d557e11a84030db217c20b2c24f02c9243e486890f0be125464a789510be1557600480132ab7075406c55598072021a3bdc233046251d2395d47d14ee29f40a98a4a8e4f1cac3bd8726aaaf)) (q (ReplayFast.packedGroup 6 0x44f206ac0652e890076007801d01a95d2e8778264ae930ccc1908e829caf38fc72284311cad27de4fb807114c15d1e54b806f14255d163178428a36f46dc120574380ea01cc4ea554b8e2e15529a1c3a92685550eaa5954318e61b8c67853c98c064f22755ced51d56118475e55438dc2550ab9cd1372e72114aba0c2cb01ad5cfe2d1858b1641385e7d48f8908d6385a368c6d50da21e4ab9ec60f22415cee6a691372e7303cc17a57378a3e4a6ab9ac62504c51b2636586c90f255cce13e9216ae6308948e04f9d81d23e72b97c7a70452132493b572d8e1a1c2c2f847d1899a1e9c42287d127515cae1fa8203107a1f7c9a252f7844a0da465292f6a03f15fc2e6410b844a042a80bd017203e14447fe57298e36533ab93c70f0e754e4e112806f02174e4c085525982de1c043d183f5107a1f7c43988bf224e4e2428a8724a31f49648c75345843e4d1292bd2572c9d5c863d29720ae4b112c25257238f061aeab90c227099e16fab8fc37b22f95c7600e8454ae3703c4a2b4fb79f6e0c8480f57198a92018c21557178e1e15526acc3711ab15c562ea85d92ac65474282801508515b366cd8fa1087e3dbaa72d6cd04ea5392b89c69725555bceb798ba4abb71094aed97118c561e4ab87d1830c955bfeb7f865299a74ee4669570d80a60bdc35595daae171eac2e55709a7660094914805905ed5c1e31d8b92a9df08c417c4a15a9de5c1c50984b314295c1e26684bb18e153bea778c7aae0b0894b485703844a0fca669c3c119a5207634c82e9103a595e3cf9656a5334e4c08448bd917a1dba081c2252532040ab80c6cd09fd5bfe14186250c955146a288f6eab1f1794ac756fdadf62fc41e88c1aadf70f341ea8c7e906f1a5c41b56f98bc2017ab52d6a51ee23eac28e8e76810b021402a805b09455bde25d92baad9b5b347a756f59ee210fc6ce56f3978218ec5df56f19f323dcc2898e78addf010c20756ed87a21e74328935aadd719b4227415f8c82057ab74c6630d155b9e34b84b30d755b966ce84671b295b8ea74914e8dd31e7c26486e8a99f05f48cc91472986533ab70d40d05a95b7e3c3878d0e755b761149276a7eb1eac2e752ab8f4e4aac1f74239a7ea08e23c2c7a5043a1e122b2c4470d2e1e64340858b0e9a1acc456885910ce1594b6dc2010915436e86d84392145206640c93a10b6d5b660de81c11cd55b5e3078688adab147443656d39a0a0f5c5a156d18c7e1ada198c02f06614bee09e92faa8cb19aca3244ed8e2613b2ab2c7112ac94b3634f92ccaad31d4cab454f38e3653caa61c62f29854dee334937a9b67181c6d951e9899a47a2a72c2691de118a631494e4a3fb47f41ad80392b015b3e24a8de2ad9b09b47704e5386ee0de45674e2588ee11747124e4d9ca63934237847708ba38eab61c6ab08025b0cadd56cb845e1732b64c00d002a021ab63c46d08b63da2b62c61f0c16193a839c56b0361203608b82dc84f309e4406883c9c9b393422f847120e5393672184591c995b0e00e91ecad832eb42618baaad7f41d4b5ec47b1c9d5aee0078017010d5ae602d8de2ad6f393c854846520e95ad630f86acad6721b47b556b184421ad2b57cfa104da3bbab56c6070d19442e78d8fa51cea38548858f86ad5712fc5e956a9885e10ec81d4d17897e12f42548d16ad4f183c9e256a1831e495c1f6449b8c4e126c9a954d7841a15e2723c4611c8d348e2c685991a452d365a696a09b63535c2618db0ad4b5a9473e85171cd95a9628d85191eed442e15b88a89e53442c79456a384362e52b50cb3b095a2d12b4fc22f09a2047ab4ec0ef02391ad635a964ea49b1e9492686b8972b2e54b2754658c525192b4dc5fb0872013411f56999f5a09dc6d04f299e520adc72c569788ee117472456958c4e125435646b5a4be1ad2b49cb6907a62b9ab48cb9524e55a3e03a818ead1b565455d4f018c8218fc696430784420c1a5cad25f2c9521b64368605006e2e526b6c2731ad935d63018fb09adf3c046b7827504d235d26b7cd6f1b5d3c06139827704d63c02b45c5fb0bfe181484756899f62147473d4d6f84da35bab35c26b2cd55a1e78d82b91f4551467d2851d1ce9367e13a8d9e9e070034a2846eb8d821baa6b8cf031b7a09b46b84f0384d609dc78156859b4235e615c8d78ad0733bc66f84b719d95a066cd826b1ddd59fe7be8f6f0866366a8b5d16b1f1d59f67c982b91e2d59ee7be8d9b08723e82b3ccd9b1f4209c477756778c3e59d6303864eabcb5794b3a843b0882364ab3acd9f087a3dcab39cc6924d6049489e805eace32eb42568ba2acdf366c13b8fa0acdb12f425f89c499cf1a8c8c695f2895712ac673566b809608fa885c2b9221556d617695b4a2d7366c21e8f6e847f00ac8b5823eac4f08d4b135669806a14748ad56238db2588a6adc0331ab5599e2ff823eaccb3d0c7a284331b1d598e1628e12acc33e8c7c7845d1f0d49ee7be8f6f08623e8215ac2b524f5597e22e846f1ed1597615c8f10ac8f0ae478952dba5b6591c7b9842f1efd0ad616182b51e410b1e33586ac857f3c3c15f8f6285770aec1638f20a4f73c3c15c8f628cbf1e9c32f927a969b12fc2548b4caa6b38ac22f900c94a30db4a9a488194a22202975c7a525d5596e110837b2c9d510e3d1944307e914069b6850094a30dec5285659801e) (q (ReplayFast.packedGroup 6 0x147c27984551fad02c605897f7801a103abf8c4771fb502c6bfd97f72fe201a40a48675015a4824206977b081e02c47ef57f7afee11ac23f97f8affb11fc7f157fbafee11ac23f97f91fbe1454bbd8fe8aff33f54bf68fe2afef176420657f58f6222d2bf9c48711695fc69288da6afdb159c282530186420cbc1998e809d1f3a3c18f832d1f893a3e750831d1d1d49c612782f692fb49c408348d7843202ec980478589861e123f3c5a311ae5fb433a87e712fa0b52bf7c36917295fb60ca83cb038d36a62c78da8af27175cbc9532386d24c8aa7ac27729e9476e8ed86f2afd714c40454b1996722c62bf4c6070d115f9e284808b2d4950d63cc9434afcb176434457e389765a42bf0c0bf28955f7e29e91b90a715f760be871b229e0d74127838aa4631b040969230afb714acbecc61108295f5e04f81fb239d043611581f0820f041c0fe810cae471e7c41e883f117e2284b9187288f8305b43e052ff89864bfabeac20d07715f4e3ce81970b1e512ab7bc0e12ded5f461c5835aa253118c89457b38baa178437b43878e3e0e1abd5d19125e55d2607d930d8da24c32b06c2a92b670284ad955ab84d209ac6c74d6d9ada3b82a85c7110e85057e122815ea99f0634652c2211949390e23a84731c8549663328454a05f088492c5023a05e409c21a9022a3fb191c32485f09943542c10949318bd6177434846f18bca177432544e388de5eca1c1c3832ec641e42d5822d0b9e1e248fe84e32ac21e2c9fa94cf02fa05dcac080c303d63284b8482310bd608d42f786f1231a54748e7838528f23ee4072896912625eac4ab54cf8d1e4944ab085530aaa016ca678213227a03ac08784511c99547e34793709943043c06181d522e62a8a1c1d76320f216ac11685cf0f1247f427193f525423284ba48383019a56021c1d5610aa61554b11805b0706533e0a195ab11090e0e2aa80cd03da44f41ef94790706453cb0694ce87074fcca8f838318c2382abe7d7cd2ba15d26066976320f208b42e7878923fa138c0e895810aa650942f7920ca84b55842a9821302764e62650d7cf20f216ac11693f519421bd406697630b9e1e248fe84e324a25584be695810246154c9cc962302763fb42388f25ae923f2c18f8eac9e4718142fd900099435d8c83c85ab045a173c3c484e324a21e2c9fa97cf284a32842f986050c0617ec9ef86892122473c2f394792a39328683c97cf2f9a033415997630b5608b42e7878923fa138c928956101fe06cc3e3808d0122023c3498cd90aa6016c4428025027632840f682cd1e4a11c479157cf819a5d8c83c85ab045a49446508e4caf8f152410957bf88fa42fa3e3c031048203063e380c0af7b11bc7b7569786ee2b7272cce592d2e42a42358e4e9cb342fc72c845f2165321e2238c868c9b17942ee864cacc30e244598f4a89c708b42e7878b20f25d8c27180cd018607548b997bd2eea1144347966089c747f411697bf2f865f3427196c92732048a271d0792f7e08b42e7878b0b565d8c9fa807d2c26138c1ce97c6af9b17ac2ee8688af8f509492897c52f8e5adabe5c4651c9d5f1ebe397c99c7e117c83757c7885e11c472257c5aa86396c844847121815f0e2f485db0d11138e27193df01e2128cbe0c5d508555efe11697632c26048c07584512cc13286b098ca108a15e362ef85d70c9553be11994eea3fb08b406491c50192584c116976320f216ac2e78789019247f4bdf800d26a61784282978caf7f56042aa51fd80fe08b49fa8653007a032400580090b9e1e2c3c497632f7a5dd422897c12f7e47f412f88b31dfe403c80d900504da59c2be0c07f071547f603f803d01920024bdf826123f95efe2ef85d50d123932bdec4270856473c2ef8454af774664a6194f2a9fb05d4a7e97b98e220d62462c7a302de2314aab57b7910a07b2321c6190c855ed62478452af671014464847108da3972bd8d1332f5f00ec0b057ad9da2421c28990cc90c7088411289e48d3f1a7c43157ab86ce091477056d9adb237e40df8e0caf53130cbaa552b8f3a0dcc8de883d2a5620eabd3c12d0a2a139e36084e6af4b183c9ef57a38082034abd0c1a9028d4c3e2fd82771a864c3c6c5579f94de2bcc0a68b92af3b530c07d80d4ae435c848bf964eaf37069411685a703e148862c49220af331c3c2a757978dde1bb42f85795845603340f955638c4610920d6c1ad2ac55d7e01c975eaf27179c37b57918c12192abc7c22f0b915e36ac08552af174a1c1f95789829a322abc3cb4318f2053455c57858ea617c4224857aaf071b2c3669118af0316dc9ce577f835e1d6c1dc55cb86e2572abbec62327c91bc62ee85ef0de11086353842109455dee308840caecf10043069766a8bf517c6795563835200926aac00b1aa913de27b87132ac55de6115811ea5134a241f8571dae3a17c2bbbd3c502414b260d792c88ea71d4c3ab85f0aeeb03c4251577380861052bb8c0a708a95dbe07891f2aedb188438985f0aed7010404f80d2aed31eac2e357678cca17c2bb2c7ab2e4d5d8e2d39078a41b148c9065761822a44f2bafc09f00495d7604c809f09415d6e284840eaeb31ec420f5757891e0352baac7a50b795d4e26784bb1905545e1149516a8471834a1191d4aea35024250574f8e221e4aba6c6fb0f220d0412182f69a8f02a46a357458a92) (ReplayFast.packedGroup 6 0x17a42f187f5019a045c4a683830b0625423fad32d0fea165c2c189c28feb4cb43fa88ff0b1624223fac55b265a60e43fa9255126e1e243d589832ac226e44dd90b713691fd64e3858b137d156e99689750ab6162c4c0455b8bda176c1fe908310da142437b983a8a6b25bc71f816303ce17b41fe84010a6a0cb44cd8ea71d7218142318ed1288e14243fa92de8a6b38fc0b181eb0afe14441fe8e612056045cc1f855a880757fc844416380460ff400884030a6a263c0b149979fb25f24b5b41638a6a008c00881633086265a4cdc32f065a3b4a29ac9a70a22007c1fe80110806266c29a8e331c7e034c08b8fdb1cc13ff68078ffc9fb717b42ed840108061bccc0b85b325922ce2730c3fd080239267ed902a9c7f176c2f483fd08021a242ab4b39a7b22ce2719c40307fa266c29a84011c665f0c2abd31d0aae41bc2358e3e9c6717b42ed86f30a22007c00884010806034c08b98171a9f16cc96483e4934f17b42ed86f69337008c008815c931f057429c498387fa100c2d58532926f17b42ed89198de64e5c37b47f584ce0cb419280190bb6178c6e492151d2a375c6f387371cc209b4767455788c6155a2adc3fd0802100c820904f20a6181471981e725be144c74d455788fa3922288cd9b07fa0ffcb3f893704ce3dbc0168f7d009a100c7cb860512323d2c97e8e750fea155c4cd855b1f4a0ca42888d828ab710047c384031f2e17b4011896f062e3cdc189838d131e156c26f8f9f0a5e265a3fac98306d20d843fa49199b360ff41ff967f126e10047c384031f2e17b42ed896f1a9e1b74a218f37063e39d448c898305fa263c2ad8f9f0a5e1bda48cc35f07fe100c2ab837f1336269c9be8918a8870d7c2f6802306220d0c1bf8287134e246431982212885353e4b784031f2e0ff47b780111f4a1444190832f0666265c79b8f5d1cea353c29949378032176c2f1893704d609dc1398eef1f423d2c90b8de70e6e3cdc7d2832112dd6126c248fa2a2b70c848ad584b8c0a08f2affce5b08ca42d2719d5ff1c6561261fe8401308f3dbc2318f86b08b1e343c3873e80a31874028584387fa100c76352eb8d324baa980c1e90a71267e9808e8e931f1004201898f2592267ac20c5ed0bb60ff420186f30a6560fe133920ab07b083410481f0b0770ff420190c9a192420c28890d6a65b069499658398b3a161c4e1512d81f644b2c1bd2e72dde07ba926c4c30d024932c1ad07b26555e76bce82f4a7b30f5c58c4b3996322ce49ec5015a02a0c94826583380a64cac1ce58318aea4742c02ca412d81418e74f833320c5378e9958de305ed57c614a980492f757c42db43cb879625eac17c48f1a9960b63688504b0570f7c91b5829a4a62b9ac13c62b0e364f92b0ac1ab2c29609625b8ba2b04741d4860851d1d812d3e2c185990b222d3ac10c62b0e1e4f92c0fc66f07520ac2c0ec5690eb9606e2cb8591178560662588c9eb02f08bc9fa56bf8cc2198c3c9515fa2be5afc23a8e3e90eb175443a58158c0a4b7ac09ced306423a2252cd52f14b2054c55050a98f0e1b6a793d0c11d8242a44548f26b023221411582130246030c88d580f8cc2199c937580d83ce41e2c05d32b2b76602aa0cc5d728310a9615286a524dd602e89b82f2affb1eac94a4aad955a0da4bfe580989de601e0bb8f3eb00b0f9416e58038d9a1412226c0f508994b7e01b92deb003327c2628a1aa5bf4b7c20457ff845e048abfec36115415fee9959136aff3029c1094aad98be0dc455657f1855a0aa4be5c66f07715ed6315870f08595af6388835caa6716dc2d985670a714dae9b585b699bb33742d954278a5e5242807d00f08de40729dfc0f101d6114a181c6c30605463e8ae80d89fb7411c22c90409fb33f6c7ec515f88da5af27f0c6cd2ecd3f7e16e809d05a93f6e22c97ca9fb342a42388e48889b11342504fd58cce0b3c3454d838c0a360a7e9c16f22be4e8a7e7c7ab0e1e1d0a7e4c0ef05ed3cfe38785529df31a14261859924991596256856488871324221950e9abb1eaca8148958c7e1e94264918e90a7131c9df42bb877e0aec70347fd85860b0470c46eb8e3654ca33dcf3f063e39f22b6c29d09cf1d641de44e58cda15b422a441b8146124c228440b8bc2176432541318ada5baa017c47d1f9211fc0178e892dde14b47f140b18a5a5bba023d45b091e4484004800b280610a2017c46b08ee011c005802f22423f547e6945b1fb500be20580b12ffa147c1fc80470016142419981310fee1ff443588950cf61bac09686c1005e139c20d84e48dd7214c7f0467b87f2185c7ef84e78bfa1b0433d86ea881702c4bfe852b1fd1011e058847f08165fc47ef8d5d008e0134058850908fe3f8c29584e6808f011c23f846b01623f3c77c8d5c9f9f175c2ef8fcf22420024214848f1fa93f3e7e7852b1fa53f5e24784289abb011c2eb8d5c808f011c05897fd0a3e3f7a023c47f008e3f8a6aed3c51b4d011e23b8fdb0162142429580472242001c6ae846b1df23f64bda8fd29df302c4284846b005e012c77c8fd52eae3f326aec04d09cf00bc7f440478c223fa4058847f008e3f7c205c51f1fc5011e1fe80b1081617742738025008e1424017c12d07f600bc19981311aba509c3fb44e781621844284846b08fe3f5c7ea812908aa15647f481310fee21ac2738fde9faf))))) (q (q (q (ReplayFast.packedGroup 6 0xed40d19007127224843ce821b12490b06be982c125a10e3e11885dd0bd60e3c3448f04871f08c41c69007046a08cc1db8747076a068c76e8ef7287a24bc4a5892306ce163c10d97d30ca206e401883210c0646dc78442fd846a08c411983b7076a1e34a8d42db8c9a59e2160c675015a0b6a10cc0ad122105ce17e8231046651d40b982fd088e086426b417385fa223c0b9877b11ee256425c890282e7223c17e8173046a08c4119877b27660bc43c8878f041e08449a383bd045223c4160890711de3fdc1b095170b0a164c47c934b11f90b0647983c7120d05ce447822701fe0bf4223823104660b040b9838f12c624249d982f10f221a5406e9347072a26121c7c2c1046a08cc799838f1e2d05ce4ac8173078e272a0b9c0e1044e08c411993b305e21e4434a878f041e08449a3898b02e60da448e41738f52438ca8b88410afe219c246848b082e11142aa857b137a270438481730ab90b0617e888f058208d4118823327660bc43c795a31329256622389b08583089c22382c11f0a24244c89007135a16144d94909adee11fc48442c1888e08cc1df895913220b044a3914905aa02b433a8b2685830b041618b26911f086417e8447135e271434b8235046208cc3bd93b305e2240447b87910f1e03741079347077a26244c98395846a08c411987a7044a3ccc78b8eeb06730e4c1ca83390676223a4b3c79d2e612596070810a91ef086417e844712ca23dc480496584320bf422384cf097626ba4b1d2c11f0a23de25b88f692c30f1c4a3495f84420ddc37f495b844a1e9c7534959846a08cc1da83b7041e1e3ca774957a72e0e2a48cc5ef0bba24624a4c225121125061e3970291d70ddc9c9444781f61aaca774219846608c417e82f12766037434a932b0ef617bc2ee96c3088e586cbe697cf1e52254c49188eb12aa02ec10c84c72869111e3c585dd001e45dc20a92550f1e4a4c11997cd003a3ca4be789491296111c708401d8466502c00e42fd92ae0bf44a085eb0bba1a344ad495785fa25044b186850bd617743468959046a59640f28e7b1e7a0c7c4ab495d8bd617743468233003a3ca24adc2331e51256617e894104660ad417e8930924b08cc16a82d30cea02b46d449118cea5742476c4c32a2d14d682f83211f850bf617e896711da24944ab937d108220e43f5882d0a6a257c803895b07ca4afc4ac814906463a3a29ac1970b1e14d4488495987ae086c0ca81c3015a4522476c8ed12ae0dc448848ed92ce4cb44ad874f078e258c3d3895712b223b441d88972f9e0b440f286810ede0ccc73d48ed92ce255c9de822511da0334be74959846625744ac93bc92bb1a04996895b0e9e0f1c3d3883b112e1dbc3b986e30dce25944ae93970b2e258217ec2fd12c5256611288ed019a0b4a17ec9670dba17bc11a85dd0462255c37986f707a245444b087ab272e24949be8839107620b444b91e112be401c2d2895b0b964afc17e82092d7a25628f0c58f07fd45464b3895707a21b748a88925265a256c3a7937d1076225c2cb91e0a6fb4d6c488532d846a08cc1ef801ea2a3259c4ab83d10b36454298ec4c30b323e1297ec7990d061dba96fd7cd05a93a3e11a8e8ea00f06bc80352dd802203c40be871b2c1e44f4b03809b02454a2e11685ab03dd49e638883808eef1e741f747758eee1de43ba44198832217c438848d0f065232938c3050779490e1dc83b5244b19bc6bf52158d2e1bfa45dd55711764e8a905caa10d062a928aacd051686163c67c51298c3217ec1368644a16f322c2678a168c631c3431850af9d7e31e2328c79d0ca20fba837d5cf2d8e3e2422c8f70a09f166c75f5031a1ee3d92812c3212791403eb6c9224a00f08d4119875b07793fde47888ef120e23cc9db88fa9fc716dc2bb4fdb9fb60f441e78b549fb732441eb8b1e9c2338447b4847d1f153f660c28d9a8dff1e9c37f4edb898e12b44ee4eb980221bb437782989d4f3b6cb274e618442495c8934e458c02102271fc4391fed38ce79296191db136be3d496dc9b5b0b2c9a14d6d9b5a10c46d74a51886610fc80344df8e12137a4e1c2291385271e34c97ab2c95270e26492788f3756ac6b6474b908a4b748fd47258e220d6a2ddc79b0b7517a63a587490fe5176e381836b0e4900462ed85e9002261224dfcfa922523e224ddc1970b1a0f4cbf049b9843e29424dad025208a40c4230905c934f0884b27401180221a3226fc4df2a61263e1119242930708ac066969c9303088cad0497581de49c24b7c20b256125364338859095a111cb6d928a926f090c7ce41058f920412008c2b30021242634b97e291ff3d0c7a384631ea1235e22c8f468feb134c26d877181e212922f6c79d0215178e20c92cc8ab71e9c35d453587ae4d045ff935a8a23131c46b4401888e45521ffc74d0f3a1dc21fec2691ddd058e388835680474474028401f83460ed200cd03708624152008c0230a22006400883ff0106058c00f83fd08ca39121fec3ff0a22045c22c9094803f007c011842f07fa10047c743fd87fa058a200c5110032004404181171c290ff6232802282c710047c3402387fa3dba00fc5110bda008c00f83fd002210040b18e3f0a6a156c2f19083215e118c22c90d52176045ca0282d120a60c9418e832d20323f8c766920b062205841bf98408bc74cb428885ed0bb6) (ReplayFast.packedGroup 6 0xadc472817312061a6417188f102da1e9c110801d0c661ce437f84a713424a54ab588e6803b0adc48182c1077e1a7441e87df11ca088417188f102da08c41438069030e05440a688f911ce4e5c47a801c85b7020416d42b7871e242c48f89c902e6037c10c83710f4e0b841c58267056e251a4a8c6eb0709242e485838f0bba08c42f289510c960a1a4a8c017001e020a4a3c4c70215242e1c782190716242c48ec37505c1242e00b8231001e020416d890a92333ccc1908f94922f38241908e1a920308d411891dc871f086400b800f010605cc1188395071e0adc48e890b0d320a1c14182250c660d7c37f84cd122d0ade160823500421774119800f1f4a01c419083331e1a399c0ae816103ca142470482b7302a4484797438f80de0e3a1cac23523c10e3e11896790c66099c0b9891d0d3208948f6836f07021bfc4b184a7099e08249fa891a85c308d47db4219a3ea240448c801d85820efc2f785dd0bd617946fa801d07c60e344ae894712aa254497f8952803b0b041df85dd0bd64cb410c86892f9e02b40f2801d072a0b841c74901a3de0b0210cc9c504322402914c23124510e5611a83951ced48a61438737050547f63408b94a1ef163c87b51f5894e17bc2ee89a10de60b04bfe91efac365f3c1f449a19342240c26289c49343268447ac901099223d24d0c4cd099e26828f6c2310f35478699e8d8ca3bb3b7c1908ef4929705cc34c82c1077e25fc3409704843305cc06f869905820efcb8282192575251e4a39007129508e60958238a36f182437b4dd380c6374a8cac0bb2329469e3cc86e306e61dbc943869ca34306bc3ad939d0a060ee28bdc5972f5145e644281eea2df02a433882aca2c703ecb8651578d2e1a14b48515181f200928a4c203031d44d62619514a23703249d051138f3a1a1c1ea950ca21f033c0638692a1ef065c8ee887929d5376e04e8dda8e27153c8cc8713062105569e3823a800300040028154a1c70eac1f250d9813656b2832d0ad25913be63cc8681267d087610e8ef8a04b1e443c5873c820b03840b78071083204127fbc5a50b9608249a54f2b82a20dc40b7951307d93c5e2cb924c9e1f087c038923f2cad149e021813b0a4e0582782c6250462182477bc73322821b2433785f08c4f189cb88401180226042771c011265d3b7600891fc9d870044bcb4ea780225d7a747c0112e39384600897848ea700443a94dad80225db20d6c011035936a600897b69abf0044b844aa380222a8a442c0111109348e008972c99cf00449674ce58022589a15ec011057931b600894e0834300440d04b278022560a557c0111d85272e00890648df3004437c49c180224e6214cc011053126f6008917a936700448f649b1802249fa4d7c0112589238600888e0935b00448f748df8022237a4d4c011234126760089134932b004488d469380221a4a4c9c011221d009600880248be300442f8494d87ae53ac94387748edb162c34b86810f321d344a688d50ed90f261e49178932300cc4c6c6c32049262e31e9722931324ac4ce89591351261e11096a0930b5d146c24963846a08c4b5e492d8bb224b24b0c22507e91dde1ea87768803162c200455b8d32156a4acc3d72fa5251626897d689c7129c27148958446225227bc5e109ed24861149720921f1e8c49047b78f6e243a486c09d1219241e2f789069283492c160477d8bde1df249fc1a724e124e601b984a90c708a44314935844a593a499c09d1b591136351844c9263004416f8173245124be3ce8aae89eb17bc27a492d8bc256921b2c36522c524a668b8ce4924b339cbba492186f6357a488c2212b95243e3359156921b554cabb490986f65302483c71521b123f63ce944e91ef0dd48fa418b86e2062a479c2772ae5223e1bd93fa8efb1c548d347618b3e348a326c2772d35157610b9112891b0da49da448ba46a48aa223c2332d0d0fbe119967c872b0c7c79c4393844a1f243e6919d107e47ec3be83f4817b131c05e868522dd0cee936919f05d10b0616082b3046624c415a42fd8b1e4d02170c597088d0b0611a823305fa2554160896107ae0ed40d1892285830b0417e895506760b842f785dd12861bcc1c98f6485c30d7c118837f128a250c486816d07a20e4c9ad822105c23d9441e831f0e6e1f7cabf828686770bf44aa879d058205cc11a823101ca18cc4868221072a058c4a2895306d21a64b278f410d6a3b8479588390ec20cec446439585fa250c2f782350bba56121c9c23521ed0cf6253935c85c708d4118837f02c50b8611a8f2c858308cc96f82e3058217bc2ee85eb046217944aa894712c21e74771826907de210441c82e10442243a171c2c102e608d41188233127e24bc49a83950f3a122c4748ee31e1e3cb406f822512820b8c1c98841107208149dd8167067a1bec1ae893289174524056879d019a248410d87e6888f05cc4c9890101be31b2170c173046a08c41198ee31e1e3cb412282e305c20e4c4a293bb040a1becacf4395927e0f1c49a438f8f5205cc0668907098a4af217ec23325bd0b06160893f05fa263411a8233076a068c4968173048a08c477183cf12fd0b0611a8233076a068c160838f07a2249a1c7c3d7058305cc160838f048a0e5449742c1846a08cc1da81a3076e1d1c17e9007128a261c494821b0b1e0b021cac2350466)) (q (ReplayFast.packedGroup 6 0x19bc1554b5b95ae05345ad56db932a0e12b6cc039013e3a9c349936d0aa553263ad94c8adab1c34132468b8c1a506434556c7ab3a03628fcc01323f107160a681c4ad87453c02942ab87520aaab5ec6d124015adea978a5915995aa66e9842a8363598cace81b0ad4308ac0f7569b8bae4482b44c78d074a0d72b33d2072e95503ea078310ac8f082cb235663823204441095647aa9a177cba5563d8f0e0ef298dc013263558be6e98426ac4f1784900561b976260a45d556199e06459ab03d20704c51c4e0fb8712aa63146475253bd9d4a1474868531b801254c238bd31b0e2e17c24f9c9f3142528469de981293ab27541b48a10a13f179c1574a2b8a1260b476349f393e628b44ed909f1455254e64888f9191516064a985810b0a28eaaffd2b7077a57e63ac85f089ff4adc1de875b09fd28be51784b7146d55ceab98decab9f05443738ed29d7b4db49004dffabf23af26fecdfd1c06118c6ff43a7874e074c1f34b63959a0da465f4b5d96c6164c5ae4eb38c4e10a26b1ceb31d5210cc6b147158e321c542f855cb85be05cc35486a52b5b3b0ca4055ab8cda1e4aad2d28b07d1568e9d68740aac35a248435509963631fc63d950918e141ae39787350f25372e6e5864d20d54d0633385f0a3f3006c0bf51d1a3a21e4a50cc4c31431412e9a0902aa07755846dc406380c647e281ac993138202aa811d0232d52412c21890349b7b1a4c8344db5a07636f46da8db6a077568c81d84372095568ead18db5886a11046da55a3887240d2ad0d63d1fe11a46b5f8690ab3f50c49d05585a26e3932ac1c09d24860aa2abfd1370aad55ce0c28ed09fc73f8c2d75561830a3a6aaaac213132a5d2aaa9c263110a26541095531802a357aa4ec27f2939546e107820b03e154563c687870e79544e1ea83d3169154360f081d5042542de85b8c8ca9df48d426b54e180b603546f151a1835e462c8d054c58f1e0b0401c811500fa31b467283b8a98305fc10954ab9baa001411f549d80b25562a41c30b0be14eae9d5904ca89f1b242f8544386864fcaa17c04b0c3250baa1ec13900491dae3b2876b1ec950ee11581a303dd0a9e18282a7004950d6b318f92a81706b42bc4cbb899232eaa02c29d0ce54fee09e817ea7b30b3405553d78e4a0d6c310864a997712c465d53d39f4a264479b43319eba38547d28fa306623e5a9e3c2d7074e0b729dec3330cf53c76b238f8085733c7415c8fa889d3180c01984e8a6ef4ddc7a853bba73a502216dc37105b53dee1fc83fb1ef54ede76191e0a76b5b1417b53ab86663a629c9d3130621320e9c98c8309666062641d393190a132464145758aea1e4a13cc27907e94e663a9857a9f6b0ecc1584e939cea0c7c79b4e879d260c9c18b8e869d273a4c18f8fb4a72731ec63884b718f14df60d59347834e00928fcc54d23f14d066dc8433206d171e2e485c704124eaa99fc5252ef54cf66e2935ea65f4b6cb5c95e4a65b35ec3079776a64b326c97fd65f1f1611647ba52f582ea051a977c4c925dd47ae8f583b6a5bf0dfc96b517fa95645fcb8f52cf81ea03ac26c52c984564d5a042d77501094b1696292c913f22eacbba9824a59313242598a012eea2ed2962cbad17a6280c2589775176d4afe15081ab25ea0bd295dc5470ad215ac91ec7931ba65b3a8d1c20f2346441435184a2828b051436c9462a3a71484b804ed78c0248f2180c323060121ee28e887b23a63912314c6292f3a530a765c52f27ad3b262a9817702c13ab601d91389d4b3b247568ecb0a2e3a92756c50b0a1a3ab2764cec91dad4a56a6193f306fe453a93fd24d293a305a938c3332da9493634294c4a4973ebc13b8da2a47f114c228866d0af148ce08c89bca463084c4429138a457045408791dd042547d629592089b3f09cc6cf51ef8f2e55528f6c6d129054786691873ea3bb073489c51599ba610a273fc667059a0aac8b786bc9ccf016413f929c9c3717842ec864e9c1318743f84df58ff21ed4a1649c98c0227226b5c6c11ad534362969490816709f40594c9780360aba51fc0092649275e1b089d6946b203c78449c9864648ca011c0230fed271616e82d7053a0f924d0c36f06e229924c7c03b02b92576312864e92ab18ec31f8af4830f08840c34953946a164c51f494b897634324a3c16f131d24be1149690923f0024a1d491d881e103400485d50851041610f8104922b165c75f490b8d565d22482c3752c5d240e256971292030dcc3718681125d23ee3ce85a30176244247cc5972a2d23d6a61919891e30a1404448ef8656061491847138e2605dc2a848e98c121cdc6eb48e78b2e162c64b48e58fee599a00bc01711de005c47284c712f123964a589788d3b11fc7ba4395898a0e3e2cb8f8485fb0ccc73f42e18f321a0442942db86c2245215bc70f0e7d08666a187f70ff244743da8ddd066e4f4a0c3c16f1ac102060cb82fc803b5c9c3c39158802f005c118800f056e007404082db11d1020604082b712060074482879f0462061c1438069070a0d7c16083bf046a08c437588fb2a8a23920c3c2b7120602041af82c1077e0074482869d107a22fc3cf8235046218cc1c286eb2aae23ea040c2b7003a241410c891d11c9007615b8219046a08c4472801d02c623c41b182e0803b0adc10c8017001e00744748081072a09ac480401d86be) (q (ReplayFast.packedGroup 6 0x6c2ec850486db0db4acc58ad8cca5f7abf7c6992fdd35861108d60a49f1e7c9274a598a1229623c2c5990f095b9e31f96e6857b08d415e445f9c2a3e3c22f8f869a5734ac2ce8b5eb14f4d846958b50b12f4c04c53579daf3a3d72aafce151ede11c47c75483813a0b2ca068025034e520a7fdcffb312d4f869f0829d2abd62ae736831f1e5d613e83a847321055efe7b78e7524e23e92ba4cf77066639b2a98cfa31ede11f470a52619eee3cbc4c88e6c9d334134813851d1d31071610b81c4a15752b4c165081a1020dc41b78a6ca1032a7c1bb8b90a0ef0ddc54b4e519eae613c7ad485b86b255e44ca4355ae9208c41aa45bd88ea11b471644818902216c2de4e4b88b642ac728846520ed116e22d8e4a9c330b5cc5482b08a1f143ca9890809c275efc70c92611c255efec5597bf1ed562ae23b84711ee93fee7fd846d08e6400ac54c2d707420b72c53cbc106f629a2c52d30129ef26845c346d98db253dc87658a38b6e16cc2b5853899270c747f4424b84de2c8c6498ca3153e092c63c4ce7aaf2339ac50cf9f1c2a11a47c353998afa147c9cc50a786e60dc4567508d86e22af2808d24905193fee8098ffb08f240426f9d08d214e10cc6f9589f8da2154ac4ec6112789626e63683e4ab874b5444795c2a7970a6c1de4aaba7962a7c1b08aaaa7970da41b88c5c954f4f2c1b08371154d62661b48cbca017118c80554838582520c1dd5897a0423ffc2379010b12b5dc4109589392222e42c26d84d2a2e2eaac48c1a72cc5623e57383d71761359e00d81ab1acd62367a4988b9e8611c47054d2b8b3e168c69556d3834e26ba944d6d3251146c610d91b0b1130f448d852899a0a45548d850419a0a33b4666965318f21d3c37387dc94af410452b51b18f3a4a22820cadb153e46c45654fc1a082415c231902a97ff34145a196d329d6168c5ff81c89b93372474d831f1f81621e82a8db90c9a40da8afcc6d21a11f763ce87dd237939568af8e55217611c484147238f2e1b8c39158859a0a2d0c63c91b119d9620e3a986dab10353e400995bea9070a74a4183b8b0a33f6c4a955ef9672489aa9dc6930aa553d6869909d29ea37a2a3cc0cb018a1a4cb3195ef0aa2050c4d753bd8426434605282b0a0ff43449de907f1d49486658d83d718fd4436c0f82d69033206490c4e4bb0a244347254a85aa762a1295ccd8528f24ae2bdbd7b729e5399e73394f32ef9553e1bd954eb0ff046c0898212b0b3617cc2c47178e2e1e4ac3ec05924d643bac33d867180154ae1108c1987a254aa607d61706191b968338c19181e2fc43728c10b0f736bc60a5879874a0c3ab6cc7892db110be7c78f7d085e3dba053c0a708a1214687782608dcb1b94428587581860324012585384ce0e2aa7fd87529fe614ac3bc3a5228961d6913985287fb0ff47a55873a1ea3d041938e6ab0e3032444252c987d24b241f156f7aa9a5bdac37c17b154561b61f48f40b0d712f47c2586984360fd2a1fc3c5287d619e1eb8afab0cb36bc61858638b2e2a1ac30cdaf18660f445fd585f98360f5c57f585d87a20f3c58744419b7241542209046a0531f741f94d738a3a1454814426984e609a46b9585ba73a140ca645859a8e23052c2bc5df23196156a1d83e2b0a730cc5408c3118464ec458448f591ea1baa795c2211e5553fe2c894fea50f1e743b7928726b5614683b910d1c81613e2448f58ae4f5c9c2928f3eb09b2ec45d5859b15cd612e16081f303ea00ec44258499b7609dc82d5843841a02ac4ca5841879a0f54594583f81860324c1658258b2e6092c1dc5031d8d60e61dd81a727260edac16c995004a084c0a0835caee306b4bb852798b362cf271dd2790e75116e23a845b08da38eaa60c53d0a72075c2b585b2a70345cca604245848a3e726cfcd9f270140be1bd902eb0531af428258258b462bc2980c36f06f209ba2d6c5b3260216b2c0cc0ab110a06ac1f3581382de223ac08d1af1b254e7e015939e900718644018ddcafc744cc9b68538867703a419d542f84e250ba477c02911dd18863498620afc3027c2b784508c43265431055358cde1e4a6f6c2731bd938967129534afaf590c5d554a39b5e2eaa880cd8529464562717d1011c5d5f4eb218bd6a20311ac88056eba9925baabe4c17d0e36084c1d98792af871bacbdbc0d52331381e530837314e10afe2cc8ebe85770aec15f8e0696330f4c58c565dacba3dd2bd5cf6104ee36426bccd9b1f4219347be471d9e3a35a4b2e84331af11886310871caf3b0b0c7d14cb399662af41b58aa6af2f3e8421d8f6eaf0b1c8413757778ffa38341628f6282ff1c3c0bf515596b24552bb6cb1b0b3231e2659c36906f632ca643c687190d5d7e4e093189aeb17fc6ba55f9822a57e2ba4c71506b127ce4f98a26ae8b03ecb8684db269d2d6e5ad8c9eae635c8414142af814a0abab96c99507015636ac685b28d23181c34855f9821e551e8998992949b551c5268153151157ae1de87552bf1359675b8f251aca57ac3e157218c4a5d2ab8fc6c90da214e286cc03f21b142ce23090b2a8a70794a29571d9afe59f2b89c2ed05055c467e497098f221e2c39f57058eaa1d6476e554b8c46552a898c7550779233e89888ceae03348c39d4e4b88b2392ab7bc93f13815b763068690a45f48bc39e871104c92a8e0618aa28557) (ReplayFast.packedGroup 6 0x468c04280872ab2016c0448117021e00e446596bb2fc2386cc7c86090e6e62d47c783fd1b6163e60448087022e556402d842f30c1468e043955900b6022408b811522e64d7c0ea91a320dd0e2604481170072232cbf040858112021c329955900ae016c08a81170072232c04293ad31f2173c3c497d10712542ac7cc6532fc33e3c7d08f7d2d5e10d4b6040858112021c32981152ab245cc02d81170072232c96d98a531f2173c2e4878b010a5f841c588d6b1f3194c96d86531f1e5abcb6058f791ba0b52599c4c3166563d60d6857cb0c30accbdf4971942225c2affc1a72bfd5b2675e8ec6abe3077c0e98212aa1739a4bc25337ac2e4cda91dc5d5247512e65228d3d0972346a83fce6b1eca0c8c796445988b23d0a752d6170049146e3a0929e8a1f41fc752851b0a1d53963d586f4a95b1eaca854b2187160e043d587110e752c765908b29163a15945924a6386c2298a882d32b09a537fe0d285a92d4137f66fe8dff08d611f4751463184b618c2471d5f105ad117eb5f88dc82e353dc2274087a962117c25381710076232cb648161010e016c47194ad131e4e5ca7298cb22e20224089811b09a6618402d9709094a44148b954e58e825394298927b31e72684a5154ad91c605c4b64898f08be022408d803b010e381c705917303a23d3423d847f1e865a9c7a848e382e25b244c7845f0112044c08d803b010e015c9ab81612d760e2c1c08711295a238c45b88ab21da07442ec93c50a6562fe8998160b0c314bc377869d27be06d216ccdaf172105c60b898bf05b245c4c4e8740a6d336bc63c42d988be05c49b4835f0112046c8b9838102e245c422f93c50c2262fcb6f948126d2015c2ec96c92d7600f446596a70112129c38894ad05b25d3c18994bd0f5663b4c3057eda372179cbf657df88a6155a855c2210dfd05c6a9890ab02e2639a2bac575261942aec5f90ab210a1d02855c381210a62fc388945102e2117c253873b0f565934a01927b156e31cc676918119e50b6608d81130e2242ac16c987e96c329dc1bb8b6485b352f418983ad05b11fbe73783331f0505c60b887ef16c21824ac898bf0aae1a74272914096c31fbcc6581712fbe155a3f7c7ef02e262fc22f85570d3a500c272927b16c238164d0919296c341ac24887568fdf05c4b648b610aae14e429e97df0ace1fba5b0d8bf0e8205c422f83812332500c2ab4171a10a62fc04498f10dde117c08988dd27be58a443a8663301e381483594e502e25d3cbdd87ab27ca2d820b8d23302e20c9c5c258f1b15a5932c77d6172be95c1e73a8f5386663e92734ce7d1cd20ccc7a9464184de19045c3863d18f5190632097068ad715ac28350e5a9ee115234ed0e51c1e1a747b858ed9e520e84bbb58eba2320f92c74d8151ea962fe1c5929eaea721d4c18568daa5e2b3222fc45f1f1d1bde36786f6ab5b2a6c1bb8b8aab572adc639814d1679529e3c8878b294e564294fce071e95117e22f95ab2f4a4a7aad5ce1508e23dbaacac6f72b121b22a7bc6692b55538e33486a72b5913e627c8f3ea2530accc5f506dad1a565456284b115ad06360a6818c9c7b38f4234906c9cfb0c9c1948e7ca0ef538cba98a1894bb0dc452e4f8d845660aa31bd1290bf618da4d0d4f7134241da471c8e31f1a0d72c73d79311b94c067b58f9524e239ca703d3012a9e381ac5ec29507c93e3601d98bd1a953cc679883211f19639609d898eac7304e4b1c58e3893e12749a7820b042241c2c70d58d0a71637ec548312b1bb19bc335906a81cf62a407357bd9f1e5ef47d158db9cf20ccc7d758d98cce2372c6bc7112d7d60c639a9830b1ab3e8c7c3846b1c294a7e7c78fa308ee385277dce0b08ee3d42702c5df301e4a7a017ce05005e3beac69c599169142c625f84a9176d4216c6597e888cb42c42329084b1a31e049685403891e500c9a958cf8f561ceaaddc67105625dfc6a34757ab76114c228875720d560d6c1a934eb19b480476356978b6a174c29c542bab7613943c94315875a50ac18a51f7a46a47dc896546ba8d60de4b4b58cb8bbe175c32758c98f263f24c0f58c78b2a164c5a452c5894e4b12c30d8611eb9115e22b9408b18b134c25298c39a8e5dfca0458c18f1e1b6c5574457aefe115ac5fd16f1e5155163cb9544a19f1eb48ba450b8a16433ac5ec22b13612d567d28f6f0a2e3e7a598cb31078e2d524a5c4cf129562ee303864f0bbe5ab2c5cd0d3210610c484e4b61a7be4d8a4aac95516c2190457958b78a0e14cac5acaaf094562ce4d982f69ed33da47368f1111523dda46bcf4911ae3d0ac58c66705a55f962f397e4b15f14f429c85a50a0d61e63c8835c8917530c317848ab0771424c1d585d93363d72c18c72f2d7e3b0a919cf471c1611947a142a784660a9a477c1112465145628a88eea2af12b48ab554586f65512889c58b2225041625a81049d731dec75c49c7895a271a1b6c79706d90eae1d59830afdf0884bf74da9858236a2a49c6852925116e253845aac8f0f34c2e43a785960e9aac7c2eb2c8d36f6ac78dbc90f700d443d53b38cc65fa277cc58b1df1176e3d185da9dc74ecc77148c586f62312b73c7a72dcd24b62f3892c85331dec14c49ad8ef626b295fc6d730f103ce07992bea54b05d49525383806e4e0a934c4bb24d11dee3bd8016ab33159c28f85d708aa)))) (q (q (ReplayFast.packedGroup 6 0x154a8ddcc7918e631ec61c8a13237631fac86cc7b18b2284c2678c789fbb641c62c4fbf9fba3efac85c6071bd9642651884e2b20f31ec2638a12b207285c64684c732051fee00587fab03b481c35646d58daa6072288cb3d19de31142888a24b20b02ac3495903942e30ec64698fd844a611abe3ca9b22fe322a490cced19de24845125059a0b2414a2bac5750f22151cb5e4575ad7e5a54b5e85752f8d316654b8c3918f65fbc62c58959f760c848195333a666444436b9354b093317461e8a9f2fde327a813d815204d0ec610983b1268d566e4ca835ca6e75c8c4d350918c0a180c2fd9090966f2cd431d8b36a19328b468484bb19d538c651684c71a112e665cc8a65175a5fbc5bb4de7802a379a2dece310b7a11ec8135089ab364e8a816d849302a40b283ed37317b5167e2cf859d15ed142e28590c88a2f322c2cc8b1e8a17142c28b907c8a17142c8444761969e1d8282cd0590a2e40aac47c4bf0d6d2a5654a83c7154916462c8859f1645613611098478d322e52c00c5870b3e2d5a9d5c8e7194521560b68e608a6b130c6d7431d863a14d2028c85500a13fae397845e9fbb0cbc7ee431d865e0c747f54c93a0620cbc64947178f1a1e4438b513599de33b489a8b3ca0fb143483e52598cca124cc4a4fc5a4b216bc16444e389c64eaa750d4812726267a50cca1930013a0693a9027275621b21d7c0a9075e0ac2336c66d215938d604385b699831d4c2be432b86560dcc1b08cc09c6338b4718846d1c690daec47984c865709bc1b58c5a86373a84195831b1d013a8675083191f89610e98a9847308562ee6bf82b4b0bf374c109915901ea0092c21d31531752b3e567837315354d66112935893af275c4ea57e18c56371aa2cc425084e177ca2c5513af6a1d0a71fcf431c1611ec7a64d6daa26617a528ce3f14a235b24e7d903139d536e38694daaba7124c109536f87a22f5a715ce2b26dd54d6525836915f942366d78c32a0531e748144c03875e63f253ccc0314f11d967b28f630eca3d7a033c17b00cd03e6ae9908d04dd019e07c8066a43338f490c550593da0f5c5035021aa6a3a3271fd0011c7e36aa801c211308538ae1ea83cd172d2b66801837115b1388e7118e2b08f611f48104e2b9c5611e4714500ba7f65412801c26f06f62a7a56cc37315b13fe68018ff908f2402a806c159039a374c0125003a0064084230900c9fff14e42a497e0857f2bac15f8bbc9ff33ffc2338ff8b13f56740694e23a0063ffc23f8e22aa971c941b34dadaa9617c46d6989eb2070ddc1bc89e8b08f0a742f840fd892603f2bb9d8471f4552160328ce6a8ef53242d94a638c165dca1b3c36714c5402630784108a231e9c2884b619bd6497213ac27516c13666a3b8b6e9a8b11ac8044ca18836029c2288013194114ae307852a800f35140038d9884eb1a3c13a51c3894a13525c2c52f238509d6bce937104ea4a7c3d5948529ba4972531ca631709521606b9485272964064fc8ba312922eb2c7fd8af2b1247b2c7ec66f0eb93af63418cf28a97152c75e462b81aa18aac7dd6170621018e03184a4ad53188c2524ef784663bda8d8c6232d5143d687a91b106523d927eccf4b1fb239d29e4c02b2791485e30592168e2b1c541ad462ba9e61094834862b06b50be635582f8b1f327e42628baa85ff04ac17f58ebb08a5d3aa6dc70f08550be607d82f8939f273ca6d8a04b1774c1c2f857e18a7214f42a3897aa0e7004c00a90731ba55aee8779874ad5719ac3379140ac2b44cc8744fef865e3fbaafdc6851ea156be0f29618aab30c9474d550f8986590a531c37114c52a4e18b83291fd109ce1398f4a86cf0dbc1bb8367152509ce1398d9aa9ab43bc94e51c38e661b248db507b839e43ba6f5c6110a5714ac206426984d23d2a4e1d14720f6153c2a8862d29a909d67a589c3238609a6134827304ea37ac9dcc60912b94e4634186b6a38726849c88b65172229845c982230992543c445884323862e5a9c8ca5d06e229b453784c914e60f64b2149c39e96270c703520b80e2366a80dc6992c89270e4e18f4a9bdb188c32749c394ba406c3a098bb077e4e444d089c31bda0ddc90549c39722270c5c95391ab5e0dbc762508b81de553280dd391211646c4329864120354e468458e06a68f585c189508ba1162d867a58a5d96c20dbc52e51b1a1ea3d02845c74131965ab4bce4fe7862207dcc034ec58d0a4e4250cc4c714310ede1db83b905424d1a725d64f07ea1e8c69d4e43943a33b2720d39d31d52e7e5d883c7173d38f61e883cf169134661eb91b099a74ee46698c7e99af33cc1eb8b3c9193415c464905496633b4418f8fe691931ac482344e3865e3b1222dc8c909c6116a519cb3107ae0f1466b445b9c86422c23b8e408593116c72582c91c7912e6b5f97e8896f12e425b8a430976346225bc4b7099e28ca3b0c76116a148ae0d680a6a3a3585401241d78d0a075a8d1c3450746084a7e5c32f063a3f2a470d61711c10e564fd8bc3072a2ef2723c44b23a136c635595fa98432374465c7ad2d7d0b2623d8e4683af02fc164408783c6075c1094085810e556402b8089007248ac04244b1897a5aaa1fec4bd193d0e2661784b1184102160438089010a045cc0b80872ab2016c1fe917107110ff604280870112045cc0b83fc8ad714f42b5853887fb) (ReplayFast.packedGroup 6 0x62a238d4510a211026a3d964c8203040411982cd059e11c447c8b9f0a122d3c09084a705660d7c1b58cd7006e1814204884f1002090471e97aa969f040423888f904660b341678b4f173f50c4c9293a0969f040447c850904ce0b341598a25a43263a247cc35f02020b3423882cf0242129c33388dd09a603c4aef88f90b6e486482c45bd8b6e06d2238c101059e0b3414782b306be11c45128b4f0b7a59e25a7cbad13f219545bb4a2588e2040416782cd05660a1c2dec66709b65f9446e8e55132e02a46a695bb2372121ca21834322223d5c9808ec71c620f4429c8b4e88e3040416782cd05660a5414b8a250cea2e7c17582ed0cce19d45cf86892622237426d84710a12334cc8085bd094660d4897970d2372451a238c35f08e1289608082950cce0b3c16682b304ce0a1c669835f09b65f9446e8d7d08e214248138e2d3222641a238ccd30cea41042388cf319de28942cb92c088e3136c2389058973f59e49958b9f32013a96143837f27e5335e7b982771b2507760ee90c4925308cc1758251052e3a92255c929098612aa47cccf319da335c47c4e81afca21d430697672c5212925a7cced144a1314b594ab3818e033c01248dfb02a3dba0f0c343282104060809135019a0d7c0f082872cf26014a5141e1820244d443a80cd05a20b04159835f1bee237c0f0892199a6007c9aa96df21e5078626d867520f63a04559990703c2075481883432e95237e06688df03ce04ec0ac850b12412ace5598487246a2d3c13396a531d12acec848ab2a26b0d7c08082d1226a0a1cb3c96c1323544d608082d1058237dcbf29219278244d26fbd7e510ea37dcc73513586be23b493a899f226a58e4a3148ed98f631e4bb688eca7835f9443a803f22ce022c51f96251a9604ec07f93c104ca09848aa837f23aa324cc4353c1a46a603c93793c111ba1e3c66e8532a55f459c929d625026a04dcb3143c598ca0f1458d51bb865e60547bb515580a6451c9f94b4fa9863d5a3b0cb4f30021d827abcf611b223d5c6a1804d27f141ee91a84d714623d6a793cc7f18f2494c58d49ada46a03544d696f905e1383ec0a8e0e9e175154acd47bf849e0a1a318ca11320d186e3df8ddc859309941bf8260857f2ce4b0041e3841e082c0f6410185660b4c08081e30c620afc164861b0dab50c4a45812104563c2a30dc3bf0cea5efca2386cf0daa0dfc30d46d5afae3a4c8dd42c9857e04040f1863131ce520417a820b130648d416f82b30da90afe169810103c618c40ed81cf05920afca4581211e1744f426942bf86be21d415f8c21850e0dfcba542bf90ea41ec15f42c982020b4c0f187fb03b6524491a969d09ae353416446318dea550c7d2461b9d2664320f1c1010116639c0f14499850e0e2a0f1c5b728a2629c7cf410185a6186c14381010c6212641bf82d32f9a0acc43a98310a7a5204a6081e32e960b7c91a969d0dab3c2cb9d8a311e4d12661ef8287070a55441a587ad2d7e093c610853d0a72021c36a8793303a1264aaf46318202186c16997cd0c620dfc1f288753062530495746318202186c14382d3070a0d0c1a583e529923084b1b41018c360a1c169810106fe18c40ed815902b6073c877991313e518c630d810105a65f341f28a3f06fe0a1c31889f390ea0992318c37f050e572c12982f53062083cb6f83bd2fca4442080c2d30c360a1cbe6835f070a43ccaa8834b04aa093c08081db02b2056c0e781e9042600944e080a309b60b22080c2d307ca53240809431024244c48ea85b30a6604ec0ae989500164664c1785b303690406aea867513e6455408099188c37586c169861b071618c4b3c97cd07021c44baf83df2e5263e4a458dff06ba174cba98538aebf586cb3c835f3252586cb3c835f3239586e30d82d307020e2c1a4961b2ebe50c44c18dc532455d7e1a483bf0cea5d7cc90805d3245648604399210a795d7e91a9900ac370e041a182d306be0f94a64961b22aa16ccc5b461b85a65f341af838b07021c4430d967931f2522c1ae81392ebe64a609084a706d5649e4bd81b4b1f30efcbebd8f92fad4a2610683a306b918c6ae582f28c37186c31894310242129c944992582b25d7e0ad975ea51319d41af95d507ca53241de87471b5e4a22318c38106920efc33a863103b605640ad81cf21de48c48a899008c63186c51f83e50c62648e43a82608c63572c17a8631041e0e52c90c7351fd54abe29c96df255d647e43a974a872b5b7c1de42bfacf20efcc739805057e07a45aa8394b203640426c8a311f2209dc6cb42bf8b6e2d5415f507b84c241ec862591db1f20daac89d5cb12620bd2c5bcfa704ee3672c4ad7e5184216ccc5b54ef8ff605844ca813906b93c2eb4e94ee87630d141a383b10f2537dec1891d49aef35dc6fb4e399a120f5c5a24df7865e37dc1358f0a9aef0cbc13b826d1aed2ace6388a13129231ea1e0c3c107a22aca318d831070218bc31844718afe644c71c989508e23efac8dc36b243235c2c8ccebf1a02611c6234b3396662cd2c8bd8252fa56076c0e8792a2a303d48a85075ad7e5a543c9502db02a41d22dec5bd2059645655784d49f976054c4a98151f9538b6c0a8e2cabbb577426a4b798d321a5c5bc591398f231ec50984cf1d7d64462389894aba73abcae958fd987231ecc7e8a12b21f1a6495547178e2e)) (q (ReplayFast.packedGroup 6 0xb0462c899f1c87585c4c9829b06192cde034838530fe05f41a2899f04de2a5caa28c748aab28942aa4a3da0ea099c01d81611c7a28f22aac35f0cea0bcc25398fd0aaa040483a8b3707be38f48ea8a109c7b4ce45aac1db039e45ca59bc675094e0bcc08082b32f7e41d41af98fd04ce00ec0b08a3d8a1246ecc74455585e60404837855506fe41d451284a70cea31649ec8a108aab1554512c43b24f5155651e810120de129c1798267056619d41af98fd2e9228442aa84d5074a0b44080906f070a0d1c5aa86750f261eb42e0853d08e1155690c8555144928f6080906f04ce10ec159927b16720f942e7d2751449155671e8f6485e72cdc080827b147a0b34a3a82f100aa4ce4108820b041e0bcc3c5879105a210ec82c83df03de520496d857f06be0e14b0790ed0b9e1554c1d85391c854f66bf28310a0b32cdc21d92db020209ec51e82cd05e61e3c178820f07ca0ef459b947500aa4ce4108820b0f161e44995843b0566173c1338a310aaa60ec8164b37820209ec51e82cd166e0bca51ec10104f6416401c82cf147a51d483a5059820210ec1698297052a416413d92db19a6602cb0051d5afca0c4a837ca3f26714166080827b26561dec5a7906f09aa520400680150236416283ac00d29e141be3558b3709aa0a5c4c94b37a8ea5282232ce572c022cdc2324f67b02a3d9a82cc01b0f220b4c17794949fdb2ce47ae4819868e0e943c945c5a2a2128a2dec98f07ca04dc09a9689077916b628488de8a2f60547b9449b92424c0221dc43b020216b428b96b92ede126c3c5925b0f1e016cbe6906f132e33744d745ad8876040402d961f0936145c4cb4575852e28f228bc05b2d9d10ee8208101010a09ec2e28fc900fe15d421d98173042016c43a97cd085210acbb791cd0cca5dc482c958112f6395221dc5c50202021413d8fc90aea016c43a97cd085210acbb780f1239a3fb421d8fff31ca581221dc5170b6e435c8699083087642ea2bac10100b6021443a97cd085210ac268848f0aea16b47ff853903425c64c3f45ad8236044cbe6811700fe16f40d0881927b226a22bac101010a15d41bf811b2fca044cc7d805b10ea10a4268842b2f9a129c03f867506be5ec49188ead0a92007429985ad0afe324c75f98488aeb040402d88750852123c268842b2f9a044c08d8117010a01fc2ba90751ffe14e40d093a109de0b3481a50758202016c43a842b2f9a044c08d808500fe0e140be92308aeb040402d887508560e143d68575228d416606286932ec13fb6117925b2db25ffa2bad36d0ae937debcb8f8e8b8b1714080808504f641641bf8df700b6020c01d800d30421cec3d5867510ea5f942148311265653044908fed321937de00b8df6a0b3508c080805b010600ecb0f914d0b8a0d7c1c2907520b262b44cb443b8876550a82cc67520b26184ba498db08763e3a83ad833084e0a54a7497dca0b35144c8145c582021714c109058949f293c5925059802e136c3d58df70e751716080805b010600ec006808504f6587c8a684db10ea5f9426a982f169e10ac24b91d520b20e14c1386eb02fa52f418982132d12171483a505985a650a4333838520b2451c29e9828aabf0acca1490c5034608b40f654e799de18f467854c194823e3aa51d7b103d95256c1683849b0317ec6c053f9a2a23a9c24f5363802e50e47534df384f60212080cdb302012c5e1998df2949f2c4452797ef162d4c461dc878f318943c60779235296d01de0158076a07f109c9f9503384fa25726e0c5c30b82021c10990e30f2526b6819903f08663702080d6cd0201109e91a89ac81ef5c3407b80fb084d3e9eb7a8fa6935b26b406a85d529cd403677a826b1b4504066d981009a6f46ccbc64a5783b240322cac58d1a6d145e2db808b0dea4d84c5385170b2a525452b507ba812638a6b3d78d2fd134fe39884b8987b04449b148edac3a14f21e2c3c511d92d76bfd940896ab1244b264591ae960a1a28bc5910a2d28f649882f0946f28f451b4a4397ba2f542cd8af4947b290c2c48a3c8b2b2d742ca85a11a7d289e34c8c3c92df0af41584921a1e2131c2618a2682035f346fb810091f33df47d0930f1b35040649082d12f9a0404159867506be25bc8138121094e2d54988967911f12d56b09822f023a03ac6a68875286219d41338287184241ec1af83bf2c264b041a194a314226494a4881b492df04044b78287164125be0808b2106be19d44b791b904ce248416682d10566359c1ef81e1142257a40f48b553029359e1af86752372099cbf2887507ca528c1bf96df04ca359c51f93f8a94743cc50895e901161424c0a53f98cea63c4238496f849e2484166923509aa04044b797fd070925be49082cd246a1354080838507ca52044b793f49243410449053c18d9a1b3c37695fc9c7b147473549219c7a248414353bd988a4ad46774921a0822482988c22f023a03b4c9152c198e2240c63d507b845e41ea818c01f19a640c28dcd90731f9431690c8f551eca63a493885092af924868628f5d1242486289ac7ab2e01431608082cf1eba4864669822d034607cc2d38d472c9941eea18991ea0b305f42e085c32f924ef2820d7cd1bed409e117969c9c7b2c840804e2da46a49bc17a84d504164fd25a7d32b1f92135247cca65175a61345bb484fa46a351c89645118f4e) (q (ReplayFast.packedGroup 6 0x16562cc8594862b029418a4fef8ef662ca6e6c7871b99140e01095fe89ff140c27f4c0d879a30321d7c671075d3f763ce91c09f1b14bc37a4f67819a3e3227cc17709f13d5e107958e85df19ac1774f25846a50f2787c233268128ae3c48a2a843309c410c4f0b8026606277ac23329053b6631191009d8308c4aa94eb7845660fa0d8c11903613a7603f9034930b26149e84e918ea64e6272bc2312aa9394608794c49c9f081c8ee4e47899a3c3a721c3d1234d37363c79876945f0f4494344ff828613fa4a5cdcd129628ba71ed8731a963ee2719c20d042264126fdcda9038206fc6fd4dbb8c9a36ea710cdaf185d383e6d78be88a0f22140f941f198022bec2cd8bfa82b3056c0ac8024833f07c40cf81a50a0d36a67488ff3037a38826c0c3cf079a2c2269fc22d1b510d66801835898b3213cbbf91f6966f36bc5404ad596f62eec5df89c7176515562aa8ef4953b5fec8b742ef85de5532505ca0b098613145064a0b9416131c6174a4f94ee45fc5fd4a41849e53ca51ec93113660bd244fc89f04dd28de2c18ad4944b5fd4423496b92d60ca480a496b9fde4052490c8ab124125a6c53883692735684137831b86363fd2489cfb928aa244a490cfb912272ce4465d5a104dd227e1bd8a888b2b168c2ca488f882210342d581f4825b3b0485c812d1c9e360485e48379d3a0ccc82f47c78046126c40087c7106d1286250849f0d4e10aa41bc7ab0c1e5b5c43a93c52242635c004838104ca34fc143480189b6171a3e3c0232f4a1be416682d1061e0b7c88546f9804635ecc5896d6828f006c0a384f308a918c68a88aaf094108e61fc804d0471173e26e90f68b8f11947c7449b9ace126a2decd531cf210e4737449b89360e2a2d6d8051f1d160687d80248937126c01196a7050d15561998e5e8a97152c28f85c68a97153c2a8878929d914367d28e75260a3cda24dc27b04ce0c3c1c283370686366c7d28e751e6e11ee014930488e3232c34444659482248222bd2b707c910ee86d8dee8747094437c434d8b0228da189c3211e750c3e804802285e728c47c741e39ca23d5a080d0bb2182143485c40238202008c0e7c2810109008e01180850201006600c902a804741040e7843b25b661840e7802303c607a41688e548047008c0e781e305a2498c166810100fe09ec1f28d4b077a16f4b6f8384857f0af41dc878d1e15078e0e7843b25b60b04080802300fe073c17982bf019a47ccbb782d31382078c09c8457132d0afe13382b32189008e0e78101212209ec133843b05660c3c19b837f25b60afc16897c50a123d9c70798151dca00c4011823c857f0acc080843b05e6073c15f830f229a41d400b82670cea0d7c1a683a300720b3cb0f899500aa5f948dc849b206208b49ab8312869b41d4133803b0b5a058215fc26720de0afa187c1cf020210ec159830f069a0f7c96d8e3d260241d41868630869b073c21d92db061e0bcc08082b30cea0d3433a90752fca3f74188899e87470accaaf849a869b00ec83a838502c24e5c51e990c861f073c179810104ce10ec159906f057e0b4496d899720de453433a98ad08e10afe96d92190b9d073e0808555022e01fc07f909108760acc15f81b307460b341ef830f039e0d3423d83451c665f34232899488f761fcbe681a0869b0dfc1df811700fe09ec33a835f08f60684c3f834d068a265480188750cca4f7c88b87c72c262844960447b846a28444b541cf86fe0efc089811b022e099c034867506be07a40e797b130fe059c0be83450a9611ec2d6454b894e09bc2a5880128e21344ae18a9e9003223c54e8aa1106e2a623e3c7ad1c8e134a2a5c88f152d0c3e15f83a307be152cbf2830e8a9704042aa83850e3e0e8c1df82bf0236045c03e807f094e0bcc133843b056619d41af87c71002227c0d091792fca15fc089811b094e61fca8b9849319e4e5c2a58ec71876316c64697ef1535227e0b9891312d25fbc4bc48019db23adc79291f1113e200449c47c7944a1f1a23dce57317211ecaf447c78202155417982b308760afc1d181cf0f8e044c08d82672f621424c0a95e88f8f044c08d8117094e19d407f90912f9a31640d991331362119604687c71cad0e8e15f81010aaa044c08d811700fa01fc1698da9074602a4b2643a38582551a15fc1010aaa044c08d807f087644e415f83bf059a0f9459b8465149e0e8c7194a4f822e01fc253827b0cea0d7c5278c6d30fe400c1a281130236129c37594c9077a1e343c3878f23da05c4763853909a26142527ce43124d119659b82bf0202155403f811b022644e4179843b070a293c2328e32949f0f941df81130236129c33a8a4f1c8631b423283e5059a0e52721c173256a25e259bc2bf07ca15540808b371c860e8e1a283a330fd390e33a82f3094e0afc1df8e430202155403f811b022644e45084e4398f62c6c95a8c38966f04042aa807f0236044c89c84a705e619d462c8a1108cb5f94c7d42bf8202155403f81170236044c89c82f3087619d41af82c105a6199c8af846506fe2cdc4cf82be966f0b4c1608e42857f0b0408b82d30cce457c0898b372c2644dc15f96df07712cde253867530924c4459c947088cb2cdc08b82d3058201fc1c2987f132a0a6c0548464966f01fc08b811b022644e4253921920b20dfcc3f8b37068a267c63f505985a6) (ReplayFast.packedGroup 6 0x518496050e784860ad4a0a941128c2267c19d500b9c5e4b02527c81d074e0f8414384a7070a293c3df834b056a55dc91287ad0f2520761d383e10232044414380cd0196031440e837f2016019431790391d4a4db4c0391630859402e16a8287109e0acc4cf823b01fe4b0459c977f21cd213e9b18c0f0e2643bc805481d874e0b541f08119050e08c41c295510f7e09541a59663135e069c83887ad01490ebe0888793318a0ebc61e43a787c20464088828704624e841d38065292a014a1d3d3a107c20464088828704622074b6f9481283a094493783e929ba0e9ca5c9875109e4db42bc541d823204441f492c903a65072499c78f126649ba9d0c3e10232044414380cb018a0b2c2699235274240e49b69154a7430f8416584d3246a0334159811902220a1c11880ff103a5b7c1f293a114b626bc87781af0b2a53d2a4acaa307d15076aa88c210bbe17846bf941d24394e8606683e5059616cc82c81af25f6598a40ec28721e603fc5088d7887c30f84bbb828705ba50c425393a1045e0474b4e80dd103a0dfca62481d848643cc4cf881d04dd4e861f09777050e0b74a1893a12916129c52796df1c5e4b0402997570e1e4b0c4bd9494a58303fcc2e9886949f0a1c879899f0c5b293c137450d8b661daa1f0c2870a1a43cc31692c101de4c641f083a1290249ba960c2870a1a43cc0f08ea531da5302316d2c131520f92286d48b0a1a18b407792c88c5b539c1bf850d28620a1ca76822f184218b4c6754ed9422522c253835f29d23ca47ab92c8a9d336bc5fd433b97be2ff45fd833b17e5539e28682870486129c1c287bf29ce08bc08e80dd17f209bc9b8881d97be2ff440e8bf0a9cf129c5fc826f26e2293aa62c7ab2dbe599a286c50d258252ac752871f056623e2a60c71f11f152aec5e82d6a1cf16cca7a450d870a0cdc87382670a19433ea0490cf1a8d4b0616b948b28620a1c11593192d42260c7b380eb0b5e41c496085df2e9630841a5933d0f252f9693f8be4a94303140668385132a628cb31476b8b2a3e7a3b4c7690ed63ec23b3cfa90ece3eaa989cf9f1c2a11fc7d14c03a626300c3c954958b2a414a8b4d1691cd90e561ca8384a90f4efc2ab53bda8be4ef459e54839b8e550c93f90dca8ef53dc9df541ba90e19129eacc8d0d023242960cf67254516469358590a50f31fc3408c7aa1bf0e8460750c7841e582cba8464d81fe49fc6b6864ca14b4b9caf24fc5aa9a5f2cb064fb5a4fe3d8a5f2caff182e4ad45f246d7981e444436b85e7055a0eea4aac6110e6a6374a2746278c4e10aa481ccef287a240a2d7c0eb2219116e2d78fc508b5029605287930cde3ed231ec95515ce2d1c31e8b449f7b0d0ca0d94629f7751c46764da59f7636942198fbca13718ec39345e58bca17743274f01ade63c04a735061ae620a3281ec2c1056a2704ac1830527a911867af8f5508c23d626dfcae717462eb4b49928716d119366df90610c9a40f2849cd7f2b06179cc7d505b8baa1092810c79307664082481c90319bd18163029092a07308c403280249b7740e46dd905a86771a6419d4df19be2429432690de9bcb426c6f2864d218d46e696087a323715156ae29590a89b305c57f8be51ada49fc95a544b8d2e4b92a1ecc110d0a33baa14d64318454f66b218b42a75730bc31d8c30a13f02941d6909f268d2ddeb0b8b76a73303dc427536f968a130c5a15363875a303a8b4ce79087e354a818c4c318f138beb238e2e9f9b57949e890669e3b59fc9e896cc847740c47e64077847645a403b47c38f863c72859c47921654cf62e087aca56f0a1c995978d1afd43ee0299563050d38be87d986696ef63ecac493928adf3e1495b421d96ee2b9c5d68bab043a2da2053c56f014d289651288b88f7338bca2646018c021ee208fc4a7023e12aa5fbd8ff0a712fb699e81208d3f2fcc5fb8bed0d3e2f7a264cbfd17f613245f850d7a73a0f927e6cb290b32328a189c43b06260c846d384391f9907c660081f121aa435c3b39052a6c32d142d18d08a56f2bc45bf92b717a532e62598cb8896312c4b6053418c765c8a4ddcb43137633e299ed5b902394c464d7948aa60b2ff457d8bf117be09bc34c863b04361bfa980cbad0d022ec2960cb0d186a4c74618421d8d32087218ac2132c2e0c5260dd8170b65304e609858b18354ade34c865ea50f086c8ab51f79eea3ec479e887b1cf547c66c18f74a3db2f4c3408bd6a3bb280c3408a06853f0a7c14e815907c947568ba83472efd2e861e183d5174147062368f74a37755a470851b9943a512c5844ebb88f2118c75d51a78c0a17ec7b944ef803613bca9d4713a3321c4a885c24f265544066a983331b4543ee1e9984097f343cc5084befb0c62a02430cbf317be2fe44308beea1b73e941908f36a187360c7b750b9a95639b284bcd831b2541be91f8576a0bf28745fd5059a8ee0f92473c8e7275533768ef83e4828f16dc0a38cdca08300fc0b05015a7be628264ecb3920a5239e473858319392d669b78b9096af609480a8af68b2b16545ac8b5f0b162d5a81ad8e10b6d0e4e1c992ca9a57629c9b08d2aa063165c2d18b2292d754f44b5826ea02b16645eb50098b665634c414de1a61e3d3a096c12d208d08662fd82188b030c142c04d17a12e378498790c2923f4cf448f44ab9a2e12aa7fad3ed26c5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cac4b9850303ee4afc763923d2cfe3eea281c5032bd6532489885051d8e25c24b9d5773191197e92483bf06be08bc23a8ed907c2537429e40679ac2019413e82cb28ea03341df835f0cbe019c323864906fe1cc439c87e912e616dc58b926b12fe07dc76398a722d6489cc424989b0a2051c639497f815a53244bf95eb2cda262258bc9730b6e0efc253811912fe56dc0fb92bf2f023b1c91e859530a24ef458b8d6292ff28442db97e730a125ce29e853903ee4162033c0650de2197c6b0827d059651d406280cb0566099c1c289950fd25a24033897324d60ef4c1d916b11bd25ce032827d059651d432f80c501961bc41c289950fd2019cb44893f135e576487d89c11ac25e341df835f094e0464a5096632d2a123c8d186bd0a7a4a245088a2b12a51fa606683e48cbf0b440328d610c0a09f41659475019a031406583bf04ce0d7c07f822f08ea35d4323864906fe1cc439c98170b96129c088857f16ee0f9428194c90b6a142429c8bf709ba197c6e08dbd0d263594493897f21ee25ca32fd4c9019a02b431986950f1e0ef40c98a11163a086c3f4865f194d1fa60e387e9107646f26bac0650de203341c28d7507c920663cc938680cf102c1c286eb297a03341f287ad0a225a2440c80672b8d35d623a822f018a032c4ca82cb04fa5a2449f89af138257648d186eb21f53586924806497f303fc55ccf7d1b3601346ba916c8a230b2c066838507ca5a241de893f046a26ba287d0971e0e08fa23dc3e72cb2036404e95ea88eb08bc07884d102490ff63c3925a87c35144b3f890286770cec2618dcb14390cee5848a81185e0cec0a687a708ea50046b0433b9502144461742b99576130c55c4147897e0ff2032c065028e04820f1cc0f31f6068c3aa9093077506a6be09120828f051c066868f04560194143945d024a06a415c859127e63d5c2ea85df056a4efc89f8dc32dfa078a15cc1a900ca051c115812528ba31a49358287019a1a3c0648343207a267c23d8fc5076a501a0d4c06524d6051c1158c69227a517414380cd0d1e0d7c1df81eb05720dfc75283e1227e370c0d48a11028a143c29d89028573051c0f5828700ca08ac935945d18d203341df913d04861a3c1c283e321e60d2cbc787ad05562fe4a6488e705720cea735c3cf079a11b49b74471813a486a220c4ab1f1d051e7358471028e01941438343028a43ccc0b96df290238bc34784411192579429c8ec719dd39ae0a38287028a0d0c03292d908e20d7c8799817290239aca218c832eea448425585391d8e138cc284e6b850e051c8798065302e5204238835f256649bc59c82cf1192617411d95ef193d36de82693c91b6d320e2ea85d9281d11c61f4814700ca099c15992d9050e051487983e5302e520495994432eea12ac23895e51d4111c6890840f0bae14dc83285b2828f051c64180651c5e267c1af828724d611ec1c298172dbe52041dc8e6b08831a3c8eb8041239a03648c7809d21cd051e641899f0582019413392d9018a0a1c9358c69028e1efc12a89af25ea110411d936b1f3d11064cf926b2f1e496c3c383b9167211042389275218511c628f8471245a175cb704147933e0d7c1c298172dbe0ee40a38e6babca0f120a3c3b9167208ec89083c50bae36d482981472071320e1f4806524d60b2c1f2856d29920ef48c687870f1e496c8e690590b2a284464190ba872b0e541f2447b866e099c7968d911cd611ec7b24ea1b04640b26f8c3d3168537961e98b3c982b305c2618c149b9716645854d83a65a008a307c60f004527ce9138c148f6f1dfcab642ab85561edc3c9484f968a33ec4ac8d0888db12f425f8c2e83531a3c07f8dc324fe37940d4846d1be11be622e8f8888e3147c20a406580ca1a3c23886f900c911c6032868f109e01941688023059a0a1ca18948b0c1e3164273837f069611c2273c0230c1e0b344f980151b8a1a24bf283e528c6139a62cc7bf293649ba427c065109e1be43474a4f8cce5b5a427c0650d1e08bc168802328625a74143860f25364a2c118884f1842177c89a484f8462008c30782cd070a43cc12b95eb07c91c661c28a4f109e1c642124a4f870a213c40e906906b923e67078e210d32423434092aa903b0d1440e484f8dd605f440ed09f04251f0e1378bdf17e22ff453b863b0d3242aa34fc69f17e1193638993fa88af1f0cb2e43e18baa184ca63974a8353372c847406587c2046408882870462099c07f806509a203540d4845706fe1eac32680c9272e103c848881d04a261d49b696171d8e35946e38c72903b032420790910366134408c811101fe2ddc40e899f28a2371c84b8d83217120760f5925c8c9b1eac26880d51e0620741f494811d42463c32680411b8d20769af87ab2dbe56c222bc1a900ca0f8408c828704620e14aa882552cc65674c3883850f7e0a1c26880d5094e099c1af80d900822fe4a288dc7260a31ec34291f0835306a403282870e3e0acc26880d511f10e9e165845683530f84066828700ca134406a8231070a43ccaa887bf04aa598c4d781a9034e0f9459c82d5133e4344a8485d72c5501961f0811902220a1c11883a7103a293c1bf9481109e019475280f722ba2a8c71780d90082579c93a8fff24fe418c639484fa9020464088828709a630f480580c922c648d44278c58a2c75b7c8b782b5282a) (ReplayFast.packedGroup 6 0x4cf4460435d8f260d2cad842c7ad3e50c42938043016215dc79282c72a12245c70b84691e610c4e2d1858b16810b1e07f83131af10196163806500cf360c3474065875e0b1c634926b003e0194160803f00ce586448f822b0186079ca2e8f2530ea056489e9583027648fc15a924925721b92033c01f019a0ebc01f8d4b04fa28fc04582b3058e31a41339249070a14241ae86eb0f121e4492d8066875f0ebc34783af058e360a1d7c2c700ca007c1d7961903ce030c11590d9058200fc634945d024a247c89e89c11e4a056409d8fc525ce41bc14382b501aa370c5f88c1306390ebe00f82c700ca00fc0668d4b0566099c14382d5075e0a1c935835f070a1efc48698c3239a12ac06a8fbf1ba24da21d7c08b0a1200fc6a5926b08ea46d492d80d50f0e0ee4a068b390bae23246da84111f9631ea163c0650582007c01f811102324abc727821301865b6a0f1d27f1f4505562368c1480cb007c0f292af03ca58648b38135026e28fc032827d0a21019e9e88fcd2eea12ac816406583ca459cb0c838505a20acc09d8267050e1efc07f91551ba22ae200fc065003e1cc439c84b900ca007c39c873106fe019c13e835f02aa078cacf82be83c7191c92482c703c649ac63483af045659cc89e906707c312acb7e9046875f38bc7b1916b24fd078e25381110232134c99582bf03c6267ca7482b52b0655dc81042c7a492191c11784750b960afc9cb81d522b259fcb7e83e0857f38bc7ae415580ce019400f86490c8e0dfc38f827d06be3f7c16e80cd05aa49243028155057e49ac16390672ce6082c1d783ad27c23b1c29c89891fb616dc4b443af85664cac14a829909562ce435f84e31d3236da163d2191eb90afe92487390e620b041af84d326560b1c24a91b3014a0afa163c4d30232044406682c128f20ebc55794f9206a468429e85950a023b1c4c48fdb106d0556032801f249202b406687390e620dfc32486470e3e019c13e822f08ea605c2e58111058e3f2414a829902aa1e3c60786db20e63612163c7390e622ddc1d682c701490eb639c82c1121a46cc15fd8430cde50320aac2b304ce0a5459c8c0f24ea267c0aa8c7b163631fc63296510f4e1f9a0aacda5135a05549e1401f80ca0afc00f978d2d59007e15f801f00ce0cee1698a4f00450afe00f8121094e019cbbb82dd057e617431642bf80ce007c16e97770242129c1af822f2d3a61743e1410d81e24cac238401f821a15fc032978d2492019c13e826706be0afc1d696ad003e49ac634891f0ad603c495b950d056a417c2718e6b067515ae2558d852f3a419c750401f870a0194bc683ad2d5a0afc086857f081602b4033827d06be129c08881191096134c99592b7056a007c1a2966326ae064caea9859260a383c710986523721a643748d808a1f1e9461a43ad857e0434032924900ce0d7c0668023075a6174a998f27028e326a1d8d77f0b650eb603382c10196528215fc10d00ca5e34924806704fa099c07f822f08ea0afcb568605070a0ec46bf80ef0e3220744cf83ac87635e34b568475215a102c92494752b924c9415a9475070a08bc1af84a70222212c2e083b1003d0eb6a28967f0a1d0afe11780652f1a102c03382c104fa032c01182d5070a0eb49358125222a03b415f940c875b0314065899508ea08bc08883ac821b019c032978d0ad65ab4924827d06be23e4935810d2f1e38bc2b692b7215a26d22b6d26b021a38bc15a856c91f3019c032978d0ad65ab4205827d06be129c088811912e2134c99592b7056a0e14425801f068a4d5c71788f892e3046408880652f1a15acb56840b00ce09f41af8475070a212c4b88d7f103a3f243c797d52a0d25c61af840b2f1a5ab4425838502320444253924928ea0ad400f834526ae4d7c7178d8520962f9200fc99f003e4c12425c1190222129c74692e3268e0ad44cf87c28e3b4e9c7e4456b80ca019c924802305aa0334bc6835f0ad61c7429e985d1a563c9c0a390ba8e3b49ac06582c1045e46d4b658125281a1e1c07683b90b020e122b5c06500ce492401182d501960334062978d08160b0413e811102321c7426987ad265650341c289952a0e598cc4891d5014a5f242ca8a2b0ad63f6c829471d8232044403280672492008c16a80cb018a5e3420582c104fa11d41c28995075b598c38e9891075a26bc37590fb2bb11c76868934730f23f2232fd4511cea3e9419990c28adb14f4a7f43a985ae62a414d82950ada1ab4c64424b85ae522c1f2822b2632260c83885af2365019e0328067291650c41df835f04964b241f4820b01da03c40f78bed1b0a16ac90483e0849701940338db329160b5c125822b2632260c7b380eb0b5e0ac48388d368497019403381211b660b5cbe784a7291609f4319835f07ca62a41d48295053a197c1c286eb271e0d7432586fb0c161c74aea8a1104de212c125471d85ae5a7cabf465f80ca04846d9827d0c8e1cc48d98edd222e1ab436d969f2b1a1af4281c5951c2d115eb42871d08ad0aae06189952be1019e033806504fa0f8c1f480c901860aac1bf86f12f1a2654964968901de5bda155c06707d208ac032924904fa537429e83e30346197c1df835f070a191c32487310e7225c4634945d2ce644f4155971720ce12ac281983b1f7525c61f480c304564924a6e853d07c6068c1df84a709a6)) (q (ReplayFast.packedGroup 6 0x1f4087811507fb26bc99b8c60821b45c4bc680db010a09fc03e828104ce5ab41fe810d05be4cac0778fc91bc612acaf18f791f263bac7a48f6b1f2a02d401b8329223a2392086c3fd2f1a5ab48b880db010a09fc23684e709565a1c8b7810d1c99139eb8e943488db0ff406d81551f1d0ff6bc696ad22e2138a06dc0db2f1a5fa41fe446998c2440a1fec3fd09ce036e1fe9171010a0a0432480db046611a43338d2311ba4e6a234c4d1022e55fa06dc0850c92191c1fe84d122e2045c253828104fe51d4234846d2c9a1eac3198445230e21f406d974f232614441b48a8314ea143c53d4511981630145f0850f8ab6464498b446d8d1e3ca2234c08507fa045c16b864927be45c4b2643fdb02e0ff4bff917108da5e349df84692d5a3932234d7e905ad0ff6c0b83fd010a45c4062809f05025e34b568469150a235a1fec08507fa264cc0b86f087fb02141fe807f070603621fec10f045e143c23682d5019a0f941fe8a5a8a1f1444bf4446d8a1e11b43038fd483f707ec7e4446db02e11b2288d8172f19143ec0b86530de2140c140827f00365e3411791c505624a94a6f446da2e211b4992450380fe27044c9809d2ffd13c61408f4a88d3194cbc684e709e20acc8b8807f07060364932809d08d113c6159822f2ffe4714aa68f2889cf045c8b8855708db194c378978d08da138e08b953088db4efc03e97ff1d4e08bc140827f266e31847fe4469a5fe59f222bc6231fad0f8639c8652878b16942758ff70b961e34a9343b1806208f203dc02b00f50eb619193308753256c4f74395ae3e62ba1a5c31316910cee79d82771b190b1e7628d9882af55848f841378c7e3502032ca9718f231fc63b882718e9007e0328121003e04dc0328157049703343474157807e35546c180d880cb019400f81370496055c16082c706761a3a163c11102324abc0e691332d760a1a0abc01f00ca04dc0ab824b8c921cc439c93f12d7e008c3464157803e04dc0e8868f00ca0dfc166943129160a1c62c84e6826f01941bf801f026e1924398841102ae04849358c69302e00fc12582c1058e08aca2e8dc5019a030c092913d284a3c947e284ab056a3efc34f42c7807e1924323827d1aaa022c51f80d91a960b541a583ac8497048401f981703ca45943a28d550116036447682cb20b1055e00f8065026e192439c87310c8e09f41bf8267094e092c1ca943129165ddc16e82bf04564c646e28bed2d3a44f407581572e2e1a7c163960d2fe20bbc98a9110872b0b04208860501fe00fc0888119255e033406181e7039a598c89995dd0d26410499591b10a1246ec36b909308ae439492194611369092e032801f03a2092c11581e9272a2fb2125c3e900ca007c045813703a21cc46aa873904fa0b5cc6495d10cd63b7432391170f1e50c4324824b075262a4b4f86db201213c428141d183ca4aba09bc1d102420ec41ca81370456074400f80cd039a31a489e980d2bca0f821d8c13703a2007c0f28120872b07440908065026e0744115837f28ba16442ea913e826f0744032801f08d2048409b803f1a9602b4c0b814906be0e542bf83b12bca2ce45ff83c511921ea455d891116890e5604588ed22cd04de1bf8d55007e03648b381371a960e52234c1d1024201940e8801f0116605c29696df0a4e010c0ae81370af216546a58d5506fe03641ca83b919390e56165839483a3007c032837f08d211b4271822b2d3a143c28886d52eca5a7c9cb87fb231208ac65087ab2dbe4e5439d81d10e164444bf883b90f720aeca3045118a1e138c234801f016208aca1881f28a1f11a4032801f03d24e5411584e317d9143603c889d1b1513d66178be9024e5fba271c4690456007c01f81111c9e030c0f291330582009425cd0ef050d11b6234822b019a2fb423480cd05ba11a4032801f03d24e52234c06506fe007c234846d09725b7c71784e32bce3ed2271c2c1147e022c07f8527008614b4890815d1a96502c2ea98090b2a10ac18e8dba897311a41f4446da55e022c117969f0f565d94aee83e91c5e14b42d28ca10f7111a600f92af05ba007c957828700ca0acc00f8a3f06fe099ca5593f304ca17542088dc717f10d2e0778fc909ea3fba187c78921510a7e3d0850e83e308a41108a9e80cb007c03281f127e20a7c01191872c990b1e9998c92853f007c0f8806527e254c20f8c06502420a7c34782c703e2019400f86d501150b1e00f81f12dde019414f969f050e0354a4141f1858e0c3c160829f00ca007cbbb8b9f050e43cc0f8834a875f19bc156434b858e0c3c14f806506be129cc2c8e2f1b8e5d5c3dc41f18a5a324c0f842c7861e019414f801f2eee08bcb4e969f0582129c5cf828701aa0b1c6e3944c858f28fc6aa94312d3e149c296923f1c5e0b1a187c065291650c400f828704620c3c6e2834b26310c3e1f4829f803e0c3c14f435da74a0b4a14fc06505ba007c14f96ef011601941ef898329220b5ca0488c0853f007c03294312916574414f8dc52bbe0d2e0758158853f019416b828706ba007c3d6829f0a4616cc1c283e51a9e0d2ca3d9174853f0d7400f806505ae57441d78613003e28fc143806528620e1414f82570be2462c28643af8a4e435c286435d803e0194a18948b045e084c07595d101da0564813969f077e0a1c16b85af28ca035489b82c706ba) (q (ReplayFast.packedGroup 6 0x5dbc23247e185822e7a3e1c0db2bbd1eb6025826b00f5119e7558ebb1d52119c7514785870a2c9c1c5476d850a02123aac2c130de441a3a2c267010a367a031c21100c51cee9c684d88ac309bc53b8bfd17e22f7c2b08a088e3337944814709803e38ec1c546e9835e532497d82128dcb5cb4b3146d78342021236aca851e951b2e3a0950a8d7f17642ea8de728c51aee14682748d3f07d480783a88d1b07dc9ce933a8cdf0fec6b54631899a15aa316c84107e105feba7817e8c43079cb0a45ef9bd64824bb245c98ad24c322c8c4d50b910ea61d48a4a8acb4d0449a44e789b63e3a1d4c3a909cd13f61bb83f48753164457c8565160a05bc1d489ef09fa2bfc03893450fc21f342f7460582de4d122f7c4c11089178e110870106f651121d4cb0b15fe0ea42b28b0502de2beca3e83711cc1158606f86991c8d0ea62c88af90aca2c140b783a916161584586863b0f3e178c58084d12eea105c1bd88ba8bc7544425988650bc5158658587ab24ba540c58785a516021a044e38b06872f1344bba419d86f61e7c380869901be087c0b7965b0caa20f442088390fbe21cc102888d031e4e2404a8561025e0e5c035806d0339164627e8565160a2bfc2c889ef02de4d143ef883d126a2c2a2c8c2210aca2c14585859115c60ddc4d3883d0fbe2bfc2d7c16f2d1d16461108565160a05bc1d48fc9049e2bfc1218afd2a6a1c249c5882b10ee1f8ca46818f160201a423a456595fe159458685af13de2c2c6ae8b01044216441af97b72a6916be0388b0b099a1e9c2d78af90d32037c3a5810b04860d7ca7995348b5f159458680ff00e216bcab280891b3516be58587a725ee2bf22b2c56515fd164658785738d2e12b48fe45658aca2c2c31d856d86f64dca2b5c21f00e21e8c1bd972b02150ea658583a9161a2bfc31d856b0d2a292c110837b0dfd15ae2b28afe87532bfc1d48565897e2c2a288c0e122a610643e443a995fe144458183a9241214b62038f6e8a230ea43198b0b0aca2c243c585112a0649742968b008a231444b84835f075218cc5258b0b0d2a27bc10f86fe8a230ea430f863314962c2c2b28b090f161a5449186dd1d861a8c57d8b0f16021e642b686bb24ba22bc4f7884306e225821d4cb0b0aca2c2457f878b0f22144435183a9160114462b586a716022c2c2b28b0915fe1e2c3c883a98e861cec1af86dd0a222c3c2b6925d075115b62d2876d160d14462888a4a8ad7292c3c5879112461cec76185108acb16e42738a4a8a5b16945878565160d1446a3e850f811639d2273cb0909ce36bc27ec37115f513ee042827489cf130c58544c987be4a8a23dc07d010911b6042812088b70214092444d8222393cb314443801e00840b04441ad4e008a217cf2931da325c18643fd899253a21d3c65d0525043653b8b6517e22f7c5fe889517f5036e042807f021a192489080da861758fc2ad42db8ab6497c93640db810a043432480db27be138c16d40db85b6045c2ab830b010a036c16d84d3022e0434324807d00fe5f34b14868f0ee20b4cbbe8e3330fe2214c4d430b810a01fc03e827f021a191c32482db01b6134c1858117074e155a185c45728f608cc3b88ef7015219c49078b5d1a8e00946918755061613f21d3d7e51e1d0d6e836836906b632ec655435ba0da0da46618cb9195d0b6e16d80db08810b8e1d383e885b7021408686490c8e036c13f807d00fe0a0499580f106b604541fe872d05b6006c01094fd26da54ecbbe98b50946179c36586cf05c606848f9890d11ba249490e9783085e0ad42bf8aa72dfa27ca171c02101e262d436585e711ba3c0c77a83a705a90b6e08683fd06b6045404286490c8e036c03e807f05b6264c75393f9135e61d404d975d013a113431889850f1e477c76186cf0cf22ce423d846085b70d6c1608745021a021417182c1046a17ac1ad80f101b60a0416d91f303d65ab4221966d07de3a1c4a14443954e3fea16dc085021a0b8c11a80db0502110c16d963288870b041df897712f24c7449343fd810a0a04086864706b60ff422d807f00fa045422180250bd61924b8498452eea4734bbe982108da26142b9918c88db0b042f785eb0466154c10683bd08da07ac88c8e8e88db0f94160445b846a264c221d7092eb90ff604280f100fa0d6c08a801b26da043403f864900420ff4bba98072ef90ff63c88ce531810d6e0788085021a0a049319581024608ac1ad83fd2e120214086835b0042006c06d97752efa602422184fb300d110e8e680f1024608ac76e844908b50ff601086490e5a1ccc1fe91cd0d9253dc76e43fd80424f04557435b810a0d6c4c983fd1c250a6e16b8fdf05360f921fec44d2fd10d6ebe68e12821b5e34bf483fd010a09fc06d835b09a64cac08d8113022e0434378840b00fa01fc14082d7088612440548d47004a4c8431090ce88873d44705846b1e8d0ff6042835b0236044c08b810d22e21bc403e807f1ace0b5c2ab80a91a8e0094630899526410d6ebc697e906b613c4042435b821a036c042827f00fe0a0431983fd01e25dbc22195f309461e4434a846d19ce0d6c04f958088db331466387851101110e08683fd2ede021413f932b01b60a043198069082e399caea8cb3198a110c66343fd821a45c4378808504fe0a04042807d08da0b5c087811507fa0b5a236d585010a) (ReplayFast.packedGroup 6 0x419c90c405fa16259c2025c04b05665a1c84580ef021e632c02f82830142007c2f3924680bf0accb43908b0096632c1088f5704fa017cbdc978c80bf03bc1599687211603ac7ab916f055203b408882a700824c92025c2b32d0e422c2ef810f01e2012c02f967a809708fc077810f05665a1c8b78111009636846cb845d1b2908fe2ff85fb1f59012e0889687009608fc21f8f92847f03bc15980eb0552043c08880ff058610b47ad83a1047e3ccc775966b144a0c7c48c8f6b1ce60794bf5442d805603fc358942f01de0acc8b7823f08ba3ba211fd08b0bbe03bc105820f0b26249c4c29418809703ac077810f01da0accb43848b2116177c15480f10222082c7d68f9105863d841d0823f009a012c7bf8ef1085a164c94a9419124d122e1338d492cf108fe79d80ff047e11bc7f283211ee6079404585311f5d10fe159968701de45bc088932500823e8c15980ef22de03ac161847308ba03647c481eb1eb10fde6529126875b186433742e5809600b42fc8619087e506a0e0c7a730d106ee06d80eb010a03944c9412b83763a7c70181c11da9038e29886f48093270c24540358bfa1b0c0148601113e59a43b1875f108e212443d89c9042e20841d6819506021b0c095851d006a0fdc071839f0cba1fc402488c70c2a52ba024c04901261eba071c70302da04ac01a83f7106220cc4178829117e08144488b9d2a02038c30a86af0cb20b9435041bb949e06fc0dd8e5c949f38dc0de905c949741f45d84a3d9ae64142463c7c1118e5402300c6011c89143621c804d0a1928de078822f08b528ae1fc8e08944b00b421f8685285d0ba634c82e8882b566428f841500160034bf64a0983ce494c765467da4a643a2002d143000a4e7a03bd8070cf90006000807693e7045c43ec87d267127be9b293668b270abc92244fd844213f2277c00d09dd0ebe1d78c8e8447164c11140638f22018a4e3c37f010926e6176988081eb03d4b9241ab83564f2a4dac1431bb52616610828c92ff002c785496fa2fa392a1acd57906b119a6334911692d700fc52b4443888653ba494d7cd1d012486752828c92273614a8948e184562a8a447c77b1479141e16085068e3744fc44743b785820eda36bc6091ded10765c28f8c80a3014420e4667845e1694b8545bb85ba050c169454d834250c2204c22f00461024220801e88131eac29585ca859f1eac3a194ad2da9088e11185ba82871a3cc6c86670d125fa430786cb31b210240a186670d12183cbf487411b3e0a341679613045e0474b6b97e52d3a0b3411986750a9a43fc5cf8985241a381c80b8ad48a9b1d0470388771e81102606d868f2d4e25fc011808500fa050c16682cf045e6364333823310ea5f9420481130a9a1b5cc2585ab2945153606d8741010a01fc2a68295125224822a6c0db0e8201f403f823322be09941098e57069e244a204c08500fa01fc117925b238a048cac0878904ca03ac4b7960e857b007c1c04143b1b2050c20480db2d4e1a3c1668d8312fe1d0443a94df01b61d044b580db010a4b643a287e32a5a0164159854d27ca45548a782bd21d9153696d90c48813050c34782cf0241050ec6c86670d1e1a24bf4860f0286249c28d414388121a3c16686670d12183cc6c97e90e825b5cbf28233010a01fc03e811b022625fc26989b50ee2014c0a1854d0f1a1c6cc3f93f311c21b5c63689219672248449c44098cce1a3cb6b82cf081126d6269811b00fa01fc11980a924b22654a6f4143823601fc1198053136a61fcad9855322be050c6af49b584661a4c0be829727e526b69088c7890ef21dc5cb83cf15ed267e3078688931337ec6d48e2903763a5a4c2d2670b4e39fc8c4497f80461db2330c6610d590e2660f838892973554792489d9af6008a25dc509319912deb3c828716d10d364a584b70b2616241a68d13097634d2282d3e70ace179c20d850521324db23fcd18b1c211f1601e889c8f3f10e4321c277009a00ac03d823d22da4c3c44a821f0fee1e7ca1097588abf46cc13a424d84ce021203cc2710c32012c0158c7d0fee447412687f90f6a1ffc3e285fb087e157c03c86430f5a1e7c4dc47b3809a1ecc20f497d92fa168c2cb8b4292fb634c68243c187822a523b4d61f27de015402b950c8ecb1d945b84767aaea5aa432547658eca1da43b349798b2e28da4bbc4791ea925ce39b838492e309c48958ddc92d3587c4b0c0590ed91a463c587910d21172611785c924b90abe077845a83db3a3415781ec8a3339d428c8f9e928730344a18c01078631ba4a1c3d528c1160e2c1858b17ad0bbe2bf83ff1799028605082ef075e46ca24ec49d05de127a46ccf23302a36ac46c8efc924f007c1464925803e0e2a31bc2c126fa4c52136c26d0c6d248e1189617124647449a3491f9c4a247a491c2312c2e0d3cbfc8024923f404c6a28e2691f323e4aa48ae491f30534acb48ed842e4ff2472cba116cd235e27585a52739215e42b920491771d14312879a913f147476b468b8c1a5ba4ab8906b0d15227602d808284ff09fc04248958bf609dc6a184391be922062fd82770872013403d487d947e01540048e4f03b245ca43bc3d707a22b92432c815106a0f72425cfad1b4228947c0483792fa24d2415c0cd0241209e3fd9212903b227c1b98371151d1f9e56790a706f609ba3f1c4a70956)))) (q (q (ReplayFast.packedGroup 6 0x129c15082a3849e5c443f342a1ac862b8a07bcc0706d229f2079c0f701e60f8a0f6c741065503de079822b01de29d407b8fc905e21a940f640f7845603bc53a80f3034e093c1288c0f05420a8c98c801f11c24b9c18d80f7153631cc14c9664854708ac0d0811729450a8611580ef049e303c1298a7528ba4c9c92880db1be64d4c811831b18e503ce11581a701de068c1848253049e094415080f314ea446c91b802513521a3cb0b843121f2487c1db86370f1a17c420780f70be60a8ca2e80db0c250a8e07f8117003e0c3c39f893885430c24128824f045603bc9ab8a7505424c6406181eb12662384c3a868f14b64fec9b682a31c82115400f824f04a6069c07f901101ee0a942f985d9061e3fe46e38aa6861f090c1338edd1aca2bf2152c5f10db60c3c146870b2e1d0a8611580ef14ea13fc15280c305424714a1d897f246a113c2d384d289ff08ac0778a7509fe0c246f980db049e094c12181a71326585c9b6843124de050c9a182a30c2617c436d8e690e162bf227fc07f081d10c6ada8b2c861308ac0778fc905e21e443c582a105c6036c57f949b0e7a254a171c01f0505069e0d383cd07aa32420d3cc2907a22fd2017cacf02e600bc1df83bb146603bc1158983019a1534a51402f959e03bc0b98309005e093c0d3822b13061ebc066854d23e64b8403f8df304261d042538df301de303c53a979308262374b1d82d70d2626e407b843115f60b8a218caa7053210c454d42e3a00a3eea14cc37106d2316a0d3cacf005e094418480ef02e6069c06d807f1be60a640a194b505e90a6606d80ef2c76009417183e525620a5414c811516590b8e06d808b1d362034464968c85334ac414a86a5204a237416b41a7959e00bc18480ef02e6069c13e84ff053216ec1f2970925610a6627f80ef0c920a6413e8251135e02b404582e3077661cc6468819153513fe07786490532179c128897109fe26bc17198f689ff50c466e85ba834f00bc1848acf02e6249c0d394310b760f9414a91df288e0b5a0d3c927051a5e4c39a872f0dba0944127871f019626bc46e97d9034e0a544dc82cb0f26579c3a38c73156e517c5178cf2834f032c06282b301de48d417a842705aa42b466c83e5165a069c27f822f02323f8cc5384ab1a2d00be1848acf02e600bc3548fc9050e1c0c1bf82a905791aa607782f1052a050c99586a907ca1c74255880d314e4122354c575132601fc03e80ef05e23f243c7932b0b6e08bc89b936d31ea16d2017cacf01de0bc40668983045605cc2ba899302523f2403e807f19ca29d499586a926a61ebc0d981430566099c89b92512d1637f40c88dd5063e1fdc017911d016a387c7e8847d1f8d0c2656780ef02e61f9c184822b0ec603342a691f314ea0a5cb5084a70afe545c381824316022be2184cacf16060c2257ccaf915952c0e127838512a71f9c7a5430982e62b3c5828fc90f2215d41c286a926562c0c3f38309160e479c03f84ab26a63364a38895315962d44694890f1a3d2c1e3048a4e86133f243c8857501de0a64aba91e700fe264c184959a960b1c0c5674b0381162c0637a8b01070a03bc11787e70e06090c1288afd05fa63ecb0b97e52c7626bc4c990268e0703bc7e4870305e12c0611780ef052e093c7e485750f221aa457f87bf2f22007a57fc07d00fe60b257eca9b04de123462d4afbac265ce48814af9997a12346944ae3b1322b2a567cacf15ab30ec1e88c54959f2a2c1108c5124e621044438acf189e45ec62a4acf951608846289273107e22845678be7188a12fc56a964b0d2e312c268961325063d6a56acc510d023152567cab9159e2b546278a8b044231443d591572a06312a56ad50f18a12b3e1e68c3a9573314c6288c450c762a2c2b68c45154712fc6284a958d0a623a40ccb1f1922319c9ea8818951f1e649c24a75b17e00ec01f811c94af32346ab8d2c949f036c00f8652944b03bc06a84271f92378c14a90732ca92726174919f038119ee90395b10be226cc33942fd8cf60c8417e49c3a636020a48cc343257d145630185148ec3133cb2146c9a69613aca6b4355851a182487589190c1208cc37a96ab0e66191c76e86c90d9e5c4c6bf940d2d6a2434165977f040e08340d1828306aa4fcc13280090b62540cc4f45b18ec216c482990831bd24274219921892e30bb478249198c125ecc32746d1a40256243684431862e0c9c7458e8308623a122dec5bd1cde39e46a9823f0c85231e10f92ec913f403c15d83a8854f0a9c983487b963221ea30acd5d0c292246110932290f750fc1d448579ec62126706847d1ea9211e4d9926e906357946f69066905f175c30398bb2eed1f0eafc80848f5f03bc3e14575801615d23b1c77b01de577c950807f034211041c2987f2c7626523afc37b2c051c0e35594652e26036c14243bb81de1dec1dd429781de1dec96b824f266e0a5c7e489932e251abeb0f82d28d431d0c32493b68aeb006c2ba43a387463b8a34fc35f0e7d1a2e387934a8cb3044c1c14305801a0c1442d461586fe5eda300d7770d3d17fe24794588bfb008c34545f9841e124c660449da69e45bc24e451d80a6602481c448b8c1637b221fc0db02410eee14a82f505e209443c7931f2da60eea1bac37521f910b610f925726890ed614a83b5041e215a161c61912e10aa639b95e28143) (ReplayFast.packedGroup 6 0x14d6c27846f2351140e7368e7108c639ea25ccf2510b50cc68768a1081fb0cc473a40a38972479caa88213014603f2175c2eb1d8113fe50883431cd111861b88dae887f36bc4a74431a6da3b1a091c12301e212aa1f8c3f11a0a2d0c2d08cec87e3631c93c8cf286b70d6c4df43ed8c12513a1f5d6c3207d0f0ebe6887513961824a1b83c30be10f161e287890f0e1b221c6c48f00b60e321e7c5a7034a08b40f743c38cc645021dbc2c51a850ade3d582b6871b134c09885c11d650d6e859880b210d0d06b21812685a3524c5fe8687194d05061bb8abe8143036cb4e972080c3036c6bd802305060b4406280cd01964ecc0a08143207e1894a1b86072c5249bc13293df00c202849358c3d06821eacc1c8b38814335ecb3180a11c91050631294370582008c0a180db0c0e4b7c483899504aa1c444e585f12f720094b5f91410cca160487681412c721eac8aa8cc10b610d067f880db20962a9a195d4fd164e26ba18dc94308c10c3e68792f31a490c0e49a95931d610bb61129298854b329c6218655143d0a8e3c3921c85432fd46488c89190e32020fdcc911912285c9ea935883db167487041079516041c1b88c3a820f00bc5078a8b043e2ae456a83ed108220ec3e7889703da1eac62280711546041c05d81fb1629094e26e856283f758c462a8c4d1df231420f6cc4f005e283c56a876118a1072e8a4810a834f374c6c2402f834e00bc5458c5106ee269c3d3883d108220fc45f8887114230ec622807525de5b9c6278c4b1aba533c6298333213505de0bb89ae81ef111435e402f81ee03bc01780852bbe069c0f691b508ea409c25380ad03f62b345a98d2f039632320fdcfdb03f62b4434083b683f71e9c7ed837709fa20fc450825303f60a842d18d1085431a5cb73945f25c9094e59e96e7169507ee11087a7122232442b98c8083db03dc077802f010a577c04581a70b6e629c0f681fb1cee08de565978916a107b65668b531a5e349c6468377209e1e7448884a703d907eec5381fb15a229541eb931c83f7069c1bb8a1c834f03dc0178b7b177e29a407787a7010a577c57581a7177a409c0568bc30b4624445c541a781de0214aef81a715d629a41108bbf0f4e130c2cc97551116210c1f883711715069e57583cf171503de01780f7034e07ec11b83cd171508de5de8a6904422efc3d392731082221c26185be83f700bc0d38a6904422efc3d380f7045e2e940fd883b107e225c4508bc307aa08dc25f868327223ad478087810f56407c3b94237977e129c2688eb50d2e2eca0fdcfdd178507b6056846c8097012c09241a7834e07b45668d2719de0ddc25e8dae83db069c0fd81ed06de0ddc54d41fb8452088456541ed834e07b429a8cec83db593c4208887034e03dc97782371915069e07b802f034e2a2c6288c4504420ddc042964f08ea20fc62588a12dcd069e0d38e5306ee2b3455b81ed03f620fc4508d5d04a507ee7ee8ad083db0ddc5668e530f560fac10d8a5515a24d9425f96d1114e225c77c96311591069e0d381ed03f6088412988af10861ddc56841fb8f4e593c41f88a103f6593c41f88a10c7e2a52129cab72dce2b020fdccdf0d2e50f425686b883db2b34677822103f620f43ef81ed0b5e34820f6c1a703da2b3411081fb107a1f7c67780751122466465f41ed81de07b20fdcfdd1a5d07b606a822f010a09d41c0817d0dd6451c36c8212834f134411782ae81ef00bc6128b6b14fa1e9c27e8841107e221c4508c112dce18fc9778c1d1846357461380b5897e15b2017c173159e00bc07b80b48253238498c40f7825203dc0d38f4b03da07ec7e495e3050d07ee13e977b2d9907b639b967b2d9a109c143825305da25520d3c12901ee1b746778ab71822269c41e883b1052225c0d38cad02da07b41c2873718e60f34143824306821dfc97e8cf283db03dc0778cef156e269c41e8829034e32b40b6974d182207ec677926f028607b20fdcc1119de1e2cb6e81ed9d7a3d420d3cc11221631cc1e689028253104c03e80db01ee03bc0948df31f920bc46f18143034e49ec1df8c1107a60f0c3fe8b3d1996030c72841a781de37cc03e8de32656240c20980db24f504a67a580f786be0a64127870281e7036ca9640b5805e2b3c0b981a701ee07ec05a843f01e60d7c15181ec81e703bc079932b05e212ac0a19435285103ce21f81211be63d247a784ab246a050c9bb8f510d62309205ac173159e00bc05a81a701e603dc0fd8129049e007c15280d505423d246c78f45086e5a0a150c35b05410a9691a8143053244bc8eb8ffc8253007c38140b582e62b3c01781fb01ee03cc077826700fa01fc08a91ad054a4cac6f192e3291e12ac672838d13263bac7ca8f331ef239cc09483230606201405a42a5822a0c3c07780f300fe46b40fd80f7034e37cc15289932c2e0a6417e8c8b191a5cbc63942a581b6457497386ab204a4cbc255832b1f7507ee07b80f3034e46d415281fb1be661b2187c0ef049e3f24a47879115fd0a9607980f706be46d403f80db01de5ffc781918f0a06409496b832a81ef03cc0d384a7054a1344187831b16c603dc34283b704420da48ab8cb6876f2954a258ac085330a64554836115350c6e1af82a2861f0a9426881a701de3d2c00f80db24a25384184d27b12050a960d382a5003e37cc88242a59e96)) (q (ReplayFast.packedGroup 6 0x178430f9733169e1bcc52784db2242002c09482ad05ae607cb8785c1051e3864208835f14220a942d18f9e89d7192c2ef83cf251611541078766855b49243058411081a448407e864b0bc2187c00085df2e662d3c3798a4f09b604a400582ad09d63ca4508856089d752f4ad2412981fa182c92480010c9617843798a4f09b6104416e871b1c5e3d8cc2e82d081fb04a439b860b081a4f1407e801f09b64e5c15fc3e9057d03f6305903302521cdc0009121001a002c20693c508224924b6298cb0abe2d3c15684eb0c02147c07e44eb9e521cdc38f85091b9a087224bd74313ed04a615987370e3e0004305840d0a124484005841124920b7416b812923661ab426d93970e8e0872094c78f303e40cc5a740019b6600043058411025210343788ed32242003cbf289cb0a12009c00696d72f4a1a3cbc687f505661c7c9cd87110622263474441298c16103420880012242003cbf28009278a492431193d11b0a125c32585f10e1e5afc3d5868f09b6522c2dd81292696154c27585951d99180e30593c52dfd0006000860b22425f9420686f10a1200349e292492dae36ccbd2868f10ea5e34159871f0c064e6c38883111b4e26446f74603a78a4484007840d09b6134ca4594312a463a442ca85b31bd113a60c290188003180c305840d0de214248908009278a10444b8833312fe13a43ff87d9210a5b5c6d993a50d1e5e34331828305663f6400080ff133b136c26a939b0f5648d438895b092ff099c135895d1ddd180e30189718de23e9240cc4c1097e29122c1c58310322f424b0d8770f250d2ec0d8bd70b3a2ef2189c3130b1a0d2a189c31319fd2556115917892a7007c1444939a78a17549f24577a73a50248638576921757640bac1752621232e3a08e2f1c7a232a47ac6070519034e02080d701a635ec7ef44af9db62b1425789e691c34d3c83d48db80a60a0a46cc62b164d0e7e0ca820510660e7a457caa10d022a92444ca730d0229ba0bdc5530a9e05ec6c24805a332451c95d962311ea242cbe14717807a258404146f1afca0f0a366c57530151a7e3478fb48c9f1b0c01b915a85530b447d1426184c20aa45294389871254e21bcc37906f629ca283c22b24fa0b04c3a81f502b6141a31bc16f043e01c428845b187ae604a288c4b50a2112563298fac86ab11d45a64315828649ba154c14f02a62a5a130c14f02a22c6a10ed3d31ce9078e46d96ae83570834adb831527d5043615481110d5a198430f80db09a6125413096752cfe0434aef81e2821b1984154810d09a61aac13084950d5a4abc0d580db2cfe5a0410e41ab8cc2134c24a81ab0d5a036c159863684c304340d58952821b0aa42d8835503560464330861f01b6134c355864f2aee043400f8f4a821b0984a6a8009292e436415a985d0219193e154949903561ab406d82b3019a4abc31bd67f2f7d16c630f967500c21a421aac1ab0f221e2c34f86ad0c3e50dc154937b2ee50aa635686610c3e0d54a1b94bb055257221aac0db03561ab4330861f2e12007cb3a84d3055312442ab41ab8cc206ac35184d28357036c3c7878b0c9e578c91486090cc2187c3c88ec30be21b34154831b035622bc33c431b811608ac53a42a981e203bc4ce41ab8c3e036c3c7878b0c9e578c91486090be21b3c76182a90d5a19840d5937b02220d542d895df243a47ac18d45b1abc6036c3c7878b0c9e48a430f86610d5a0aa47618283293259fc40241ab8be21b343678ec30f161e3ca18948b2d4215e438b86370b620fa41f281ab23be399498588c08d5b198406d95e12d8a1ab415492292d8a134c35188d88d5b036cb6295e10f161e44470466181b608bc4448661045e134430f878b0d5a24e406689030de203544a99455144a172a4a9c0db05c5240e03096748de3198449c80c501960444356822f09a2187c3c880db12aa5c2437886530816572466c828305be09444a991331205255633089390222134406686ad045e036c00f8a4f0bca386ca2a817705be254c899916692a708bc4a7802f2fc662ba4a7c5092d9124e6356822f09a21e2c3c880db2d3a5154ae488e1803e1cfa356c0db0cc2578c154878f0f16193cac5861f09a208bc2e588e10c1258a435681110656241eb3f8aa71e951ab630f80db0d59240e4d786adad3a57343564177ae2e522c0bd817691c31e2c21484252caa005429092bb30052226af096c511121cdc00f46618d22134430f80db0cc24924ad397728cc308bc268878b0f22047470a80ef28ee19847c3846b1f45236630f878b0f2257843509208915f12442694889ae1647d4b84485b80265212334c5570cd2384a40cc59717951b669f680570db12036bcc86cd2a39202e5c383d1176120161f88f9e8ffb1e8c17645198a323dba3f3d59b07011e363c6870f0c4d13ae2758549010e16ca3d7c05509491dde16e86008ee761743a38a108ec30fa4300474787ca62a41f4473da31a0d6a38ed13705aa5342015c02b1ab51c0e7179355128503468a680392c3e034444491728db30154af846c9846a61fc089811b18da4d1a24cd0f309310d1e1a3835105051ae608b8f8e8d5335bc46c46a586fe0a0a327c6092306193a349c3cd066918de24a84248b7f0b7c0b989b28b330c947a64581850a0a3402c95b08ac73ca40f282b48a9b5e740f293708a6b14d47c991c11f51) (q (ReplayFast.packedGroup 6 0x19640ae831b24a20f3c69f83bf03ea4b240dd837f02fa1bd41ce85011d8e06f20ddd2510636584c00c868f01b60e140dd97b30e5e4d4c40691d3037a5eb493d927e837b49441af80db061106ee00c838524a20c6cb09822f010a01f406d976527f614045088ec705410576042807d0b56141c9cb8659003237cc117838507c6468c2e58787243a2a74c504019803206ecb09808501b603940ae81a10d1e01fcabf840f272e4a2c7a5854d150906ee17c815d8032021403f937507d238bc042807f045e00640ae8e9b0d1e06ec0de415d9a9644e40ae8135041e03bc7e241bdaeee0ea20ddc1490032584c89b83e91c5e1a3c042807f035a05343dc89ef2242184483141ad85a23d8a00cc08501b60394117868f00fa01fc151961303e638bc1f482bb07520064106820f245606b49188e9b025605341689587208904ae5418a7f14f500660f982a30d1e0fa415d8e2f0d3e584c04280db01ca01fc09581bb131e3a74bff8e9b0e56227c1c685a500325a6c227412b83e60fa434780db003604ac1a98357022616940458296825707cc151868f07d20aec1d48e2f045e5e3c0898ead1d3604ac4c481bd06320b421abc2a32c26114434781f307d20aec1a9811318362a1448f435383e60fa4717869f0546584c11780db010a01fc1098dbd073200620f9c2a32c26021406d80e5045e1a3c03e807f03420e0c089987f03e60f8c1ab831b24a225541e785c106a63a748018a5b23c611a21a9c38d073e05c41a9864c86af08bc151808501b603940d08383022607cc1f196130d1e01f403f85ab25160d5c74e839f074a0f14a0585270d390f16347808500fe113cb4d869c873f0f8cb75921c83e7528c2d581f286af16ac99a42a3810a036c072822f00fa045c0878357073e16acc3a85cd0a0e585c151439f822e0d5cc0b822f01b6021403f8e2f07d2586406c96c70136251434f839f204658bc2a49159247614e21cfc3e90733448430888ca86af043c08b80db0d1e0c6c17c83e9052d0be608b8382852f38bc74d88c92d6d08564c9810f2c2d06f608981170236585c7e181bd1c39081689d8f4a833716fc17a41738346250a09ecb391f810416a0c844e81fb31841c28e23234a3fe2079c5a5078902e65208c95049e2a84110816f01e62c9409e8a1b01722ff499580fd25ae3214147829501c231ac59a8195073e08143bc862c817303cc5928aa114823254127833704ce0f4c05c826f28da1c042f18307302624242fb88031dfd02e60798b25027a286c05c8aa114823254388810525e1058ea97957c820b1aac642810518f504f60798b25049e25d496b80a10f222ff41ab83d30fb63d72079c24f05be05cc09e80ef12ea1e44a3f8dcf1d6e03cca45413d9542290464a8a1b03362ff409e8c7b02de01c44c383d5194d04f60cd8bfd1436290464a8aa102de0884127946d04de329c38881630e4a1e747ee813d108231ec44380710996144464f8c850f561aac17c974f18061d6c8a2419b81fa2a841108a41192a028496b8ca714360a5463583c7237a20f43ef860518f503f650d910b190a038411292d7052a31ac5208c95051e093c2ba8215194e0f1ca3680fd04de066c388816319324bc4876878f3016196a10aca1b22163214070822525ae0a546358a41192a0a3c1278b25166a065407ecaa128da05bc137820502c620cc1cc40a182ca0a5a000c0fd0c164f14000895d0f361012000c129042a1eac305840d01fa448400793c52492191c9db85e7089210bc000822f24ba50c40508deb31d500063059121001e03f409482150f56103432393b70bce1124217800909aa0004c22873f133a5d3c3c6920f225a0992000c60b2242003c07e8129042a1eac2068647276e179c2248001082249246f586d722820b5cb8283e30c0111263059121001e1ab4c8a442f81fa182c9e28282880b03f4305840d025208543d593972242003c00596c50916632c4ae8d23273637ac99f970b2bba21dc104820b0e2a12941b3845521ae3fc210ac60b2242002c924863309b6134c08680f1042a122cc65895d0ee2115420293b50822103426d8dff094e10bc43b856e885f129c43b9916880b182c07e821512ba4f143cd421589b6134c078810d025203f4000860b081a44840078009278a492432382152bbe522ca1882d70dae10143fc8d470fea4f4427689c50be1101626d82d70b764f14a4584d301e2577c20691210012147c79f984508561dc4907870b0e8e1b6a10ac12909b6191c26980f1021a03f4000860b2242003c004840d278a104492484a7080a13ac91a910b2d3a522c98c86d7042a14542bf851f1e7e10ac9cc87710892111490783e9276e348c804842f30e61e54168848117f51456208876089d7136c26980010c16492427580f1278a104498c876089d7134c26d810d0252191c3059121001213ac215877100161394206851f1bd615fc8b7871f01fa000492484a722424f142088515077e1c0a28ac5151f0a049a28ac00721ba40747688515219913ae09484db0002182c20693c50822492438784eb0a3e522c2a944eb89b60ab63b081f5b0aa07d2152c7a30f3a3502094c60301fb00043059121001610342089249094e18cc07e864b2e66178430f8b4f0de6293c26d84d502520efc27582a50ee627c45888b25044a0c2a152c0fd0c164924000864b0bbe) (ReplayFast.packedGroup 6 0x286463d830b18710b6e01d81db051a0024141862504ca453c01f80270086464c78e80f883b700ec0ed8d9f007e009c00682db1c36637a16dc03f004e010c01d81db1b3e1e6c0049735229e464c4d080090076010c78e41db83b600ec02196cd007e010c0138e0483b7529c01f802705ba0efc01d8043001a002470d98df03b60b6c20e869c85b7194c31983ef170e2e4c78e916b2cfe0adc2538d8517224cac16d8b7283b70024021803b0ca65cd48a797b91e3a26841024027804e076c32996750e1a0ff4201c6f127350ff60ed80430076009cc85967f0c0e25743cd8bad2cee2eacc7984cf2589076e01d802705064ecc37886250c0e5bfc021803f00125fa4bf293a505a6076c81f8265222259fcc0783ef133a641c7c741db8076181cb7f962927be1bc4021803f00121c449cd83fd0242522c5f687f503b6649c9e843fd8076181cb7f828327664e943788009133a171a013c04300765b340058027007e010c01d82b307fa367c1468b87007600fc2018f8f024227e42638bac8807010c01f8405036a0ca4201852f31cd1016021803b004e002cc1786651a9a121c8d38329047a1fdc3d8840511ba368a202c40511ba3eba202c8b511ba3e0a1fecd9f1b1e3d3c63e87f7311a48cc3d8982f1a9a5fcc7a243f183d2010c34e43ef95263eda1e9d8df078b179c70c43bb8f5619248a091e0873f36bc645439d83d21a721cdd4810d461a9c7614399811608acc5f42f1a9021a8c3538ec30825096ebba84aa8143096c1cc80a084b72b9c178839b04b65aba1cdc7370ca50bc690c8f5d07022b9c077839b2d5e0bc47e482cb021a11b21cdcb1b09fe0e6c16581d1246a2d347c7439b810a11b4813839a84b72b9c042892b04b616ec2369027077e0e6e25393d884b7227412d83bf05aa0a5459c425b810a0e0412c825b135e465cbd582cb126624fc1f240a181de0d7c5a296512c2220f4414892b01420e6c16580cb018a109c17a94750f22090c1278b2b2716336459f439b81de0d7c5a296512c2221044438a530736090c127827d04f62cac8138121124e12345a184a7168e5d5475c83f08737028407798bd05e1028605083bb165e2d14b289611107220b42dd889d05aa0a3c5a486810e9e1f741cd832116350e661df83bb16710286529835f06d20284595438d92161c921c4c6ed155e45021abc16f1cc10c8e133865e806b0c8c01a4353803e28321a0c57f27290c261e8826e85f344cc4de899302390b9e3ce978b07fd0aee2cc8f5e8557297c9668a6680bf129c22d80f100bd0aa634087990dc60aac46186b30efe0aa2155c6e30f061e0445e87228553471c3b742a3894e4a9c1c442a188f2368214fc40b248d083627f8554838b27ac03a8a2c837b44dc33895d28377127ca7184a2835b3a6c1938fb2831b016c3d7412b8c3622e200cc2612b5500460c6812b00321a3c0d680111ea2493409384bd28e100460de868f025606340d681bb07c6021406d80e5003201f403f81c505a2083425384ab028e03c40088aa6841b08341b481f1010a3e4c269964318ba327c8858297944e5a42106ca9f154a2a5c2cb986a838b02140d0807f06e20d849b281c5094e134c08b987f041a442c4ca829715b62b5c546869911a25a448e488a503fa2b4c8ce82e708960a3c80142979f0a15fc4bc844b0d790836555838f156107169b2808500fa01fc7c984ab057203c400884bd155506f60d6818d02561a3c1f481bb9e823d8c9b2837105a106b60c683cd0d1e0aa20c6c0190d1e05540c681ad08c20aa20d6ca7717de2a1c1e89210831b04ac00c868f17f62a041b88c2f0f4e055404280db01ca01a46ac83a9034230cc09383d120264b540b3987e825706b400c81551f1e006409581ad02aa06341af808507fa10fc0dd8b37053e01a4974924102ce0534c3f81a1075106ee9d58a81186215b461741ad82560e146f980190d1e021403f81bb035a06f20ddc0190d1e5334042807f037612aca1a887f07de043c1558f5a8377021403e807f01e2111c008418d825637cc1af80190d1e0214133807d00fe01a40dd84a709560ae424380f124fe3bcc1c2818d066e594c115801100a24b744d28fd31331063600c81bb05724dbc10b812b06be01a4b7e896f107a1f7c0c6976d135906ee1af801930f61a3ca66829682571a3c09581bb038a083414bd24d1f2508360348019038a0ae44e381f302da0d7cb7e898683e732c42618cae838b006434781c5024e3e8a0dec1bd095603c4995937108e25a1a0e2c1bb0256006434784bd10fe0d047c941bda86a4dd4b3e41bb82560d7c00c81550d1e3e4c0aa8daf024d04ae4e380851be60d7c00c868f00fe01a425384d3022e044c08d932b035a10fc0dd812b034261fc0b381bd181213d454041bd8f524ba4c318ebe837706eca9886ef224106ee9289530835b045ca8f415d86423cf2095c35f00321a3c75683e92eee61741fe401980320574347808b01b638bc1f48e9b052e1cac08b977680330574117801902263ab408b868f07d218040ae868f0032045c1f49777075208bc0898ead1c5e3a6c26885a5025605340d6401982ba0064117868f01b6021403f98171c5e0fa41c288c92f1e16940dd961901b25b1c04e8345056a37245fe41bbac265ddc1d4812b17fa30dc61a81c51859057617c8019045e021403e807f2c26))))) (q (q (q (ReplayFast.packedGroup 6 0x41d41a681d9007e62fc3fd81e5063a5ecc39b83b90dba4f340b09807301a05241af846901f646ac8918a310bfa5794b459095208e377c85e96fb0c8511a61a681d9063a5ecc39b81cd13090ee60f282c1039a07643e180ef13090c763fd81e505820c743e1801e863b00fc0f28ca9301a3e3c18e8c93216d0c767c7834d007e4f340f281d9317e505c654980d03ce073428583b914c65b7c88c831d01f62484a4083f087730a043e28f5d2dbe0ee488c8943063a2384357434d807e4f3401f8ca9301a07940f3838b069a1bd4649826f08d22864080434d8ff6079416087c30dea007a18ec34d063a41da10cc61904310f1e1e38c6a84b7129c12d448d8eb25012040c3db0101122e06d84da8247129c0914489856620ba172c99f0d1d09c613882e488c31dec42344478412118209fc13f088d0a963d382a488f711ec36c40378012216a015c03700550c1600d8304890308843af44718f4e13f2010c02109dd11b649198fa88d342dcbe343f987f21eca0bfc17f0f251186108875488b7206471844598f56244a226c03f08990d469c9835112c10c667698fe906320bf2224c6292d5d111e2a496272e310c262618597097a34220c5cbdd061229c41108bdd08b22f640c583978d0211720c5c44917aa062c538822117b21e9c1f9883f114220ec44b8bdd08b62ebc22c893d0d02167477c96910d6e2f045e786950d2e111c8c4979b17722814061896b072d116e22c8bd9077e116c5e08bdd14e20884340859d08bb6344b48445b877e2ebc22c8bd90f4e11245ea8bdd14e208841f9883f1142116c34096910d6e1a5c2238bb909a2281222dc44917aa4d740c5445997b211245ea84a7175e13342598a05146e2ee2224c44917ba29c4aa7891488ab165cafb444989862f620c5cbdd15ea2f645d78a71031612fc947883f11421a0435b437d8b461a0422a418b97ba2bd43ce837d1486062c320437d97ba0df45028bd9175e0f5c11784bf0d024ad45c1844909a20aba22ad8d125c911261be8a05175e2f6425f83d70d024ad45c180ef0b461e7404294b7015a2444320437d86fa2f62223c43f1496553c26680710bda080c216443f887e29ba154c2a914c110fe538863b14c910d651f8027129510be24b9747170d107637e888c8097012c0904413ad9a2474b3d440da96226c2202c4cd0ac90ff6266883f114220e48ce88410f9e1e9c34c91fb27524ab442243fb90f24a3a1f8c4a709565dd423243d3a846126c34743c5a846249a1b9c87508550bc624784d3014e04c42e185c11ba63aca11ad54f15c20dcc55241158d022a3a087c10f018a0042087c215022e0bc4042821506be036c072803900fa009408a8117021e53f4a37823501f10bc65568aa7046b12fc7c74215810a00e4178809f1fea043c03e8117022a3d2c10a82351d5a0f1211ac09f01b2360c9b689af0bd617749f391210a69085608a823504290f161788ff5013e021401c80d905663d2c13d980b022e360c06d826707a63e3c11f83fd078a398c7908f0d1e3200cc0c886b111621fdc52c83f11e250f1611f803907f63bcc72f8edf1dda00cc0c888b10fee3b9c435846f078a5d6c77243fb847e186473a819107f61fdc79a8f3d0cde11bc7f493ad1e5d0fee30c809f03221fdc43584051f360fec36387f10cae11542ac94490a12144c9288f74880b06443fb886b00661864458865d08de10147b683fb27ed101601c840f1efa3e5c28483c487fb08fc7f28fad1e3e3bc479d8f991cf24ebc32e86c70fee28ac4358f7f078a142492896f087e321ac1e243d38596630a1e2d3cf289214fc2ac985727c90bc604284f105e1091e12386ae85e33e849f782f1078a1ae422c811707a64c921e2c3c5010a0fc413d8f4687e3021431982851f160f4e44e868e878b045c178965f1f1d0bc67c382f127de045c22e8f8e85e30f1431980850f8a24e489f85dd0baa4d4c08b8115239a3d2c96e82f107090f167c393ef022e57cc6bd90a11af6045c1e28435217d0f1601c840f1af6045c85f8069095612245a698170a962ad46748ceb0b6233821cec2df25390b6e290980283b70c9caac406586d2318a021c4d905e5009e013806530a600fc0ed82dd00860e7416d94910d390e76032838b004d0b6e03282db004e00fc0ed82b30076010c006800904fa102cc6f839d12a23c721cec5090086237a16dc043056600ec16d808b0a120c3216dc1db05b50c36b66966f11bd019601380430046019401f82db11c50196013800900ca1ce401f82dd05ae002cc0f9183059246cc021866880cb019416dc03f07e20b72032c2db0016003401f802705ba0f4c16b981f138a0f949e3800f0086184c6919135007600fc0458065061a148c34e430d8a9e451c490838080cb022c01d80432d9a0d7c01f800b02920c34291839d21b601921cec57f0a1215f470993e908a6129c24390af2bd2245c23e884a861b010c01f869c85b7010c01f81db05ba509c34e41db804e010c011402785b600ec0ed8283007e009c006800b31520c34c6f824f07890b6e01d81db051a0a0c312803f004e0b5c16e800f00160e743c8878b0cd65c4c264808b0d420b6a1cec03f004e0b5c1fe829505ba010c1ce83e487fb00ec0ed828d05061894319803f004e0b741df82d700860024132914f05b65ee4782871129160fbc9cd8f1d10c6) (ReplayFast.packedGroup 6 0x58c4616934d07fd089e03a8c1684230dec3db91ee83ff167461b41638752085c61b956f02c6302c1b481ff0fda30920ffc227185e07fc10842278b36073a0ffd28f108221644ac858f037211ac9464163986e0ea4947884110b205f41138c3502c61a2c0ff4163aade0fa40b14227986e0ea49478841110e15741bd93b1185e309407991470b9e30b2108c0f3185907fe8a382531859079e54181e397fa0dc40e78597186d073e5fe9469244d02d617e8329063100a65268106803b06fc2bf8029003a0d2c05a81e30b3a29cc50381a5045a60dc5d88089080e073a0f1c1bf003a0d2c014857f14d227ec9ca818b174a0766260856a839f01c46c940b5803a02d45e1858717a102d62ce858b177500760df8029016a165c0e785830f3a2804112980523da2f4c5c88b592e062524b48883f176a1e0434c88a11c8640a45bf86b703161b74319801d2e89073e0df81cd839a4e5ca9441cda72e381a05ac029037e281c05a8bdb272e062c5398631176102d60148a0717ae13140e680b514e5073611387a924ed02d61b88b96805306fc2bf80290b06069405a8bd717b6130c0ec97d2816b00a42c1834b037e15fc2cb80b5034a076205ac4b117a647b449d81a5045602d45b680cd1bfe4cd4840840d321e260c5bf40b589622eac5368bd323da0694159868f016a062c11096911fba455c3c18781107a20fc5da90290fbe21cc45095230dba1adc0b38633003a2f142a285430872137494b857906be545205acbab17a647b438f863b092900a601480b5039a292c2ce8f00839b15fc0df822b2e1502d62bf81bf045602d4b85818a816b00a438f80b50b3a00bc5df8a69312e1a6434096b0816b00a42bf81bf17860de42c38bd1034a2ec438f822b080e194cc1b838b200100a60df9397031600a45ed8a731762292c05a4029837e4e5c0c5857f0366162c0e6843f06f6073c07981a503b2120441e87df10e622fc0f19301174e2eb4a95816f0e02604c9c4911f224e00a48a587d52f4d078e240883d10e618ec5e3981308724e8a0e7c1cf175107369cb818b039a29ac4828b8e839b4e5c0c580f3034a07640e68a651c0e29bc25f82a8839b1e5c240837b039a20f441f8ba7178e22fc45084bf0d024dfa0ecc3bf2f2a38aa0e6c70104420dec46294bf039305241df979a837f2d5c0f181cd037e162c2d18aef15e6292433386810442062c60c8ae4837f2d5c0f181cd15ee2f6c539858d0f4e085c5e881c90cce062c3808379149652fc0df941e839b078c5ab81d915ee162c0e68aee83b3078c2d1858d03b22f420f1c59f15d6168c5e141d996ae07640e6ca49039a0dc457241cd93da15640e68af3134e20f43ef860515cd07665ab85a3172e29cc2ac81c906e205bc5038bb1085a2f6a0e7c63b1799073657680f315dd07265e880f3179106ee94788792519058626995230b6d04d613381e281ef0a9407b94eb108221743f5883d10e61f7c10d8135032a065c0ff85a307ae341c69c8cdb15ba54dc6968161244e34ea0b0c5a511ae1af49ce8d31088a137494b8541086e10cc24140f78b461a0468c8749129a086ca758841110e5ea442e87eb026a06540cb83d701ee12fc22e40f783922af467e8cd11a062444a9b966919e212142d280f6826f04dc68541358b4653ac1eb8c408203552c70340c7a776351a051c03f03b207340f381e5058204040b08135018e09ec877827d03764e540e79551014656740ac840f2c91073e0f381bb272a0e12063c0c7037704d426d810082530f441e340c783ce4e540b08101018e04a44f98286818f079c0ec85cb272a06ec063813502c20794160803f00460b540e7932b10fa0a1cbc6840b056243e465481391e4a44444b59151164d073e0f381bb004607642e58787026a079401f871d2526079c0ec85cb0f124e540dd80c7026a05840f282c1007e0e14221959b12d621f438982870ba623a429941bb837627cc08041bb807e04d4a68816103ce0a1c347924906b504d60b0810103ca0b040e681d9007e030cb318117003e04d44ca802521de25cc14341618202079416081cd007e06ec372838b0202079c0b041bb83ce04041c580c302c34e5426d41019f1e6034080808502c203341084161b01a1192080c03f03b207340f381e5301a04040b0846524fa0b0428389c100fa374c3c281bb09550586c0681d9039e3e3c15180cd02c10a8e7c7803f03ca07640f3810124fa603416082a312d628c42e287e3093a1a4415a8a0a8547031c04e8a0b0d1e158a108c1d902c3092c02582a28203076401f8211069a0404398803f03b20584c0681e50582567415794170702110c16482eb246a164c02142af8e6232a431287e682030c740b0834d007e32a408082af0bc2480c2ea808503ca079c87588310a16324c6394211842262fa157c70d301a07940f381cd03b200fc15782f70422108417942f7807e4f3479f42af8582111ca124101839a079401f8ca9063a079c0ec81610202033434782af010a2144ac19679056a1d92080c1d9039a0584c06810110a25abc2d64101863a0d34a4081d9039a058401f8ca9301a07940f3835f05ee03ec5188fbf02010bde109949f05ed0406498813b02020e7a18ec1d902c20d34c06803f2f661cbcc5f94170702110c2c982c901f6010a0b0c34d03b200fcc5f87fb02c20c74bd987370772)) (q (ReplayFast.packedGroup 6 0xb2451c806f06ee08949548d2e859328e40378377040634bc2f68293898233ba0dbc7ab0e1e05ec2e48792825b1e74aab93a30bc61c042fb942d0c2e1b7c44c87b50f621fc42f4889b0d36224a05ec2b324c22844436406790de56f2011c12d0046171c011812d09b5008e09680bd0286019c26980f1246a06dc378868f0046110499f828722aa24a20dbc0bd003e1104008412d825a175c172412d8d1e04b444e835c825b02f434780232d4e4484007812d000206dc20483c4836f008cb5380bd00020a1c8908009059a135491a887505920f4a096c02325364cb43e39753284502f6347812d07161eac05e8feb0f8d062613b8e78825b02f426d8f8f08ca02f605e868f0c1e227480a40bd87161a3c30780232242002494d8509082202f444e80850a565cdc842948110ea4f7c096842b025f522c79f412d87e21fd4963812c817b08bc05e970b071502f634780230a56421459040b786020cea04bc6832ae501463d382eb06d2025c41f970302de089406f87d30722014204bc0df0f4e131c3e6881f1142231c42282e910a6156c33f82c280a30bac1b882ed012e21c43e58050812f0bac3d387df10e601443e687cf107e22b40c4970280a3089406f816f06e20bb43de8095233a0ba442f8369098e1e9c4758699017a231c9658845016e01ac0db93491012201c4098293012e174493487bb00a204bc2a041b78e0e18742a24189844a037c0b782eb06e20bb43de8095233a0ba41b484c70f4e1a6405e885305c2156c1d38815102220d489283dd1bba06dc0c442ed844a1a643d380df017a131c3e48839114a4b2cb81885305c202ec4328f0885d7131c06f87a711d61a641128935172a1954176810b0dfe20f441c867f00e220a48ce82e90c320b0c322932911320ce451a419d921e0672169c37129110abe1f687332f21094ec528f4a841f083c984424782a62b9a108c6cb0e4222ac1f7826e83ff2a9c7a041fbaefa236a0c6c1ff03f608440c68247293a00e406d87692c3e4fbc129805700aa11ec116939526ae0b54bc6940c848f07ec0ff80db0f161da492a93ee8423036c8a693ff03f706348b89530831b084434781fb03fe1bc48428281048e181c8b880db2fd221d49ef978d273660840c6820b094a13544cb418da736608415b87ab2e164fd426a818d094a005c83a9339072a16d4b5e85f883f707fc37890850502091c303917101b608b4bf496292fca4e949ef90752f1a198c16992930f565c2c9cb82b72e9e0efc0f48311097602d40fd4247848e07fc06d822d2fd21da4b85978c848f00e44da80db27da091c06b41ff83fe036c23241ff89163e3a0e6cbdb17260f445ed8a6f039a2efc1758b9b02da2e4c1b1881717a607fc501821f02a20db40c588fb07022bcc74a93950afe07a415742eb97b607345df8b930dce29bc0a881ff1406087c179879d26b60dc441e8825066a0bec175818b0716559c8a78bc685d707fc5018a6f17b62e4c47d8af305d61eac5378bdb17264d6c41d889705e607345df86e7272a58c417742f397b60f445c942eb97b607345df8b9314de2f4c111888b10864d6a157cbdb14de07345df81ff1406087c8de8841110e088c5e9883b112e20f44398ff30b4e2f341ff86dd056e137c5e341cd83fe0734c028bd317b60abc53741cd85d6073457942eb97b62e4c0ff8a0311f629ba0f7c22b041e03ac076815903dd07fe17581ff03150bae5ed8a6f06f62e4c1e8935b107a20ec45f8897003a52ca0ffc2eb03fe3d2a175d4d914dd0abe8c08b9283ff0abc5e382eb045e3574b858bb705e64e5c3338af317b607fc5e642f3975a2efc2f7852c85d70d7c17542af86be29bc0b782af107a1f7c8938b932f3e05445df939705d72f4c2588dae855f29bc11083f50f3a2f6a155c22121125102154c70b0db50966004801304b2339a151d07526722d544c742539f92270a113d03b1fe100de2538143084e105c1138a6f1702088401b84d1045e18ac5db8b9b01d24b3443487c1032621d48ac40378286109c1138a6f094e530c5e987a92952220c439803729a63d2a01bca6f082e53cc5e3816f0a8a1bec01b8372844f19d40a18427082e089c11084a72986094c2688b790c560d9c5ca4253894e089c129822116fe1a648408b9484a70884977917f203636bcb22888303160da43c1887316ea1c94a7981670a8a2df2113c4a714be1a64b2588ad110e219c15584d114da007411497a883633c0c0d842118c0e58a20f3d6a7124d073e34c969082c7058c6158a83039e06cc0f38bfd2c8e3caa0f3d46703cd07fe1fd840083cf30940f381ff186a2a0c0b18c2b060e305a0ffc1cf186e168c541821703fe1b745fe83db0422199c1738c2c8423073c54188fb141907fe61b81ff1506073c10b816318564a5c3ef883d251d07fe541806903fe2dbc60b807106a63d2a0ffc2271505079e0f38c2e839f519c54181ff186a0ea40b18c2b02de30dc3ce81cf185e4e5c612952107ed073e2cb81ce83ff0ea40b18c2b150605bc0ff8c2f186e1e5c110902f0bc60deca2083f7184a1b7441e81490b5621ccabd853683ff30dc3d08a8302c630ac4c08883117e0dd45fe41e38b4646520b1ca8302c6078c617416382c630dc0ff85ab01e630b42c58f9e83ff30dc612947302c630dc3ce822107e620f441d88bf112e07fc1088c350f56) (q (ReplayFast.packedGroup 6 0x134401881ab2022079c33080fd013a25d45a780d5120d03f6096868e813b00c40d5828303ce198401881ab2b1604b426884a70c4a0274004803f0192099407e87ab0c925d3c91297050ea621ec0d883e7069e0ad40d68c012e7e218207ec1e70c4a0274064803f025a18cc0d584d10062129cb7f979101fa1224c39816307522a145f9821b242903f6096809d01920fa204ec1e7025a08bc04e864901fa5b1c10283e909122a1207ec12d013a079c3248625006206ac808958b022208bc26880c31cae556c44281a511b203f204ec1e70c4a04b433080310356562c088822f094e5bfc3d5809d0186395caad970a813b18cc0568f0326be5b1c06c817f013a5c1443d83e7056a058c1d4821b06162fac08a8be283cf00c414681ab83ce1344018801f02ce04b414380d5275a008c088838509320d2422692c90355079e2688031003e059c096828701aa4eb40118111045e1eac1bf85cb31de2824a6e81ab9b8e3724bce8bf0825b00c4096801f02ce0a1c26880d5025a00c400f93ad02ce1b74011835f019a0acc088822f02fa06aa052c0a505a906ae6e385bd04c20c32096c031051a087403084d101aa198401890112b160334088822f025a1fa416a81ab2f1a079c10841ab8c4a032c06282af281a0b7c1d182512fc60c3c017412d819a0444117817d043a018431284d101aa198401890112b16032c06292b31cae4df40d788d9234a06ac24682af142207fc1df90e3025a54220ffd58b25660b540ff83b3243204b61dd812c843b00c41414211967207fe82581fe83cf18ac19541a191c60fa2087c0cd021d04fe935911520c1046e06d82e302ce0a0a08bca7307a22982089c297193d01fe09f987a80fb008c16b4031802206846f982f301b6021408b803105ae079c108811b022601fc03e97e504ce11b41f58f4b24f60aaa108c2f3010a01fc0898509073251420d0c117002200c406d82d702bb008c3b6413fac9e4d04c32403180620042060c509235a5142018c2b3028608cc179808500fa045c089811b01b600c4b6f874106fe16ec86f80c1027e068417c8527016202a4720815d11ce385a0aecf31122e11ac0ae8fb0834303041598031022e021417980db0e8216ec089811b06fe437c92885090e3e087209fc71f02365c2c05892510a120bcc10e40c1822e021417980db00621d042dd83bf0226046c1bf90df06be050c11984a70c2604fc06091350f565d942f389c522ee28444a782f6827f02140a1823300fa045c089811b05fa0be2060c4d30062021417980db0e820dfc6f994812dbe08cc03e807f022e044c08d80c103423d9ca91895516ba1dc409f97e30a7215249c0413f827e19e2060c5bb028608cc14d83e5004a4db4bf185572f02351a018c143022e54c4179808500fe045c089811b01b644842ec85bb00621b2c10883df1d5900c608b85bb010a01fc89085d70be60acc13380ff05de06cc1ef87630562023470a83b100620302177c1430466021403f811700220e1418382ee861f08cc01282f908610c1e14d8c6d132a61fa17ec0a90aad0bde03a802f0d324f5495542f385e6627427142f3a84618340a18023010a01f406d82f32fca118443a82650ed90bce30693df010a036c01180e5028601fc08b871120060d6436786c885df0f947f642ed804e4f32175c02305190b86ad6836f06e229a2164ce6922ca0fba155cf37062e430a149c4e91bd109e6323872d0e66059c11996ab0d410916ad4814f02a22c8a0c7ce7708f239b20bec0272271059e39b829e82bf18246f6412da7e63184b3240dd9266461203acd2f159a03745a98075147223ec64640dd959a323403a82c9039a33bc51c80711a5e1e7406e935b06e220f4420883910761f7c44387cf105a225c30284cb108a34846938107025a15ac696412d845a34bc1e88075136e1eac387956527ea5c2cb188cbf09aa15fc69286ab07fe0f243c986dd19aa5c14b6f404d8fbe21cc45f82ab252e013409640dd80ea0a4c51c4075959a00bc6778d2f05d608843ce807502be0fd417688411072349c433919d0f560374c0b8d5d0c2a059c68795dd197e2d4c3eb85b502da0a3c27b84f911da335418894c881bb34bc3ce82eb159a08841fa883d0fbe33bc1768d27107234840b7929707ee01a4b5b817d019a577c23a80dd024105f61758acd1a5e1e746778d2102de0fdcb5b814905da349c110802f05be058c8898d252f360f3c2d383e301860b820b3c02f0f56605c6ae9631094e0c3a06ec4a701ba1064687415f9a5e2b34696815f1a421c0447e8c8c82bf2b3469680751a5e1e7411082eb07ea20f43ef8829117e057c65f950111224de42ed863300d2090c36e895282bf057c697879d05d62b3411083f51076225c41e88bf1a5a53cc6468a570dea54ac1e894b3124a11e49288f7682bf05f46778d2f05d60bb4693822f0f3a2b3411083f51072467403a802f04863e7468784d1227a4b7493540759a5e1e74566822105d633bc01781cd07ea01d441e87df117e09146968f0102be063c13c8729197e059c12186fb2fa109166778d2f05d60bb4693822f039a2b34110879d07ea20f43ef85af1a4220e48ce802f0f56605c6ae8d0f24ba09144028cbe85db12f448a42eb959a0dc4646403b81e208bc31091ad00765a7a172c08b2d6e3a52170c3af30b50b3602581628593) (ReplayFast.packedGroup 6 0xbc01693ad1bd61844891977b2242002c007839b20d6006c26980f100624c643bb83e903424432016c0050062007c011835f0036129c04e82d9003a00b486e90d5066602c4768409d800200c4b37402f800a00c4492802f000a00049d68deb267e448c1c5802300621efc15682d7018e6352017c385000900b675f91ec800b00c4000828d01fe3d2c6cf802d0e8200746f591232ef637a48698ecd0a1217ec1498327000900b60188001051a4a7a00dc02d005e006c01886ba805b0004050802d045e13440189431034e59fa017c02d006250c411784d1005e069c000967f014100be018802f00360a32017c02f0ca600c4268801b01420004096967e805f029c15980a1003600bc2688031017a02946cf96612f7651ac00e818b0c56030486985c11bd602c404e843b1d9e432c1bd91d8817b029c050801b09a200c405e97e11165030631d863f031502f6050801b09a200c43d58fcf02be371a052c01b0f562d843a040a1805e006c01684d10062029405380bd01420a2ca5b805d059e03e2050c6f11ace02849cd40bdb14a47fc84294ac814f006c7a540a5814a02f401884d1005a029cbc69487296d02f6052801b00620a3412940a7803600c4000828d014a006c12940a58e3e006c01684d1006252dc0768459014a464c9bb8d8f1e8a00046f040a5805a134401894b701da522c3d5802f003602942ab800116c248bc146872523fd029689b912928ee0b5c3888a7881431c44553401b89a2006c018801f014200b40528deb0046029c2ab86f50b4a0412053c4d1003600c400f80a1005a02946f585c1004608bc1bf872f0aae05c4a7b845323f2488a052c01f02ce008c117970b24ba1e1c05286f52476506421280a707d225040fa81ef02b6038c29487852816113c46040a7804652dcae89431277e07bc2bd967b0626385a052c02305ba007c37a923b084a1f8400f8167004638bc82a903720ae36e421c927e81430284018801b003e059c268838509325f0a050c0310036007c017802d045e13443d5872f2e1602843c980a50a425954bcc40a5ab8a5652050c01f0f5608bcb85872f025e14842b497152b29027628f97f70da1006e117838b2e16029400d8deb1641006e268822f07161eacb85809d0cce028409880a708a2479420d82130026006c0bf40a5871602743338023005a1344c658001089e155a050c023005a155a04ec22f005a00c404e80eb02390276011802d09a20274c6580012fbd02761c58023005a134404e8b210eae155a04ed77b164100be016822f00625a72016c02d013a00bc2f280a1018a032c37280310142027401786530bca1344117802d004619841f091b30e62031406580a502ee0004b3f8111019a059c060871f0b96386cc65857101aa0b540e89697017903561d9875c814b1794c6581a72ac603546de817b1b5a2d3c1d580a481430274016802f07c208bc2e5800109a200c4050967f034e55746c240a1813a00bc330802d0ca646cc1f0822f0b96000470d98cb02ce044426880a101ee06dc33e80e9129e304207bc71f00461424333927f1ada1d747d88f751ec60e943278f3c81d300b404e802f02ce0f84000822f0b9602843298e1b0cc20d7c08884d1036e19f44a787188143028c8bb81eb28a233cc34f83d5182100be0168023006203f4b3d81a501d200c407e967b005e00b40d280a1015a03dc42793610b4a62da07bc2b3006203f4b3d802f157600b40d280a1168a4b9c33e811519dd00be018802d01fa59ec0d280a106be13440178ab52ca215cc55f40a180460334074402f834a5abc121803101fa59ec016835f09a2129c0178b3b0d2e11c41108b9510721a148ce83a91f3a0284589402f834a00c407e967b005a008c01780e9a4fe5a62017c217006203f4b3d84d1094e00bc67583d706f900be0d28471107e22843d3802d005e085c01880fd2cf60d7c05684a70d2e493c4af8b9501d2199c1898911250d03a607b8136805f0acc0d296af048600c407e967b005a0d7c26892e70cfa04540178cdf01d2272208ac02306be04520d2c03101fa59ec0168023013a4c047d14115a8a2053c36e85bc81fb00b41af809d09a20354b5781cd022a03340d28a4914ce03f40e041a589a20454066809d01aa5abc0e6802d06be02b43d389a701fa2ba400e8911171103f641f88a1094e1344056809d01aa5abc08a80cd019603146de8031039a03f434b965703161eac0d296cd227e5c9c82d41a589a202b404e80d52d5e04540668031082603f60e68ae714ca1e9c00e80fc822b134406a96af005a008c04e8111045e045406480c3058e36f4af8935711ca3d8a08ac4d101aa5abc04e80311b7e4d7c21485d5227e5b32016c09d09a200c4253802d0cea092c08a8745034a00dcb3d41a5839a2b9c5d1869713425a8a08ac02d013a421207ec911170d00b607e81150c66568c38f809d09a200c407f81a51b1e3d0c016827101aa3b82016c03109a2027407e81150c6606947a28f510bea363c38f80ff1e8600b43a2850c834b0694b3d94ad23fd06967e787ab02bf478caed41159f4203f408a809d09a200c4000812d11fe59fc01884d1013a03f409685e50cc21eac8ff974f09f661149dc838c825b558c0af82b6822b1eac04e84d100624dec04f866d08a653dcba785d731961c3c2ff962b23fe3d3a07ed29f013b)))) (q (q (ReplayFast.packedGroup 6 0xbe0268d09018200440078abb017a08ac08f80cd005e0f5460b40c1809a171c26d804d9576013467d8d090e9a0304683858b18f61b8cb7640c7843625640dd83d708d606e2060d397157602a605e8d08809b342406080f319ea02a406393971576341c3cb816f06f601340e483f6818f02f455d404d9a0e1e5c55d821f134603e4b819813107a210c037804c818302a468084c501fe139a054cd09145231ec55d800f015200141e89763005f003c0178d00817b2d1405482210f3a38e41f98841001e078c51440a984421e7471c83f310821fac41e87df168a02a41698c7a81631684a9b40a9815a129c5a280bb015228a2055c1a3251502a6008812080fb05b4382888d0d8a0cfa029c011000a45aa00dc01b002302ac00280530046384c72c8085002202ac02980232ba201f4054899304f616ec002958116ba1b346a39251226e62a427985771a1a5e82029c0ab001e02c4b538efb00a6003c06d874101f212fca3740b181b600146fb80db0022003c055808531161db42dd800525b256040298e131caa265c33293bf2ffe47cc71a84ab0b6603e422590250a3a096a029c0530157043c0084053800a003c02984ab302e627406d8df701f202f2029c0852c26036c002989d1bee02acac080b101ca003c15c80bd01f20da4a5a81f304b647344ba87110e4a095c029915512f63f8429a40bd9e9602c6c4e8023000a5ef2055c0051f1e08ac1c18122814f14bc0ee40a18a3e4f7204bc337025501861b88146808b05a40b587ba806328f474d402f8612484200dc0050241003e7c780058036003c0029530803700bc066801b008a0f941658111023201842f385d7033617ac3ac8a5b135e00c4050876a80630f9400d80310b6641640d786e931f6374caec4061805e011416580cd07ca044408c817d000a006c01880970b6616dc82c81af200e598c030892d31f5025e0178045059603341f28097014300bc01881af200e5324b3180610d19025e8c68096808b00bc066800f000a006c05080451eba029c01780cd1672046408880ab035e5dfcb31834531dd0116050802f0222033408c817d008a02c474d800f006261cc6c88f631e82061445740b1808a00bc066800f000a006c05380ab805e033459c8031035e0924bbf966325f60a0c3cd8876808b0b0401780cd018a032c0078005003600c415e89952cc6011459c81af014f16cc39e4045805e032c16080c500620af44ca966306be0444066811902fa001400d84a71d360114053857f0476165429d81af21da41fa053c02f01960b040628031057a2654b31819306be00bc08880cd023205f474d801b2baa02b400784a72a2e2d6cb0888410fd6071c0fc8b5e808b34ac02240a1805e0334007800505aa19c414e813c812f003c002835a808b545c022406182f205d2022c245046d00de0b98e2e805f003c030802f05a23d4401782d1003607c40308037008a328c6538aa5046a0ddc1b48b9718c61c446e7809725d6310a04bc00f006203bc96b8165014255ca022c037005e0b44030800f003600c4253804501de0f541c7908115562b6454f8c9f0e224b5c12c8165012e0286477811c808b006c0f884a707aa0e3c0894037803600bc0f8816317f629dc6008a5d1e2e53ec34a869912ea2f7a017c061001e00dc01780450d0e3d42022c02f006e006c25380452a3234f2022c037005e018400795fa805f00dc00d84a701420dbc1b88361079a27bc5398adb15be2ac47c2892f008a00ba050c371006e0f6434380610036129c3ce838f21022aac56c891b0e22373c56b80a11d6a4724b4888ad114e2b4c0fe95d510ce225caa08acb0b52141c1f186bd060a1114c3a929103ea2b0c0ac8491091e03d2050c6950d3225d45464037806e0284052c37113dd028601b800f000a006c01884d3294a35a424780a0806f018400780371ea1018600d8061024e003c7d1406186be129c6d740458d2a25d201bc1630036129c340908c805b36741508d928053059c00f400f8d1e029401180312b1600dc3788607021a00a40a1800500365bfc030811b0b7650c401683e527be5c141de800f2c7210d41a88045125a1e240128dcf0621029601b8607004600c432985e53216257405280a7071a0d9a053c0373216001401880232cca00dc08683150c0e2574b3a990b0bca00c401186530cea129c1c688bb173100de011801b0062129c34780ab019a0a343a28037014e0daa01bc03100460a343a28005134200dc6e340ab800a00c405580b12d9a2682058c143006202f487880b0817b02ac053868f056600a42848023000a00c407f86a8816302ac053868f0046006c253802d016207345328bab29961e9474a8947004e28fc6a58ba7229e0972058c0230e89029e0a18023000a00c45288449014d02ae01882ea814f008c0028031006e2942014c023014e00a4c73874080531a3c05380290c8e008c01888f5000a006c481948b28624f7c0b081b48053008c0a18675003600c4253827509a603c491a831b2bbe57540558e9505ca611c01440ab800a0b8429689a0814f008c7a58e0700463d2c0a18c6125ae008c00d8f4b0cea129ca378ad9103a08a480d40a58062008c13a40a1800a5dca04ed63f0d6d00be2538229039e165c548402d8456006c0188bec801f4b3c055400ba16a11ac72d40058002006c26980050046) (q (ReplayFast.packedGroup 6 0x1fe209fc00512d104f60028590827700144314137800a4772098c00520e904be00290c8825b0014c83412b800a116a093c0052c490496007985e82470014a824121800a27d208fc005139d04760028a14823700144ea4119800a50ca08ac00f221d044e0078edc82230014bb5410f801e2212086c0052e8104160078d2281ff0014b1040fd800a4fb207bc0052c3d03d60028a2081e300148a640ef800a50e2076c005271903ae007899481af001406b40e9800a277a072c00513cd038e0028a1e81bb00145094083800a020a012c00f0049036600289fc819b00144f640cb800a2742064c00513b1031600785f0818700144ee40bf800a27aa058c005145902a600289f8814f00144ed409b800a27ea044c0051475021e0028a1a80c300144e9405f800a279202dc00513c1015e00289e880a70014503404b800a288a01dc005148d00be00289cc80530014522401f800a135200dc00509ad005e00289fe802300144f1400f802e0016007822b0096008c008800500a60b3402d800f809600440078029003e00ec00d40138d86233c180400f80960e2c02b80112d020afc02580230026006c16a8005002249ac1c0802f001e0d0c02f94c3121a0fc202fc04b07020d0c15f8013005e003c1da8b331eb9004e00d804b0026059c01dd3ad0075004e15f801b05960014008926b00960e0402b83e500265abc03083432c79004e1f2805f00960e040028011057e006c6348963059649ac02b808706861894a6195eb0c16004a043c0112d01018602580110e11017e0258381000a004415f801b059649ac06e9475068656f2009c011000a419c0094057803a003c0e684c3005e006c0e680ad14da2bc43d398928077004400295e50027004c025402f800a00ecbc74013802600ba029c00f097e004a01dc011000a048401d80530026012c00880052bca4f8c00f8b2080a7012c00880050036014c017803b2149014e00d80ad0b4a014c025800f002200bc25484751a2a256468d4053801e00441aa403b809600140b39817149d004e00986810075004e009800f002211d402b403b80260014c0b80530026012c01180052f1e496cbb185a50f160184b09803b239e4b9c02f85672f5a2ada030c01300a60014bc785a52ec6003c256804b06be33a45a6928119bd017e002801300a65d8cb28978f0b4a15fc0078011015a017c1eb835480bf012c1af964f1076225c42087eb00224b443ba87810dba1ad400f863d01623c0202dc011000a20aa029c00f00a6015c340804b06be12b455a8ce30442162c3a6988918e1015e2568cea80a7016c009c00f095600140088121015a012c011800f09860ae43d3801300a6010406580c9182a4dbc34291c100ad004e078800f000a004c04d80c5013e030cbae8c15094226ec3c792c280a7003c3d384c300a60224007936f057202b402f405381b20014008971a8097012c0078005002212ac078945700c2012caea800f00a6055425580870022130c25f86850f4e37c45a183f3017e210441c883b0fd6467440d81d7051e48d462386992c8218cc144824305d20804bc381c280c33d2c025800f009a12f40308ad6810f13ec029cf4b001e021c25f804b097a2b5c008800506ee014c2589011024102260088005019a5de2043c04b0036021c025804d0f4e003c066936f057202b42618c792f0e57044888e95032e06542bf916719f2333409d939c810f003c15c804d06e240c202fc97d00af244463c404b80ae012c3178011045e0014b39404b8036017c02b8231045e003c008800527ea496c3c4878b2eea012c14692d9019a031409f812530fa27043be84b9060a491c59c83e5044e38f454c84ad1541012e002822f00221a3c0258005045e4fd436a405f80ae08bc00880050b2622ec117805f001d016e008847480af015c7a5805b039a0014c0b800f097e629202dc0110505015e008879a80ab00449f74037831a015401b8011002e0e6c26a4037806e00f401c801101120154a5a802304f65ecc3344055802202248a690750f5600dc004805500ae5c2c043803d0072016ca6d87430046155a02dc037007a00e402d8556810f124c272817f2e9e41ac0de82f50b01016e01b80090022008c46e88f10cca44b4167405780aa00dc01e80390022453410585c3036a1a74a01892880ab004426a403780221eac8a6808300b6015407185c322e60394397803720d615c487291c2806f004404480e50502038c2e18017006e0e6c39d40378022039404482810046020c07185c322e6015c02a80a7313a016c054808703aa0b7401b8f5c815349ec05440e58022020c02c818d0ed9038e3d5801124aa4534b16818d313a0044041805901120a1406dc0230d3903560089338818340348808333233502f61bb92388153006473a404d809a2aec1b88c7a809b3d2c017c35f009a34048be8841110e00bc03a8abb04463422026cabb009a02f406080a9005e01d41ef8abb1a12333c63d874f0dce0d04b7640c1817a1eac1af8c1701822aec68482212c62444c67d40c187d2013205ecd071a1200bc03a8c7b11ee2aea026c04d168a31ec0178075157602f468495cf0146088401780750dce0f449a88d01005e01d48c48cfb1a12162417340bd805e01d463d8abb02a201345a280231a120f4474d80a32246215a026cc7b005e01d40d981530a1d) (ReplayFast.packedGroup 6 0x1c2c78787110f565c24c228e2d2b620174252811d00ab007c7c740358066008c3a09785006a008c019800d1f7205ac05a403580aa00cea11860d0d12198cbf283c3000a1eac9d296290066008c7168581000a1834b1493a531ce38b43d5845f0d12198cbf283c3272e4f7c43a8033001a008c12f96af10ee00d4103820900ce04047a04035804603b403181011e9500ce01180052fca508c1e194ac801b0014019800d0622008c36995f52736008ca6f400d806a0054019800d00b221d4131400d8272008c006973d03ee1bc47a596391d8e0a6202cc13105d500d601181311e9600cc011828306cd00ce0118005006652b401a963500ab008c027c28d0a3500d601a8059000a008c01994ad01aa58d43654035806a008c0028033009e0a2428d404f800a00cc0ae4035800a008c01994ad2c6900ce0118d670e22100a010c6ab2b7d006e08d837102e9004e55f8bb100de02c2001c0210026000c0e981eb0046006c01a809f00aa023403c86f5283248ec0198509231a050c29a848728b6124caf8809324fe013a049c0cf01d60e12046d5e51b8e01ee247801e80f3000c051801303d65a9402a801b004206cc03c853b00f649fc1ef8331250d01ee0118f751f5a36848fb814503ee025c77940798046517caa18fb080ab000c00281eb2729013e4258f74806b008c00181eb00260d6a019c09f0eae50648564021831a000c051801303d6059cb5281df077e008c1af80050a7a4e5492a9079027a01d4329878b094e0d6c13e8b4f091e041cb3f869928be4aaa009d2490026000c0e981eb0146077cc1b93ad0a6e006c01080050006077c0e981eb12ae60da010c023050e3e8c0a28a11250d004e00181eb014601040e981df306e44fc9d685370baa004cb3d801b88f603da009cdd30352151c2a480210249000e1df80ad01de043406b82b3024e004c02a800302e6492489f93ad011a0a1c2ec94631422006cb3d8427124209bc01984c10f4615ac95e8a888067021c31d8fa0803749241438243275a39d413380ad06be284400d8427187204b41c980dc800701540098267024e035c159802306be013c03c807b000600cc36e85bd006a3dd47d68da11f022cc4c0a8881029e2c6a01ac04f0046035c02a807b024e0d7c159800300661b742de80790026099c0498261302a62aa001c01300f201540278287024e03bc07e803500060122019c01300f200ca049c079250d01ee009807900aa013c143824304ce049c08680ef004640fc213892106860f94a64807b041a4a1c0ab407ba83246341ad82db22a901e602780552d99013e02a80fd0046013cb3f916b08ae5dca027c01302ce00ce09383228037366c0198e931e6e08e47be400385be043491a80ad021a035c15981270026099c143804f00f203f4c0a846308de14247c7801b28a253940018f150dea027c3ab40038dba469cb04823d0fee203cc0a850908de11e4011835f0cba0a44001808d012a024c03d8e770b7a140ca1597b50de901ee6cd916d00f6060c0c092f880f3469cb048f111b2639b47b998ab047a19743fb880f0522000c04a809311e601ec0c18181023a4be2027c12701ae004c13382b3021a03bca3181451bb2179c76390ad302a3da2024c04f03c100d613380d7056603bc011835f1eea605410a95611bb20a1a016c4c1097e021a009c085024e035c15980ef005a00d400980792cf6008c11f9609047a1ffc426835f0cbe012436e8dd915ce16f45c38153270662aa03cc02d01ae00d40938013010a043404c862900f1026604296cc80f30acc024c023047e197c7b786dd0092354c72f80791cf10126c0a850911f2366c3d68eee8027008c01a823f005a004c09380d70566043402097db009218a4973851f1cea06443fb8fa51dde3e8c78d8fa1075a3e5a024c035010a004c02097db005a049c06b82b32cf62b9c5c38e752202636c3f7814d110100d69248085006a59fc0168127009100d601681270026021401a804982ce197a01ac023006a36846c9846f08c601247c7403580463dbc21e8f8f05e25dca016c013010a049c06b810d01de03f4016803502e602cc04c8d53233602840c440b3a4964034050c0a10165026604c82b311461fdc41080b701425a04059c60b00824a74059915d111e1e3c1549216816f5abc09a8337068602da01ac0d70566049c0428013005a00d2024c2f11b2900d601197bf2f7a5dcc178967e805b059cb374013810a049c06b82b3021a03bc07e802306be00b4009811102e6026401a86dd02ce361c29296af047e04d40248dd9066e16f419d8033063e09043fb88210fca0bfa01ac023018209dc1358179006a39ea0bccfa100023e3c23986f881835b946d040359f623c84b4c8f8b1de60e7445440138046030466b98110c66059c0598035002503067cf802308f23e8a01ac0c131b602cc508402d837e3e7a009c3bf06b614d401680131f623dd47d48e7b037e49c4b4c84571ad1004eb5280350026063a01acf7708f23eaa009c0131ee23ce401a95ed08ae3e9a009c1bf08f246bc66b8f2f2e6a0cdc0094005800a20020bbc0050e2d05d600289d682e70014bd14171800a10ba0b5c0050545010e002804282cb00140e2400f801e0e22069c00501a5034600280d082c3003c559415f801e19ea0adc005095d05660029042828f003c9be4143801e))) (q (ReplayFast.packedGroup 6 0x19dc439886725220244031841f104617a420e87f280270144012804b002500b60288025009600b4009c0130ad62a92016c02500a2012c112802d008215ac31d88af0139010694380a0805b1c7c0288025009608941ea802717e2334c96980f9250e611c61c402780a20094025856b00810096026802504de2a840ec8050804b329c3ce8065039a01340288aa100e2009459283d7004e00b462f8aad2a4900b61bf80b8804f329c0128b2507ae01440268aa100e21e7461f80df0176040a012c051009a2a840388005194e1e7403281cd045a4e5c016805506be2ab405c8711187e373c42287cd107e259cb818163077e04a4413830502c20094013982a80ab01340168aa100a201c4653879d00a901960288065194e01343ce8073005a2a841bb805480cb019402580510f4e099c0b8810b040601a4457842d250d01a6133806502e2014449a883f11421e9c02596d100aa2a5a032c3770081014604380e3009f1a04050404b898e00b406e40458082087c38f80df0d3200140068fa30f4e4a1c03884cd118e47a4085874b0fa21f241af82430c6646747e78285239601445c64041801a22bc7d1403b915e1a04032403385661a3cbce803b00661424020804527ba013a022c03b1b1200ca020c2b3007600cc284945329ba1462019c033007601141648fa305660b42019c03b0566034402082b300765374ad78fa30096059c04c86091fb2476c01982792d0d012e159804b0075010601d8041249202da025c0030d750116001803b9c02020a019cad10d0601d2009cabf0096004c058804d0f4e04ac02a4013809a004c34c80b1126a20e48ce91fb107a20a432a87a700de087c4d5812b0dfe2e542fa86190cba00cc38f82c300fa4c0a019c04d0162004c32a821f0d3204ac5ca865d126a20e48ce91fb0dfe18642fa80df10821f3c084808f18fe090c41d883d0f4e01ac03680331a0a26ac685803b06ca067465a8ddd19ee202489280f30dd61eec02287f319fe0bec0a5819909c204ca01dcc7f0162087c02687a7126a20f46858365196a004c34c8839233a47ec12189ab033a33dc37582fb29e622fc4128cf32a86054439386930431004e09580130076342c63f804d0f4e00cc6828069196a05b41fb956b02a22d249cb8cf280d30dfc7a5403b809a00cc682856d007600a45a4403b836602c4026893510821fac41e87df0f4e31240368013043e31fc90c956b29120d944878169015e32d41fc8303221633aa01bd235008500ce2dc8004805300d404280290076350468587a700e2133402a8d410076342c266807106be0ddc1b4818b199200cc68e910b18ae1a643e8874b0c66090c14240339a8200ec2668071043e18dc8a98d330f922904a79919d126e315a014c03302563e3c042837b006a0a9411083f500524d040008037016215b44c586331496015403480890b5633cc7a5902f004633dca989773022a123c2828550811302c401a82a5010a08841fa88410f9e022405692cb23ce3122044c0010d3a008c71f405584420fd441e87df039500a6042802903b20132019c03300a9021601a823515be2afc05f8035080a2b82041c0012a61018e1bd816f0bc64e243a88e60806f49fc0464035806a028493f8035157e4e5c679804d18fe054401b8cf70e1e39d401382ed1d91012e1b88c7e806f05441b88356806b4e5c01b803515a201c40444035814200dc034806301064e5c1168675006a0d7c1bf804b15be02fc4ad8ac700021a140428a870146009c2ab8493317d012e03880b50052012c0a88854806b3d2c33a803700d2020c05e8adf154a0d8455880c10e22373c05f822515be4e5c116803515220ff493983bf0782209c0d18305250a0584aeb40c18d0a2a1a05ec07106e2038a01bc0371b3502d60718ca718c605b42164085ad9a059cb839451192100de9cb822d24a204c4bd7808527ea00dca28408580ea022464884cd2e0e00dc7c74083810a02d4041808514e6482c02940b5810a01345d880b1157e004c0a080bd00463e8c000812b1b2611f441b40839b3601cc0b24063800245aa003c063000e020c045409f80465a2cb57823d0fee4474c0a82870a2e364c772809f04d9020e01185310a5e1a72003c0070a5e14c405180da800f028c01187fb0dea1cd43978005272a169c87291230aad000605080cf016a0304000847708d63e3c7c38fa5082a011c7bd8f971efa1b0400382c5018d001e20a8d9b000e4f1400285d70b863abc8b98082818f185c2fa83b7112a504c3fb4001816a00040638e14819f37ac05a40c7a7c6013a060cfa1000300047c784772492385205ac0b500023e3c2398f9e816b02d49d6804e816f0acc35d811900060ad205ac0b51c29013e05b804e806700cc09740b780820014207912100c6000c2eb85d901a616aca8d983d045a45dc29b813d0426067c3c5810f0846083a027c177009d02d623f8f9e81670cbc7d240ab88fa37e2050c00d1f45027e1c38ddc8133059c27d40979b7210f4815409587d202ac1f140938d4619ca046c68f1f4500f61b88ebe800f00f400340798b1a031a033c0a321d1018e0518126800f0104003405d8986115202cc147054d003e304800e806b093c3524033897e00a425a8d1a801b001401a8d670066003401183ef006a008c01982b727361c34b3a81fb031a0a0c30381050cca) (q (ReplayFast.packedGroup 6 0x1400180011422059c7f2400b8002436a001c003000a000400580071925002e01a800380060034003800b004600140008fa3122e11f4af4400b80060034003801d000a00241908da3001a05242fd803306be001400483210f3e001c011800b00464372005ce5b2146002c23b80472181003600280011d25002679b8001800200240068007000a003c018400d800a003c0124009800a003c00b800f000a002400e8283049e43d4884802e8013003c00e800d00260054004968100210056002800d001e00540b38024802b0014009800d001e005409c80071f7a006c00c40158066004c002800d001e0074015985d003e027c6a880151bb1007e00e95e7065a45a200dc01d1aee004200cc01d1ae20042009c005001a008c007801d00321424004828702ce004c09c80671f4602cc4244013803a0a1c0b3801e8013142400281450686320c37b8013027232a400480488033099c002800d001e006c003802101660062010c00d0036001c00280b3001a008c007801d2096025c823807b1f81006e002800d001e006c0b3985c803700740198267000a003400782872886371cc0a8019065a39b200cc03331d100360078005002e0014006800f003a0a3401790f50d9e491c45b91b70226068c13c9306801b003c002800d002f00a487a400d801e0074146800d0506189400280170d9e1824a0780c5068e373c01788b700b23e8c01f808b0a5e464c15d832512ed005e00790f50009003e007801703ca07a40069312802f003c21a83e8801f009c00781670032006c6eb86bf002d006e00c8033004e003c0b3835f000a1b3c00686dd003a00ac39a96cd003657d49ed92bf1fce0054b038627096e5abc04f85bd07be091a00dc343002d0066013800d001e059c367801d050e24646be83a10932059c00e82871bb200541a1814500660d7c36786dd0e6a41ac03b95b10042572c6d88dc70b7a006400d8036801f009c0078029803a09a4008400f804e1b3c006801d051a0a0c3049247236e044c396873304f253dc00792d704a24afc0af400f804e1b3c00e828d248e044c399872d29ee46dc28482830c4a099c0168033000a0034a078255005260540078ff9064e119a007c6cf236e491c0f5852107ca01dc6a783a51f9a170c00780ec805b0074013802d04e60042016c00d0e8e1b3c00e828d248e46dc08982790e5a1ccc8bb82d729ee0f8c02183a50125009e0168003004d00b6013802d000a008c7d18f53015500b6ba48004803b0074002802d0072001c7a583251eb900e600e8035800a00c67ae832d1ce900be0ed8f4a805b0074002802581663d7200fd85d00090076000801d02d63a4c002401d82d604c41268011003e57d4012835f06fe1bd4001800d0066039c04a813b00390096098801f2bea03c41268011004a00e409f80eb053e09fc32493d6804b04c400f800d01ce3e8c01280a5000900a67a583271cd9007e006816b004e000c0028fa31ea602acba4401d805a058a00bd6af0023004411080170052007400f8029805e00a400b80110442073443b9273108200c4008822110ee005c00ec1cd003a131c1cb403195ee073400e84c72329005e01780310152005c9cb809b000214b200bc011005e014c09180cd039a088493988410fd600140e687a706e2053404087ed002e026c079818701b100c601880530022062c09b801d2a7e0012018c18b039a00443188bb104424c0400e84c710161172017c0050962004411081cd003a00f48f68bd716b21172008c1170022089453981cd11120074263845c805b055403f40279e9639f400240258002464a005c00b21b9006e11680ec8027266c0184011817e006c008801300f200ba00dc02d01ca006c0128013005e02fc00283db01ca1e6401380e9251e1a0441d88972a81009e009802f017e001400d84a701ca1694bb4890100ad0096261805e80370014009802f017e0f6c072801b00c21a0495a401b817e004c01780e500361a042d1812102b2117200dc013005e03940ad86810b461aac07d80e50f32004c017923525620a3c1e580c880270394002801300be006c05f802d02760f44012916101921d3c02e4025817e004c012401b817e0394340801300be0394261801300be00442c2874d0026017c002813b07a246fa009c03b017e0014072801301d24e5c02b86811c85004e05f800507a200ec01380130dce00d400885890ca20d7cb71801a806b169c05f80050dce4e5401a403b817e03943a780c9004e03a4340939701fe00141e88781067a4aaa01ac0e50a121bd42d3800d03d9004e072868100261b9c002401380b6004c3d5802701921d3c00f80e50f321dbc46a8859244258c40084013804e03243a7801f01ca1e6402b86e10e021dbc46988cd117e223400986970d32047c07a80c322160182013c027005b00cc0654027804e0f7c14a800d05a9009e00f80e500c21a64012859d004e00448e484bf014d009e1ef85a71ebd009607280610d32017c09d8f16803f0f4400240138e0255b2002c005002609bc0138035004e0094009826f005a310c0288041154a01c40328b970096003459480bb106e3e8c7c7803b2216007a016c04500a1009e027802480270144016802718e20384012869712da004c38f87a70096089407c8a97126a259437f8303172a1ff441e8841107201b403586390c6a) (ReplayFast.packedGroup 0 0x280011e960c5c00440018002001c00580048003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35442 : (runProg 6 (evenMask 217) (s35442,get4 s35442 0) p35442).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h44 h76 h82 h88 h90 h96 h100 h102 h108 h120 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u18 := (R (R (R (R (R Z7210 u24 24) u44 44) u82 82) u88 88) u108 108)
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s35442 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,Z7649,(R u1 Z3 1)⟩,⟨(R u15 Z732 15),Z4780,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5339 u90 90) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),(R (R Z6896 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3759,Z7758,(R Z188 u76 76)⟩,⟨Z1016,(R Z4948 u76 76),Z1016,Z1016⟩,⟨(R u38 Z1945 38),(R Z5559 u90 90),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u38 Z2767 38),Z7096,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z366,Z4034,Z366,Z366⟩,⟨(R Z1259 u17 17),Z5080,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2131,(R (R Z5783 u100 100) u120 120),Z2131,Z2131⟩,⟨(R u63 Z3024 63),Z7340,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z567,(R (R Z4420 u90 90) u126 126),Z567,Z567⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5219 u120 120),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2349,Z6785,Z2349,Z2349⟩,⟨(R u63 Z3238 63),(R (R Z7537 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3553,Z7683,(R u65 Z31 65)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4836,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1808,(R Z5394 u120 120),Z1808,Z1808⟩,⟨(R u113 Z2622 113),Z6971,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3820,(R (R Z7789 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1063,(R (R (R Z4976 u76 76) u90 90) u120 120),Z1063,Z1063⟩,⟨(R Z2027 u111 111),(R Z5582 u90 90),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2829,Z7127,Z2829,Z2829⟩⟩,⟨⟨(R Z402 u88 88),Z4122,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u18 Z1297 18),(R Z5110 u90 90),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2168,(R Z5840 u120 120),Z2168,Z2168⟩,⟨Z3086,(R (R Z7409 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z646 79),(R Z4574 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1478,(R Z5257 u126 126),Z1478,Z1478⟩,⟨Z2367,(R (R Z6804 u24 24) u88 88),Z2367,Z2367⟩,⟨(R u63 Z3270 63),(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R (R Z7707 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R u18 (R Z889 u17 17) 18),(R Z4898 u120 120),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1837,(R Z5429 u90 90),Z1837,Z1837⟩,⟨Z2667,Z6997,Z2667,Z2667⟩⟩,⟨⟨Z268,Z3861,(R (R Z7826 u44 44) u108 108),Z268⟩,⟨(R u18 Z1093 18),(R Z5029 u76 76),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R u38 Z2043 38),Z5636,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u49 Z2920 49),(R (R Z7153 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4254,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1366 u31 31),(R Z5152 u100 100),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R (R Z2211 u44 44) u47 47),(R (R Z5872 u120 120) u126 126),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R Z3121 u108 108),(R (R Z7501 u24 24) u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z691,(R Z4698 u120 120),Z691,Z691⟩,⟨(R u32 Z1501 32),Z5296,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2494,Z6838,Z2494,Z2494⟩,⟨Z3345,(R (R Z7583 u44 44) u108 108),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3682,Z7730,(R u65 Z128 65)⟩,⟨Z966,(R (R Z4923 u76 76) u90 90),Z966,Z966⟩,⟨(R u38 Z1929 38),(R Z5519 u90 90),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2727 113),(R (R Z7063 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3885,Z7851,(R u15 Z309 15)⟩,⟨Z1141,(R (R Z5056 u76 76) u126 126),Z1141,Z1141⟩,⟨Z2102,(R Z5762 u100 100),Z2102,Z2102⟩,⟨Z2977,(R (R Z7308 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4354,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u32 Z1395 32),(R Z5190 u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2314,(R (R Z6743 u44 44) u108 108),Z2314,Z2314⟩,⟨Z3186,(R (R Z7519 u24 24) u88 88),Z3186,Z3186⟩⟩,⟨⟨Z712,(R Z4745 u76 76),Z712,Z712⟩,⟨(R (R Z1547 u90 90) u96 96),Z5314,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2531 113),Z6865,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3436,Z7620,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,Z7660,(R u65 Z19 65)⟩,⟨(R u79 Z743 79),(R Z4785 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1736,Z5348,Z1736,Z1736⟩,⟨(R u113 Z2569 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3763,(R (R Z7762 u44 44) u108 108),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1020 u82 82),(R (R Z4952 u76 76) u90 90),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z1978,(R Z5567 u90 90),Z1978,Z1978⟩,⟨(R (R (R Z2800 u102 102) u120 120) u126 126),(R (R Z7102 u44 44) u108 108),(R (R (R Z2800 u102 102) u120 120) u126 126),(R (R (R Z2800 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4048 u126 126),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1277,Z5084,Z1277,Z1277⟩,⟨Z2136,(R (R (R Z5787 u100 100) u120 120) u126 126),Z2136,Z2136⟩,⟨(R u63 Z3037 63),Z7376,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4454,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5227 u90 90),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2354,Z6791,Z2354,Z2354⟩,⟨(R u127 Z3249 127),(R (R Z7542 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,Z7691,(R u1 Z37 1)⟩,⟨(R u32 (R u15 Z768 15) 32),(R (R Z4865 u100 100) u120 120),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1814 u100 100),(R Z5402 u126 126),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2633 113),Z6978,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3829,(R (R Z7798 u44 44) u108 108),(R u65 Z239 65)⟩,⟨Z1070,(R Z4984 u76 76),Z1070,Z1070⟩,⟨(R u38 Z2031 38),(R (R Z5586 u90 90) u126 126),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u127 Z2850 127),Z7133,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z406,Z4138,Z406,Z406⟩,⟨(R u18 Z1303 18),(R (R Z5114 u90 90) u126 126),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2172,Z5848,Z2172,Z2172⟩,⟨(R Z3096 u44 44),(R (R Z7481 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4586 u100 100) u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1482,(R Z5272 u100 100),Z1482,Z1482⟩,⟨Z2381,Z6817,Z2381,Z2381⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z7562 u24 24) u88 88),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,Z7714,(R u1 Z89 1)⟩,⟨Z936,(R Z4904 u76 76),Z936,Z936⟩,⟨Z1911,(R (R Z5472 u100 100) u126 126),Z1911,Z1911⟩,⟨Z2688,(R (R Z7011 u44 44) u108 108),Z2688,Z2688⟩⟩,⟨⟨Z284,Z3866,(R (R Z7833 u44 44) u108 108),Z284⟩,⟨(R Z1100 u24 24),(R Z5037 u76 76),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2047,(R Z5652 u126 126),Z2047,Z2047⟩,⟨(R u113 Z2940 113),Z7159,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z459,Z4282,Z459,Z459⟩,⟨Z1375,(R (R Z5156 u100 100) u126 126),Z1375,Z1375⟩,⟨Z2230,Z6723,Z2230,Z2230⟩,⟨(R u63 Z3125 63),(R (R Z7505 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z696,(R Z4722 u120 120),Z696,Z696⟩,⟨Z1507,(R Z5302 u126 126),Z1507,Z1507⟩,⟨(R (R Z2502 u108 108) u111 111),Z6845,(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,⟨Z3392,(R (R Z7592 u44 44) u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z141,Z3688,Z7738,Z141⟩,⟨(R u18 Z972 18),(R Z4930 u76 76),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u38 Z1933 38),(R Z5528 u90 90),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2738 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3982,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1154 u24 24) u31 31),Z5065,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2109,(R Z5766 u100 100),Z2109,Z2109⟩,⟨Z2989,(R (R Z7312 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z513 15),(R Z4370 u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u32 Z1400 32),(R Z5198 u100 100),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2327,Z6747,Z2327,Z2327⟩,⟨Z3196,(R (R Z7523 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨Z716,(R Z4749 u76 76),Z716,Z716⟩,⟨(R (R (R Z1552 u90 90) u96 96) u126 126),Z5323,(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R (R Z1552 u90 90) u96 96) u126 126)⟩,⟨(R u113 Z2535 113),(R (R Z6874 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3452,(R (R Z7626 u44 44) u108 108),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3519,Z7669,(R u65 Z23 65)⟩,⟨(R u79 Z751 79),(R Z4813 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5375 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2575 113),(R (R Z6951 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3769,Z7767,(R u1 Z201 1)⟩,⟨(R Z1046 u17 17),(R (R Z4965 u76 76) u126 126),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2006,(R (R Z5571 u90 90) u126 126),Z2006,Z2006⟩,⟨(R (R Z2804 u102 102) u126 126),Z7107,(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩⟩,⟨⟨Z383,(R Z4062 u76 76),Z383,Z383⟩,⟨(R Z1285 u90 90),(R Z5088 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2144,(R Z5822 u126 126),Z2144,Z2144⟩,⟨(R u127 Z3051 127),(R (R Z7401 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4482,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1455,(R Z5231 u90 90),Z1455,Z1455⟩,⟨(R u38 Z2359 38),(R (R Z6795 u24 24) u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3257 127),(R (R Z7549 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3593,Z7695,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4879,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1821,Z5413,Z1821,Z1821⟩,⟨Z2645,Z6985,Z2645,Z2645⟩⟩,⟨⟨(R u38 Z251 38),Z3842,(R (R Z7809 u44 44) u108 108),(R u38 Z251 38)⟩,⟨Z1075,(R (R Z4990 u76 76) u126 126),Z1075,Z1075⟩,⟨Z2035,(R (R Z5614 u100 100) u120 120),Z2035,Z2035⟩,⟨Z2871,(R (R Z7140 u44 44) u108 108),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z426 1),(R Z4198 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1307,Z5131,Z1307,Z1307⟩,⟨Z2182,(R Z5860 u120 120),Z2182,Z2182⟩,⟨Z3106,(R (R Z7493 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨Z669,(R Z4638 u120 120),Z669,Z669⟩,⟨Z1492,(R (R Z5276 u100 100) u126 126),Z1492,Z1492⟩,⟨(R Z2397 u126 126),Z6827,(R Z2397 u126 126),(R Z2397 u126 126)⟩,⟨Z3318,(R (R Z7566 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,Z7722,(R u1 Z104 1)⟩,⟨Z949,(R Z4908 u76 76),Z949,Z949⟩,⟨(R Z1919 u102 102),(R Z5491 u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2697 u100 100),Z7018,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z294,Z3875,Z7839,Z294⟩,⟨Z1122,(R (R Z5041 u76 76) u126 126),Z1122,Z1122⟩,⟨Z2065,(R Z5670 u100 100),Z2065,Z2065⟩,⟨(R u113 Z2952 113),(R (R Z7165 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z475,Z4300,Z475,Z475⟩,⟨Z1382,Z5174,Z1382,Z1382⟩,⟨(R (R Z2237 u108 108) u111 111),Z6733,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u63 Z3140 63),(R (R Z7510 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z704,(R Z4735 u76 76),Z704,Z704⟩,⟨(R u32 Z1513 32),(R Z5306 u126 126),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u49 Z2519 49),(R (R Z6851 u44 44) u108 108),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3399,Z7603,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z159,Z3716,Z7744,Z159⟩,⟨Z980,(R Z4935 u76 76),Z980,Z980⟩,⟨(R u38 Z1937 38),(R (R Z5543 u90 90) u100 100),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2745 113),(R (R Z7087 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3998,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5069,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2115,(R Z5772 u100 100),Z2115,Z2115⟩,⟨(R Z3012 u126 126),(R (R Z7317 u24 24) u88 88),(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4394 u90 90),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u32 Z1406 32),(R Z5207 u126 126),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2331,Z6768,Z2331,Z2331⟩,⟨Z3200,(R (R Z7527 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨Z720,(R Z4754 u90 90),Z720,Z720⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z5330 u90 90) u100 100),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2540 113),Z6879,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3464,(R (R Z7638 u44 44) u108 108),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3525,(R (R Z7678 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u15 Z760 15),(R Z4822 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1770,(R Z5380 u100 100),Z1770,Z1770⟩,⟨(R u49 Z2598 49),(R (R Z6957 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3793,Z7779,(R u65 Z221 65)⟩,⟨Z1053,(R (R Z4971 u76 76) u90 90),Z1053,Z1053⟩,⟨Z2013,(R (R Z5578 u90 90) u120 120),Z2013,Z2013⟩,⟨(R u63 Z2815 63),Z7121,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z394,(R (R Z4084 u76 76) u100 100),Z394,Z394⟩,⟨Z1291,(R Z5103 u90 90),Z1291,Z1291⟩,⟨Z2154,(R Z5834 u126 126),Z2154,Z2154⟩,⟨(R u127 Z3062 127),(R (R Z7405 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4566 u100 100),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1468 u31 31),(R Z5237 u100 100),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u38 Z2363 38),(R (R Z6800 u24 24) u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3266 63),(R (R Z7554 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,Z7701,(R u65 Z62 65)⟩,⟨(R u18 (R Z885 u17 17) 18),(R Z4886 u120 120),(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨Z1828,(R (R Z5421 u90 90) u100 100),Z1828,Z1828⟩,⟨Z2658,Z6991,Z2658,Z2658⟩⟩,⟨⟨Z261,Z3854,(R (R Z7818 u44 44) u108 108),Z261⟩,⟨(R u18 Z1083 18),(R (R Z5017 u76 76) u100 100),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2039,Z5628,Z2039,Z2039⟩,⟨(R Z2883 u24 24),(R (R Z7147 u44 44) u108 108),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z440 65),Z4234,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1355,(R Z5137 u126 126),Z1355,Z1355⟩,⟨(R Z2186 u108 108),(R Z5866 u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3115,(R (R Z7497 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨Z682,Z4668,Z682,Z682⟩,⟨(R Z1496 u95 95),Z5290,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2454,(R (R Z6834 u44 44) u108 108),Z2454,Z2454⟩,⟨Z3324,Z7577,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3658,(R (R Z7726 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z960,(R (R Z4918 u76 76) u120 120),Z960,Z960⟩,⟨(R u38 Z1925 38),(R (R Z5511 u90 90) u100 100),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2701 49),(R (R Z7029 u44 44) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3880,(R (R Z7846 u44 44) u108 108),(R Z298 u102 102)⟩,⟨(R Z1126 u88 88),(R Z5052 u76 76),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5704 u126 126),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u113 Z2958 113),Z7171,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z492,Z4318,Z492,Z492⟩,⟨(R Z1390 u95 95),(R Z5186 u126 126),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2295,Z6737,Z2295,Z2295⟩,⟨(R u127 Z3165 127),(R (R Z7514 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z708,(R Z4739 u76 76),Z708,Z708⟩,⟨Z1518,(R Z5310 u120 120),Z1518,Z1518⟩,⟨(R u113 Z2527 113),Z6860,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3418,Z7611,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z164,Z3735,Z7751,Z164⟩,⟨(R Z995 u24 24),(R (R Z4942 u76 76) u100 100),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u38 Z1941 38),(R (R Z5547 u90 90) u100 100),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u38 Z2756 38),(R (R Z7092 u24 24) u88 88),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u79 Z344 79),Z4022,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1181 u95 95),Z5073,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2122,(R Z5779 u100 100),Z2122,Z2122⟩,⟨(R (R Z3017 u90 90) u126 126),(R (R Z7327 u44 44) u108 108),(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4410 u90 90) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 Z1412 32),Z5214,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2344 u111 111),(R (R Z6779 u24 24) u88 88),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3232 63),(R (R Z7532 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4774 u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5335 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),(R (R Z6887 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3489,Z7644,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3498,Z7650,(R u1 Z8 1)⟩,⟨(R u15 Z735 15),(R Z4781 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5342 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6899,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3760,(R (R Z7759 u44 44) u108 108),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4949 u76 76) u120 120),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u38 Z1946 38),(R Z5562 u90 90),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2768,Z7097,Z2768,Z2768⟩⟩,⟨⟨(R Z374 u24 24),(R Z4038 u120 120),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1260 u17 17),Z5081,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2133,(R Z5784 u100 100),Z2133,Z2133⟩,⟨(R u63 Z3025 63),Z7350,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z576,(R Z4432 u100 100),Z576,Z576⟩,⟨(R (R Z1442 u90 90) u96 96),Z5220,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u38 Z2350 38),(R (R Z6788 u44 44) u108 108),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3241 63),(R (R Z7538 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3555,Z7688,(R u65 Z32 65)⟩,⟨(R u15 Z765 15),(R Z4837 u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1809,Z5399,Z1809,Z1809⟩,⟨(R u113 Z2623 113),Z6972,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R (R Z7790 u44 44) u108 108),(R u65 Z233 65)⟩,⟨Z1064,(R (R Z4977 u76 76) u90 90),Z1064,Z1064⟩,⟨(R Z2028 u111 111),(R (R Z5583 u90 90) u126 126),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u127 Z2846 127),Z7129,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4126,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1298,(R Z5111 u90 90),Z1298,Z1298⟩,⟨Z2169,Z5843,Z2169,Z2169⟩,⟨Z3093,Z7445,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4579 u100 100) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1479,(R Z5269 u100 100),Z1479,Z1479⟩,⟨(R u38 Z2368 38),(R (R Z6805 u24 24) u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,Z7708,(R u65 Z70 65)⟩,⟨Z917,(R Z4900 u126 126),Z917,Z917⟩,⟨(R Z1843 u44 44),(R (R Z5430 u90 90) u126 126),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2670,Z6999,Z2670,Z2670⟩⟩,⟨⟨Z275,Z3862,Z7827,Z275⟩,⟨(R u18 Z1094 18),(R Z5032 u76 76),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u38 Z2044 38),(R Z5647 u120 120),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u49 Z2921 49),Z7156,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4258 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1369,(R Z5153 u100 100),Z1369,Z1369⟩,⟨(R (R Z2212 u44 44) u47 47),Z6713,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R Z3122 u108 108),(R (R Z7502 u24 24) u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z692,(R Z4708 u126 126),Z692,Z692⟩,⟨(R u32 Z1502 32),(R Z5297 u126 126),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2495,Z6839,Z2495,Z2495⟩,⟨Z3352,Z7584,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3683,Z7732,(R u65 Z129 65)⟩,⟨Z967,(R Z4924 u76 76),Z967,Z967⟩,⟨(R u38 Z1930 38),(R (R Z5520 u90 90) u126 126),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2731 113),(R (R Z7068 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3886,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1142,Z5057,Z1142,Z1142⟩,⟨Z2104,(R Z5763 u100 100),Z2104,Z2104⟩,⟨Z2978,(R (R Z7309 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R Z510 u90 90),(R Z4358 u120 120),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1397,(R Z5192 u126 126),Z1397,Z1397⟩,⟨(R Z2318 u47 47),Z6744,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3188,(R (R Z7520 u24 24) u88 88),Z3188,Z3188⟩⟩,⟨⟨Z713,(R Z4746 u76 76),Z713,Z713⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),Z5315,(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,⟨(R u113 Z2532 113),Z6866,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3437,(R (R Z7623 u44 44) u108 108),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,Z7663,(R u65 Z20 65)⟩,⟨(R u79 Z744 79),Z4795,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1758,(R Z5349 u120 120),Z1758,Z1758⟩,⟨(R u113 Z2570 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3764,Z7764,(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1021 u88 88),(R Z4959 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2001 u47 47),(R Z5568 u90 90),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R (R Z2801 u120 120) u126 126),Z7104,(R (R Z2801 u120 120) u126 126),(R (R Z2801 u120 120) u126 126)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4054 u76 76),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1280,(R Z5085 u120 120),Z1280,Z1280⟩,⟨Z2141,(R (R Z5788 u100 100) u126 126),Z2141,Z2141⟩,⟨(R u127 Z3045 127),Z7396,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4458 u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5228 u90 90),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2356 38),Z6792,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3250 127),(R (R Z7544 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3578,(R (R Z7692 u44 44) u108 108),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u79 Z786 79),(R Z4866 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1815 u100 100),(R Z5405 u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2634 113),Z6980,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z244,Z3830,Z7799,Z244⟩,⟨Z1071,(R Z4987 u76 76),Z1071,Z1071⟩,⟨(R u38 Z2032 38),(R Z5609 u100 100),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z2852 127),Z7135,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4150 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1304,(R Z5117 u100 100),Z1304,Z1304⟩,⟨Z2179,(R Z5849 u126 126),Z2179,Z2179⟩,⟨(R Z3097 u44 44),(R (R Z7489 u24 24) u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4587 u100 100) u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1483,(R Z5273 u100 100),Z1483,Z1483⟩,⟨Z2387,Z6819,Z2387,Z2387⟩,⟨(R u127 Z3296 127),(R (R Z7563 u24 24) u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,Z7715,(R u1 Z91 1)⟩,⟨(R Z940 u17 17),(R Z4905 u76 76),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1912,Z5481,Z1912,Z1912⟩,⟨(R (R Z2694 u100 100) u120 120),Z7012,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨Z285,Z3868,(R (R Z7834 u44 44) u108 108),Z285⟩,⟨Z1110,(R Z5038 u76 76),Z1110,Z1110⟩,⟨Z2048,(R Z5665 u100 100),Z2048,Z2048⟩,⟨(R u113 Z2943 113),Z7162,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z462,Z4294,Z462,Z462⟩,⟨Z1376,Z5165,Z1376,Z1376⟩,⟨Z2231,Z6727,Z2231,Z2231⟩,⟨(R u63 Z3126 63),(R (R (R (R Z7507 u24 24) u44 44) u88 88) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z697,(R (R Z4726 u120 120) u126 126),Z697,Z697⟩,⟨Z1510,Z5303,Z1510,Z1510⟩,⟨(R (R Z2503 u108 108) u111 111),Z6846,(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,⟨Z3394,Z7596,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z146,Z3697,Z7739,Z146⟩,⟨(R u18 Z973 18),(R Z4932 u76 76),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u38 Z1934 38),(R (R Z5529 u90 90) u120 120),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2739 113),(R (R Z7084 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3986,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1167,Z5066,Z1167,Z1167⟩,⟨Z2110,(R (R Z5767 u100 100) u126 126),Z2110,Z2110⟩,⟨Z2990,(R (R Z7313 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4382 u90 90) u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u32 Z1401 32),Z5201,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2328,Z6764,Z2328,Z2328⟩,⟨Z3197,(R (R Z7524 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z717,(R (R Z4750 u76 76) u126 126),Z717,Z717⟩,⟨(R u32 Z1618 32),(R Z5326 u126 126),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u113 Z2536 113),(R (R Z6875 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3456,Z7629,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3521,Z7671,(R u65 Z24 65)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z4816 u90 90) u100 100),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R Z1762 u100 100),(R Z5377 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2593 u82 82),(R (R Z6952 u24 24) u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u1 Z206 1),Z3771,Z7768,(R u1 Z206 1)⟩,⟨(R Z1048 u17 17),(R (R Z4966 u76 76) u90 90),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2007,(R Z5573 u90 90),Z2007,Z2007⟩,⟨(R (R (R Z2805 u102 102) u120 120) u126 126),Z7111,(R (R (R Z2805 u102 102) u120 120) u126 126),(R (R (R Z2805 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z386,(R (R Z4066 u76 76) u90 90),Z386,Z386⟩,⟨(R Z1286 u90 90),(R Z5092 u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2145,Z5828,Z2145,Z2145⟩,⟨(R u127 Z3056 127),(R (R Z7402 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z618,Z4498,Z618,Z618⟩,⟨Z1464,(R (R Z5232 u90 90) u120 120),Z1464,Z1464⟩,⟨Z2360,(R (R Z6796 u24 24) u88 88),Z2360,Z2360⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),(R (R Z7550 u24 24) u88 88),(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3595,Z7696,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4882 u126 126),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1822,(R Z5414 u126 126),Z1822,Z1822⟩,⟨Z2647,(R (R Z6987 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨Z255,Z3847,(R (R Z7810 u44 44) u108 108),Z255⟩,⟨Z1076,(R (R Z5001 u76 76) u126 126),Z1076,Z1076⟩,⟨Z2036,(R Z5615 u100 100),Z2036,Z2036⟩,⟨Z2880,Z7141,Z2880,Z2880⟩⟩,⟨⟨Z429,Z4202,Z429,Z429⟩,⟨(R u18 Z1308 18),Z5134,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R Z2183 u108 108),(R Z5862 u126 126),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3108,(R (R Z7494 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨Z671,(R Z4646 u126 126),Z671,Z671⟩,⟨Z1493,Z5285,Z1493,Z1493⟩,⟨(R (R Z2398 u102 102) u126 126),Z6828,(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨Z3319,Z7567,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z113,Z3644,(R (R Z7723 u44 44) u108 108),Z113⟩,⟨Z950,(R (R Z4911 u76 76) u100 100),Z950,Z950⟩,⟨(R Z1920 u102 102),Z5492,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2698 u100 100) u120 120),Z7020,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨(R Z295 u102 102),Z3876,(R (R Z7843 u44 44) u108 108),(R Z295 u102 102)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5047 u76 76),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R Z5671 u100 100) u126 126),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2953 113),(R (R Z7166 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z478,(R Z4302 u120 120),Z478,Z478⟩,⟨Z1383,(R Z5175 u120 120),Z1383,Z1383⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z6734 u24 24) u88 88),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u127 Z3162 127),(R (R Z7511 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z705,(R Z4736 u76 76),Z705,Z705⟩,⟨(R u32 Z1514 32),(R Z5307 u120 120),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6853,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3403,Z7604,Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z160,Z3719,Z7746,Z160⟩,⟨(R u18 Z984 18),(R (R Z4936 u76 76) u126 126),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u38 Z1938 38),(R (R Z5544 u90 90) u100 100),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2750,(R (R Z7088 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u79 Z340 79),Z4002,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5070 u120 120),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2116,(R (R Z5773 u100 100) u126 126),Z2116,Z2116⟩,⟨(R (R Z3013 u90 90) u126 126),(R (R Z7318 u24 24) u88 88),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4402 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 Z1407 32),(R Z5208 u90 90),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2339,(R (R Z6774 u44 44) u108 108),Z2339,Z2339⟩,⟨Z3201,(R (R Z7528 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨Z721,(R Z4758 u100 100),Z721,Z721⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),(R Z5332 u90 90),(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨Z2541,Z6880,Z2541,Z2541⟩,⟨Z3465,Z7639,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3528,(R (R Z7679 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u32 (R u15 Z761 15) 32),(R (R Z4823 u90 90) u120 120),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1785,(R (R Z5381 u100 100) u126 126),Z1785,Z1785⟩,⟨(R u49 Z2607 49),(R (R Z6958 u24 24) u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3794,Z7780,(R u65 Z225 65)⟩,⟨Z1057,(R (R Z4972 u76 76) u90 90),Z1057,Z1057⟩,⟨Z2015,(R Z5579 u90 90),Z2015,Z2015⟩,⟨(R u63 Z2820 63),(R (R Z7123 u44 44) u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z397,(R Z4106 u76 76),Z397,Z397⟩,⟨Z1292,(R (R Z5105 u90 90) u100 100),Z1292,Z1292⟩,⟨Z2155,(R (R Z5836 u120 120) u126 126),Z2155,Z2155⟩,⟨(R u127 Z3063 127),(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4568 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1469 u31 31),(R Z5244 u120 120),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2364,(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),Z2364,Z2364⟩,⟨(R u63 Z3267 63),(R (R Z7555 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,Z7702,(R u65 Z63 65)⟩,⟨(R u18 (R Z886 u17 17) 18),(R Z4888 u126 126),(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨Z1830,(R Z5424 u90 90),Z1830,Z1830⟩,⟨Z2664,Z6993,Z2664,Z2664⟩⟩,⟨⟨(R u38 Z262 38),Z3858,(R (R Z7823 u44 44) u108 108),(R u38 Z262 38)⟩,⟨Z1084,(R (R (R Z5018 u76 76) u100 100) u120 120),Z1084,Z1084⟩,⟨Z2040,(R Z5629 u120 120),Z2040,Z2040⟩,⟨(R Z2884 u24 24),Z7148,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z441 65),Z4238,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,(R Z5149 u100 100),Z1356,Z1356⟩,⟨Z2187,(R Z5869 u120 120),Z2187,Z2187⟩,⟨(R Z3118 u108 108),(R (R Z7498 u24 24) u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z688,(R Z4672 u126 126),Z688,Z688⟩,⟨(R Z1497 u95 95),Z5293,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2477 u44 44) u47 47),Z6835,(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,⟨Z3325,Z7578,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,Z7727,(R u65 Z118 65)⟩,⟨Z961,(R Z4919 u76 76),Z961,Z961⟩,⟨(R u38 Z1926 38),(R Z5514 u90 90),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2706 49),(R (R Z7030 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3881,(R (R Z7847 u44 44) u108 108),(R Z299 u102 102)⟩,⟨(R Z1127 u82 82),(R (R Z5053 u76 76) u126 126),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R Z5705 u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨Z2961,Z7172,Z2961,Z2961⟩⟩,⟨⟨Z503,Z4322,Z503,Z503⟩,⟨(R Z1392 u95 95),(R Z5187 u120 120),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2300,Z6738,Z2300,Z2300⟩,⟨(R u127 Z3166 127),(R (R Z7515 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z709,(R (R Z4741 u76 76) u100 100),Z709,Z709⟩,⟨Z1519,(R (R Z5311 u120 120) u126 126),Z1519,Z1519⟩,⟨(R u113 Z2528 113),Z6861,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3420,(R (R Z7613 u44 44) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z165,Z3739,Z7752,Z165⟩,⟨Z1004,(R Z4944 u76 76),Z1004,Z1004⟩,⟨(R u38 Z1942 38),(R (R (R Z5548 u90 90) u100 100) u120 120),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u38 Z2761 38),(R (R Z7093 u24 24) u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u79 Z346 79),Z4026,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1235,(R Z5074 u90 90),Z1235,Z1235⟩,⟨Z2125,(R (R Z5780 u100 100) u120 120),Z2125,Z2125⟩,⟨Z3018,Z7330,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z556 79),(R Z4414 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 Z1413 32),Z5215,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2345 u111 111),Z6780,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3233 63),(R (R Z7533 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4777,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5336 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6889,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3491,Z7645,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3500,(R (R Z7655 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z4782,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1712,Z5344,Z1712,Z1712⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6919,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3761,(R (R Z7760 u44 44) u108 108),(R Z190 u100 100)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4950 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u38 Z1949 38),(R (R Z5563 u90 90) u120 120),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u38 Z2769 38),Z7098,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨Z375,Z4042,Z375,Z375⟩,⟨Z1273,Z5082,Z1273,Z1273⟩,⟨Z2134,(R (R Z5785 u100 100) u126 126),Z2134,Z2134⟩,⟨(R u63 Z3031 63),Z7351,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z579,Z4438,Z579,Z579⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5222 u90 90),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2351,Z6789,Z2351,Z2351⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),(R (R Z7539 u24 24) u88 88),(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,Z7689,(R u65 Z34 65)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z4861 u100 100),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1812 u100 100),(R Z5400 u120 120),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2624 113),Z6974,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3826,Z7792,(R u65 Z237 65)⟩,⟨Z1065,(R (R (R Z4978 u76 76) u90 90) u126 126),Z1065,Z1065⟩,⟨(R Z2029 u111 111),(R (R Z5584 u90 90) u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z2847 127),Z7131,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4130,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u18 Z1299 18),(R (R Z5112 u90 90) u120 120),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2170,(R Z5844 u120 120),Z2170,Z2170⟩,⟨(R Z3094 u44 44),Z7461,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4582 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1480,(R Z5270 u100 100),Z1480,Z1480⟩,⟨Z2375,Z6807,Z2375,Z2375⟩,⟨(R u63 Z3272 63),(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3620,Z7710,(R Z87 u82 82)⟩,⟨Z922,(R (R Z4902 u120 120) u126 126),Z922,Z922⟩,⟨Z1871,(R Z5466 u100 100),Z1871,Z1871⟩,⟨Z2671,(R (R Z7004 u44 44) u108 108),Z2671,Z2671⟩⟩,⟨⟨Z276,Z3863,Z7828,Z276⟩,⟨(R u18 Z1095 18),(R (R Z5033 u76 76) u120 120),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u38 Z2045 38),Z5648,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u49 Z2930 49),Z7157,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4262,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1370,(R (R Z5154 u100 100) u120 120),Z1370,Z1370⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z6717 u24 24) u88 88),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R Z3123 u108 108),(R (R Z7503 u24 24) u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z694,(R Z4710 u120 120),Z694,Z694⟩,⟨(R u32 Z1503 32),Z5299,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2500,Z6841,Z2500,Z2500⟩,⟨Z3357,Z7587,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,Z7734,(R u65 Z130 65)⟩,⟨Z969,(R (R Z4927 u76 76) u100 100),Z969,Z969⟩,⟨(R u38 Z1931 38),(R (R Z5522 u90 90) u100 100),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2732 113),Z7080,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z317 15),(R Z3974 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1148,(R Z5059 u90 90),Z1148,Z1148⟩,⟨Z2107,(R Z5764 u100 100),Z2107,Z2107⟩,⟨Z2981,(R (R Z7310 u24 24) u88 88),Z2981,Z2981⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4362,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1398,(R Z5194 u90 90),Z1398,Z1398⟩,⟨(R Z2319 u47 47),Z6745,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3194,(R (R Z7521 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨Z714,(R Z4747 u76 76),Z714,Z714⟩,⟨(R (R (R Z1549 u90 90) u96 96) u126 126),(R Z5317 u100 100),(R (R (R Z1549 u90 90) u96 96) u126 126),(R (R (R Z1549 u90 90) u96 96) u126 126)⟩,⟨(R u113 Z2533 113),Z6867,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3445,(R (R Z7624 u44 44) u108 108),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3510,Z7665,(R u65 Z21 65)⟩,⟨(R u79 Z747 79),(R Z4796 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5362 u126 126),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2572 113),(R (R Z6948 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z194,Z3765,Z7765,Z194⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4962 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2002 u47 47),(R (R Z5569 u90 90) u120 120),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7105,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4058 u76 76),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1282 u90 90),Z5086,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2142,Z5819,Z2142,Z2142⟩,⟨(R u127 Z3049 127),(R (R Z7398 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4466 u126 126),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1447,(R Z5229 u90 90),Z1447,Z1447⟩,⟨(R u38 Z2357 38),(R (R Z6793 u24 24) u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3253 127),(R (R Z7545 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,Z7693,(R u1 Z39 1)⟩,⟨(R u79 Z788 79),(R (R Z4867 u100 100) u126 126),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1817,(R Z5409 u120 120),Z1817,Z1817⟩,⟨(R u113 Z2635 113),Z6982,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z247,Z3831,Z7801,Z247⟩,⟨Z1072,(R (R Z4988 u76 76) u120 120),Z1072,Z1072⟩,⟨(R u38 Z2033 38),(R Z5610 u100 100),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z2855 u120 120),Z7136,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4186 u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u18 Z1305 18),Z5125,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2180,(R Z5850 u120 120),Z2180,Z2180⟩,⟨Z3099,(R (R Z7490 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z659 79),Z4630,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1490,(R (R Z5274 u100 100) u120 120),Z1490,Z1490⟩,⟨(R (R Z2395 u102 102) u126 126),Z6820,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u126 126),(R (R Z7564 u24 24) u88 88),(R (R (R Z3316 u96 96) u120 120) u126 126),(R (R (R Z3316 u96 96) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,Z7717,(R u1 Z92 1)⟩,⟨(R Z941 u17 17),(R Z4906 u76 76),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1913,Z5489,Z1913,Z1913⟩,⟨(R Z2695 u120 120),Z7014,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z287,Z3873,(R (R Z7835 u44 44) u108 108),Z287⟩,⟨Z1111,(R (R Z5039 u76 76) u120 120),Z1111,Z1111⟩,⟨Z2049,(R Z5668 u100 100),Z2049,Z2049⟩,⟨(R u113 Z2946 113),(R (R Z7163 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z471,Z4296,Z471,Z471⟩,⟨Z1377,(R Z5169 u120 120),Z1377,Z1377⟩,⟨Z2235,Z6729,Z2235,Z2235⟩,⟨(R u63 Z3127 63),(R (R Z7508 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z702,(R Z4733 u76 76),Z702,Z702⟩,⟨(R u32 Z1511 32),(R Z5304 u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2504 u111 111),Z6848,(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3395,(R (R Z7600 u44 44) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z152,Z3703,Z7741,Z152⟩,⟨(R u18 Z974 18),(R Z4933 u76 76),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u38 Z1935 38),(R Z5530 u90 90),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2743 113),(R (R Z7085 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3990,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1168,Z5067,Z1168,Z1168⟩,⟨Z2112,(R Z5770 u100 100),Z2112,Z2112⟩,⟨Z2994,(R (R Z7314 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4383 u90 90) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1404,Z5204,Z1404,Z1404⟩,⟨Z2329,(R (R Z6765 u24 24) u88 88),Z2329,Z2329⟩,⟨Z3198,(R (R Z7525 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z718,Z4751,Z718,Z718⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),(R Z5327 u90 90),(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨(R u113 Z2537 113),(R (R Z6876 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3458,Z7631,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3522,Z7672,(R u65 Z25 65)⟩,⟨Z758,(R Z4818 u90 90),Z758,Z758⟩,⟨(R Z1763 u102 102),(R Z5378 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2595 49),(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3773,(R (R Z7777 u44 44) u108 108),(R u1 Z211 1)⟩,⟨Z1051,(R (R Z4967 u76 76) u90 90),Z1051,Z1051⟩,⟨Z2009,(R (R Z5574 u90 90) u120 120),Z2009,Z2009⟩,⟨Z2806,(R (R Z7113 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z390,(R Z4070 u76 76),Z390,Z390⟩,⟨Z1287,Z5095,Z1287,Z1287⟩,⟨Z2146,(R Z5829 u120 120),Z2146,Z2146⟩,⟨(R u127 Z3057 127),(R (R Z7403 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4502 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1465,(R Z5233 u90 90),Z1465,Z1465⟩,⟨Z2361,(R (R Z6798 u24 24) u88 88),Z2361,Z2361⟩,⟨Z3264,(R (R Z7551 u24 24) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3602,Z7698,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4884,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1824,(R Z5415 u120 120),Z1824,Z1824⟩,⟨Z2652,Z6988,Z2652,Z2652⟩⟩,⟨⟨(R u38 Z256 38),Z3848,(R (R Z7811 u44 44) u108 108),(R u38 Z256 38)⟩,⟨(R u18 Z1081 18),(R (R Z5013 u76 76) u100 100),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2037,(R (R Z5616 u100 100) u126 126),Z2037,Z2037⟩,⟨(R Z2881 u24 24),Z7143,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z434 65),Z4206,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1311,(R Z5135 u120 120),Z1311,Z1311⟩,⟨(R Z2184 u108 108),(R Z5863 u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3110,(R (R Z7495 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨Z676,Z4652,Z676,Z676⟩,⟨(R Z1494 u95 95),Z5288,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R (R Z2399 u102 102) u126 126),Z6830,(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨Z3320,Z7571,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R (R Z7724 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z951,(R Z4914 u76 76),Z951,Z951⟩,⟨(R Z1922 u102 102),(R Z5493 u126 126),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2699 u100 100) u120 120),(R (R Z7027 u44 44) u108 108),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨(R Z296 u102 102),Z3878,(R (R Z7844 u44 44) u108 108),(R Z296 u102 102)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5050 u76 76) u126 126),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z5690 u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2955 113),Z7168,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z483,(R Z4310 u126 126),Z483,Z483⟩,⟨(R Z1388 u95 95),(R Z5177 u126 126),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2240 u108 108) u111 111),Z6735,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u127 Z3163 127),(R (R Z7512 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z706,(R (R Z4737 u76 76) u90 90),Z706,Z706⟩,⟨(R u32 Z1515 32),Z5308,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2525 113),Z6854,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3412,(R (R Z7607 u44 44) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z161,Z3721,(R (R Z7749 u44 44) u108 108),Z161⟩,⟨(R u18 Z985 18),(R Z4937 u76 76),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u38 Z1939 38),(R (R Z5545 u90 90) u100 100),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2753,(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z341 79),(R Z4010 u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5071,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2119,(R (R Z5776 u100 100) u120 120),Z2119,Z2119⟩,⟨(R (R Z3014 u90 90) u126 126),(R (R Z7319 u24 24) u88 88),(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4404 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1410,Z5209,Z1410,Z1410⟩,⟨Z2340,Z6776,Z2340,Z2340⟩,⟨Z3202,(R (R Z7529 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨Z722,(R Z4767 u126 126),Z722,Z722⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),(R Z5333 u90 90),(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R u49 Z2542 49),Z6881,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3467,Z7642,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3536,(R (R Z7680 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u15 Z762 15),(R Z4824 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1788,Z5390,Z1788,Z1788⟩,⟨(R u49 Z2610 49),Z6960,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3799,(R (R Z7787 u44 44) u108 108),(R u65 Z226 65)⟩,⟨Z1058,(R (R Z4973 u76 76) u90 90),Z1058,Z1058⟩,⟨(R Z2024 u111 111),(R (R Z5580 u90 90) u126 126),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u63 Z2824 63),Z7124,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4110 u76 76) u120 120),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u18 Z1293 18),(R Z5107 u90 90),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2156,(R Z5837 u126 126),Z2156,Z2156⟩,⟨Z3068,(R (R Z7407 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨Z643,(R Z4570 u100 100),Z643,Z643⟩,⟨(R Z1470 u31 31),Z5245,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u38 Z2365 38),(R (R Z6802 u24 24) u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z7556 u24 24) u88 88),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,Z7703,(R u65 Z65 65)⟩,⟨(R u18 (R Z887 u17 17) 18),Z4894,(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨Z1831,(R Z5427 u90 90),Z1831,Z1831⟩,⟨Z2665,Z6994,Z2665,Z2665⟩⟩,⟨⟨(R u38 Z263 38),Z3859,(R (R Z7824 u44 44) u108 108),(R u38 Z263 38)⟩,⟨Z1085,(R (R Z5019 u76 76) u100 100),Z1085,Z1085⟩,⟨(R u38 Z2041 38),Z5634,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R Z2885 u24 24),Z7150,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u65 Z446 65),Z4246,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1357,(R Z5150 u100 100),Z1357,Z1357⟩,⟨(R Z2188 u108 108),(R (R Z5870 u120 120) u126 126),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3119,(R (R Z7499 u24 24) u88 88),Z3119,Z3119⟩⟩,⟨⟨Z689,(R Z4682 u120 120),Z689,Z689⟩,⟨(R Z1499 u95 95),Z5294,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2478 u47 47),Z6836,(R Z2478 u47 47),(R Z2478 u47 47)⟩,⟨Z3327,Z7579,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3677,Z7728,(R u65 Z126 65)⟩,⟨Z964,(R Z4921 u76 76),Z964,Z964⟩,⟨(R u38 Z1927 38),(R Z5517 u90 90),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2707 49),Z7032,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z300,Z3882,(R (R Z7848 u44 44) u108 108),Z300⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z5054 u76 76) u120 120),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2083,(R Z5707 u126 126),Z2083,Z2083⟩,⟨Z2965,Z7296,Z2965,Z2965⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4342,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1393 u95 95),Z5188,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2303,Z6739,Z2303,Z2303⟩,⟨(R Z3175 u126 126),(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z710,(R Z4743 u76 76),Z710,Z710⟩,⟨Z1525,(R Z5312 u126 126),Z1525,Z1525⟩,⟨(R u113 Z2529 113),Z6862,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3432,Z7617,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z173,Z3756,(R (R Z7754 u44 44) u108 108),Z173⟩,⟨Z1005,(R Z4945 u76 76),Z1005,Z1005⟩,⟨(R u38 Z1943 38),(R (R Z5549 u90 90) u100 100),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2762,(R (R Z7094 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨Z349,Z4030,Z349,Z349⟩,⟨Z1236,Z5075,Z1236,Z1236⟩,⟨Z2128,(R Z5781 u100 100),Z2128,Z2128⟩,⟨(R u63 Z3019 63),Z7333,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4416 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1414,Z5216,Z1414,Z1414⟩,⟨(R Z2347 u111 111),Z6781,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3234 63),(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4778,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5337 u90 90) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2546 49),Z6891,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3493,(R (R Z7647 u44 44) u108 108),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3501,Z7657,(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z742 79),(R Z4783 u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1723 38),Z5345,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2568 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3762,(R (R Z7761 u44 44) u108 108),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4951 u76 76) u126 126),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z1977,(R Z5564 u90 90),Z1977,Z1977⟩,⟨(R u38 Z2773 38),Z7100,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4046 u126 126),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1274,Z5083,Z1274,Z1274⟩,⟨Z2135,(R (R Z5786 u100 100) u120 120),Z2135,Z2135⟩,⟨(R u63 Z3035 63),(R (R Z7365 u44 44) u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z586,Z4450,Z586,Z586⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5225 u90 90) u100 100),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u38 Z2353 38),Z6790,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3248 127),(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z35,Z3572,Z7690,Z35⟩,⟨(R u15 Z767 15),(R Z4864 u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1813 u100 100),Z5401,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2632 113),Z6975,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3827,Z7793,(R u65 Z238 65)⟩,⟨Z1069,(R (R Z4981 u76 76) u100 100),Z1069,Z1069⟩,⟨Z2030,(R (R (R Z5585 u90 90) u120 120) u126 126),Z2030,Z2030⟩,⟨(R u127 Z2849 127),(R (R Z7132 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4134 u90 90),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u18 Z1302 18),(R Z5113 u90 90),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2171,(R Z5847 u120 120),Z2171,Z2171⟩,⟨(R Z3095 u44 44),(R (R Z7469 u44 44) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4584 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1481,(R Z5271 u100 100),Z1481,Z1481⟩,⟨Z2378,(R (R Z6813 u44 44) u108 108),Z2378,Z2378⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z7561 u24 24) u88 88),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨Z88,Z3632,(R (R Z7713 u44 44) u108 108),Z88⟩,⟨Z927,(R Z4903 u126 126),Z927,Z927⟩,⟨(R u38 Z1873 38),(R Z5469 u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2682,Z7009,Z2682,Z2682⟩⟩,⟨⟨Z281,Z3864,Z7830,Z281⟩,⟨Z1096,(R (R Z5035 u76 76) u126 126),Z1096,Z1096⟩,⟨(R u38 Z2046 38),(R Z5650 u120 120),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u49 Z2932 49),(R (R Z7158 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z455,Z4266,Z455,Z455⟩,⟨Z1371,(R Z5155 u100 100),Z1371,Z1371⟩,⟨Z2229,Z6722,Z2229,Z2229⟩,⟨Z3124,(R (R Z7504 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z695,(R Z4720 u126 126),Z695,Z695⟩,⟨(R u32 Z1504 32),(R Z5300 u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2501 u108 108) u111 111),(R (R Z6843 u44 44) u108 108),(R (R Z2501 u108 108) u111 111),(R (R Z2501 u108 108) u111 111)⟩,⟨Z3375,Z7588,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z139,Z3686,(R (R Z7736 u44 44) u108 108),Z139⟩,⟨Z970,(R Z4929 u76 76),Z970,Z970⟩,⟨(R u38 Z1932 38),(R Z5525 u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2733 113),(R (R Z7082 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3978,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z5063 u100 100),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2108,(R (R Z5765 u100 100) u120 120),Z2108,Z2108⟩,⟨Z2984,(R (R Z7311 u24 24) u88 88),Z2984,Z2984⟩⟩,⟨⟨Z512,(R Z4366 u126 126),Z512,Z512⟩,⟨(R u32 Z1399 32),Z5196,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2326,Z6746,Z2326,Z2326⟩,⟨Z3195,(R (R Z7522 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z715,(R (R Z4748 u76 76) u120 120),Z715,Z715⟩,⟨(R (R Z1550 u96 96) u126 126),Z5320,(R (R Z1550 u96 96) u126 126),(R (R Z1550 u96 96) u126 126)⟩,⟨(R u113 Z2534 113),Z6868,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3451,(R (R Z7625 u44 44) u108 108),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R (R Z7668 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u79 Z748 79),Z4806,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5374 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2573 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3767,Z7766,(R u1 Z200 1)⟩,⟨Z1023,(R Z4964 u76 76),Z1023,Z1023⟩,⟨Z2004,(R Z5570 u90 90),Z2004,Z2004⟩,⟨(R (R (R Z2803 u102 102) u120 120) u126 126),Z7106,(R (R (R Z2803 u102 102) u120 120) u126 126),(R (R (R Z2803 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z380,(R Z4060 u76 76),Z380,Z380⟩,⟨(R Z1283 u90 90),(R Z5087 u126 126),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2143,(R Z5820 u120 120),Z2143,Z2143⟩,⟨(R u127 Z3050 127),(R (R Z7400 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4476 u100 100),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1452,(R Z5230 u90 90),Z1452,Z1452⟩,⟨Z2358,(R (R Z6794 u24 24) u88 88),Z2358,Z2358⟩,⟨(R u127 Z3254 127),(R (R (R (R Z7547 u24 24) u44 44) u88 88) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,Z7694,(R u1 Z40 1)⟩,⟨(R u79 Z793 79),Z4876,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1819,(R Z5412 u120 120),Z1819,Z1819⟩,⟨(R u113 Z2636 113),Z6984,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z249,Z3832,(R (R Z7808 u44 44) u108 108),Z249⟩,⟨Z1074,(R Z4989 u76 76),Z1074,Z1074⟩,⟨(R u38 Z2034 38),(R Z5613 u100 100),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2860,Z7137,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z424 1),Z4190,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u18 Z1306 18),(R Z5128 u100 100),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2181,(R (R Z5851 u120 120) u126 126),Z2181,Z2181⟩,⟨Z3101,(R (R Z7491 u24 24) u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z660 79),Z4634,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1491,(R Z5275 u100 100),Z1491,Z1491⟩,⟨(R Z2396 u102 102),Z6826,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3317,(R (R Z7565 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3641,(R (R Z7718 u44 44) u108 108),(R u1 Z101 1)⟩,⟨Z948,(R (R Z4907 u76 76) u90 90),Z948,Z948⟩,⟨(R Z1918 u102 102),Z5490,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2696 u100 100) u120 120),(R (R Z7017 u44 44) u108 108),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨Z290,Z3874,(R (R Z7836 u44 44) u108 108),Z290⟩,⟨Z1112,(R Z5040 u76 76),Z1112,Z1112⟩,⟨Z2050,(R (R Z5669 u100 100) u120 120),Z2050,Z2050⟩,⟨(R u113 Z2947 113),(R (R Z7164 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z472,Z4298,Z472,Z472⟩,⟨Z1381,Z5173,Z1381,Z1381⟩,⟨(R (R Z2236 u108 108) u111 111),Z6732,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u63 Z3128 63),(R (R Z7509 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z703,(R Z4734 u76 76),Z703,Z703⟩,⟨(R u32 Z1512 32),Z5305,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R (R Z2505 u108 108) u111 111),Z6849,(R (R Z2505 u108 108) u111 111),(R (R Z2505 u108 108) u111 111)⟩,⟨Z3397,Z7601,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z158,Z3706,(R (R Z7743 u44 44) u108 108),Z158⟩,⟨Z979,(R (R Z4934 u76 76) u120 120),Z979,Z979⟩,⟨(R u38 Z1936 38),(R (R Z5531 u90 90) u126 126),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2744 113),(R (R Z7086 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z3994 u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1171,Z5068,Z1171,Z1171⟩,⟨Z2113,(R (R Z5771 u100 100) u120 120),Z2113,Z2113⟩,⟨Z3005,(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4384 u90 90) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 Z1405 32),(R Z5205 u120 120),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2330,Z6767,Z2330,Z2330⟩,⟨Z3199,(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),Z3199,Z3199⟩⟩,⟨⟨Z719,Z4752,Z719,Z719⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),(R Z5328 u90 90),(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨(R u113 Z2538 113),(R (R Z6877 u44 44) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3460,Z7636,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3524,(R (R Z7673 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u15 Z759 15),(R Z4819 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1765,(R (R Z5379 u100 100) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2597 49),(R (R Z6955 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3774,Z7778,(R u1 Z213 1)⟩,⟨Z1052,(R (R (R Z4969 u76 76) u90 90) u100 100),Z1052,Z1052⟩,⟨Z2010,(R Z5577 u90 90),Z2010,Z2010⟩,⟨(R u63 Z2814 63),Z7114,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z392,(R (R Z4082 u76 76) u100 100),Z392,Z392⟩,⟨(R u18 Z1290 18),(R Z5102 u90 90),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2153,(R Z5832 u120 120),Z2153,Z2153⟩,⟨(R u127 Z3061 127),(R (R Z7404 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4564 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1467,(R (R Z5234 u90 90) u126 126),Z1467,Z1467⟩,⟨(R u38 Z2362 38),(R (R Z6799 u24 24) u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3265 63),(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3613,(R (R Z7700 u44 44) u108 108),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z875 18),Z4885,(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z1825,(R (R Z5416 u120 120) u126 126),Z1825,Z1825⟩,⟨Z2656,Z6990,Z2656,Z2656⟩⟩,⟨⟨(R u38 Z260 38),Z3849,Z7813,(R u38 Z260 38)⟩,⟨(R u18 Z1082 18),(R (R Z5014 u76 76) u100 100),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2038,Z5625,Z2038,Z2038⟩,⟨(R Z2882 u24 24),Z7144,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4216 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,Z5136,Z1341,Z1341⟩,⟨(R Z2185 u108 108),(R Z5865 u126 126),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3112,(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),Z3112,Z3112⟩⟩,⟨⟨Z677,(R Z4662 u120 120),Z677,Z677⟩,⟨(R Z1495 u95 95),(R Z5289 u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R Z2400 u102 102) u126 126),Z6832,(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨Z3321,(R (R Z7573 u44 44) u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3654,(R (R Z7725 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z952,(R Z4917 u76 76),Z952,Z952⟩,⟨Z1923,(R Z5508 u126 126),Z1923,Z1923⟩,⟨Z2700,(R (R Z7028 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R Z297 u102 102),Z3879,(R (R Z7845 u44 44) u108 108),(R Z297 u102 102)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z5051 u76 76) u120 120),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5692 u126 126),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u113 Z2956 113),Z7169,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z484,(R Z4314 u90 90),Z484,Z484⟩,⟨(R Z1389 u95 95),Z5183,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2241 u111 111),Z6736,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3164 127),(R (R Z7513 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z707,(R Z4738 u76 76),Z707,Z707⟩,⟨(R u32 Z1516 32),(R Z5309 u126 126),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2526 113),(R (R Z6858 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3417,Z7608,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z162,Z3722,Z7750,Z162⟩,⟨(R u18 Z986 18),(R (R Z4938 u76 76) u90 90),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u38 Z1940 38),(R (R Z5546 u90 90) u100 100),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2755,(R (R Z7091 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u79 Z343 79),Z4018,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5072 u126 126),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2121,(R (R Z5778 u100 100) u126 126),Z2121,Z2121⟩,⟨(R (R Z3016 u90 90) u126 126),Z7321,(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4406 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 Z1411 32),(R Z5212 u100 100),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R Z2343 u111 111),Z6778,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3203,(R (R Z7530 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨Z723,(R Z4770 u90 90),Z723,Z723⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5334 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),Z6882,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3488,Z7643,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3540,(R (R Z7681 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u15 Z763 15),(R (R Z4825 u90 90) u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1789,Z5393,Z1789,Z1789⟩,⟨(R u113 Z2621 113),Z6962,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3800,(R (R Z7788 u44 44) u108 108),(R u65 Z227 65)⟩,⟨Z1059,(R (R Z4975 u76 76) u90 90),Z1059,Z1059⟩,⟨(R Z2025 u111 111),(R (R Z5581 u90 90) u120 120),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u63 Z2826 63),Z7126,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z401,(R Z4114 u76 76),Z401,Z401⟩,⟨(R u18 Z1296 18),(R Z5108 u90 90),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2167,Z5839,Z2167,Z2167⟩,⟨Z3071,(R (R Z7408 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z645 79),(R Z4572 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1471 u31 31),(R Z5248 u100 100),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u38 Z2366 38),(R (R Z6803 u24 24) u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3269 63),(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3617,Z7704,(R u65 Z66 65)⟩,⟨(R u18 (R Z888 u17 17) 18),(R Z4897 u126 126),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1834,(R (R Z5428 u90 90) u120 120),Z1834,Z1834⟩,⟨Z2666,(R (R Z6996 u44 44) u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u38 Z267 38),Z3860,(R (R Z7825 u44 44) u108 108),(R u38 Z267 38)⟩,⟨Z1086,(R (R (R Z5020 u76 76) u100 100) u126 126),Z1086,Z1086⟩,⟨(R u38 Z2042 38),(R Z5635 u120 120),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2912,Z7151,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z447 65),(R Z4250 u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1364 u31 31),(R Z5151 u100 100),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2189,(R Z5871 u126 126),Z2189,Z2189⟩,⟨(R Z3120 u108 108),(R (R Z7500 u24 24) u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z690,Z4696,Z690,Z690⟩,⟨Z1500,(R Z5295 u120 120),Z1500,Z1500⟩,⟨(R (R Z2479 u44 44) u47 47),Z6837,(R (R Z2479 u44 44) u47 47),(R (R Z2479 u44 44) u47 47)⟩,⟨Z3328,Z7581,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,Z7729,(R u65 Z127 65)⟩,⟨Z965,(R Z4922 u76 76),Z965,Z965⟩,⟨(R u38 Z1928 38),(R (R Z5518 u90 90) u120 120),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2719 49),(R (R Z7054 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3884,Z7849,(R u15 Z308 15)⟩,⟨Z1129,(R (R (R Z5055 u76 76) u120 120) u126 126),Z1129,Z1129⟩,⟨Z2084,(R Z5761 u100 100),Z2084,Z2084⟩,⟨Z2966,(R (R Z7307 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4350,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1394,(R Z5189 u126 126),Z1394,Z1394⟩,⟨Z2304,Z6740,Z2304,Z2304⟩,⟨Z3182,(R (R Z7518 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨Z711,(R Z4744 u76 76),Z711,Z711⟩,⟨Z1534,(R Z5313 u90 90),Z1534,Z1534⟩,⟨(R u113 Z2530 113),(R (R Z6864 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3434,(R (R Z7618 u44 44) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z179,Z3758,Z7755,Z179⟩,⟨Z1006,(R Z4947 u76 76),Z1006,Z1006⟩,⟨(R u38 Z1944 38),(R (R (R Z5550 u90 90) u100 100) u126 126),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u38 Z2765 38),Z7095,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨Z353,Z4032,Z353,Z353⟩,⟨(R Z1256 u17 17),(R Z5078 u100 100),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2130,(R (R Z5782 u100 100) u126 126),Z2130,Z2130⟩,⟨(R u63 Z3023 63),(R (R Z7338 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4418 u90 90) u126 126),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1429,Z5218,Z1429,Z1429⟩,⟨Z2348,Z6782,Z2348,Z2348⟩,⟨(R u63 Z3237 63),(R (R Z7536 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4779,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5338 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6893,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3495,Z7648,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35442 ok35442)

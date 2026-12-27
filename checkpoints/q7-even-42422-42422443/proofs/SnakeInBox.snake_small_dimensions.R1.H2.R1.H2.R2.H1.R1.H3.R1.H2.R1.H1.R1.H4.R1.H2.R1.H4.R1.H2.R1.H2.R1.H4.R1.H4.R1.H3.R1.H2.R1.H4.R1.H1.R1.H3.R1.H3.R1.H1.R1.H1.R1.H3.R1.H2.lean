import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s35889 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 1044943972181000228) (lf 57349)) (node (lf 123156108116120) (lf 1008919572671741987) (lf 123156108116120) (lf 123156108116120)) (node (lf 59928551710733) (lf 138550545711168) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657386792662171752) (lf 14966898758) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5033271307) (lf 3211625) (lf 8707908131370195288106) (lf 5033271307)) (node (lf 133603213615283) (lf 102258876825616) (lf 133603213615283) (lf 133603213615283)) (node (lf 16577650839) (lf 1116994970222854202) (lf 16577650839) (lf 16577650839)) (node (lf 66528440393833) (lf 1098976173398310920) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15944596496403) (lf 136350381572112) (lf 945863680062013508) (lf 15944596496403)) (node (lf 94902964506261946789871642) (lf 7379535382582227583000) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1585320401457348640) (lf 1008916275210747976) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 9445872513900345131196) (lf 7231889365801174908940) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14698111123) (lf 927848737836482614) (lf 14698111123) (lf 14698111123)) (node (lf 13490495621) (lf 9150404801462079504412) (lf 13490495621) (lf 13490495621)) (node (lf 66527500755017) (lf 1004418175020449804) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178773) (lf 8707628896098669903892) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204359) (lf 3457353) (lf 129749620588580) (lf 1204359)) (node (lf 1892519) (lf 119859854573658) (lf 1892519) (lf 1892519)) (node (lf 1062962225558880396) (lf 1135020367875637326) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577880243) (lf 15838576735) (lf 16577880243) (lf 16577880243))) (node (node (lf 42333143932939) (lf 3195253) (lf 882806688208945208) (lf 42333143932939)) (node (lf 134702859493557) (lf 109958679560208) (lf 134702859493557) (lf 134702859493557)) (node (lf 1646745) (lf 1117002666804314176) (lf 1646745) (lf 1646745)) (node (lf 141303956283625) (lf 1062958370958917640) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 99516071190661) (lf 963853888912646168) (lf 115462277578826) (lf 99516071190661)) (node (lf 1126003273486385306) (lf 7896107267041817853976) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1876163) (lf 9298167931624653324364) (lf 1876163) (lf 1876163)) (node (lf 2105583) (lf 8707691942095406694412) (lf 2105583) (lf 2105583))) (node (node (lf 86322065875085) (lf 109962102112320) (lf 86322065875085) (lf 86322065875085)) (node (lf 113812943986823) (lf 1134992876326354972) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315742795) (lf 122606686879780) (lf 7315742795) (lf 7315742795)) (node (lf 3473695) (lf 127553281785876) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630618117) (lf 3195219) (lf 108862791794726) (lf 4630618117)) (node (lf 7315218469) (lf 927825091356721168) (lf 7315218469) (lf 7315218469)) (node (lf 12470404365078690807826) (lf 918834384642506806) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980549875) (lf 81366276538376) (lf 16980549875) (lf 16980549875))) (node (node (lf 1171471) (lf 3473789) (lf 7305793462074738245692) (lf 1171471)) (node (lf 101717107957911) (lf 1135026961187029008) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 1008923970718318656) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255266875) (lf 127550328897544) (lf 8255266875) (lf 8255266875))) (node (node (lf 14429659287) (lf 927848736091652124) (lf 134155988795496) (lf 14429659287)) (node (lf 139100906021021) (lf 9150512885654113337368) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852630117) (lf 1008926170815397978) (lf 7852630117) (lf 7852630117)) (node (lf 8658034753) (lf 7748524300655548481548) (lf 8658034753) (lf 8658034753))) (node (node (lf 778273) (lf 123151745310784) (lf 778273) (lf 778273)) (node (lf 1477237857281687560) (lf 8265069172313467502620) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 68727060930667) (lf 1004413778718703654) (lf 68727060930667) (lf 68727060930667)) (node (lf 3244331) (lf 1044926379994693668) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355835527) (lf 3342685) (lf 7305793452179133595690) (lf 13355835527)) (node (lf 1368207) (lf 102266661453840) (lf 1368207) (lf 1368207)) (node (lf 16443400341) (lf 9150503894947532996662) (lf 16443400341) (lf 16443400341)) (node (lf 8121147447) (lf 115454224138248) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 4295254032) (lf 8707809062073997606972) (lf 1204243)) (node (lf 66524279136281) (lf 819754098428919832) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839492374438441861196) (lf 8043699260418551283784) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 70926889558109) (lf 828739301008506892) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10268893333) (lf 119859855130714) (lf 10268893333) (lf 10268893333)) (node (lf 581699) (lf 9298275989428408090648) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 122606955347976) (lf 7047274535) (lf 7047274535)) (node (lf 3318163) (lf 8707908114877520871436) (lf 3318163) (lf 3318163))) (node (node (lf 1826959) (lf 1008916280780783688) (lf 1826959) (lf 1826959)) (node (lf 129206509478091) (lf 1008906384169500726) (lf 129206509478091) (lf 129206509478091)) (node (lf 138554371768524) (lf 14966784056) (lf 138554371768524) (lf 138554371768524)) (node (lf 3506487) (lf 101161244229668) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 548869) (lf 3178821) (lf 1062960569982205988) (lf 548869)) (node (lf 417827) (lf 113260637323342) (lf 417827) (lf 417827)) (node (lf 59929625468941) (lf 1008916279774150728) (lf 59929625468941) (lf 59929625468941)) (node (lf 1990771) (lf 14966931530) (lf 1990771) (lf 1990771))) (node (node (lf 9597722763) (lf 3244397) (lf 115460666966066) (lf 9597722763)) (node (lf 6863008549520194945170) (lf 112155286831120) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2040023) (lf 9150485882748046737466) (lf 2040023) (lf 2040023)) (node (lf 66528306077753) (lf 12616957960) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1243008891927830546) (lf 878287699444989976) (lf 111063962566726) (lf 1243008891927830546)) (node (lf 103916399648939) (lf 9297996766251510611992) (lf 103916399648939) (lf 103916399648939)) (node (lf 17248821409) (lf 1135017065582559304) (lf 17248821409) (lf 17248821409)) (node (lf 1153060609204256956) (lf 8560054939110678544396) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 8043618171440365453450) (lf 100066497790006) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8412634141899923931268) (lf 7600896313666168111132) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960349040712) (lf 1004406080929234964) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326229) (lf 101165002326036) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335435) (lf 3244363) (lf 1099008059235991588) (lf 1335435)) (node (lf 1908903) (lf 123158389456992) (lf 1908903) (lf 1908903)) (node (lf 12322920488879339945998) (lf 1135024765922148438) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9224480056519836713138) (lf 1062972121699680338) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5167521805) (lf 3252619) (lf 8707755016679445807160) (lf 5167521805)) (node (lf 1098981675520925874) (lf 981896874993221648) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711950489) (lf 981896874993221696) (lf 16711950489) (lf 16711950489)) (node (lf 16712114361) (lf 1044946171204288520) (lf 16712114361) (lf 16712114361))) (node (node (lf 12147990677) (lf 1008889885857439768) (lf 134153975529546) (lf 12147990677)) (node (lf 35738222026781) (lf 9150485864056349065240) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892547) (lf 8265105228598277226574) (lf 1892547) (lf 1892547)) (node (lf 2056415) (lf 103363488743436) (lf 2056415) (lf 2056415))) (node (node (lf 103914654638229) (lf 112155286855744) (lf 103914654638229) (lf 103914654638229)) (node (lf 8486466157489772093634) (lf 8043681221830785957916) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7181262891) (lf 122608700391460) (lf 7181262891) (lf 7181262891)) (node (lf 3195173) (lf 8707809040083765051412) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3342675) (lf 11140825126) (lf 10000375941)) (node (lf 4093943821) (lf 83570400100368) (lf 4093943821) (lf 4093943821)) (node (lf 16309215443) (lf 100063074844726) (lf 16309215443) (lf 16309215443)) (node (lf 16980582645) (lf 909808493555515400) (lf 16980582645) (lf 16980582645))) (node (node (lf 5301723147) (lf 3383707) (lf 8560172059089269456956) (lf 5301723147)) (node (lf 100617327796375) (lf 136347495825424) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126021967331803290) (lf 1008926169741606976) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16980599003) (lf 1099008059235991560) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642887) (lf 1008913529384468508) (lf 8707908153360427843666) (lf 14429642887)) (node (lf 138551150198940) (lf 963853890657894424) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852564517) (lf 1117015860944175200) (lf 7852564517) (lf 7852564517)) (node (lf 17249050873) (lf 9002920912068589207564) (lf 17249050873) (lf 17249050873))) (node (node (lf 516111) (lf 7516741696) (lf 516111) (lf 516111)) (node (lf 15638012101) (lf 9298122869240100470812) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930637) (lf 1099000915765919782) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391789) (lf 846770192460890148) (lf 3391789) (lf 3391789)))) (node (node (node (lf 891803995751956615) (lf 3440993) (lf 9002893906963499352106) (lf 891803995751956615)) (node (lf 130853293572238) (lf 113261777895440) (lf 130853293572238) (lf 130853293572238)) (node (lf 16443285653) (lf 963870383332311094) (lf 16443285653) (lf 16443285653)) (node (lf 7986667575) (lf 11140382728) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 109962102112272) (lf 8707908141265799938108) (lf 5570453523)) (node (lf 12416639157) (lf 1008905282778824728) (lf 12416639157) (lf 12416639157)) (node (lf 12839492374438441746460) (lf 9298077857433082495048) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 68726792364093) (lf 909804095509135372) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12416458905) (lf 13087703152) (lf 12416458905) (lf 12416458905)) (node (lf 1630403) (lf 900818891990171676) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 122608700391432) (lf 16040927463) (lf 16040927463)) (node (lf 3482023) (lf 801722100888141844) (lf 3482023) (lf 3482023))) (node (node (lf 2214830097) (lf 109964249923656) (lf 2214830097) (lf 2214830097)) (node (lf 129207314800843) (lf 900822192135667770) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 1004410481660166204) (lf 7584211023) (lf 7584211023)) (node (lf 3391803) (lf 12616957988) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286739) (lf 3293509) (lf 15570108452) (lf 286739)) (node (lf 1315106069256880132) (lf 981902379597906006) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 130305886871749) (lf 927853685504589900) (lf 130305886871749) (lf 130305886871749)) (node (lf 8255332403) (lf 14093533247) (lf 8255332403) (lf 8255332403))) (node (node (lf 11476787339) (lf 3408241) (lf 8707809056576439468082) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 123151745286160) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101255833) (lf 1116994970223247418) (lf 15101255833) (lf 15101255833)) (node (lf 13872496543863466164280) (lf 891820483057057800) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 86321931657363) (lf 83567380529176) (lf 127556637229126) (lf 86321931657363)) (node (lf 138001394393259) (lf 963853888912883736) (lf 138001394393259) (lf 138001394393259)) (node (lf 942181) (lf 9298086866831360507980) (lf 942181) (lf 942181)) (node (lf 1056863) (lf 801717705660317708) (lf 1056863) (lf 1056863))) (node (node (lf 51129505521685) (lf 900827140340645946) (lf 51129505521685) (lf 51129505521685)) (node (lf 56630687948871) (lf 9297996768450533867548) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257865) (lf 9932890132) (lf 15638257865) (lf 15638257865)) (node (lf 3522841) (lf 108861583835156) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 97867675353126) (lf 7158066364012550996100)) (node (lf 7181131819) (lf 1135043458626453624) (lf 7181131819) (lf 7181131819)) (node (lf 1071978770998051014) (lf 123157382824032) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13724936103172250681444) (lf 765688905285599240) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 112710479093899) (lf 3506553) (lf 115461069619256) (lf 112710479093899)) (node (lf 1098981675520925844) (lf 1135019264605519888) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 51133398278219) (lf 1135019264605519936) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360888) (lf 753672) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1677910035) (lf 1116999920173121560) (lf 14093615186) (lf 1677910035)) (node (lf 68723570860061) (lf 8043699234030272217112) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925283) (lf 1008919573745631310) (lf 1925283) (lf 1925283)) (node (lf 1153058960071049438) (lf 7305793435686459179020) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 720662262378037388) (lf 113254932701248) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8486466157489704943750) (lf 9298059818845317169180) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 778276) (lf 15906726059) (lf 15906726059)) (node (lf 3326245) (lf 765703198936973348) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1105927) (lf 3473751) (lf 6936804527508742930474) (lf 1105927)) (node (lf 1351112876378849292) (lf 85766202163216) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 16309182611) (lf 7600959378354602573878) (lf 16309182611) (lf 16309182611)) (node (lf 16980549861) (lf 91262015537160) (lf 16980549861) (lf 16980549861))) (node (node (lf 1171591) (lf 3506559) (lf 111063291478076) (lf 1171591)) (node (lf 828762948696850582) (lf 702645109048705048) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332555816989) (lf 123152819290176) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250203) (lf 6789068428839538032652) (lf 16846250203) (lf 16846250203))) (node (node (lf 13745439023113) (lf 1135014318951071772) (lf 1099005860212703324) (lf 13745439023113)) (node (lf 516155) (lf 981868289167409176) (lf 516155) (lf 516155)) (node (lf 15638241477) (lf 14965792804) (lf 15638241477) (lf 15638241477)) (node (lf 3162371) (lf 129751768203276) (lf 3162371) (lf 3162371))) (node (node (lf 1319063) (lf 136352529055808) (lf 1319063) (lf 1319063)) (node (lf 58829174317131) (lf 1008892085954936860) (lf 58829174317131) (lf 58829174317131)) (node (lf 110016824881924623630630988) (lf 14966669354) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3522861) (lf 1044928579017981988) (lf 3522861) (lf 3522861)))) (node (node (node (lf 40133852274697) (lf 3539297) (lf 115460130095146) (lf 40133852274697)) (node (lf 11289920815357227327522) (lf 136351522422800) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 12618104422856248672326) (lf 9298167919530025418806) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130743) (lf 891806189405683720) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 117660831105040) (lf 108864805060676) (lf 12013707411)) (node (lf 16711622839) (lf 819738699360550936) (lf 16711622839) (lf 16711622839)) (node (lf 778327) (lf 9150512912042392404040) (lf 778327) (lf 778327)) (node (lf 139105067245805) (lf 1044912086343516172) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107144219) (lf 136352529547384) (lf 6107144219) (lf 6107144219)) (node (lf 11953940561512800755778) (lf 1008905283047260188) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16040911047) (lf 778248) (lf 16040911047) (lf 16040911047)) (node (lf 3293449) (lf 9932406804) (lf 3293449) (lf 3293449))) (node (node (lf 4362346521) (lf 1135017070347386952) (lf 4362346521) (lf 4362346521)) (node (lf 8634058123378647646346) (lf 109963242963008) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1958123) (lf 1004411581708681284) (lf 1958123) (lf 1958123)) (node (lf 3522875) (lf 909834881834975268) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 1044950569250865188) (lf 1204357)) (node (lf 1324114368157466630) (lf 1117010368419266646) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 129756131049668) (lf 1117004869854494796) (lf 129756131049668) (lf 129756131049668)) (node (lf 16846332147) (lf 1826908) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624500363) (lf 3506545) (lf 846777891189915704) (lf 13624500363)) (node (lf 103915996995733) (lf 918844280247222288) (lf 103915996995733) (lf 103915996995733)) (node (lf 1843401) (lf 963880277192015936) (lf 1843401) (lf 1843401)) (node (lf 16712130805) (lf 909835981346619400) (lf 16712130805) (lf 16712130805))) (node (node (lf 12147925139) (lf 900827138058944536) (lf 8707809067571555745862) (lf 12147925139)) (node (lf 138001260044443) (lf 1116976278525181976) (lf 138001260044443) (lf 138001260044443)) (node (lf 106994141370981130044981282) (lf 981896876469731404) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 909407) (lf 7453313345080875483148) (lf 909407) (lf 909407))) (node (node (lf 51131384569869) (lf 1008908582051905594) (lf 51131384569869) (lf 51131384569869)) (node (lf 98531217785703672605851654) (lf 963856087936139292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016073) (lf 1044916484390510612) (lf 16712016073) (lf 16712016073)) (node (lf 3473693) (lf 8560199058696801173524) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3457359) (lf 103365233573926) (lf 2483101701)) (node (lf 15771984011) (lf 837753097467133968) (lf 15771984011) (lf 15771984011)) (node (lf 1728595) (lf 138550545711216) (lf 1728595) (lf 1728595)) (node (lf 1675407238955417700) (lf 945832893064773640) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 112159649513604) (lf 3375485) (lf 134152767569976) (lf 112159649513604)) (node (lf 93696104730989123407855638) (lf 1008923970718318608) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 113257214492736) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 115454895603720) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838921751) (lf 878304192388087836) (lf 15570108508) (lf 5838921751)) (node (lf 8389107741) (lf 9298077831044803428376) (lf 8389107741) (lf 8389107741)) (node (lf 7315726437) (lf 9298140915524447191126) (lf 7315726437) (lf 7315726437)) (node (lf 8658067553) (lf 8560172032700990390284) (lf 8658067553) (lf 8658067553))) (node (node (lf 846764701413179532) (lf 117660831105088) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 57729259986953) (lf 8265060165114212745244) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250155) (lf 129749620351012) (lf 16846250155) (lf 16846250155)) (node (lf 3309863) (lf 891803990382395428) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617368583) (lf 3178845) (lf 9002839863767970807850) (lf 2617368583)) (node (lf 1351139265865875468) (lf 85769423388688) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 2007251) (lf 9150485880549023481910) (lf 2007251) (lf 2007251)) (node (lf 9298276040563618513076) (lf 107756703219720) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1224988445433233416) (lf 13087703056) (lf 12617220156) (lf 1224988445433233416)) (node (lf 1107986125593821334) (lf 8264843990133075312664) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725987057741) (lf 138546787516480) (lf 68725987057741) (lf 68725987057741)) (node (lf 2072701) (lf 8559955859918876213260) (lf 2072701) (lf 2072701))) (node (node (lf 31338296188937) (lf 109963242963011) (lf 31338296188937) (lf 31338296188937)) (node (lf 96718788228421268288241696) (lf 9150593950447406153752) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1099008067021611204) (lf 122604941836296) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3252619) (lf 9002956940865608237068) (lf 3252619) (lf 3252619))) (node (node (lf 1269903) (lf 927851479636181059) (lf 1269903) (lf 1269903)) (node (lf 99740291179273090748661770) (lf 1134992876326748188) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 138554371817700) (lf 1004418177570586674) (lf 138554371817700) (lf 138554371817700)) (node (lf 3277107) (lf 1044932977064558628) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1138699) (lf 3260771) (lf 134151828045866) (lf 1138699)) (node (lf 102816619602099) (lf 963870381587218448) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038389123694614) (lf 918836583665762362) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781943) (lf 1062942977795899400) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 123156241842192) (lf 13154091076) (lf 14161240211)) (node (lf 1116994424628740248) (lf 8264961083723387158552) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1827031) (lf 8265123239698251857992) (lf 1827031) (lf 1827031)) (node (lf 141304224719037) (lf 91268860657676) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537361547) (lf 878304194132918326) (lf 10537361547) (lf 10537361547)) (node (lf 11953940561512599404548) (lf 819740898383806492) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15503777959) (lf 1004400582834143244) (lf 15503777959) (lf 15503777959)) (node (lf 3457297) (lf 1062930883167944724) (lf 3457297) (lf 3457297))) (node (node (lf 6510092321) (lf 1117004870861127756) (lf 6510092321) (lf 6510092321)) (node (lf 59928551710789) (lf 119858847760448) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856946281) (lf 1062972120760156228) (lf 62129856946281) (lf 62129856946281)) (node (lf 3350935) (lf 1062957271447273508) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 1062958370958917668) (lf 90117)) (node (lf 303139) (lf 1008919577168183374) (lf 303139) (lf 303139)) (node (lf 59929625468997) (lf 918844287226576968) (lf 59929625468997) (lf 59929625468997)) (node (lf 1657395039200723052) (lf 1004418178912763974) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 2885804043) (lf 3260777) (lf 9003056036550084984874) (lf 2885804043)) (node (lf 133602810945683) (lf 900822184887795728) (lf 133602810945683) (lf 133602810945683)) (node (lf 9076798001593970114710) (lf 1135009369000771642) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393785) (lf 12348489736) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 15944596496389) (lf 136352529055760) (lf 1044942872669552708) (lf 15944596496389)) (node (lf 94905178124558541550665770) (lf 7527109335172172431384) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12987084341976450695200) (lf 9150593976835685220424) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060609606975676) (lf 7453250294686092181516) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12550627467) (lf 963877534855512118) (lf 12550627467) (lf 12550627467)) (node (lf 15369609413) (lf 837755296893321244) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642341) (lf 122605478903828) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195157) (lf 97866467393556) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335431) (lf 3539273) (lf 134148203970596) (lf 1335431)) (node (lf 12282290311) (lf 1117012567442522202) (lf 12282290311) (lf 12282290311)) (node (lf 129756131000460) (lf 1008923976355545174) (lf 129756131000460) (lf 129756131000460)) (node (lf 16846315731) (lf 15839518828) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140957189) (lf 3277173) (lf 8707746009480191049784) (lf 1140957189)) (node (lf 134702591025301) (lf 1117002666804314128) (lf 134702591025301) (lf 134702591025301)) (node (lf 2039961) (lf 1135017065582231616) (lf 2039961) (lf 2039961)) (node (lf 17249018101) (lf 13556596744) (lf 17249018101) (lf 17249018101))) (node (node (lf 12147957909) (lf 963859940656201752) (lf 13556744266) (lf 12147957909)) (node (lf 1126002723126591642) (lf 8043681219631762702360) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876131) (lf 1117004865827897420) (lf 1876131) (lf 1876131)) (node (lf 2105567) (lf 9002839847275296391180) (lf 2105567) (lf 2105567))) (node (node (lf 103914386186389) (lf 109955995164736) (lf 103914386186389) (lf 103914386186389)) (node (lf 127008023060679) (lf 7527172387765978988572) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742763) (lf 122606955348004) (lf 7315742763) (lf 7315742763)) (node (lf 3490079) (lf 129752305074196) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483200005) (lf 3227987) (lf 9002902911963730853926) (lf 2483200005)) (node (lf 4093992973) (lf 963853888912556048) (lf 4093992973) (lf 4093992973)) (node (lf 12470512451469747699730) (lf 927841584031465526) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104664576181) (lf 765693303332175880) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1140973579) (lf 3506557) (lf 7453367414664683094076) (lf 1140973579)) (node (lf 135802102669491) (lf 123152819290128) (lf 135802102669491) (lf 135802102669491)) (node (lf 1126021967331868874) (lf 117655261069376) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8255135803) (lf 129749620588552) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159251) (lf 963877533110681628) (lf 134156257230956) (lf 12282159251)) (node (lf 139100905971869) (lf 9298086838244058185752) (lf 139100905971869) (lf 139100905971869)) (node (lf 7315693637) (lf 9150593986731289870426) (lf 7315693637) (lf 7315693637)) (node (lf 8657969249) (lf 891789698207891468) (lf 8657969249) (lf 8657969249))) (node (node (lf 221207) (lf 123158389325888) (lf 221207) (lf 221207)) (node (lf 13490512069) (lf 9298086840443081441308) (lf 13490512069) (lf 13490512069)) (node (lf 7584194667) (lf 11140587558) (lf 7584194667) (lf 7584194667)) (node (lf 3309867) (lf 1062940778772611108) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 107763548586026) (lf 11208417415)) (node (lf 1958055) (lf 12080119824) (lf 1958055) (lf 1958055)) (node (lf 2007237) (lf 8265069186607118663734) (lf 2007237) (lf 2007237)) (node (lf 7986896983) (lf 6174310408) (lf 7986896983) (lf 7986896983))) (node (node (lf 1812111379) (lf 10939269136) (lf 1044938474623041596) (lf 1812111379)) (node (lf 66524816023577) (lf 98966247571480) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839366271999406604316) (lf 8265060189303468556360) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 68727329366109) (lf 846753699786424332) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12416393367) (lf 123157382692899) (lf 12416393367) (lf 12416393367)) (node (lf 614467) (lf 819754098697355292) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 97862910623752) (lf 7449927719) (lf 7449927719)) (node (lf 3326211) (lf 9003056020057410568204) (lf 3326211) (lf 3326211))) (node (node (lf 999887088542466190) (lf 109958679560227) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 113813212455051) (lf 100067638640694) (lf 113813212455051) (lf 113813212455051)) (node (lf 1957999) (lf 101161445851192) (lf 1957999) (lf 1957999)) (node (lf 3211577) (lf 1062950674377408548) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 90119) (lf 3195205) (lf 1098989367538040868) (lf 90119)) (node (lf 1368227) (lf 113262784806990) (lf 1368227) (lf 1368227)) (node (lf 12249124496039062568972) (lf 109963243290696) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8255348851) (lf 1004418179181199434) (lf 8255348851) (lf 8255348851))) (node (node (lf 10403029131) (lf 3211631) (lf 11946131506) (lf 10403029131)) (node (lf 8929061901273753084066) (lf 113254932676624) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1761433) (lf 9298059835337991585850) (lf 1761433) (lf 1761433)) (node (lf 13872528070710259515496) (lf 103360267517960) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1243006692703223812) (lf 107214464548888) (lf 8560199086184591867974) (lf 1243006692703223812)) (node (lf 103916399648923) (lf 900803493190172696) (lf 103916399648923) (lf 103916399648923)) (node (lf 140752589668512) (lf 9298276015816687157320) (lf 140752589668512) (lf 140752589668512)) (node (lf 1056891) (lf 9002776796880513089548) (lf 1056891) (lf 1056891))) (node (node (lf 1286173) (lf 107214598438966) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 8264979100320919928860) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004680) (lf 882786897200971796) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3375385) (lf 828743701471100948) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597579) (lf 3260747) (lf 6936741474914936373286) (lf 1597579)) (node (lf 1908921) (lf 1117015865977405536) (lf 1908921) (lf 1908921)) (node (lf 12322920488879339913230) (lf 1008926175378800730) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2007157) (lf 1099008066416705644) (lf 2007157) (lf 2007157))) (node (node (lf 1946263557) (lf 3375481) (lf 111063023042616) (lf 1946263557)) (node (lf 9002857885867424759956) (lf 1008918473160097808) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711753881) (lf 1008918473160097856) (lf 16711753881) (lf 16711753881)) (node (lf 17249018089) (lf 1062960569982205960) (lf 17249018089) (lf 17249018089))) (node (node (lf 12147925125) (lf 1008889885857701912) (lf 8560235117180634153034) (lf 12147925125)) (node (lf 68723839311931) (lf 9298059816646293913624) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892515) (lf 8265123242996786741326) (lf 1892515) (lf 1892515)) (node (lf 2023663) (lf 846753701934104588) (lf 2023663) (lf 2023663))) (node (node (lf 103914654638221) (lf 112163272884288) (lf 103914654638221) (lf 103914654638221)) (node (lf 7896134315035445444742) (lf 8265042150715703230492) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 122608834625572) (lf 16040960235) (lf 16040960235)) (node (lf 3227941) (lf 1062930883168403476) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 127554489745446) (lf 13221601413)) (node (lf 7315365925) (lf 1116976278524854288) (lf 7315365925) (lf 7315365925)) (node (lf 14430134419) (lf 1116992771199598646) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028021) (lf 9932275720) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5301723143) (lf 3408255) (lf 8707746011679214305340) (lf 5301723143)) (node (lf 135801968418983) (lf 1135043453861691408) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 119854284357696) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980598971) (lf 666609713080860684) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429905047) (lf 89620667564060) (lf 9003056058540317540434) (lf 14429905047)) (node (lf 1135011022429913244) (lf 9150548914451132366872) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 6778560549) (lf 1135030259722092640) (lf 6778560549) (lf 6778560549)) (node (lf 17249050849) (lf 115458116829196) (lf 17249050849) (lf 17249050849))) (node (node (lf 778255) (lf 13087146048) (lf 778255) (lf 778255)) (node (lf 127556839325892) (lf 981870488190664732) (lf 127556839325892) (lf 127556839325892)) (node (lf 8389533805) (lf 1004410480452206634) (lf 8389533805) (lf 8389533805)) (node (lf 3440941) (lf 882798990016725028) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13745036271623) (lf 3473761) (lf 108863060230186) (lf 13745036271623)) (node (lf 1466419) (lf 117659824472080) (lf 1466419) (lf 1466419)) (node (lf 134154513055892) (lf 8265123229802647207990) (lf 134154513055892) (lf 134154513055892)) (node (lf 16712130803) (lf 1062940778772611080) (lf 16712130803) (lf 16712130803))) (node (node (lf 82814444134824463330082835) (lf 109955995164688) (lf 9003056046445689634876) (lf 82814444134824463330082835)) (node (lf 101717107974297) (lf 98966247964696) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826911) (lf 7896134315027861192776) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419772) (lf 9395535884) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 828750302635278484) (lf 136351522422819) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1663171) (lf 918833290499686428) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 122608834625544) (lf 16577798375) (lf 16577798375)) (node (lf 3383707) (lf 828743699055018004) (lf 3383707) (lf 3383707))) (node (node (lf 4362346525) (lf 1117002671837872200) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478226456770) (lf 1008908583192756282) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449960527) (lf 1004413780195098684) (lf 7449960527) (lf 7449960527)) (node (lf 3440955) (lf 103360267517988) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 15838576676) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1008923977362178134) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 981896881033134156) (lf 112713566560397) (lf 112713566560397)) (node (lf 7718199347) (lf 14093639762) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624270987) (lf 3441009) (lf 8707908135768241799218) (lf 13624270987)) (node (lf 103916265447603) (lf 7516717072) (lf 103916265447603) (lf 103916265447603)) (node (lf 16711868617) (lf 9298276008120105762874) (lf 16711868617) (lf 16711868617)) (node (lf 13872528070710259417144) (lf 13153894408) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 99516071190675) (lf 107212584779800) (lf 129755660517446) (lf 99516071190675)) (node (lf 138001394393243) (lf 981868287690801176) (lf 138001394393243) (lf 138001394393243)) (node (lf 876647) (lf 8265105227498765598796) (lf 876647) (lf 876647)) (node (lf 1007735) (lf 8560090967907697573900) (lf 1007735) (lf 1007735))) (node (node (lf 33537050976269) (lf 927843788759089210) (lf 33537050976269) (lf 33537050976269)) (node (lf 47834057990151) (lf 900805692213428252) (lf 47834057990151) (lf 47834057990151)) (node (lf 136904835899593) (lf 14966489108) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375389) (lf 7748524305053594992660) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3490125) (lf 101166210285606) (lf 1089541)) (node (lf 10994736881380117200906) (lf 702645106632753168) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1071978770998050958) (lf 1117015864970772576) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724936103172250681444) (lf 846753699786227720) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 112710479093893) (lf 3539321) (lf 12348784696) (lf 112710479093893)) (node (lf 1499191) (lf 981897974504865808) (lf 1499191) (lf 1499191)) (node (lf 67626206978123) (lf 963883575726948416) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056315) (lf 15570108424) (lf 2056315) (lf 2056315))) (node (node (lf 1677910023) (lf 1135014318682636312) (lf 127557442535506) (lf 1677910023)) (node (lf 4362575901) (lf 8265060162915189489688) (lf 4362575901) (lf 4362575901)) (node (lf 1990851) (lf 9150593980134220103758) (lf 1990851) (lf 1990851)) (node (lf 2105473) (lf 107761535320076) (lf 2105473) (lf 2105473))) (node (node (lf 846764701413228692) (lf 113262784528448) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1646665) (lf 7600977378459460927516) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 1826852) (lf 16040943819) (lf 16040943819)) (node (lf 3162407) (lf 801731996492808228) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006706695) (lf 3490135) (lf 7231952432688632627242) (lf 1006706695)) (node (lf 1351139265865924644) (lf 900805692213133328) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 133605092909203) (lf 7896107283534492270646) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664461493) (lf 93461307228168) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13892706439) (lf 3539327) (lf 909830484996472892) (lf 13892706439)) (node (lf 1107986675685277862) (lf 7379400274593406222360) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725718605901) (lf 1117015860944044096) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846250171) (lf 7231790286609372577804) (lf 16846250171) (lf 16846250171))) (node (node (lf 31337759301641) (lf 12080119843) (lf 1099008059235991644) (lf 31337759301641)) (node (lf 516151) (lf 9150566928849641881624) (lf 516151) (lf 516151)) (node (lf 16443613413) (lf 122606687084582) (lf 16443613413) (lf 16443613413)) (node (lf 3187075) (lf 134149814779916) (lf 3187075) (lf 3187075))) (node (node (lf 1319055) (lf 918844288233209928) (lf 1319055) (lf 1319055)) (node (lf 58829979623499) (lf 9150593952646429409308) (lf 58829979623499) (lf 58829979623499)) (node (lf 139104127639757) (lf 882803389875388466) (lf 139104127639757) (lf 139104127639757)) (node (lf 3162419) (lf 1062942977795899428) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740205138888510980100) (lf 3162467) (lf 11409260586) (lf 9740205138888510980100)) (node (lf 11289920813158002606098) (lf 138550545711120) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12617996332616565440534) (lf 1116992771199991862) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577880279) (lf 11408850952) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013723795) (lf 119857706909712) (lf 8707755023276515573828) (lf 12013723795)) (node (lf 12416622745) (lf 7379517368183718068248) (lf 12416622745) (lf 12416622745)) (node (lf 778319) (lf 9298086864632337252424) (lf 778319) (lf 778319)) (node (lf 139105067245757) (lf 1098955282677268492) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3959644179) (lf 138550545711139) (lf 3959644179) (lf 3959644179)) (node (lf 11953832472922519257092) (lf 98966516400156) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040911015) (lf 1826824) (lf 16040911015) (lf 16040911015)) (node (lf 3326217) (lf 945837291111481364) (lf 3326217) (lf 3326217))) (node (node (lf 6509830169) (lf 927853686511222860) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 112162266251328) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 13154115652) (lf 16040911055) (lf 16040911055)) (node (lf 3178813) (lf 13153894436) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 1062964968028782628) (lf 1335429)) (node (lf 10847144912192639614982) (lf 1135024766928781398) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713499443340) (lf 1135019268364009548) (lf 112713499443340) (lf 112713499443340)) (node (lf 16443662547) (lf 15570108479) (lf 16443662547) (lf 16443662547))) (node (node (lf 7453250302387237781643) (lf 3539313) (lf 8707709980683172020280) (lf 7453250302387237781643)) (node (lf 134702859460787) (lf 927851479636181008) (lf 134702859460787) (lf 134702859460787)) (node (lf 2040033) (lf 981894675969933376) (lf 2040033) (lf 2040033)) (node (lf 136905775554745) (lf 13288128520) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 86321931657349) (lf 918823944382414872) (lf 9002956972751445442630) (lf 86321931657349)) (node (lf 846779546229620890) (lf 1134990677303099416) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1892581) (lf 9298140910026889052236) (lf 1892581) (lf 1892581)) (node (lf 115457138689183988937637950) (lf 101164465455116) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85835946946058649289785356) (lf 102265521045562) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 98531217821732469624815622) (lf 1008892084880932892) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117020816129425608) (lf 1062930883168165908) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490077) (lf 8707773011286746021908) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3490127) (lf 8707709970787567370278) (lf 4630585349)) (node (lf 1053944578863022218) (lf 83567178874896) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 63228026216531) (lf 1135043457619820664) (lf 63228026216531) (lf 63228026216531)) (node (lf 1675407239156768868) (lf 76971988058120) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 112160656171146) (lf 3391869) (lf 8707809059874974351416) (lf 112160656171146)) (node (lf 93696104730989123407757334) (lf 1117010363385823248) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 1117005965339246656) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615675) (lf 1044950569250865160) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893331) (lf 89620667170844) (lf 15838576732) (lf 10268893331)) (node (lf 11658900736126696767516) (lf 8043708241229526974488) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 7852597349) (lf 1008923971792142422) (lf 7852597349) (lf 7852597349)) (node (lf 8658067521) (lf 8707745985290935238668) (lf 8658067521) (lf 8658067521))) (node (node (lf 270363) (lf 119859854393408) (lf 270363) (lf 270363)) (node (lf 57729259970569) (lf 918820093407363100) (lf 57729259970569) (lf 57729259970569)) (node (lf 15772246187) (lf 129757338239012) (lf 15772246187) (lf 15772246187)) (node (lf 3326247) (lf 11140382756) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617434119) (lf 3244381) (lf 7231970447087142141994) (lf 2617434119)) (node (lf 1400999) (lf 1116978477548142608) (lf 1400999) (lf 1400999)) (node (lf 1728661) (lf 9298059833138968330294) (lf 1728661) (lf 1728661)) (node (lf 2023543) (lf 108856349065224) (lf 2023543) (lf 2023543))) (node (node (lf 1224996691971784716) (lf 107214597963792) (lf 127555966140476) (lf 1224996691971784716)) (node (lf 1515577) (lf 702645112269930520) (lf 1515577) (lf 1515577)) (node (lf 53332555702301) (lf 1135043453861691456) (lf 53332555702301) (lf 53332555702301)) (node (lf 68727732084845) (lf 8707529812508821061644) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10330320810210796666888) (lf 109964250480712) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11806492703664705601568) (lf 9298167903037351002136) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449944167) (lf 81370235961352) (lf 7449944167) (lf 7449944167)) (node (lf 3260675) (lf 1044912086343974924) (lf 3260675) (lf 3260675))) (node (node (lf 1826971) (lf 927851487487967304) (lf 1826971) (lf 1826971)) (node (lf 99740291233316286277107722) (lf 9298275991627431346204) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 130307833233612) (lf 1044932977064927282) (lf 130307833233612) (lf 130307833233612)) (node (lf 3309875) (lf 846777889042399268) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1006739467) (lf 3309923) (lf 8560235099588448108586) (lf 1006739467)) (node (lf 100617462112403) (lf 1008906378532012048) (lf 100617462112403) (lf 100617462112403)) (node (lf 14430134471) (lf 927843783054721082) (lf 14430134471) (lf 14430134471)) (node (lf 16577650871) (lf 11945787400) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161436819) (lf 123158389325840) (lf 127556503011396) (lf 14161436819)) (node (lf 1531963) (lf 819738702581776408) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 981894677446475848) (lf 1827023) (lf 1827023)) (node (lf 141304224653501) (lf 8707610877302113878028) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12550643867) (lf 100066497396790) (lf 12550643867) (lf 12550643867)) (node (lf 13758963909) (lf 7379517370382741323804) (lf 13758963909) (lf 13758963909)) (node (lf 9076870068535266164902) (lf 1004410478438940684) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490065) (lf 91269397528596) (lf 3490065) (lf 3490065))) (node (node (lf 10805813401) (lf 1135019269370642508) (lf 10805813401) (lf 10805813401)) (node (lf 42336231399437) (lf 123157382692928) (lf 42336231399437) (lf 42336231399437)) (node (lf 70926084186217) (lf 1099000917779185732) (lf 70926084186217) (lf 70926084186217)) (node (lf 3375425) (lf 1098986069003108388) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 13556596772) (lf 155653)) (node (lf 319523) (lf 1008919572671742019) (lf 319523) (lf 319523)) (node (lf 51132458639373) (lf 927851486481334344) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657395039200723048) (lf 1099000917913403462) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 2885902347) (lf 3309929) (lf 101167015591986) (lf 2885902347)) (node (lf 102816619585683) (lf 1135009369000722448) (lf 102816619585683) (lf 102816619585683)) (node (lf 1843415) (lf 8043681238323460374586) (lf 1843415) (lf 1843415)) (node (lf 70926621122665) (lf 882808885621522440) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10182728842672787832836) (lf 138549404860432) (lf 8707908145663846449220) (lf 10182728842672787832836)) (node (lf 94905178124558541550665754) (lf 8264979098121896673304) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450695200) (lf 9298167929425630068808) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060609606910140) (lf 93467883945996) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14698111115) (lf 981891933365026870) (lf 14698111115) (lf 14698111115)) (node (lf 13758931077) (lf 7379535384781250838556) (lf 13758931077) (lf 13758931077)) (node (lf 66527500738633) (lf 1004396185324437524) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277077) (lf 8707664924895688933396) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597575) (lf 3162443) (lf 1062977062656868388) (lf 1597575)) (node (lf 15503646887) (lf 1135026965952036954) (lf 15503646887) (lf 15503646887)) (node (lf 1695823) (lf 117659824685142) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 16375513183) (lf 16846315699) (lf 16846315699))) (node (node (lf 1946296333) (lf 3309941) (lf 108863999754296) (lf 1946296333)) (node (lf 134702859460757) (lf 1135017065582231568) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711950537) (lf 927853678659469376) (lf 16711950537) (lf 16711950537)) (node (lf 141303956283577) (lf 945866977925742600) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 99516339626117) (lf 963877532842246168) (lf 127556905664586) (lf 99516339626117)) (node (lf 1548349) (lf 8265042148516679974936) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 1135019264605814860) (lf 1925351) (lf 1925351)) (node (lf 2056439) (lf 7231970430594467725324) (lf 2056439) (lf 2056439))) (node (node (lf 103914386186381) (lf 109964249595968) (lf 103914386186381) (lf 103914386186381)) (node (lf 127008023109831) (lf 7600959364060951412764) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449960491) (lf 122607492284452) (lf 7449960491) (lf 7449960491)) (node (lf 3522847) (lf 134150351650836) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630683653) (lf 3277139) (lf 111061815083046) (lf 4630683653)) (node (lf 7315365931) (lf 981868287690473488) (lf 7315365931) (lf 7315365931)) (node (lf 12470512453668770955282) (lf 963870381587300406) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16443662517) (lf 846758097832804360) (lf 16443662517) (lf 16443662517))) (node (node (lf 1140973575) (lf 3539325) (lf 107764756545596) (lf 1140973575)) (node (lf 101717107859607) (lf 1117015860944044048) (lf 101717107859607) (lf 101717107859607)) (node (lf 999919527894007962) (lf 1117010363385823296) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16980599027) (lf 134148203970568) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642899) (lf 981891931620196380) (lf 1044950569250947154) (lf 14429642899)) (node (lf 103916332548252) (lf 8043744270026546003992) (lf 103916332548252) (lf 103916332548252)) (node (lf 7315693605) (lf 1135026961187209306) (lf 7315693605) (lf 7315693605)) (node (lf 8657969217) (lf 9002902897670079692812) (lf 8657969217) (lf 8657969217))) (node (node (lf 221199) (lf 7516717091) (lf 221199) (lf 221199)) (node (lf 128106595147973) (lf 8043744272225569259548) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722662989) (lf 14966636582) (lf 62129722662989) (lf 62129722662989)) (node (lf 3326251) (lf 1098969576328445988) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 8560172049193664806954) (lf 13355901063)) (node (lf 1958031) (lf 109963242962960) (lf 1958031) (lf 1958031)) (node (lf 1613973) (lf 9150512902146787754038) (lf 1613973) (lf 1613973)) (node (lf 7986896951) (lf 129749620129800) (lf 7986896951) (lf 7986896951))) (node (node (lf 3422724115) (lf 4496818192) (lf 1062952873400959036) (lf 3422724115)) (node (lf 1405189058262908952) (lf 900818891721736216) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 12839492374438441861148) (lf 918844282663174216) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727329366077) (lf 882782497342259212) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10805780629) (lf 123157382692931) (lf 10805780629) (lf 10805780629)) (node (lf 680003) (lf 837768497206870044) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 101161445556232) (lf 7986798631) (lf 7986798631)) (node (lf 3350935) (lf 747678904554389524) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 109962102440008) (lf 1318945) (lf 1318945)) (node (lf 129207314784459) (lf 1116992775226589238) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211051) (lf 1062972119954849848) (lf 7584211051) (lf 7584211051)) (node (lf 3277113) (lf 1098979471933243428) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 155655) (lf 3227973) (lf 14093533220) (lf 155655)) (node (lf 1400995) (lf 1117005970372755534) (lf 1400995) (lf 1400995)) (node (lf 12249124504285601153036) (lf 1117002670831239240) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7852679251) (lf 1062972121162809418) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476770955) (lf 3285391) (lf 127555295051826) (lf 11476770955)) (node (lf 8929043885775664726162) (lf 117653516058640) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101255881) (lf 8265069188806141919290) (lf 15101255881) (lf 15101255881)) (node (lf 113643749955258445950943288) (lf 1044938474622779400) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1243008891726479364) (lf 878301993096364056) (lf 115462009143366) (lf 1243008891726479364)) (node (lf 138001394393267) (lf 918817891968090136) (lf 138001394393267) (lf 138001394393267)) (node (lf 843877) (lf 8043708269816829296716) (lf 843877) (lf 843877)) (node (lf 1056887) (lf 7231925394598193938444) (lf 1056887) (lf 1056887))) (node (node (lf 15944730714125) (lf 1116999922186387510) (lf 15944730714125) (lf 15944730714125)) (node (lf 47834058006599) (lf 837755300114546716) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835915977) (lf 1004411578487455764) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424537) (lf 103364025614356) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335443) (lf 3293515) (lf 93469628776486) (lf 1335443)) (node (lf 15570763942) (lf 1135030264486920288) (lf 15570763942) (lf 15570763942)) (node (lf 131405532717255) (lf 1117012566435889242) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867123) (lf 666609712007053320) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5167489029) (lf 3424633) (lf 7748542339243313807416) (lf 5167489029)) (node (lf 1098979476296319124) (lf 112157702848528) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1117015867253129368) (lf 112157702848576) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17249018041) (lf 1098989367538040840) (lf 17249018041) (lf 17249018041))) (node (node (lf 6641530511650192507012) (lf 1008913529116033048) (lf 8707908148962381332554) (lf 6641530511650192507012)) (node (lf 4094124061) (lf 7600977376260437671960) (lf 4094124061) (lf 4094124061)) (node (lf 1990891) (lf 981897975981359182) (lf 1990891) (lf 1990891)) (node (lf 2023647) (lf 8707709956493916209164) (lf 2023647) (lf 2023647))) (node (node (lf 103914386137229) (lf 113254932676643) (lf 103914386137229) (lf 103914386137229)) (node (lf 8486430125394151096454) (lf 900805694897848348) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 122609103093796) (lf 16846266603) (lf 16846266603)) (node (lf 3260709) (lf 8707908119275567382548) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221666949) (lf 3408215) (lf 129753513033766) (lf 13221666949)) (node (lf 7315169293) (lf 1134990677302771728) (lf 7315169293) (lf 7315169293)) (node (lf 16309248211) (lf 1135007169977516086) (lf 16309248211) (lf 16309248211)) (node (lf 136905641205941) (lf 81370034634760) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1171595) (lf 3441023) (lf 108864268189756) (lf 1171595)) (node (lf 135801968418967) (lf 810733705034432536) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332555817037) (lf 1117012562409111616) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846315739) (lf 6272559594774731063308) (lf 16846315739) (lf 16846315739))) (node (node (lf 7896026202252887867526) (lf 107212853608476) (lf 9003074072938827055186) (lf 7896026202252887867526)) (node (lf 138551150149788) (lf 9298122867041077215256) (lf 138551150149788) (lf 138551150149788)) (node (lf 15906709733) (lf 9298276029010826690656) (lf 15906709733) (lf 15906709733)) (node (lf 17249018081) (lf 9395994636) (lf 17249018081) (lf 17249018081))) (node (node (lf 86441664369572614215221262) (lf 136347495432227) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663051) (lf 9150566931048665137180) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 1004413778987139114) (lf 7584194637) (lf 7584194637)) (node (lf 3457325) (lf 11408850980) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13745036271621) (lf 3490145) (lf 8560181056392919564330) (lf 13745036271621)) (node (lf 32439284424723) (lf 123157382692880) (lf 32439284424723) (lf 32439284424723)) (node (lf 1761367) (lf 1008906379606097974) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 846770192460890120) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 109964249595920) (lf 9003074060844199149628) (lf 10134659219)) (node (lf 136901614297269) (lf 1116991673835913240) (lf 136901614297269) (lf 136901614297269)) (node (lf 794719) (lf 8265069196502723313736) (lf 794719) (lf 794719)) (node (lf 114852675792889672658288700) (lf 945832893064970252) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269787) (lf 136351522775160) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 927840489754443804) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 122609103093768) (lf 15638257863) (lf 15638257863)) (node (lf 3178761) (lf 882786895388770324) (lf 3178761) (lf 3178761))) (node (node (lf 6509830173) (lf 1135017065582231587) (lf 6509830173) (lf 6509830173)) (node (lf 8043708269824413548682) (lf 1116994974249844794) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13503521126143666995278) (lf 14966816828) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3473723) (lf 1062952873400696868) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 16375513124) (lf 1106053)) (node (lf 56628540137479) (lf 117658683834454) (lf 56628540137479) (lf 56628540137479)) (node (lf 130305886871693) (lf 1008918478797406284) (lf 130305886871693) (lf 130305886871693)) (node (lf 111830139851395719213236274) (lf 14966997074) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 11476885643) (lf 3457393) (lf 7231970454783723536440) (lf 11476885643)) (node (lf 101716973740181) (lf 136347495432208) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430052505) (lf 918844280247222336) (lf 14430052505) (lf 14430052505)) (node (lf 13872528070710125199416) (lf 107758314094600) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 99516339626131) (lf 900803493189935128) (lf 134153707094086) (lf 99516339626131)) (node (lf 102816351084699) (lf 1008889885857677336) (lf 102816351084699) (lf 102816351084699)) (node (lf 942183) (lf 9150548943038434689100) (lf 942183) (lf 942183)) (node (lf 1007727) (lf 6936804511016068513804) (lf 1007727) (lf 1007727))) (node (node (lf 51129237020685) (lf 927848738104918074) (lf 51129237020685) (lf 51129237020685)) (node (lf 56630687883271) (lf 918820090991345692) (lf 56630687883271) (lf 56630687883271)) (node (lf 16712016101) (lf 1004418175557320724) (lf 16712016101) (lf 16712016101)) (node (lf 3391773) (lf 8707754996888236507156) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3359055) (lf 8707691956389057855526) (lf 872488965)) (node (lf 12550758539) (lf 98966247243792) (lf 12550758539) (lf 12550758539)) (node (lf 1071978770998018190) (lf 1135030263480287328) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1675407239156768882) (lf 882782497342062600) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 85771370446980) (lf 3187075) (lf 127555697705016) (lf 85771370446980)) (node (lf 31339772796967) (lf 1008919572671741968) (lf 31339772796967) (lf 31339772796967)) (node (lf 50033349713947) (lf 981897974504865856) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615731) (lf 15838576648) (lf 8389615731) (lf 8389615731))) (node (node (lf 3691192343) (lf 107214464581660) (lf 129756465823826) (lf 3691192343)) (node (lf 8389140541) (lf 918817894384107544) (lf 8389140541) (lf 8389140541)) (node (lf 8929278100447367282850) (lf 9298167932724164952142) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067577) (lf 7748515293456293724172) (lf 8658067577) (lf 8658067577))) (node (node (lf 846764701413228684) (lf 117653516058659) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 57729259987013) (lf 7896125283639350624284) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 122609640030244) (lf 16040943787) (lf 16040943787)) (node (lf 3211559) (lf 846767993437601828) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 101166478721066) (lf 2617319431)) (node (lf 1351139264657915916) (lf 981870486713761808) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 8929206034056095482002) (lf 8265042165009354391606) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549813) (lf 97859890610184) (lf 16980549813) (lf 16980549813))) (node (node (lf 1695887) (lf 107212584452112) (lf 8707773033276978577468) (lf 1695887)) (node (lf 1107986675685277846) (lf 7526974227183351070744) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 51133398229021) (lf 1135030259721961536) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846119099) (lf 81373255860236) (lf 16846119099) (lf 16846119099))) (node (node (lf 18143619751945) (lf 13087703104) (lf 9003074085033454960744) (lf 18143619751945)) (node (lf 11806208975238779568160) (lf 9298140881439586730008) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906676933) (lf 122608834625599) (lf 15906676933) (lf 15906676933)) (node (lf 3195139) (lf 945832893736435724) (lf 3195139) (lf 3195139))) (node (node (lf 1826977) (lf 927851479636181027) (lf 1826977) (lf 1826977)) (node (lf 58829979639883) (lf 9298167905236374257692) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104127590605) (lf 1004410480989077554) (lf 139104127590605) (lf 139104127590605)) (node (lf 3195187) (lf 1098971775351734308) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9740205143286557491204) (lf 3195235) (lf 127554758180906) (lf 9740205143286557491204)) (node (lf 11289920815357025861650) (lf 100059853537296) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12618104422856248672278) (lf 9298276005921082507318) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880247) (lf 93464662720520) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161207443) (lf 119859854393360) (lf 111063828348996) (lf 14161207443)) (node (lf 16711622837) (lf 7527091320773662916632) (lf 16711622837) (lf 16711622837)) (node (lf 1843423) (lf 963880278936961096) (lf 1843423) (lf 1843423)) (node (lf 139105067180221) (lf 6272640659568023879692) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6107389979) (lf 138550545711171) (lf 6107389979) (lf 6107389979)) (node (lf 97926681079912863791333380) (lf 1116991674104348700) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 129757338238984) (lf 16577781959) (lf 16577781959)) (node (lf 3375377) (lf 81370034765844) (lf 3375377) (lf 3375377))) (node (node (lf 4362346513) (lf 963882483530252364) (lf 4362346513) (lf 4362346513)) (node (lf 1679437) (lf 113261777895488) (lf 1679437) (lf 1679437)) (node (lf 1958119) (lf 14966882372) (lf 1958119) (lf 1958119)) (node (lf 3277117) (lf 107758314094628) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1597573) (lf 3375433) (lf 1098993765584617508) (lf 1597573)) (node (lf 1499303) (lf 1008926176385433690) (lf 1499303) (lf 1499303)) (node (lf 1062962225558880396) (lf 1008919578309034062) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16443662515) (lf 15570108511) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155085) (lf 3424627) (lf 7453367412465659838520) (lf 1155085)) (node (lf 134702322573461) (lf 981894675969933328) (lf 134702322573461) (lf 134702322573461)) (node (lf 1843353) (lf 1008916274136809536) (lf 1843353) (lf 1843353)) (node (lf 16712130793) (lf 945864778902454280) (lf 16712130793) (lf 16712130793))) (node (node (lf 99516339658901) (lf 918841536568459288) (lf 1044943972181180486) (lf 99516339658901)) (node (lf 1126003273486450858) (lf 7527172385566955733016) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1925349) (lf 1008918474234003532) (lf 1925349) (lf 1925349)) (node (lf 2105595) (lf 7748461250260765179916) (lf 2105595) (lf 2105595))) (node (node (lf 85837127537679366701088780) (lf 107214866874426) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 118211393167559) (lf 85769423683612) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925227) (lf 1062972117538930708) (lf 1925227) (lf 1925227)) (node (lf 3522845) (lf 115458653700116) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3539279) (lf 107763280150566) (lf 1409392645)) (node (lf 4093992997) (lf 900803493189845008) (lf 4093992997) (lf 4093992997)) (node (lf 63228026183699) (lf 837769590544482358) (lf 63228026183699) (lf 63228026183699)) (node (lf 139104933028083) (lf 1062926485121237000) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 918820095354028164) (lf 3416479) (lf 1062950674377703480) (lf 918820095354028164)) (node (lf 93696104730988573316399126) (lf 1008926169741606928) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825607806998102042) (lf 1135020364117164096) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8255332443) (lf 1062964968028782600) (lf 8255332443) (lf 8255332443))) (node (node (lf 10268893319) (lf 900809546141335580) (lf 16375513180) (lf 10268893319)) (node (lf 103916399665309) (lf 8265069170114444247064) (lf 103916399665309) (lf 103916399665309)) (node (lf 7047258181) (lf 9150593984532266614870) (lf 7047258181) (lf 7047258181)) (node (lf 8658034801) (lf 9002893890470824935436) (lf 8658034801) (lf 8658034801))) (node (node (lf 270359) (lf 123151745286179) (lf 270359) (lf 270359)) (node (lf 1477237857281687620) (lf 9150503880653881835548) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 9224444023324234301610) (lf 134155384815652) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162411) (lf 945847186716147748) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4765048839) (lf 3277149) (lf 103365502009386) (lf 4765048839)) (node (lf 1400975) (lf 1134992876326060048) (lf 1400975) (lf 1400975)) (node (lf 16443400389) (lf 7896125297933001785398) (lf 16443400389) (lf 16443400389)) (node (lf 8121147507) (lf 111055640756232) (lf 8121147507) (lf 8121147507))) (node (node (lf 1224996691971784712) (lf 102265520603152) (lf 129754989428796) (lf 1224996691971784712)) (node (lf 35737953558553) (lf 9150287705672744402968) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057693) (lf 7600977402648716738632) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732084829) (lf 747674506507878412) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10330428900450345598996) (lf 113262785364046) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11806492703664705568800) (lf 1116976278525575192) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986815079) (lf 14965571592) (lf 7986815079) (lf 7986815079)) (node (lf 3285391) (lf 1062926485121892364) (lf 3285391) (lf 3285391))) (node (node (lf 1237135) (lf 963880284506996808) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385788735498) (lf 100067638247478) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 138554371817676) (lf 1062972119552196658) (lf 138554371817676) (lf 138554371817676)) (node (lf 3359031) (lf 882806686598234148) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1812045835) (lf 3342691) (lf 1062942977796309034) (lf 1812045835)) (node (lf 133602945179827) (lf 100063074762768) (lf 133602945179827) (lf 133602945179827)) (node (lf 16577650887) (lf 1008908577555349562) (lf 16577650887) (lf 16577650887)) (node (lf 9150697582724241866934) (lf 945853783786012680) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7748434236364146507923) (lf 10939662352) (lf 129755526299716) (lf 7748434236364146507923)) (node (lf 33539064487979) (lf 9297978751853001097240) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843297) (lf 9150566955237920948296) (lf 1843297) (lf 1843297)) (node (lf 139104664527037) (lf 6789167508031340363788) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14698127515) (lf 107214598045750) (lf 14698127515) (lf 14698127515)) (node (lf 112713432342661) (lf 7527091322972686172188) (lf 112713432342661) (lf 112713432342661)) (node (lf 1908841) (lf 9396019212) (lf 1908841) (lf 1908841)) (node (lf 3522833) (lf 8707610881700160389140) (lf 3522833) (lf 3522833))) (node (node (lf 15100813469) (lf 963883583041880142) (lf 15100813469) (lf 15100813469)) (node (lf 59929625469003) (lf 12080513088) (lf 59929625469003) (lf 59929625469003)) (node (lf 13577380161132323242088) (lf 1004413780866187334) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3408193) (lf 13288128548) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 111056849027108) (lf 286725)) (node (lf 352291) (lf 1008919579315667022) (lf 352291) (lf 352291)) (node (lf 59928551661581) (lf 981894682009878600) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657395039200706664) (lf 13556768842) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5033517067) (lf 3178861) (lf 107764085456946) (lf 5033517067)) (node (lf 133603213631667) (lf 109955995140112) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761481) (lf 900822187572265018) (lf 1761481) (lf 1761481)) (node (lf 70926621122617) (lf 891816085010481160) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10182728842672787832836) (lf 138551552344080) (lf 9003056050843736145988) (lf 10182728842672787832836)) (node (lf 94905178124558541550600218) (lf 837753101091291160) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585337444088922144) (lf 1117002666804641864) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1139548161054703804) (lf 765688908641288204) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14698373275) (lf 1008913531129298998) (lf 14698373275) (lf 14698373275)) (node (lf 15369543813) (lf 7527109337371195686940) (lf 15369543813) (lf 15369543813)) (node (lf 66528037642313) (lf 1004400583371014164) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293461) (lf 6936804515414115024916) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1204363) (lf 3195211) (lf 1099005860212703268) (lf 1204363)) (node (lf 1515687) (lf 123156241973344) (lf 1515687) (lf 1515687)) (node (lf 12322848423038629232654) (lf 1117010367412633686) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16309182643) (lf 16376389748) (lf 16309182643) (lf 16309182643))) (node (node (lf 42333143965709) (lf 3342709) (lf 7748524324844804292664) (lf 42333143965709)) (node (lf 846777897163571348) (lf 963882476215304208) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 15101141145) (lf 963882476215304256) (lf 15101141145) (lf 15101141145)) (node (lf 16712114409) (lf 111056849027080) (lf 16712114409) (lf 16712114409))) (node (node (lf 10537312389) (lf 981891931351760920) (lf 129755928952906) (lf 10537312389)) (node (lf 4362575931) (lf 900803495874592792) (lf 4362575931) (lf 4362575931)) (node (lf 1990887) (lf 9298276018015710412876) (lf 1990887) (lf 1990887)) (node (lf 2056431) (lf 7453331359479384997900) (lf 2056431) (lf 2056431))) (node (node (lf 88521223348365) (lf 112155286831139) (lf 88521223348365) (lf 88521223348365)) (node (lf 118211393151111) (lf 7896107269240841109532) (lf 118211393151111) (lf 118211393151111)) (node (lf 8255266859) (lf 122608163455012) (lf 8255266859) (lf 8255266859)) (node (lf 3178789) (lf 8560235087493820203028) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3293523) (lf 115459861659686) (lf 4630814725)) (node (lf 7315218445) (lf 1008889885857349648) (lf 7315218445) (lf 7315218445)) (node (lf 14698602707) (lf 1008906378532094006) (lf 14698602707) (lf 14698602707)) (node (lf 139104933028069) (lf 882786895388639240) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5301739535) (lf 3359103) (lf 882808887232200764) (lf 5301739535)) (node (lf 135802102669463) (lf 1135030259721961488) (lf 135802102669463) (lf 135802102669463)) (node (lf 1126021967331868826) (lf 1135024762163740736) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16980599019) (lf 1062977062656868360) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159239) (lf 1008892084880957468) (lf 1062964968028864594) (lf 12282159239)) (node (lf 138551150198964) (lf 8265105198911463276568) (lf 138551150198964) (lf 138551150198964)) (node (lf 7852564549) (lf 9298276025712291807322) (lf 7852564549) (lf 7852564549)) (node (lf 8657838145) (lf 111060070252556) (lf 8657838145) (lf 8657838145))) (node (node (lf 188431) (lf 10939662400) (lf 188431) (lf 188431)) (node (lf 15638012103) (lf 8265105201110486532124) (lf 15638012103) (lf 15638012103)) (node (lf 7584194661) (lf 1004418176765280294) (lf 7584194661) (lf 7584194661)) (node (lf 3375405) (lf 828755793682972708) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 8707746001783609655338) (lf 13356032135)) (node (lf 16040419495) (lf 112162266251280) (lf 16040419495) (lf 16040419495)) (node (lf 2007189) (lf 8265105215404137693238) (lf 2007189) (lf 2007189)) (node (lf 7986798679) (lf 134148203511816) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570207763) (lf 13086752784) (lf 1098981670956793916) (lf 5570207763)) (node (lf 1405189058732695576) (lf 918833290231250968) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 12839492372788972978204) (lf 9150503904843137646664) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 68727329235005) (lf 891789696731217932) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12416393365) (lf 123158390014048) (lf 12416393365) (lf 12416393365)) (node (lf 1614019) (lf 98966516006940) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 122607894986760) (lf 6912794663) (lf 6912794663)) (node (lf 3416479) (lf 765693303332306964) (lf 3416479) (lf 3416479))) (node (node (lf 2214830105) (lf 109958679560259) (lf 2214830105) (lf 2214830105)) (node (lf 120410282221707) (lf 102266661503034) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584211047) (lf 1099000916973879352) (lf 7584211047) (lf 7584211047)) (node (lf 3359035) (lf 882808885621522468) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155659) (lf 3260741) (lf 753700) (lf 155659)) (node (lf 1466531) (lf 1135020368882270286) (lf 1466531) (lf 1466531)) (node (lf 12249124504285601103884) (lf 1135017069340753992) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7852679219) (lf 1099000918181838922) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624254603) (lf 3375473) (lf 134152364916786) (lf 13624254603)) (node (lf 8929061900174174208146) (lf 119852807749648) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16711950551) (lf 9150593969139103825978) (lf 16711950551) (lf 16711950551)) (node (lf 13872528070710259515448) (lf 1062952873400696840) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1243008891927830532) (lf 83567178965016) (lf 13288308806) (lf 1243008891927830532)) (node (lf 103916399583387) (lf 927825091357048856) (lf 103916399583387) (lf 103916399583387)) (node (lf 876645) (lf 8265069198701746569292) (lf 876645) (lf 876645)) (node (lf 1056879) (lf 7748434228663000907788) (lf 1056879) (lf 1056879))) (node (node (lf 51129237069845) (lf 1135014320695902262) (lf 51129237069845) (lf 51129237069845)) (node (lf 56630687899719) (lf 9150422815860589019164) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712016103) (lf 1004413777510744084) (lf 16712016103) (lf 16712016103)) (node (lf 3490073) (lf 107762072190996) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597587) (lf 3342667) (lf 8707628905994274553894) (lf 1597587)) (node (lf 1400875) (lf 138551552344176) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 1135026964945403994) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867109) (lf 76968229961736) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5167620109) (lf 3449251) (lf 909828285973217336) (lf 5167620109)) (node (lf 1098981675319574676) (lf 1117004865827602448) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1794139) (lf 1117004865827602496) (lf 1794139) (lf 1794139)) (node (lf 16712016057) (lf 14093533192) (lf 16712016057) (lf 16712016057))) (node (node (lf 1237015) (lf 107212585173016) (lf 9003056054142271029322) (lf 1237015)) (node (lf 8389107771) (lf 7896125281440327368728) (lf 8389107771) (lf 8389107771)) (node (lf 1925315) (lf 9298140911126400680014) (lf 1925315) (lf 1925315)) (node (lf 1958111) (lf 9002857861673805905932) (lf 1958111) (lf 1958111))) (node (node (lf 6936696433977169445004) (lf 113260637044800) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8486466154191170060422) (lf 9150485866255372320796) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726091) (lf 516132) (lf 15906726091) (lf 15906726091)) (node (lf 3309861) (lf 9003056024455457079316) (lf 3309861) (lf 3309861)))) (node (node (node (lf 107762072780933) (lf 3424599) (lf 134151559610406) (lf 107762072780933)) (node (lf 7315365901) (lf 98966515712016) (lf 7315365901) (lf 7315365901)) (node (lf 14698569875) (lf 7527172402059630149686) (lf 14698569875) (lf 14698569875)) (node (lf 16712114357) (lf 1062930883167813640) (lf 16712114357) (lf 16712114357))) (node (node (lf 13892706443) (lf 3473791) (lf 8560181066288524214332) (lf 13892706443)) (node (lf 135801968320663) (lf 6715317487938654404632) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057755) (lf 1135026961187029056) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315707) (lf 6567707499954620760076) (lf 16846315707) (lf 16846315707))) (node (node (lf 1253401) (lf 1116999920441557020) (lf 1062977062656868444) (lf 1253401)) (node (lf 532543) (lf 8265123213309972791320) (lf 532543) (lf 532543)) (node (lf 16443580645) (lf 1135043453861691504) (lf 16443580645) (lf 16443580645)) (node (lf 141304157634784) (lf 127552744914956) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 1319067) (lf 136350381572160) (lf 1319067) (lf 1319067)) (node (lf 50033081294923) (lf 9298140883638609985564) (lf 50033081294923) (lf 50033081294923)) (node (lf 8389501005) (lf 11409285162) (lf 8389501005) (lf 8389501005)) (node (lf 3506477) (lf 93464662720548) (lf 3506477) (lf 3506477)))) (node (node (node (lf 40133315338245) (lf 3514795) (lf 8707773023381373927466) (lf 40133315338245)) (node (lf 63225878437907) (lf 12080513040) (lf 63225878437907) (lf 63225878437907)) (node (lf 65426781003847) (lf 9150593966940080570422) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130775) (lf 882798990016725000) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 113262784528400) (lf 7453376426261984362564) (lf 10403094675)) (node (lf 12416639129) (lf 1135006072345427992) (lf 12416639129) (lf 12416639129)) (node (lf 778331) (lf 927851481917931592) (lf 778331) (lf 778331)) (node (lf 114852675792889672121417788) (lf 76971988254732) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959660571) (lf 136351522422851) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 981883685282988060) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 516104) (lf 15638257831) (lf 15638257831)) (node (lf 3211529) (lf 909808493555646484) (lf 3211529) (lf 3211529))) (node (node (lf 2214797329) (lf 1135017065582231619) (lf 2214797329) (lf 2214797329)) (node (lf 8634004080183119200394) (lf 1135009372759359546) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943823) (lf 1004418178241675324) (lf 16040943823) (lf 16040943823)) (node (lf 3506491) (lf 891820483057057828) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 115454895603748) (lf 1138821)) (node (lf 1324087979878400006) (lf 117660831318102) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 130305886822541) (lf 112162266546252) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 778332) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624369291) (lf 3482023) (lf 103366441533496) (lf 13624369291)) (node (lf 134702591025331) (lf 138546787123216) (lf 134702591025331) (lf 134702591025331)) (node (lf 16711868569) (lf 927851479636181056) (lf 16711868569) (lf 16711868569)) (node (lf 136905775554793) (lf 1062957271447273480) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537312403) (lf 900803493190197272) (lf 8560235114981610897478) (lf 10537312403)) (node (lf 138001260109995) (lf 83570400428056) (lf 138001260109995) (lf 138001260109995)) (node (lf 942187) (lf 8265123241897275113548) (lf 942187) (lf 942187)) (node (lf 974959) (lf 7231952416195958210572) (lf 974959) (lf 974959))) (node (node (lf 51131384569877) (lf 963877535123947578) (lf 51131384569877) (lf 51131384569877)) (node (lf 98530627489893313900199942) (lf 927827290380304412) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241481) (lf 122605479362580) (lf 15638241481) (lf 15638241481)) (node (lf 3440925) (lf 111060607123476) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3440975) (lf 7305757421183091310630) (lf 1409359877)) (node (lf 15772115115) (lf 819738698689216528) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092016033906830) (lf 136351522422896) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1675405039932162148) (lf 9395339272) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 918820095354028164) (lf 3219847) (lf 129754720993336) (lf 918820095354028164)) (node (lf 31339772698647) (lf 1117005965339246608) (lf 31339772698647) (lf 31339772698647)) (node (lf 67626072629275) (lf 1008919572671742016) (lf 67626072629275) (lf 67626072629275)) (node (lf 8389615723) (lf 16375513096) (lf 8389615723) (lf 8389615723))) (node (node (lf 5838675991) (lf 878301993364799516) (lf 134154512400466) (lf 5838675991)) (node (lf 68723839311901) (lf 9150503878454858579992) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 1117005965339525198) (lf 1876069) (lf 1876069)) (node (lf 8658067569) (lf 882782498953134092) (lf 8658067569) (lf 8658067569))) (node (node (lf 846763051944411276) (lf 117658683621440) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 40136939708425) (lf 8043699236229295472668) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250187) (lf 14966030372) (lf 16846250187) (lf 16846250187)) (node (lf 3260711) (lf 882796790993436708) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 8707691958588081111082) (lf 4764803079)) (node (lf 1351139265865924620) (lf 1008892084880637968) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 1728709) (lf 900819988549009462) (lf 1728709) (lf 1728709)) (node (lf 16443547829) (lf 103358119837704) (lf 16443547829) (lf 16443547829))) (node (node (lf 9346855575561) (lf 89620666875920) (lf 115461338054716) (lf 9346855575561)) (node (lf 1107986675685179542) (lf 8043483061248158040088) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68725718605853) (lf 136347495825472) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 666609716838957068) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31337759285257) (lf 109963242962979) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806492703664705601592) (lf 1008889886931681304) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443547845) (lf 122609103093823) (lf 16443547845) (lf 16443547845)) (node (lf 3219847) (lf 8560235083095773691916) (lf 3219847) (lf 3219847))) (node (node (lf 1269911) (lf 927851485340483656) (lf 1269911) (lf 1269911)) (node (lf 99739700883462732043010058) (lf 1116978477548830748) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1135037413930598604) (lf 14966734898) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3227955) (lf 11945787428) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9740205143287027277828) (lf 3228003) (lf 129753781469226) (lf 9740205143287027277828)) (node (lf 92487031319406406267060242) (lf 900819985864507408) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12618104422856248573974) (lf 900822184887844922) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577781975) (lf 1044928579017981960) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 123151745048592) (lf 115461874925636) (lf 12013756563)) (node (lf 16711622809) (lf 7600878297068635340824) (lf 16711622809) (lf 16711622809)) (node (lf 1827035) (lf 9298122893429356281928) (lf 1827035) (lf 1827035)) (node (lf 141304224719085) (lf 7231871351402665394188) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537361555) (lf 138551552802940) (lf 10537361555) (lf 10537361555)) (node (lf 11953940559313576148996) (lf 1135006072613863452) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781927) (lf 122604942032908) (lf 16577781927) (lf 16577781927)) (node (lf 3440913) (lf 1044916484390027284) (lf 3440913) (lf 3440913))) (node (node (lf 6509830161) (lf 981896882039767116) (lf 6509830161) (lf 6509830161)) (node (lf 51132458688581) (lf 117659824472128) (lf 51132458688581) (lf 51132458688581)) (node (lf 1958095) (lf 1004418178778546244) (lf 1958095) (lf 1958095)) (node (lf 3309885) (lf 1044942872669356068) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 1138823) (lf 3424585) (lf 127550328897572) (lf 1138823)) (node (lf 1368199) (lf 119857707090010) (lf 1368199) (lf 1368199)) (node (lf 129756131049612) (lf 1117005969366122574) (lf 129756131049612) (lf 129756131049612)) (node (lf 16577880275) (lf 15571083368) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140957195) (lf 3178869) (lf 107764488110136) (lf 1140957195)) (node (lf 103916265447573) (lf 1008916274136809488) (lf 103916265447573) (lf 103916265447573)) (node (lf 2040009) (lf 109958679560256) (lf 2040009) (lf 2040009)) (node (lf 16712130745) (lf 108857825738760) (lf 16712130745) (lf 16712130745))) (node (node (lf 10537345173) (lf 927848735823216664) (lf 8707908146763358076998) (lf 10537345173)) (node (lf 1126003273486450842) (lf 7600959361861928157208) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1990885) (lf 9150593979034708475980) (lf 1990885) (lf 1990885)) (node (lf 2105591) (lf 828739303424589836) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736280076) (lf 109955995140131) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127007486189767) (lf 1116978477548437532) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449976939) (lf 91263693275172) (lf 7449976939) (lf 7449976939)) (node (lf 3359007) (lf 9932865556) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483134469) (lf 3162451) (lf 8707745999584586399782) (lf 2483134469)) (node (lf 2885984269) (lf 918817891967762448) (lf 2885984269) (lf 2885984269)) (node (lf 12470512453668972421186) (lf 900819985864589366) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 136905641320629) (lf 1098955282677071880) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 112160656171140) (lf 3441021) (lf 9003074058645175894072) (lf 112160656171140)) (node (lf 101717107957927) (lf 119854284357648) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 981902372551442496) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255332411) (lf 1098993765584617480) (lf 8255332411) (lf 8255332411))) (node (node (lf 12282175639) (lf 900827138327379996) (lf 129757942218856) (lf 12282175639)) (node (lf 139100906021045) (lf 927825093638864920) (lf 139100906021045) (lf 139100906021045)) (node (lf 7047258149) (lf 1117010363386036310) (lf 7047258149) (lf 7047258149)) (node (lf 8658034785) (lf 108861046964236) (lf 8658034785) (lf 8658034785))) (node (node (lf 270351) (lf 123156241842240) (lf 270351) (lf 270351)) (node (lf 1477220814650114056) (lf 9298077833243826683932) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1941613) (lf 1004410480183771174) (lf 1941613) (lf 1941613)) (node (lf 3195179) (lf 91265639432228) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208351879) (lf 3293533) (lf 846770194608521258) (lf 11208351879)) (node (lf 1958059) (lf 100067638165520) (lf 1958059) (lf 1958059)) (node (lf 14161584277) (lf 8265060179407863906358) (lf 14161584277) (lf 14161584277)) (node (lf 8121147479) (lf 294920) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224996691971768328) (lf 107214866432016) (lf 134153036005436) (lf 1224996691971768328)) (node (lf 66524816023607) (lf 9297861658262689251352) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718491165) (lf 7896125307828606435400) (lf 68725718491165) (lf 68725718491165)) (node (lf 70926889558125) (lf 765688905285795852) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10330428900450345598984) (lf 117660831875158) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 565315) (lf 1134990677303492632) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 122606686879752) (lf 7047274567) (lf 7047274567)) (node (lf 3293443) (lf 1098955282677727244) (lf 3293443) (lf 3293443))) (node (node (lf 1826967) (lf 981894683016511560) (lf 1826967) (lf 1826967)) (node (lf 120410416455883) (lf 900819993112412214) (lf 120410416455883) (lf 120410416455883)) (node (lf 1135037413930598604) (lf 1004410481391730744) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3424567) (lf 12348489764) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2885787659) (lf 3178857) (lf 1098971775352143914) (lf 2885787659)) (node (lf 102816485367955) (lf 1116992771199516688) (lf 102816485367955) (lf 102816485367955)) (node (lf 14430036119) (lf 102262098100282) (lf 14430036119) (lf 14430036119)) (node (lf 2039929) (lf 97862709297160) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 13087146000) (lf 134153572876356) (lf 1220629)) (node (lf 67624059232299) (lf 837753097870065688) (lf 67624059232299) (lf 67624059232299)) (node (lf 1585337444088922204) (lf 9298140907827865796680) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1153060609606975724) (lf 6936741460621285212172) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12550627475) (lf 900827140072210486) (lf 12550627475) (lf 12550627475)) (node (lf 15369576645) (lf 8264961085922410414108) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642343) (lf 14966423564) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522835) (lf 93468420816916) (lf 3522835) (lf 3522835))) (node (node (lf 15100813465) (lf 981897981551394894) (lf 15100813465) (lf 15100813465)) (node (lf 51132458688525) (lf 136351522422848) (lf 51132458688525) (lf 51132458688525)) (node (lf 13577380161132323242088) (lf 13288333382) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3440961) (lf 108857825738788) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p35889 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xae61a982b8a3971d5c40551a3869e468a8e4c03b06e9471e1b4806101aa0ec28e2c08f07d9470e0be817907d947062768505033a46fe4338795917a1e528dec6050f271e4c41a40bf8d8e1b1429a40bb8176005c05f51bb811e0fba8d9d1bb21fa46cc87a51bba3760fec1fc8f50a377449c2038f46a3733a4c75a83f91d4546de0e280daa36b1b2438251b388020fe4799443389f6035421951b1811e0fc28d7c6cd089a131a8d6d1ad21fa10147a851ad8806102479951ab9e9a44ec20390f8a35315348d3c5af0bb54696401886d90de21b28d1c1f906b9468602480ed0061467e36181750609467627b86d50e61466e0268388a333192438141b98c4e03ec14641b7836e073c0dc519781ca04328cac53f0421464e2b3805d07352206039876f8f521d5e45b876e8a1f202c3ab88810a1d46463a9880886e30d7c1b8518f8dc618e28c6c18b0219462e1af8378a31302d40d081a703c5461e4068889915222223aec75d114618e28c2c67b02960b52412c825116a20228c1c825116a1e9a8c0c547008a0de28bfc6250daa0a3a8bdc0e7021945e60f681cd0a061e7c4648864a2eb0d9430680e70889211608688278f5a1e164468784902f1a5c35087308fb3012c1c447b58d261e3c43788b08f671b242634799811a02d23b0c69d0d561cc2385c36b0b7602641f745a78a761dbc3b887570ec2228444286370a1f14542c540ef8da60c72003c007000a45d2076c0ef01da078a001c0c1018e01b4001917922f600e425e803700663dc405c808f011602fc22f811f1b664014807900d098a12c42198b3a83931f4c45a889e80df1584385858b0013143c3d94003839201bc06380c1007200dc8bc8f710b4e45ec1b3803900660024001879907ea104c8028db30b420f6441387570f6a205c38587d91f763ff4105806722fe06840d380b1108945fe01c84131b660dec5d284338bee10ca3ccc03322fd10de27d85f7086d1d661228fce8b4f00e401b8f7122f600e4019917f0072002400183f508264014808900f0b420f6441388290eae1d643da88430f32002400380050002086428a845f0b4e40328bfc0bf017206b404687099fd209147e647078e0e1c74384517d80ca00c28bac60f04e5221e09f82eb02d521160f180ed00611eee27d84328ecb1d943dd481b8f722056431881a8f7b1c6c30288c70f272324447476b916a20923a9c75310291c2e00380010ac20862287c8b510fd072601c8033031645e48bd81c9017e12f620b9012839345ec01c80371ee2143c8ba83f5007245e48bd8413200a16840018009018e0f64414875910ee20943a98887201e00dc25e8539031601bc0e281bf006a00cc37185d10e1609140cd87930ed6231c0e488448c1722d43de41c98d021a1429c81cb0392002400385f90afe1c6c3058518a2f700ec01c8ff2a2eb062c8bc8033017d211629c81cb039221fc422858b0dbe1b6c2ad855d0e3545ce0a081e2908b21fc44f87be905b1d7442247d9801200043e1c55f07311f063ab88808f7f162c28a8630897b12f401c90110f3308a47dd47698eba1f623b3c757102d12f60c58039006612f48bc870b816a02347e645a789621112289c8b70f69143e2349014897b01bc0e581c9038a06fc01d8035006e001c00087c10a26158410c87b30f6a1d4c3ab885910fe1efc42088750e16143c28b85a30b4a169c2d485890b161cf4301888f112222543b587670ed221544638795106221ac38d819b033a102c32f833922ea141c25e84e08e1707240e281bf007200d401b8009000e000c119832d03361e4c3cc876b0ed21f9c3e6830504b21afc29c85188a27062c06380390066002400380030002144c10c87b50eae209c8bc80bf016a0fd404790050b520f62289c18b018e00e401a80330012001c00185130e160cb411987c30ec220b48b98eea8e17158c289850d0f82062c06381c9038a06fc01c8035006e00cc00480070006066c3c987950f321dac3b387690fce22443e682590e1645e601c80351dd545de3b0882c8e1702fc05a83f5011e40141ec8825105a1d4c3b088870f8608cc182870b0d7618142e847c1800e00043e082190f6a1d5c8bc82fd22ed45e63ea87bf000e001400182750a2e08ca8bbc7c10012031c000800704321ed43ab8827031607140df803b007200d401b80330006066c3cc87690f9a09642d191788f8307140df8039006a00dc3e0917705fa09640cd87cd112e1e628bbc18b018e00ec01c8035006e00cc0038001048a45ec41387570f6a085c15a9177016a009c8be8fe91ee20a7c7ef517da2fa11947b8517d9eda3f740b3812ca2f7144c01d8039006a00dc0198009000645e68b991779d96119477247d7916a1eca3e0c5150a26001c002800304ea08cc3eb88a90f8145ce05f83f507b245ca8bac009000a110a8b9c0b5011e40128b8c0df22df21ac3bcc8970ef117860a28149006117762f0851d0bb945b60a38143006145ae09e813b006145a6364817d098d22e63f388c91171459e1a7835aa2cb0a54078828ca2c7100c75850af81e2187414650a183a2075c0da509da13a42841fd90aea13b0ffc202909ca2c305e40be83f0a2bf101c861515d83a607640da515b8e3a05ec18f437386be0dca8acd15922b600d401c8ecaa2b74564720803f1c59456601b803d008638ba8abc1f906b1) (ReplayFast.packedGroup 6 0x7e492ec74724b7459c92cc80324af21b4283525589f2111c8b45253a2ce09643e68800a4a31d1c8b3524f8baa194437f524d8a0a46fc0cf524b818e10a2924c77901b9491e44a8604a48b023c05e5243833e46fc28152418d92132291fc5e9071a10aa91ec805113548ee3a88808a47302bc2e68258a46f47f4283523583fa142a919c78f100548961c683c0a3fb21b444c51e9a31203728f2c8350ee9476e8c48604a3a7140c37791c9913a219a8e0c50522de03728d6c89d0ddd46ae0638c1ea3331d8c432517183ee02a48b88502a32f1d7c3d05195839a21ea8c7c0db0c0646263be889aa2f3151c9125157816200c25f2c0c701b9234e39c84dd0a051fc63f8887091a308bc18348cf81f6189c1474183841e060a466c0492311232e27691788f7f14ec3df48c9877247f20e4c2090391231e0f691c0917b0dac8e948bb8a82463a45bd1ad235522d620391e8915f00ec5f248a9869e476a1bcc35f06f1228e1af91c8912f01148f247c386c21f0a437c2032329218e022919690771d248cc435d869e0d72119c20704650f761b183dc87370d841cd42bb86a60aea10dc205043508661028218842f081410b43d986c60f6215ec35305790c0e1a883028423080c1084277841209da13ac20904e909c61048270900f0d3c8ab4359869e0d621abc34f06ad0d561a7835486eb0d7c1ba444386ca110a1cbc361072d0e661b08398887f0d9421f444186ca110225dc4ef097510a627984288eff201c3bf40eb900e03aa402c80710091fc640387f08fa3201c3e84791900e1e423bec8070ef9073643781cc8f3721bc3cd483390de20ca3fcc86f10751dee437877a8f1f21bc3c740138ff2004a3d8c7f90f611dce3fc87728ebf218c3af485f90c6217a423c863108d225644b88949073225c41c4821912e20823e6c8970f9918564578614909f22bc427481f915e207a44ec8bd1175215e45e8856906322f441847e9917a1fa23e4c8bd0f9121de46488768ec723243b1485591922152425c8c9109520d646488348fcf23243f347dd91921f72446c88d11452176446885c8feb22343fa47e5911a1f9242dc8a910b520a645488288bdb22dc2f647e3916e1f8a3d2c8b50f491d4645a8750907f22d441f471b919e1c6a445c8d30e3521f6465871a90f7234438d4879919a1c6a43bc8c70e35185644e86148bdb222c2f6451990f2146243ac8770a3121ce43a85188f4b21cc28c47a390fa14623d0c87b0a3107363d181cc8f3f1e840e6477f8f4a07323b1c79f039903ae3bf80ea80271d8c009475f8ebe004a3adc75b00251d563aa80128ea31d44009523188460fc2180c35106010c161a88304860f0d4418344b989de12e2238c4f108e111d6278847488f313c423c447389e211ca23bc4f108ed109e2798426885713cc21543d786c60f5a1edc36307b511161b284448a0713b428144ff89da13fa280c4ed0a01487627b921ca42b07e490a47b389ee1eca905c20d241514160fb8504a3471d1c8d151c386d6470a8e2c36b2389473631391cca3630dac8d8518186be46028bfc20f22fd467e1a8919ea3770dac8dd519386c2464a8cdc36723351f661b387d8a35f13dc8d7438986ce0e22261c4f709850fce1b583f287db0dac1f643eb86d60faa8b2c20f22c942be10790ae886313ec218443589f610d211dc20d04750a261078288851b083c146445586da11521d7c369075d120e27c84828523083c148428b841e0a2a147c20f051d0ec61b483b0875b0da41d643a986d20ea21d5c36907550fbe1b583ee87e30dac1f844cb89ee132a263c4f7098d131627b84c4899313dc264516186d64582285c4f50a15486e1b4921aa3e708348f941b9841e06e2917c54f0cb14766072827323b20432916c8690f1b22bc3c6522b808a0dda914d1e106ed489e293865890a721bc42947df915e1f7a912c63724470ddc910c811114932060728c80a43f1e1c452521d830a1eca90dc0670af20ec290cc20f0d961b14148521781a20334018437786be0dda90ac4ed0e8e140a3cec8070f39484e0fc920c8a0f13b42835211827e0b42745c68b1c8b21a4456c8af115938ce7198e45032e06647164e459c9a064c71d4e339c8a38cc0ca8e8aa41f1c7c39286fe99030d7c022810b23c20dda5c7cc81173e0c9c5c7520d89da1d1c28191a522cd482e1b585bb0a6948260248798a40f073c0eb816a8f8b1fe43e25205a40207ec0eb81b283070a44018823503060c82901c5770ae61cc2139c20904e548060fd816a99030cb41998c80a3ff1b2c18f51fd8abe015c2c5807523f722143b8c8630ee147e61b483c70ada0eb28fbc6cb064147d60bd81b4a3e716ec04c823aa3e314f42c551ef8bea17c429a51ed953202945d14be5877614f41bb4ae195c247b45ee82e317c947b616e82e117fd2b865768ae105be2b8a8f5cd191a4a133c68e51e980820de62a183789023218c408478790c61e1a8f3c5530dfa19628f2c35f080a06548c091e3a32e478640987898ff21e228efc5250a4e1b5a8eec51d0a3e1b5a1adc739069e07e419a835aa3b71cec1ac450589da1d0c28251d98fa61e028ebc0bf0e921cc28eac36909f613e41d851d384d2024c06a83ee8393183c0728639039209d23e9c8b50fa547462e585cd1a41473e8e790fd0a8e450a8e7c5410a8643fa8e6c0fb08a9)) (q (ReplayFast.packedGroup 6 0x7540fd8aed258230349779271099a307c616843522d20e2c1ce8439184e04dc2838473215f213c434497194e225ac5ba92d5186607dc61d809d17fe1d1c4b68c190b9a49e48d58ded24a2483496d87ff100213340e380c7109e22546168c1f0c0645a42fb84350e2e10e4223838b24dd25b65ff896b24760c9c5f68c3702f625ac5ba92d518662ffc3a38c3b013a29c40fb925b262a496c8d58b7517fe48ec1938bed0d960c8412d825f046e097418f8c3b12d602c405992d518661d1c04e8a7103ee25c44b687071c461c1430e90af0e3e07ec3288aed0a6a4b04606859124e215ec1cf8c1ea4b7496c8d58b7517fe48ec1938bed0d960c8412d825f046e097418f8c3b12d602c405992d518661d1c04e8a7103ee25c44b685bf0e0e1c1430e871f0e4642bc0fd8aed25823034328837b0a6a10642c8857b073e0fca92dcb7517fe48ec1938bed0d9630ec04e8a7112d64b5461981f7259a132460f83cd0bd2031c9758428a47725ac5ba92d518662ffc3a38a7103ee496a61dca7112d62dd496a8c3303ee46ac4b8896d17fe1d1c0db90a122ba30ec7948f4d064e2fb40bd86cb23ea0c8418f81fb01e22bb49608c0d046e08d412d923b183213346168127099200c41f792fd874201a291dd1ab12d62ffc61d8f29064e2fb40bd8b7514e24b5461981f70e8e48ec8fa4c3b97fe25ac5ba92d518661d1c53881f70152306461d81cf247707ec92c92fc987746ac5ba896b25aa30cc53881f717fe06dc61b915d0e8e25c44b691f5036a2fb40b6817d02ee05e41938c2d24a21b0c3fd88010fce22540938307006208bc123821f0c06178c1344b7594e246ac61d8bff03ea1cec19a8b75013a4a9c0638c1f086630dc2e590dd082a17725bacc3b17fe0cd453881f512d646ac1ad8f29186602a460c9319186d25ae4b58c3692df47cc20c496ba63a30ec5388b75014a07a48d5896f12d62ffc199874524d63ca495388030176071406280c3018e1dec3cd83f52636066c60f80df186600dc219874b0a16105420981ff21ba43145768379020248ea98eca7116ea029498e8bfea647215c433531983fa1cec8d5897112da25bc4b581b7036a47d40b6817d02ee05e45f68c2d06561aec8b38f290ff61ff440087e7113a22548cf8307024e4c64232845b00fe00c43758603218a435c02885470c1e17942f3804101d2465a990d167033e1e6c401531b94e207a4953920d018e134498d8c1ea63f031c06d531d94e207a494588030f361dec19b80db236e031c26f84d7183e306498dd27318594c6686c85bf0dc6108c23490dea62f4b0c1bb5315882a10cc60f93138bd2031c8c7531190962194283530f90da140a3adc133026209cc3b4875aa5cb05bc972530d82ee05e401852e586624b92985c13502bd4c2638b8476a60f078c16482688f3f1de43cf5305911e180a981c17b23ed42be0d981e322da42ba97ecbff235625c44b6925123460c9c5708bed043a47dc11b92fca60305dc08b81b2a5ff20941bb52fd8d9605ec8ff82db214247d40fd8ae105ae0a1c38f86790e0a175429a52fb8e3e1c9438252f98e760cd496d52f78e961b2c38252798182035493c918e86b71d1c1ad52f58ce61cc2979c6210e614bbe2e687430a0a219c43587c91062225412a840f0c0618042a585e704224bbc8f8435ba4b20d6a978c58b25df1f043d452ed8da60c82945c33725154bae8f280daa5d31cac13452e7866e4ac2972c6bb060d45ce27c9172a5c71cec96f52e186f6106296fd1670dde4b7644e87fca5b707d405492a6a5b3208443552d78236044401852d390f24b3e4278476a3574b3c8d592d325ab1d2c91a52d394e24b4c0fa8bfea5a730dc61d873723564b3c0fe84f5064a172c5ff834724ce05ec3ff8801109e225428586030e421c5c2f48c1f01aa10d40f18485071604bc23b8c26a5a301c406e52cf986e0c94619874317fe07e492c9266a59b1b24965c17d24f54b26283922d02bd4b1e0598127036146ae8d58c36a54b116437f51ab94e20c945ba81e917fe49ac401877b069a46ac619874b0a1607fc57680a501be01c495251ab986e46ac5385269879a10a28d5cb750e860d349348c1903da0c9496384d1185a1b245ff80a523554b1e5ba832524994a8e3a292a2a58b07643d9529f838a4a9a8d5c345254e4a7c8d552c38f62204a960c07101be4afe8b78506a57b07740b552bb86b24ae6919815ea56f45b416b52b58b96463a959c4dd24994ac60f584dd241949360f680a50a0a493443581c50ef2036a957c38d0cd204e423b52ad827e0b52925c5e924954aae063842b07721812954c3cd083d4a9e8b3926101b54a9624c8c0ca54749ac950d23d0c054a7e1ef818709914a76377879d8f3a231294dc24d1e094a660ba86c3060d4a5e32086fea52b0dec20e5293827e0b5a948c39f0a6946de8db819ea51f49848b3528d826e057a945c73b22cd4a262b68430a50f05f426452858bd210a2941c579075d4a060bd8346a4ff05c426b86b9097549f63f388d0a4f70f7c264524d83da493293cc5e9183d49de0fd811f036149d61f1809aa4e70f7c219527183ee17a491bd2370c0549be23c8c26a4db0f7c303c1870daa1322300c6070e1e1802935c1eb24cd49a619281ed09b648345ff52678e8a459a932c6ef0e2a180a931c37b084549863bd8802a4bf) (q (ReplayFast.packedGroup 6 0x934727823f0b62390a050ceb728c2397c2a4945d28be515c292859d0c1a0e141c08033002a0d9442487a3088611b41d79455072a0e441c78211014233742f78430a8ab0e0400a852508da0ebca2b80331d32515474f54618066397c9d6c54927594fae04083ff27d5517e10182071cca16c4729545d8066515c1268e5d28aa398aa2bd4570b5e16eca2dc24d28b308fc73c54578b7616bc73282471ca5515604080e7032a0ffc258810d0f021dac41f83db28a7145c22254518b625122a27c52d0475513618491f2a897211c3ed5449861208eaa23c19322f5511636484c2a88716c42ef54418b62176aa1fc5af07dd3aae30680e7032a45ec3c0883f088a12bc258823f1d5639e4a1ec5bb07e105a60b4816303c550ee2b08055043150e61a0828ea86f157c1dc8057073150d62b0931ca867157c1dc858aa863144c3aa542f909250b63c4810aa857101c1ba5429812e026419053518cf64d42a13c03f007238d2a12c5130f51508e446827510c60cc431c54218a96507e0238210a83b1d041ac941ba8261a3aa0cc5490c1e084413987d30f4d4e5e1509396a82f07ac990541581d2184c2225413900a22caa08c1f106b9503e3a0868f116620141ae540d8e820d72a05c40306f150262588444a80f1d944095405831602f2a01c7510f0150063eb8218a7ff006401380b8a7fb007c05c53fb8032009c05e53f988ee4fde1c58434a7eb4eb445353f38a3e14b42ef53f18b92463a9f7c6890c6d4fb63ef8776a7d712c41ed51fb80e647ec2c453e98abe16229f3c21125860dd29f2cc3f05c232829f1c6a70b354f868e58376a7bf12b4306867f0c6d4f7601d8377239601ca9edc8150f414f66404837690331d7440c53d78076204c40587730f8201d417091f0a7ab1dc49e553d38a4a175a41cc83910a14f4628d85250bb54f3e0788290a79b16bc8dd53cb80ae01d29e4c04302ae1dba9e3c52d0cb14e4e0a79392a78b011c98bd31704214f0e02b815700e94f0640987b110dd4efe4088376a77b00e443753bba70222ea9dccb3724af4ee463047e1a6a6495c3f053b985ba0b8465753b7888620b440c52f18a7e4bc443753b58a9208429d9c7670ea928de51b82df14754e56072939481431e9c3d787510f0e028408653b1908e1eba9d7c04302ae4e529d6c7b104214eae04385a907b54ea63d6888d0c654e9e07d862705214e962d785d6a7471b641a453a18aa20f243ec539f882e0e229ceccd705c231229cdc60f01ca4e6c13987db0fa61e1c44f810b05c618da9cdc2df05ba4e66085921f0c6d4e5e35482f8a72b042c413886ea72719fc17c53918772157c1cdc05707354e3e021810b271b209c108538b8ada0eba9c4c61301d2110a9c3cbdf15ca0b745f8538584224e0e31b9381911a1eb29bfc60f0c6d4df68b7935ca6f70d4435d88768fbb1f743fd53798e8a4a9e0fa92a688a7149c1d6845309054bce31292f2a6ef1aec37753758c8219448f753738cbe04dc23b52cd83ee031c96685068e1f031c428884b10722194215870f26b91dbe03a876f04214dc602a803b00ea472c1b9517d83c64d1c8be478f8cbe04dc39f81f302ba1e2c3c7884b116211dc349838b0afa0f2a9b7c1870daa131a8e4c73923914db60ff896aa6d749841ae536982de1aec18253678e72133c2815365899a0f3c89153638e8e4d729b0c1f7263d4d7e1bd846aa6bb07dc283535b826e197c23a53598f621e8a9abc26b0c560aba38dc8950e35309e1988c26a6ab45b4018827b05a94686046820d2341490e0f6817109a2490a9a9c2e1026a198415d51d1a3a2352c2e78d1ca6a3052c241534f899e2b7a9a6c6b923a54d2e0f9815ea693197c347534781f203d40f15345825206ba62ec135026e31729a1c73f259307cc96453418e761ae426992dea67f05ec0f1533d82f60c8299dc17d07ca132299cc0b3070a108a99bc07126154cd610e8268a66717dc06a8434a4eb033c93a525b8272496a998c0b107c6106a997c59b04594c0e9819166a65b0c1c981c7e90ff92ffe5ff8374a5230d04981525183f24942927c17b23fd25c61bd86c907be25c492784c30832076422685d3252210da982c877260946de0f4877b0f3646da995c8d3265345bc06d53138e8607dc98953278f3e036a992c1f7257e03728ccc4ed026e466428352cfa59e0604144531d80aa086a98dc07102bd4b3e0dc92cf05154c662dc823aa62b1ae437752ef851e45fc31384c6a59f189426352cd88524ae641c886a82ef05dc08b81b0a53b03c414451c98a064724376527b88aa11aa93cc1ef2625474e39c91d2a4df0db41b584c4a2af05ec0d9413b83ae04f409d9277258e455a92dc669057148ee1f3818509914836010812c985b0f7c61651ab8e6e07a42e58c3b814a463a41bd2cf106d30de3bf883c9867479406e4c2d8e3a1c8426481d90f751e763ce819e984f05bc35d929d033d307e02a8561232d306602480b4981b05cc1824bff8b162fb63e0880a96eb4ae41ae4aed86664c82538c78d0ffe0d724b8c6c924f525b63ca819e86b707e41ad496b8e96142a239ca7112d62dd496a8c3303ee2ffc4b68c1908e605f40bd8c2d17da1334193920c88e730dc4b68c1912d62dd496a8c3317fe1d1c61d809d14e207dc8d585cd24f225c41938bed0d960c84117808d04be02e401980490366) (ReplayFast.packedGroup 6 0x114aa70c5b307e5537e2d5854d0a6953762b883aca9b701840f154d984460b5a748ce9129b244441dc90faa9b353347494e91a9b2533474854d9a22243c2a6bc3b51ff9535671b94d39d6a093472f54d181ca2112a67c561043144461dd83b72221533675983b51d35532e979828ea99307c40ae492589a2140a491c923124a14d2a63c1eb03ea07c451954c589ce530e42d8842a983530420183f921a5530686383fd21854aae2f480c7100620043bd87f9112a4aac06e54bf8bde14d2616c3df185a142c0e781d309921c9c3dd4aed83da1d1c57654bd8b961cdc30154bb818e17a421554b9811a08eaa5bc7210e4e1bfaa5ac6cb04f20cfc18f81d705a152ce2668504a8ab17a4a2a54b183da067aa57c2df05ba2d62a56c73f269152ae021947ea953183c13953118e7e07cc988935aa94f0ed49154bc589ea13e427b8bb5178a13345e354a589623822a04c0e72811376607380e51bb1186e27c84f70c361152a51c325035d5286073938ea8a7187432c4845808621141084dbf9b7e118c6fa53eb835a4822455d349109622aa9e1c55323ce1bf429685d8a70b1cfc9214db79b6e065c6d34dbf9b7e0ed429e84671b2601141bb88130f6208446d953178962514c9f540118b420042969c027003202d2700c0372785371e1a087029b7f13e427d8dc5243638026d0c53f275e00349e44d95835a30626b5c3430175357e02182109aab0084146455d8abe15846aa8dbf1abe15746a9c4651b2515762af85611ad636546aa8dbf1aa615742ad850d0a2a13ac01b8da104221e9c3d787ad107e1e1c44692d308ae371a969c0e70886042c22286370c7204dc34286b925a536ae0cb86e728fd35ae6aa84631b7d355698b80450a1a36ac1bb88130f6235aa6a9c4f909f6355490d8d52a62f157c2b0850d1b26368423380471b2a4c5c28685150b024e12a4fc649069952763ab8782a937010c0854e03911217426e3c4f909f6371c90d8e029ad708446d04d5f89f213ec6b5921b1abd52663eb876ca44718e40239222a92f01542c59495801208626d0c4f909f63682707c1ad1c1d524e2338d928edf00e402a876ea73f1554025939ea9231b642ee51f189ee13ec20991c49a8b35145ec434b869636ca5f6cbed23e1523e3068636a91b009c0964d459a8a13446a54dd1844e09a21a5c34b28de08fc6e8548981d209d2a21c3bb11454f5e1dd93d69c1f0a7c1a64dc18b6208ea6d5c3bb1ae536862b0855f1b42486c6d54d6783f21d1c1ae91a524291e7e3cf80dc887b1d4421e87a486970d2c6c94b31975e134468148258ece50da1a5c4651c320d2c70f845b1bea0d7c29e8041080a2cc44128e0b1c1e18348c588091ace1e941018dac9acf13e427d85610abe370490d8dfc904b387c29e8d67080a01049f5882523152cc622d8b311c294c963c5815e9acf116c70a4c37986e10a2598ce090696389c28b8e191bea10140208e1f0a7a462c404883f0962111421f800d101e223404e86370a7a462c40987730d122cc40a781671ace0eec03a4b318d1219fc27a84f9095a106c27a84f71a2e1e3c5984dc9818e4c92008c4b106c64fac4159177105a1e8400884449b7f13e427d85610abe36fc90d8df09b2f0e2c1e54d9589f213ec6e4921b1c093626078828e88bb11742804d878b6217626c2c743246d11768fe86028697119ca448d9d1c3e0d2c3d38d83007e21ba1a5c34b1b1209246c1434b907e154c04e81d503b606c46c78d970dfa0d2c14d8d831b0e08fc6c29443083611746ca948b896250521a5c6fd107e1dac1a584591b2a12c49f594150b52361c1848d84a91309346c154878c3a03c414e828ea90b1a2ca41c8ad10f1520602e8567073151fe306921f22f551f67228692a8f707cca3cc15d0f1a21a428354778cfe12b2a3ac75d101d4f4e28d93d2a8e730545b584d1182551c61fd918aa71b4e34087542da85a204aa37c4f709f651b604c85bb07e551ae30e828e8197007c05a40c98192032c3a852dda5ba1baaa34c309068d04169c68104a8cf13e427b91cca8cb0c241a25463880a462a90fd21f0c7151861128534870b0e14a308b4f09ba2d52a30c4d109ae2d6aa2fc129036551768e6846aa8b74784083519781ce18348cb5457a48e0d72a2ac7430a0a508e8fe8604a69f1d141ab5247a48e200293cc8130ee649e49e54d7989f213dc07080e701ca36046bc862708a94c8630780e506ee2024409880f0fa61e24a1151cd86da473293cc80b0f82204c3b988090ea6157ca1b80570b1249e403952df89ee13ec94fc5af07d54a0e26f80a703d21cdc19b929f26413aae32f81370e820b8c1ae87ff0f1a213c456815f1cff11dc1dc86929ceb1b540c38320800f151c44f88a50fa620440038376872b1cec35c92de871f019c9414387867e47fa1c2cad7269e2b62050c2ef05ad013672f824d047e39fc019838f1d6e0e5412480a10c1a0e141c3804b009a005c75594550f0e45ec73a823b061238caa2ac549114a18e436c85df28b651247474e7f80660e3c75b8549072a02843068385070e005c126823f1cfe3aae12685490c1a0654755810d0bbe1e1c36c88a50c7139fe73f8e7504760bec13a87d3113e18e436c85df1d85390e02e8218872b02841c28387009a09342ed8e4e871f01341c740a1809a02841c7c0e71c95028602680a11c82)))) (q (q (ReplayFast.packedGroup 6 0x58960fc8506ac470c846c4547d8e7e197ca3e562188e6298c1718a34ac3f43fc88a83b71d6d297e531847305be297ab0ed5eb0905579608e920094ff09e4af2831e94eb198416f9544946f29fc51b82e305c229d253fca9514960b7453f54eb8e7253aaa95c7412a55586e0e7850aac331d0439e8a92ac2f0e9c0344a798cbe29e2b0ac27d0c5152263079488a52f1c9c3909296959f2b4416f8aceac2705bc280490d92fa0b7c48656118e6a33524c6c9d105ba263296cd2d907810d663a08358ac1f15c41d8560d8b92474ab05c73f0e823342666c4d1199955163a09544ac132bec16f8b16a73b564c9ce55478e82551ab03cc9f1a0e0b8c5934c698cbe1984634560383f2580ab02ccd10fba31b2b01c1ed03e62b42b00d4d926a957fe6078c09099e301aafec5512b7d57ee2b883a8abf3008c00f8015044645b403455f7964a0b8c6814c53826e04d4629495592aa11cc171890aabeb2c540f38b9aabe70b8c57255f18e821d14683511d8a9a56fa881c5432a253b062c38ec1223a0edc88155ef811602240f155ed809602d2af5c061075955ee32f838d2af611daaf4c43908e94aee8b592bb0061579e08e82f32409232e09c88caabcb075c16a55e3802a007c05e55e1ab6a11aaaefc4d90a0539fe1718e7e917322e49bb55dd89b2133c60948cb89a205c446555db8eca229aaecc85310051fc62e585cd18350c060f6816f2b021fc418055d785c20b8c62448c789b6231aaeac6430c5125f648982e112f9574e3fc8802aba3008c1d652bb822605aa73fc1370cbe07c43a0833711524aec3ff884f115a39faae7c439109e4d6aae6c2d903ae0c8aae5c43926b55726024812cab8f16ac2ec55c582f60cf413c831eab87082c10782d2ab831c9c3908702ab7f15a42cd55bd8b56176aa5fc5f3297d12de25b8428aa0b0a0418f522da45a056a86ad0d52a0a432aaddc01d005602f2adcc3250e0956de174821d04fa0b4aadac20f06da189c29a55b384fa0b52ad8c2df2a2d1a5633481390e4e1cac42787df0d2956be06388368d2b11d492d843904d618a2348c6950e1a1a42885ce9922160eec87751bf83da2942280d1bf0a0156b61a08700906f04e441b55ab826e4aeaad4c3352a450c0e35d8302ab4f0cd417188a8ab4b0f3420c4837871a19a441b559fab3e12b2ad1d0b5214a0ed484f55a181ce2112acfc44726a1567639f8506a30b09e48c2559ba0ea0eec831559982960b62a58c13908e946fe8df94b0ab2f3d3c3448f52ab2b38dc7a783bb1e65464e8c98e42906f20dc215559385c60b7463954d7a9ae4042403c4dd066e201aac8c0ff08d5535ea6b8ff2ab1f04dcac1558d84f20e1cac5c1d705b1562609a94ecab0f1d5c3aa55858b0e07e4ab747e18e7e1f82ac1c38d0cbe11da3f0c1f30fc156063a18506aaff161cab7557da4360f2aabdc1c7085555e672f8ff307764042abbc0472315556eaad8eb4aaeb0ab413f8348aae703b40a655718cc20b84349556f8e8617f4283556d86fe55ae32b8558aad3111c25655678d8621daab2d4250421558e0a582d6aac33ad489f83b92225557e0468e72a23f3b1c88283b7223d55761a08704aab743f41db91129c87159c7215559a13e3a0c1db90a4aa7f418c83583b71ce54c5607b953e90af215c3fe479d82e21e7498a555786120ab2aaacb1d192a0b8c673555386120d22aa8c7412575553e5a4838d167d4aee0f892baaa9b1cfca3e554b8b9632c2aa4c5cb0b9a33a2a8ac5cb20254cde0c38322a39754548048ff907ee408203bd1cb00ed1ed633087b5266d529e93c94a680131584a1d80090b11129e25284a705f11f763a081f10fb9551e0f89545aa8a0d62a99ce5f2a663fcaaa2d4130d25550e5fe952318615506032847f075d54fe185828eaa7b1db4039553b8cc204d48ca55398e7e54de0f98506819700540655521809254828c9c7b9102a464aa9ac401085154ce1db8ffca44b0e349128477103b212c40e47dda6a61f741ac553188ae4d4296cd2d90a0d54be01b8e58aa5b0c3c11d552b83f251f2a94c4392621549e1c68476aa4707e4a91552581e20a32879c3b9077643ca403d215234a201aa91c74724b2201aa90c1ad025a009c05a551fa8763df2a8ec123056151f6a3e8506aa37087416b5519843a0282a8bc6610d255456a8a8ff507fa3fc2a8ac3f90806401aa89c03b00e654468e588a2aa1f3914283550da9061a4aa85c8ad112517f643588950bf954264089442aa0f3c9c1fc8f24aa0b0fec7965503811a02e2a80d403021953fe01d83bb29fb0154a1d949900e553ee30780e504e9537e07294a8a33307cc8cc52c183de4b02918c5b324614fbe29d93eea69b133c9a6539580864e5299bc1ef266d04ee0e8813aa99b15a4a6f5111a2225332492c1ed124951c60209470a94f14f4a535447807a511aa31c04128c54ace19c92b2a9ef152ca7b54d9828e5362a7cc33324d5028609f80a0a84f011ca13536986624da2945c1eb2515234e0f688d2916b0d7c45a48af86be22ba403c747100d45a627b9168a9ef011c1ba54f5868e53ce1a6817b0645510e29e9442a48b012c2099244a83f14f4a0f54f18ad215ac39854ef8aa21f62a76c661057153ae28192b9085553a60be84c6a9cf0fcc20c54e58a5214842cd54e380ca0eaa229c1d703a206c20a2c021028a) (ReplayFast.packedGroup 6 0xf72b93c42f2bd5460e8c183dcad070124b415725811e012405c5723882a5c8604780b8ae3f13cc27884ed19d6126469443d789e613bc1eb443f8c1a13bc278843ea98713bc278860d2e3a530c21f571d89de13b437184e0ae37022404787ba87af02041eb444189de13c4073844090b31dac42c5719882e02eab41c1ad2d0509ce3098272ae2f16841ed53d7806a01ca98ec56100aa20249eb87d726395c56ac090af08ed5c4e3388730a87b0264a1e457980ce15e2b88c3430e0d419633786b0a0c3006c01480b89cdf418483283b91cdd15e62bc83ac88970db42259216a6330c4498c4623a5e60a2a30fc6230c3e1cc2b87c4052885186630c86170e615c363658322ae1707d4b84c33522cd5c1e0f48c3aae0b045c0939216ae0704540929216ae0307d41939166a4b31d1c92c56ff900621b49ae56fd8e2e1a4ab7dc54d0b355be6336866b0a695bde1ae81c70ffe1e3491956f58e2a1baab79c38b26655bc62d894b8addf17a4301536b83ea4daab76c65f0d254dae9b580dcadd719c4a8c531b81aa17dcb678432a46707bc98d4593a4662bd22c6c58d0b255ba63a1935c8b27164c05f56e78e921bfab72c39d26655b8e39e935d10d221ac45688950d165b8638b8604adbf0b8c8d156dd8a8e218c307921eadb70cf499e56d9824a02cc0db56d78b5e0fcab6ac3a92bf65b4e2ba8730823753c42cd41118236044490b81e302f24b5ab68c20b04d15b3e8f98268a5d34ba416c406180c20eaab66c1f522cd5b2e0fa87452556459a57cc73d15f15b162f4873d0b0e18144498899109e5b12b64d36b01b55b1e09f816aad3f5a7c7d0410580860412997c20b0a56148c99756c58ff255eab61c36b06ce14bc29085d908315b062c38692aba314acae856bf97e20cd460756bd8bd259ea947d28f01bd5aee08f81b2ad73146c29285d8ad6f17a4ad756b587525ace1d780610f755ac60f48339014a1e72b57c5b707d55ab62d685d8ad57192435854af8e7a52bab54c6550e0d5a9e11382d8ad4b1d0492cc1f924b15a8e6df8e1ea5431d149508356821f152ca504109821e001408456a18ad24f8ab4fcf8f076a3e42b4ecd411a96135c5e854ab8a9252aab35c54b2cd5584639f9610990b1b2c642562983de58a2b05c73d2c1556de33a95b6ab130b84ac441458ce60512b4dc6c9250d558e33d9562a6771b4499d524f8682493a93cc3b924f110f61b2843ca2fb0da48be4c3789e630da3adc1350eb55976b2e9580ad330a9c37e82acad2f340467d84d117595a5685b8f1b080e427ab49c24d1f8d48b60f9922cad033c6c82a823f1fbd42062028f1a9e034a6cb408f51047e404a77fceff049a091c7e54eff9e0209047724edf9dbe3bfa7e4d02521023d8276fc24f048a092c76f4eff9f923b8c1208efe9f9309347e45691812a0c5407b8188800f151c003568fa3e6106ab46c4d119355a2e0af923306a92036270885b10193d1e1fb8f46ad13025c2608188ad0f08fc82e53e78a96011c9f35673ace608f41248f00ad0b01140238f70800f001c31c5683811e105405e510da26644341dc8eaead034a6c83b4c67826a04dc633445d8e861172b3ad67515e917f63a185fd0a054a6eb40824125355a0677582471f9959f629f83b900ae2202790cfe31e4208fc82b4fc9848e093c7e44e31acfa38c2b3fc247049a3f32b3ec247049a394ab1dc47b01f92e2e5c5963aacf759d49334eab83e23aaab3cc489075159de6c28c9caceb48f4b1e56739f96090c772521da43a50fab38c5552b7959be2a39026acdb015402b8fb8acd7150c29e9024acd314fc2a2854b220939f6306860f1cf9599e3078638accb183431c450183da1402b31d09f1d060eec85a559bab3639caa2cce8921b60eec8624e319c6209047174af785be2bda840c23f210138f671e94591cc9598602a888180722204108565f9ff2419c11e90ca80ef228c01d8076acb301148bc46338c1a18ca723c0431c8d4f062a28210a1d33a3c8748fed219600ec9e09442ac7759645cd504180ae01548204b85970a2e4c1968c76abeb58ecafa565d8e86508ab09c1ed2c25491e3a2924724d5596ea9f955b048254cab2cc32d18f92e1619983271709595e0919206acab0b846214c85867e0c825c0c17102de3212567cacf170158e63a19638aacf13bcab355f5ac0657d2b29cf5121ba090c83b46918e821a441ae5651865a31e25c6c333064e2e32567c2e3159d593e16f82e315f5593600d8029017958e62e69236a95f56042c3942295f3161c302498da95e58e41718af8921b24344c6564b8a920654a554a1f8fae1e9c437494b9296134450f55d58e4e1cacaea4af58e8a0d724bec2df05c62bd2486c90d05c625f2b24c0e5283147f68fe8600ac8f31b416e8b56a4b349648d15645868604a415856438e42142a3cbc84f0f2d2e2e19983271715590632586b0ac7f158497845ff8e8a17fcad9d23d24cd518617495c30296558cad99460ac7b1d1430144718cbe11c2b1dd60303e207ac56c4b8197020b7456e5639a95e31ba4c6c98d126131d65b082dd18e958de2a99452ac6b1cfca8794acac6705f493b4691a8261a428ccc171233158c602e821aac5f04a40db522580e2161c32f8137244958b6278865f232958ae07f815c917322e497256118e825842b14c1f103ce2942b13c12f0575)) (q (ReplayFast.packedGroup 6 0xdb44a18913129d250e4a1878d10d254e24a1c4ff06ce0da41b6894526a25efc48981f306ce0db44a181372b2205724a2c90d03e60d9c1b6846b01fe04a40ae8135126d1c4e33095892f0e1a3a376c9330dda28c40f984ff06ce0db423580ff2a7221a43c697bf02b91bb61b4836d026e04d4bd544ff8c5613fc4998a310e7e1bb49ae89068ddb21a445697bf0e7e0da41b6868f295a1984bd544ff89fe18ac376873909fa0da41b5836d09ba2514484894f24de130c0f981d70e4a120c4a1865f11ce569c171941a8ddb239c1b5836d03f20cd490a91c910ce21c435986b9113a201426197b7124d13fe315873906ce0dacbd384ff099e27dc511892703e6239c19a95a705c61ffc3fe88ad113a106434785bf0e261baa27fc73909fe5e9c39c886710e2227440286ed03e6239cbdbc3352b4e5edc51146edaf4e249c35c97bd0dd95efe17188e693ef133c26c89f6af7b0cd4473530fa61e2262bb6c3372ed95eee39d936aaf730d3c47350598bd2281ebd48a0693e7031c4f945fd8bd217f27f2cfe520b208fc79157b78d721cec3765417814a505abdac1db0e615ece33882d2a8e31dac4049470934b2694b74576f802620bc1ee544384f20b4c16887252edd4c7698e9442af6317a44f9d7a913e55446a888074a8471d0cb7485e928454eae25893aaac63159cb1857ab931e4d4450d575597ca283ab0dc1f701b556ee0fb9329a652140aa22c1f708b94426add91b287f30d9c1b4836b221243c41fc9112937325144dc8950a5730d9c1b58418a4e30da41b68135026e28964c389d1a6a2284a4e5c8db26a223c24e1c8ed06ce0da474849bb87f2448a4dcca2d09a228924d9c36b06da51124d5c5e91b0925164a284d709ba28724a2c949099e25124d2c86b0ef24d82489c12908d5239e47389cb122626944d589b30e7a126c4e849ab9356272c290852f06ce176c2e690fc936726acbd489b31396031c1b585cd2dde22643fc9285079e0fdc4dd961b2eaa44ea4d2c9131356239cbd489b31396270c3a185cd24e1244e4e597a91366239c1b383692f565ec44e197b3134a01c495c8e91122626e424b94e4af67127c25089d113861d0c0fb85e906ce0dac489953910d648dc3bc85bf26c2027421057b189325ea44d989cb134a01c44898491095226e4b6289d0af57239c4e597a91366031cbd589c32f5f07dc06e97ad8ef221acb7457abaf5226cc2f480c72f56037424c87750ef6269441a8899247e2be44dc848f13a15eae0f7849d12253aee2588ebaaf5317dcbd4470f871a1c3c95757a986d20dac218507d83ae07440d94759a0fa1d64810507d847a092c83e51a58e8e4d8c8d29700af4f05f493757a581aa10da08ec1fb023a06cabd1d46b119e03dc3d95557aaae0ac2bd0c1fb267d22e6351874e86630cc445c579f88f611aabcec6f527a54b663a1858725b10cae1959376af3713740f691d2ad571d24b5544bf897e11aabccc5ab0b5a1cc29a5c13505c24d2abcbc33314b94f1e28e93c6af2b2f8c57582dd17f959a6b34966b1ff214e47fb57938c7a191c29a5791819a025c0f1578f835a5722bc6c3b12f1714941f953cd882a4f32bc4c04506e95e1e3078274af0b3bc40ca8f76a78b152c9e252b9818e48fc95c96e8ab3b07dcace48398cbe04dc2f480c7085220e423a5229a4520422accc67b2b312fb61dd8bed28855e0e293851f0b354f569ea87aeaf0307ac57a88030ef607d4bbfc0c7014a036a947c1f5066602949475261a4c20362b60c65f2d810ca6194926aaefb05bc198819e8f3b135c3ce530b85ba4c2a10ac7d3040a183c07287a50ea20854a54526990061fe42f480c724d2031c40188010ef6225406d96ef013a16fc20f52f589f24bd2bbdd2f305214fc639b93f0aef302bca0b5777829619ec10e82d8a73318340739398aeeb0c2c14857738b9a58f2bb8d39d16b9036606c81bf01bd5b8639e87ff100222b444a96e10d251dfe1a981350efd5dbe0eb831eaedb1cec0b884d7282d4c8e0639378986707d40638c33297512ee281932309754cb6194926b02de4cb2bb5c1c701b5232e39f88caaa0b1b3ca8257698a7a0eec9ee51fda3fa1412987c743261d5c9620a9724923b1d0ca1196e89237247448d8030aecf11cc1718ae694e307c453854c1a9824372139c0e904e55d962d783f0aec717a441b57618b1e165429a5573aae6078abafc41b2dae108abaec52b0a46166ab37c53d2cdd5d6e2039012aeb317342e78d4eaeaf14c429185d6aeab14bc29085d6aea7161c89f57518a4a14742cd56d1841a5b4213dc27b05a13bfe77f90671ff208fc79d5431a8620862ba7c5610b115d363eb8216ae9707c40fa8a46ae931cfcb7f574786e248849f7407f840e01fc3a853f58a924fd4b3257458a9a1762b7ac73b0b965bd495057438c1a1112ba0c55527495cfeb7491a515e95cf60be973b83fa06cab9cc5f50e615cde2b683a8830306140c048c5918a1baa1f4c6cd0a6a0fa42645735830e1b5418f48c5918a20148b357338be60e9421a484786d6154c4234181830200c21f2c3e509851ed617087b4ae630e7c2f98434ae5f10c421b872b03ba120ab96c56d0905586e3a5961b24811b3636686d10a69518e2a39462ae5756fc2cd97298ada10d2339c56b0ce614d2423c5af0a6916a642388a4810f13cc27780870b52) (q (ReplayFast.packedGroup 6 0x1de406e849f096d236646d8025091e260c46c8c33071a12944bf48d9804a129425b45c591b2009449888e705b624e4493842506d20db49a8895f12d217143a28941113218142be8949843a08b24a0c02510da1fe4b74923f12ce12944ad493f8936009249cc2db004a5ea449c493191ce0b7416d80252f5224c406389811273249c4ae493191ce0b7446d88d985b6009446c892784f20874bd9492390d62254a5e490d8ce20b5a485c21d2969242601d95108d6f17a4abf46b58d6e1ad443949078cc20b7c347411d82f614cc0178341249e0474146490381524d82458d09d1e3d21ee1b4836d132e4d444bc48078e4a1c0a2fec17109aa0cccbbc45c592d217a44ae45299e4a0fdc7934503ab0e01d225ac73d10f50fe60f88af48557120433e402591ce0fe415589cb0556240c06380250a0628aa012c2ab120612d449880251366288c1b4836b090a126450c89eb00e20e344e88e988a070d3c15584b5126200944d98a2306d20db43a39523121a25549a88907143246644a744b591ce0aac24e8a2b0e8e5894438880503f2459c1fcc2ab004a0ccc2398907129d0aae1fc848b100e12d4281802511e2257c48382aa896f25fc03888da87f30da41b683f926a2201c25a802513660dac29494e52e5e1cfc276836706d217144e18e9110ca07dc48c89e913be5ee44bf89db106a04d433085e9018e1d8c25b88768b8b54e4ace88d48a53121c1fcc807096a1cfc2818025136614cc290852f06ce14a41b48923142207cc50b84ad11620f2c4fa857d099a54e443388312f5227f42f483cf259a0fe42df85fc87f30d9c1b597a913fa0f3c87a83b323660fe48dc809d00ae24242e293dc9213133420683cf2f5227f2458c36706d610642df97a9135627f2403c503090a126440389dc896b140c509836906ce121c25a89e085571cfc9ae8871100a195409188e7234a468c16f925105b60c9419982ab127209e449b450392120094281849d06ce0db445889669213140c01289091216239c39f962510ca20d4434884f2f522574abd85e912d1242e48484a112b524261b3836d11631954091846a8a0700944858503116224b448488d5014a26cc4938909270a0ccc47348b18a06126445845038a061e343ff97bf11ce1d04a084503804a140c32a813706ce0db4bdf88e72b22532249ac0c72f52250240cc53b10321f0a281c50312ce255449a45038932256c46c85032f522572485c025120e242c4aa8025120e24d496a8966926b04dc1b3836d0e7e07ccb1a94790c565642483c36706da195448948b19232201e1b38369096b539474840bd932201c446f4025804a25dc2998521004a196405e88e712aa11cc48581f12b4e1ffc401878d10da201c4b3836706da11ac24280ff096a257a403d215099e201c4b097a7126912d609b94c8817b5ef44738025093a02f4bd38967256224d205ec5330a42009432c836706da02f44dc811f08d502f69098966804b009424e80bd096a0d6c47348878e725bfcb85487993be5e9c49f44b591ce009425a895103f628c42458a1b0cbe02f4091888710f254aa443c4b512a2009425089f105e60d9c1b4857d2b4600940fd8a31024621e616f8887131d12d605e8a310e7e241c9ae8871100a239ca7c8a2e817b02f44a48a2d0672009405e8a2b0942278425a894911ce28a482c924689ff18ac23544b58b0e28a205eca2d14561cd4012812306ce0db4bd38a1d09de1ae423584a10c56278451480bd2f7241642c39484817b0da41b6865f0cc22892012c4ff017a00944a48129096a28a482c8a2d14561cd4bdc892d06ce0db4bd3846b090e28743158a1311621ae432f8879115a5efc34744b5945241645168a2b0e6a5ee41b3836906da27842c397a708d612b450e862b26a213bc35c94850cc2261a05ec499004a0d9c1b494e5017a3a4449f40bd890a02f4bd384b513965ea4473891f13fa3aac4ed49cbaf52283248dc33d22ad22c627884ef142121ee2c387b4896b539427988b1123227ac4f489dd11da277c09b87350cbe17a406381ef0d725ee443d919510a61fe49ad84b5085122c61b3836906da22c448d838d139627444fb807111fe274c48149f786ce0da41b68931125e274e2c38ec10962445a4e8c36906da3a7c2588e9c939723d45108927244a288a48dc5330a4214bc1b3852906d20db44918a1911e2285c50880710b0e3aec76048b18a661484297852906d622c41c68923143223c450b80710b0e3aa2458c36706d20dac88546ed871a3a6a281c071018e07bc09b95832492214205ec02506ce0db44998a3112a204a4235862b093212144f88a1b145e197c39e85870d1622c4429958f2f52283a012c18b004a5b0c28189fa804b13fc012892d145623ec05e86ed20b228a2376c73503ce49c4bdc836906d60db43768a1d24de130c0b681d70e4a1acc241962d14251bb639a81e724e25ee41b4836d09de1ae40b881cd2a7621ec4c3865f13a102f60638a06804b062c015801d004a5b0c05e40258dda1484297836706d6009420d85de804b121424c836706d610840178025005600744fc891b13a627d473f88e68ddb062c281c3f50a4214bc1b3836b0bbe442227fc6ed09fe137439c81ed0a0621c4402928b11cd25161b4836d13024d444fe494386d20db44e544ff89fe0d9c1b68943122624224a1c4ff06ce) (ReplayFast.packedGroup 6 0x152cb3749318a7e357a497c1f92e9509ee0a1827a925b1044ba04927811a4c6248fc01d0652485a48cc3532a75242eaeb96048eb708243ad490585c6551a480c2e32aa123fe06992fc8fbb0b743ee48f98e8256c2479c72505b123c62a185d091c754e4170817310d123763a591b491af07ecb5d47ed8e8617a48ed9360865323e43f6820f11c6037c46e832911e223cc192921309a2133c46b924f1209037e0fc80de8fdb1fb447c88d9138e26bc06381f7041a235494d809d2f5a036a46ac5e90e8607dc91b47ed91f2235419387ec91ab07dc92e47ed91f223fc3f6832511e2266a3f6c8f911fe2404063874724264a9c04e87ed041e148c298820d13360ca446a8f01249e1762480c8d9141123fe0fb925d11b20c944788993041a23fc989824504963f3247fc20d048609247e648f98fda23645018a27137e23e447f8325064e23c44cc48ff83ea17a410693232cfe59ea47ed13b201e090483948f5ae1a0d12474c73b2e15239e063936a91ab252c513483783ea2bd23f6c7ed041e148c298820b041a20dc390874b0e9a239c13481d903a6235424c849d11d24cbc2ec82f90846118c23282ae91d300a400d80b5036604a417c932e91ab083c41b871d041a082c390826903b20c8c0e980c111ce1d343a5873311b223d41928499090a0d1c997812905b606c404e88d511fa238c48088e9269e23ee2c396e091ab4a9c46a89af138e2684bb1897a91eb083c41b871d041a082c390826903b20c8c3a58348906f1fb424c883691e3083c106831b063a076439396d090f7031c47a48378a4614ac41b849b0b3520de46c95d1246a083c105820d0a1607940e781d103a607fcb6892e90bc61c9c191822d106e3a444eb88e9127a27944d08b8510f520de16d9235003600a405a820f0a62126c231846508ae121417c84c7055e0fcc192841f0b7e20dc47e967511c520de47880c711f620dc50a48fb818e5af449d89cf11eb1cf4b8348f1941259d44d748ef84d223b60e9850a91cf083c105820d0e3e1c8416c88df83ba09a246dc1f52d791fb683087ec91b303542fb96d091ab28549bc89b6906f26244f2883714111fb629885230bb61fb243dc0a5264521e62f4963c8fdb083478047d18bd207e4b3d479fad0e3ca23c5c47d075d1c3609182ac8653061c194442b8be209a21e8c1fd036109c61c68835109610ac38b952682eb0a1419141738cc204d43c687df115a0574ac4868f01fe4d5a0acc1750d860c1c12b87cd0fd9054e30783b70ace151c01d835f00aa081415a96310f721edc28988150ee220443b4887329024f2c0398375295209c42f583d1018e05640a98173186d1bb623d838e8d5f1a6435187308cdb34145d584d719f117161a081b28a67158429f858a89970114265452f8cda15ea290c04501ce132ea2d8376896f39f474086131d7d0dae89b8613211d0da679490d9032a3e321b3c1ed03d607a45484329841e083436a8322860b531c1aa411d8e8a515a017c02f1d0a0ee4864402f876e0ed4746402b83e2164ca64401d91ce249c08e801d005d00962a38376803b0c1400e802506ce0da474886af00560edc84f4305803a00941b383691d221abc741411d803a4962017c931004900ae00e83692149007647383290a4214bc1b38369003a00ac2ec802f066a047451485cb2ab5047692f88e6805f00bc01284a3126500ae00e80250952239c01788d5126624bc0fa83350b965af4bd4891e803b12dc49f88e703ea007401782db125e28a48d2925d133a0ccc4a689691216047200ec4b7127e0ca4473836706d20c149b1886b112a007495c85bf0c0215f4748401d91ce4d8c435877903ea4974290802b0a5e0d9c00e836b0172176c8d997b113e6361412780da896f24fc25b8305805e0c1449644b791ce07e4bd48329005e009446a88ef11f623fc24b96eb2b0223c446d90af255d0db63e88870865300bc4938919060b128c01240df864e4972017c927005d02f63a49640805f171416d8025005614bc1b5836d11ce0b740178153096e087448697b303ae0774135823b04d21c9c26580bd11ce07c406f88ff0e8a0c9c47a9303233d037e47381f1069e5ea403889db13d221e427980c70e8a07344019700805f239c0f8834f2f520da41b6879f005e250c182887b128a4d4406f430591ce5ea44cb89fd142e1d149559700805f1e7c47397a9005e237c4ca838d18662672017c79f11ce07c41a797a9005e260446d80df818e236406e402faf520094299802f043a2434bd981d703a209ac14780df06d21bb447740df826e239c0f897a90f16212c06f877910020c9c8b392670e1a549c50540df8f161f9c47381f12f52037406f80c7013a282c182815b0f1a1ffc1949267126a0c940da4305813a031c0e288e703e25ea407f8305126a064c9b4919f141e26cc4ff4305835e0c941a183050d765d523c5c8e703e25ea43c587750ff6056c06e80df01fe031c04e8a0b0652499ca5189348f3f239c0f8834f2f520da41b6899112fe23b44ed935109e6031c4ee8879026e1e7a49cce311c791f8e3f187a8926f0eec836487982ea05bc43c49318936278246cc1f1004a1dd43bc886b26c6261c247898309e204dc3b1817502de2614bd389368b8b239c16e89310b8a2362493c49f00492366bd489811316236c0f880250e8a23644c3935d10d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ca43918e1f1b8a284c1a58db3144a03fc021831f0dfe1d741bd84131c4e225c2e88dab049628b22e8c19106f6010c1fa82110f4e1eb43d5883f111a222444b8a2b0a2e183451686e30c7617442c38c0f1bda0a4c6eb4a2d89f213dc6ee91cd1c5128ae45d8e0d08ae50247144897808608443d6888d09ea13e49ca860f029e51dc31b475d83220fd42359467144208446fd8df91baa1eb4371860f0eb90c7e6d98a25008603fc70f8dc50696284c0c883f5082e11aca338a21042237ec6ea87a70f5a0c7c072860f0fa622346f4884504ea18e40c58896944b387c5098dc5069636cc5128d930e521c8c51586ff1c1e37b2515c191082e0fd45154a2583220fd45128417145728846fa431f864a1ca40ed831f2de208f46e54a29944237ea512c24b1c45225e17d93a28697387c50988971b66389c1a58d53143306441bd80431af208449c787ad029e223422b84f509f24f7c6c0434b9c3e0d2c0ca803f108a084400687a70fae533a44bce1f1426225c5128d7b0696065407f846b108a519c50c4a25912e387c5098a2383220fd4510d57710261ec4a1048979b7a36a46bb834b01fe225c23594671b49285e52e8a55099e295a43cc53d008a462a424d181008a50b2397d4210a964b0cabb46038bd21d0c92587930c0517fe06385e925691026bb38bf283c32ac42678aa883230644397818b0812048c0f044098e5e062c4248a17032203fc20487290e4613d427b88791a2e347459981710bd2079c65594f90666200c60a879b0caa066c37f85ff069521e6397840909ee13440f68d192b0221c440294f919511cbe0c888790e5e04a4510472f8322119c204819110f204a439487230dfe1c0c2df83250e5d17fe2be85bf0bfd286e09b947a90f3102450b8bc5177621e456a84a3177a2eecb6284a1174521e620484f517721d0c4248a170e521c8c0f9850710d622545ca887924be16fcadc4191881207540ed81910362288c50d8bbb0e5221243918a170bd2289438183250dfe16fc2048a292cf62e52514c40903f22e52513c4a317792896424865503c1286e0c88a1b1b25288e6c981db03aa06440d8840909ea2ee450dc1951afd212620484f509ee21246908d1709ae2ee2424ca23177e133c5db4191832213d44248a1b144a47447114a2589ea13dc20481911092286c8f5845909ee10245118a25099e172c71586e724be32a2512c1d503b62efc0d9832524be32c2511c4d109ba346a510c40909ea13dc50ec9fb1835286e39487232549212642484f709f6471470448498322385420484f7096234644248d1b0b96388a424c4f708121ca439186ff0caa304a0f0c40909ea13dca39419188121ca439185bf0bba0644381832503c20d0c397c4f509f6305c60a8c110fa22fca0f0c2ff032213e427b93fb08aa11ac9d0819127f613dc27c82ff08aa13ec8e281e085ff14b428f85da83c3364c70f8d73109238220c8c5dd0b7e13dc39781e109f207540ed85530dfa176c0d985250a5a16c49fd95e308aa47540c896a3042609a20c8c4f709f647142be819105fd285e20484f509ee13ec6868d0f09a22eca0c8cd9303aa076c0d98191081213d427b8d17177212c4507c1971bdd06462be8e15081213dc27d84b11a322edc68685e9032255ba17fc72903b60c840ea81b3081213d427584fb1aae363c6f58dcd1c1637f40cb8bc5170e2ee45d98bbb08de0bfc3a185e90f79102650784091c11283e20483ff07ee283c1fb8df50792102470483f71bea35cc2318d531c3e102470484571093389c70a84b101ce5d0c42487b1277a36ca204d2df0811283e5078a171be928660728dd4942f4e7c6bf49f993f230d250ac01527f9284e29d853f1b792846a338dd4941f388c1fe8e08881313dc27d91c51c4610246bf4a0d8cd252c2505c5d30baa263a326c64d0c7e14d2504c1ab0f31281e0f7935327da036a501c0f12f1d27fe0ab939893fb152c91149fbabba30542698c2a93f32dc426b8c2a93ef1e9c9e049f5814a4caa4f9c3af1d2127c626c921293d7091c81449e9813a3c024eec7c1286a0acc4ee49e58e9a48d24f0c0a52c25277e43296e893bb162c9c9807493b70194a6d49d789ae5ac24e9c0a7236d274605292a6939f26440d845c582f617124e5c43d27b1271e06980309387071c0af49bf8666484a4dcc17d11ad26de0fb91c09367104c4d7c555234d0006000800d021526869ed8398888b039c222499d80d200c24cdc72b0e421ac24ccc1ef00e247a457c45718ae25b4a40dc81b1c85265e1148268803b0074bc94995803a5d821f4c01d07d11b3600e86cc8ce700743394181803a06024c9c01d2e09264600e930c8b1b00742c6498f803a5be24c5c01d2e05044600e81109313007495b4987803a51824c2c01d2bf1260e00e96009303007495d497f803a52fa4bdc01d299925e600e937492ef00749aa4971803a4b5a4b4c01d2341259e00e91ee8277007409d4961803a25c20c1c01d0305257e00e91d6817f007405f495d803a45b24adc01d22d5178600e85e0806300740184535803a14d24aac20f04160bb4bd949518482093477a494f9dba091c7d8494d89a22bb24a5d02f047e3bea4a2c1f12d15250e263975e86571cec19549418e7a5b0249fc6c90dfd24f60fc973e82ff153cb50417582fe05d249dc7472c4924d607b97749267) (ReplayFast.packedGroup 6 0x3cc0a64d5da73a5824bb84c6599760b746324d59921a0b5c2b5859a8dd31ba437391429aaf15246af4d538dc64fd26a8cc9d05be315269cc60d2705346e9b7946c9a3323341464d178b6e0fca686c319047528be0738195007a28bc3c0810c99531834a044c81919e225e30391cc8a3315042d083630962183443a8519105220b444b4c61a01e06547754c379dc23f840ca8f6a98670f9c2624bd989ba133c5d44bcf85ba0b8c6304bc983a64af25e2d4f3063904460a081fb022205aa5e1c1130242247a5dfc2eb2bc92ede90585b108390f9622383e49767111c9b74b558612233a598c54b2aed2bb648f826880bf018c02f81e28bdf07648e191610bde10d256ec0570772055c01b807495af0c540f14ab18a8e48aa52ec86323c2009252ac12708a528b604a81e29457552467285cf1a11260e174898293b70fbc1f685b7098d028605089da8ae302842b846af81421aba311c0a10c4528a6050979094470284bcc4a2181425e8250cc0a12ae51d86050876082d302840b44a1381425dea508c0a12e71283e05094ca8237028408d411181420442501c0a12bdd187e050861e8c33028430c49fd81425b524b4c0a12e25257e05094f0919b028497948bb814245f2444c0a1267d22160508968910702849a3481781424c1a398c0a111991cb605092028e5302844af47238142205a076c0a101d9198e050873083c702840f1461b8142276c1d6420b8142082c37886f70ba6480c29a455d81c6063408644f985c6496221dc43b0cc611d227bc49f08e513d60068104843718344fe41df80724bc20edc54719010756013823a8323005490640a19c32028423380a1043607540ef814f1c3e06441fa84f509f2284c232845b095a0ecc27b81db1b5236d46de860d2e8d076e27b81df029e13d4050821b09f212b41d9845b08ca075470f8a130aba06441fa8a211bf637dc344860d03b513de05084650e51076e2c581d51c3e284c0c883f5110a220c408888d06e24fbc6fd40a183be053c27b81db28ce075439680a10e461ac45118e1f03220fd41568a1308e61a246de8457145116a65fc8bfb099e300227bc4631446077c6c981571ad2288c0ea8e1f03be364c0ab819107ea14f45108d5c83bf13dca4980a10e5a077c0ea84f72d46084c16b8e1f1b6614fc6af938f0f5e03843c3861b1bb2283c30e8a2a89ef075470f8db30a7e06441fa85a909ee03fc9ca846b1442284227bcd9303aa387c6d988890b521cb405087230d6214fc0c883f509ea13dc5108dfb0d1211cc091812915ba2d4c2688b58911316a4394c1d51c3e36cc29f80a103220fd46ef8de7008e55dc9d688128d7b0a6450145a9814237840ea84651b2606441bd8e1f1b6614fc4989395271e1ebc3d680e70f0e223408481951c4e2864344939f0c761b8c51644fb87764f1210dc1d501421c8c39684670d61076e0ea80a103221c8c27a84f90e5a1ac49af84ac83ab02840c881df03aa076c27b86bd08ca05ac2d484fb082e10440d88a551ae629747048d7f0962086a27dc6bd08ca028439484fb111235d227dc5a90d7a119439488bb09f62ac452e8d9295631af46b6946f23e235841238d5894bb02840ab8de0911336740ab8de48e531af423187230e521bfc44488bb94ba1b8c71148898d7a06440ed846503aa13d40ef80a102d613dc1c281b1082616a4a528b548b531af422b8e1489f71af423187230e5216fc37f846503220dec44484f909ee13ec2588d2f19fe34e41c68e051b1a1834a0485a91175297635e84631c4d29566a986bc945f1dac41f93168d7b37d435e8db29457526c0708dd905360a32507d49b0212039c5074a238142378235eca2f03210c7e15a82728143089c6d980a10456387a050c31f08c6028210dc19515ad0286050831f1b7e086c0c883f509ea13e435484ad029e37d49b88d7281431af418f821b09ea13e439684fb0d5212b40a78a23145635a414b861d077237c41d5802101420a32511c53f14451af6a49831e86972cc467e421b863e1aa41158aed1b26086c70f834b03220dec1d98a5528ce2ac21a5c31f05b608ac6e2820504362974576834b0b7e07540ed81b31b26387c1d9853f278a06441bd83b309ea13ec6f4819716da2dc45b9884504924c4c00688811ad10d2e0ea81db0366364c70f855d03220dec1d9862b2cd20d2c2758de9049637e2275c3b327890d2e39487230e0a06441fa84f509f213ac27b84fb1aa236a46d38db71b760d7c1b886e9069620245ea8bc917862f3c5ed8bd90f4a1d0ca56865f0bd21af4a414aed88ce0c7a52ec22b1c3e0c7c15182971b26116452e4ab183220fd46d48da51b6e14f41b8804523c52aa6022922894bb06441bd83f514aa376429f8a21108a065c6f44a2b9b524e546ea421b863e0a840c8837b03be1cb410d841923ce187416c887989420be210dc22b03220dec1e5831f054206441bd821b003e023c8ea84230a4e479a10dc22b1b8a387c18f9493094251bc150855d03220dec1fa84f909ee13ecb6b978d00a20be4159821b14561ee4408887894ab06441bd83b307ea360c6d48db51b6e039c1b9c045021a47841b94a318b2214d2517c3f50e5d28ae6d48df90482372a512c5af2e89225eb8b800f2e85222627c84fb078e5cda3aec5492ccd174601c93f4869716842d18dad28de368a18fc22b0322)) (q (ReplayFast.packedGroup 6 0x4da60f5835ca6cb1c9c3825363822a04940184b75826e2dd22efc5550822177c1c486c9002e5d92090c74106ad044e0908113006123d647a834ca6ab0a64168533f88a6049c99f53478ae2445a6c0c53b1b012f661dc8e5e8cdb19b45ec8bb109a233fa0c0c18109893f3e77782431f9d3c1e124823d1e0d4cfe0eb809b12b94cde5b3833516ed4cae1968b66970f0c9c1998b86a61b5164abc823d2b35417e193833316c9414678a8fdb047e4142795d05f1e5608fc7f55307826a251295bcf33047e418a175c27905d545f626a84d119c542060228eca8cef19dc2bd505da10242ca829d0531e2e08fc7ee4e799cf23992817c1ad22fa0d32815d02f1f853a3e95b8241049640aa73cce8f1cf11c26384824104964172981d0511fb6090484d494b92963f0a784c349069a09e41914e6d848209347844e57866a494a729ce6d1ca6091472b4e6d8482092c73652fd890205ec92352f588c60f2a979c3b920e94ba614d9452a2fb0a648be52df9ea2404c12490dca5af3bac1258f28a587107c1c449ff806e27fa747c23d1d1d4af620994eea0ef41dc11e90dca577355c7d152b9869a0d2414991a4a56f3ec41228fb4a0af415c11e909aa05f40bc11e903a99073f7c12090549743418c7f9824121f92e4673982411cbd2e0e6418b9117060cbc5d0503780ae015481b52b5848a54fa958cc151ace2fca956c60f20294aae2dc8662a54b093485152719fbe3c6c8afc24d216d41ee8af95069fa33bc41238fd0a0333d5c80c823f20f5360e0508d8303c549be2bb906513f9457e200915e9917322c68280df19453c865f9925f18293bf67908efd048e5a4a77ecee104823bf292ec4650561495e6719213192949462b5867c97230c9c19a8b9099070ccc19c832d1905491e9238ca3065e31da923c335064e322a594cc5916522bcc16f8b0aa47f186446682aea46f1894154522d8dea16b42ef4c59a7ca0b741718c58a4572c346579373194d48a65958b0b15a65db45915223992a4964671521fa7722f3c4be8b0c979f2f3c92b52178b5e1eea90aca8715461f7453b520d85e60ab2901c5ad0dad47ee04a952ca3e30c24145852d297147be75082d89d171cfc745935c8c3f186430f51c1869a47041a451eb812a08ea8f4c54d2371479e2a685da8d271cf434951e38a9e1bcc08d4efb86461b3c77d51db8a9a5becb5c86fb0dea046a087c157021d351613c83489797351426e84cf1795475e36786d31329475608c8030a36f1c948db51c9a13e1a2487f50afa15e28328e0c293064542ae7c490b11e3642ac51790b2a373288c2ec51b78b7a3a828dad3a708d5469636a93369d3306ac74c51a18aa64f1c2ec51998baa174c750518185820a3271ec01f1c7945f61918348a2e70f8c3dd516d89b2103a8b5cebb2f3a0eb28b0c0a516e5447e1bd83caa22f02841d74e2b9c5611ca6aacd550759442e36496af23654426392830d05b143ce24383b090f3127c43c50d1a62229b2867cea10cc51936176864d0d6125a63a4896885d70bac9564ccf9dd64f147994cbd99aa32c465e9365199d433607e8030a1930bcc5e150c18b5a1b3c29a506da5ea19dc29a506189ba2daa82cca7b05be2a427f0c73513ad36fe6df8cda9ed7526403a4e09988e382466948cb86a6031c4654f2783e628ea224c629110611240a6461f8c3e11aa77dc6d30a693bd62b891c6979f2f3c1708c409d830c3c0d283489d7715c41d64ea99d0642d41dc90a49d4319e433a85349d3f121c33e4e9d847614b41484e99a7fe02e40a68a029d1b16dc3314e8785420d32742d22d2a6d3a063a6850a9cfb1cf439f8d008d4b1a6c352866292172d5c4858d489cef3cfc79983b51e9d39c62d885349cdf0dec2ee4e3d804e0532718c1e314320534441846a9c572bac6129311186138a63318323119a19f2713c30f012a3702711c3290df6174c2ea861f0a69387e0ec81dd123e58ec8e34e19a78a3cda70ac6f50df6198a707c16905f2383634f86ad0cc5382e31286d69c130b8458a4e0586722c6a5e1c1d303ba2f0c0b54dfd973a0cb463f4dfb83f606ba6f6cded1e5137e60fe979f095937de90f810c9beb1784a714df1a23e43cc74b83b51d4124de7378df1126e39c26f8c3b5076e39da6f7c5df0d8a14d26f6d0d921a23e3451790d69bd7263c3584de9815e02a45294de7814a2e4a6d9c16102ca078a017c02f1b6643026f2d5971e3537863dd85791d21377e540832f152d377623f83ca9bb31c2c8d9408b811602d26ebc6710d6136fe62682e1163536f66df8dbc9bab23341658a230a6936a66d490c49b9b12241c74dcb83b236360e981b28aef1c9438e86b0890312046c68b9289030cd41998bb0859f12042bb82cf029a12ac33e4dc5890e49ea6dfc3352f2d143601d80550a1936f65288339152d36ee04685bb23e64dbc1f94db7975a0ccc64f417f8e4e05fc381450d80e6544c3b6850d280136d610081e29b67433c1dd8e869b5b07ec8b94da9a1b20fdc8684da7a19a3a241db90c49b4b263c3944da392b628826cec6f70c31364e02584170171363e01b8daa9b1b0ce46514d8388fe0eaa6c0c0550ac247ea6bfca03017135eea218b849af307640ee80fc9aef02fc37f4d758c9e527a6b9ca7715460b7c5434d6d85be11ca6b4c34d2aa60ab26b0c6cd0985225e44b93a69abf) (q (ReplayFast.packedGroup 6 0x477a25fc4bf28b95af621683caad771b9c9fa56b3ac221ce43a18d4e938f033c4e356b1a7021442b57d14121fe0eec75b56a39de21cbc79c545da8ba0aba94fc7210af5201e38f88069a7f531cb3a4c7398d231cc3348d3ea43b487494f4677874a19da94ed1c704d1459605f87028c4b4a748b2862526795a864ae82d8ad275b841fc51079266152429f91069a97352c66a8d8519b1352e92c8d4aad1757649b9517fa2fe53a2861c3ff080a430a91ed23d15e95a2665689ab19495a1e4fd8c34acff05f42624d4bacea352a8fac1b723ea3622b37c0f92d11594e05380d8a7e317a49f8523da47a18029dcc2af08d64ee49c256518e4a1cac83656418ae214d2b1fd43f1e8d480608f92008b6f16dc8dd497192e24802686c1a71afd0c5e04a8d0c83ab16e418b81d5142558ee11f95949aa33544681562da53e3d1a5c3cb872ca22e52b12cb7b05be2ebab0bcaab014a2ee25eacbd519aa0ce45cd4bd5866a0ccc5ea49f583ee27d2aa5cde72426552ab09c47317f60b7c5f0550f8e7e543c39f868aac13173c31c5605817e1c02b00cc4f192a0b7c67355f99d424a4a903c95b240128b690381b0812302445164e039c0611ca5e1cbc304d13dfe1208f7e9c072f7c16f8bf08f57380c3d555f7816602c44ad55f382c257be5018c18a3db3ca4702cde923d92b7e7028adf15a138161998e04abbb1a2429d89fea733497c9cc4df19be224dc12094d6aba3183440c4e99817602e400f8e989bcf379c5434e7999462cac16e8c5a918b1cec4624adf866a2b7a729ce531cf1034e0a480d2ab8711ecafd5237a46e4f3aadcc4890c3e49eaa40cbf12be611ca478c8f106f1034e06996169037206ca4052aba55652e2ad8d5f7193956ae0528b79959e2de456882e1173d4ad6aad92b51b4d386670c8eeea3ef074c4c981b09bbf4f147ef4d5f8d960d121f6d1f71cea0fb2542cddf066a2a1256bcd5f15ad569e2398bfb05c62ba2542ca97064e2a12ac8c11703420284018518783d2291a478d18711e1563e9e290fca607135c6a15095a13e415e9f38fde9f8f415c7e393029fb73f6c9f39094aa93552458d832f15fd4dd69ba82b0ab0f19043288534a79f0aa49e782b08fc75accb9b42e785ce1f8c10854e38af2538aac1cdf1049600ba9bed37d26c155fe1068049011a256c398557b8ada445a644cc891942037c68155778532519211cc23904d155ce2fb97a501aa5b3a77ad21b1dea10aaaa9cea105ad538eab183a929c615d416b5509a88256f413454ffa87653fc3dc80a92a115096a12943aaaa317dc06a8268aa972a7c0528baaaa930cd41938b08aa8f198c2b8867c9fab3a8416949eb9de627ac7ea4fc7848a092c7e3553f8b962d8282bd0571fc554ee59385cb165554b6aa58cacaa570764134552784863f1a31dcdfd052118d6aab94b88a2318ec2888634a93b52740845513879a10323c9d6ef0f2652eaa88c5cb0e6e275aa83c801112a53da8eac12b23a94baea5d80c725d54c3e9878600a0ab415485b82411fbd525626b8abc8a6714cc02a8561292953de2e5860081ef03dc19054f39bfa0a3a82ed05d213d53c64bf8430a9cb2bd41ae8db5ac163522163c2c71b6901be037963ea9b722b44a054cd8982106aa37cf391fee093488253fda6665d7a891c52d27f93d1e8918f4728dd4ac650e92b0a5bf40447a7824d227d4b5e96f92d7049a093c7f452ada55a3f5a76fcedf2ca5532e1888346a97f0b0418581e2a95345541268f62a94b37f40c154a38dc6407aa4fc6f70de2433aa4cc5f72c1d524ea1e84329e8f10147a3479d8e6a1e72a42c39f07c214d2a2bc43324354e4e0d581a503c546de39591b6a44f146c9134dfd81e64e4a5c6cb8d1bf9427696e85dc9e331b2c4af48b1a13a22c4a2b83f71e31520e2a98a230de217622d9c5b307d551e6604925917e151de2d983f0a3233fccbad8eea8d631d243584e8da32253da2d9c5b31d1951be79983ff21e9519e1718472a8c30ca4394545b86720ccc6005457a13a3c5aa0dc047283537ae3a48deaa8a71d24381544ba1b23d340c98f9ea8634ccc6ec4bb78a4a14742968bb6a85b4ccc3854d4585623514156508180824202a0dc03f00863b4aa0bc64b0e0d50463038348a8031cac393862912fd46468c89480a7fb147c2ec53fb8c8a4fb6423841aa7cb25fc21a53df8f1245ea96ec5530dee3fd651185da9beb1d046fa4ff19fe24b747fa83ff1dc94b761fb83fb1ddd3fc67748ff1080a401a5e5c0e527b50b3e27e8bca80c7018c167420b8baa082a4e8c33313a137d617195aa8bbf16bc2ef4c33aba237d252ec04514b9157601e855c920f1d0448349978bee265a4c3c67b130d1b3e36792dc87cb1b441f24185830a30ca5dfc13f177d4f761b1976ea7b70814a1853d9866a5bd29e3c333282d25deae189769bb30fd46ec53b99cea473249ac2ad126a0ac29d6d415289609ca16ac2d52b862572891d1231e9a0fec87c4989ab8626229d1cd0b16560b8c6514e09a16e427c20190b295fb0b8c16f8afc931b2634704539d97f64e6657482dd17c14e5662a8b2505ba32729c9c0f703c54b76140831c828b0a240a2828a91531cec96e88a8a70b46d4157538383e62c329bcceb121f20eec89c506da0da198a9bac2ad067e0a421f6c09707d94d46256845b26a14dc61868293141d) (ReplayFast.packedGroup 6 0x4cda7fbc2272aa13f6e00b948c999f333c17c48f388a223cc0b980b11c563f3617c81a7034201241948cce82f305e40da4f8784be198a479cf871c5611440b98329083602644794f879c5611440b983291f0e23ce22d81171e2a428420d85af2e8a447c03383a12dae45fca7488f305f13e1eb5c8173003e05e4243927508360ec42d79745223d3c560938117006138ae2288e2b1e2a4b4cae44f1582e6106c2d7974507ea0ecc84a894915c138ae228817307ea362402481a10162069c89183b30652045c0188f151c56425278ac5b100be3c0eba2822c9c570ca4570895d0446536416887252c453626228817308360ca422d8127022e351e3cf91f301324dbcb6b803107424cca69fd30309ba13446a34ccf92ba264c0f1445182e60dec22840f7851a03dc145436986d2512a228c45105b605cc243935f14d710e4239915d14d641740f78ae894533e1c84c81951e2911460b9848726be10e42df84732c16114420a84332afa08b47158a6b0afa18044498899115a21b4ace95a72dda308a228d35f090e0ca420d81b7009e16bc1008a290a9a16441e382292e8a14d499995c1089a1144a368aec94530f2c116921b074210b4217888322e51fde6ef909e82e7128424c8172843708ac1e541739a7e02ec0b9854d28821e7a0b9cd3f017605cc2328d890bba1b641d985bf0fee116c10d8a2907663d1cafa8ccf2c2e10cc92c9688945311941e5845b04021774194921d0256121c08c83a1006205345144e19aef63f6c12495269b8b0924b39823d07ee3c0a69fc173025236223fbc2e912911fd62f48d3e8fe74ffc05d9291052105ce24c81728677524caa841739c3208ac70c817303071554a2095bd044e09a40668d930f3d05ce7e68d89055e386417482db05fe17742df822704ba05cc1e5833b017608040278dfd052248640c1831501410cee38585dd05fe5a6c0db93ff1b8905ce12e825f045e441c15786d906520f2c98d84332dca0e8417d827f0d9608d41e6954715ae00c439981e5040200cc027846b0316027421c83b30fe6121c62587f50676095c3e587cf10da141c58a8173188d1fd692c835d0ffe42bc42796d28fe71fcc3fb87f50fae20443d6837704223edc72c943b1fed42be40187fd10661f2420593c504a9312ebb7932b19a6331462590af0a0d4cae57a92592cea1ffc5ac8d3d0e2e213c63384749f9b38642ee822707965704aa893d1090e5d8a782c74b0e0538661588d898942126470c8d8908e603fcafa960b1e0a0b6c7e64f0588e6582c6c495f51c3203fc7828ae11f9b5bac243976b2da22fea782cd891c32087405d83b308ca5764a20854d045938662508e190aaa51046c480bb0f3f3f34782879ea0bf417c9958be69c3312646c480bb1c315e360548a4eaef73c5c9e28ee09c3357d423983b322ba569c2049621159a02a426d8e18abb33f349e292b69b1357642328d892bb20124a8185dd0092121c05c95c127fe5c6cabe8aecabb31284aec576185de5b1aaecc4991b1257642ee924f2de24ffc0c586d92ec2155402595bd15da089c10e8ae108ae5de67c490b91fbe52ac85857619b1257642ee924f2de24ffc17f846b2b82121c22a969b02fa16bc0d988bd03ca0874570915cabb336249ff82ff0bba0a3414792912882096c12e85550a9a08b416d82c1111207940fe915d88e611ac21c848720ba2fec5748c2329ca57649ad505da4b22b8c9888bf69b1306dc08f8d889e0f3c1c7954d89893206dc2ee82ff0652417416d82f9044e457485095c1100e542413482d90aaa362407882352ec223fc0938030aed749641ae8ae914da1ffc40180a90f1a1decbb594c8aec31c2c7a396eaad135a24655505d836e0bfc2ee915d21425704403951b2a4a2b8492796eb20ba09a4a8491f30aaa22c282ec117024e0ca410f825b00625d842d785db0aaa4172bbac21d2ac53c16124823d1e093f367758fcd04863fa2abec2292af95dc67dd96311ff95dbe6a4925919ad594638f9650a39307dc53148ff8446051c47f51bf9d4214d44bf8591044a0e7c2bd50c183ee46fa7aad0c106413cde8e490fa8437263490f8b792ede136c7778f371ebe086c7aa576f946e029c5bc4acd96ce0b8c56657679bfa0a22bb1d1c7243609a2887c3b9221d5d860bc809aaeb70b0c5115755a8e6133426d8b6eae971eec21b85f3075d02de6e580b6ae8f25fc3dd5741a62a06c2455c65f026e22ac23b573f832a5682b9cc53b20215c2e3a5916486d35c2c1b4572f8a921dba883d10712663fec29d8ff6a18f431c3978feaa7b702049ed571785860c343315461938e10d28b9c031138e45ca297c52f28c1464e8c990f0aa171984a8557139f1e3e841dd8e4aa7fb0f1c9fe55918f12042293dc48524f50c8e0d3959086174304185828706455c2e0cb81991da95c0637886f70235363621a85ef1b19562e75082872b1647faa4ed49d00e94346b808c0894d729ac8688a34a6074c0c6a6570583da141ab81d3850c0e5172b80cae508e61f845ef48e383e6238a869d0c707f6434ab7fc73f0d1d485690a8a3cadf3531c1ac5457a8ae0f2ab7ac03b008a3902b75cc1714ce2fcc49e8c14adab087443c56d396664d6c68956d195c6286c5fb56cfaa462b445cc9311173d0c2e0eb830b05b1542e2c386012a161a4ab61cc9f1a120cdc5d656c1acfe)))) (q (q (ReplayFast.packedGroup 6 0x35b632487069837306c94e8e9e9837306c8308c1497c735b45f151099456563c80950d580764f82845d78b075141ee32a85dd2d724fea670d257174645f4670507597f60ccc5b85073871e09a4aa895faa0b741ec86a4fd18a8e51d27e4ce9128f13d46392871d29053c9e1d594d71cee09240174c71823e114c232816a98d70e3c1164b7f98e22dfc26b8c6a9e173bd48128541204d3bd629f853b0a7240a274fcb7709b630d226ad75509aa51ca368d36f23e608ec36884c29cdb17749e891648d9f1b3c29a4d979f92365c7e84dd98aaa51026cbce6d1f9136260ca84e89a97404489f824120e9333e1a683450d965b9a666d00f1e9a08fc8394c2b999a2e7a26ad1c909aa30aa663c84f1b2e4dca497c92f1e4d29ae4978a6b03de2a4253cc66114f132060f3918698e709047854bcd8aea0ec2535c92f1e4e2c5247fc7390a0d23ce6ec8f008f07090482d471b8ece1e0a2d5cf511f46064c86e42c78eb2436210dc49f09420ca4163871b23421bc437b82f90c823bd410d42c78932128438d82f904560f2c47f90990df61bd42b882270652121c8e382c70762005400f80210b56064499f81a9199d16ae2d5846a858f0b1c98d45ab84560f2c37d86f50ae2089c38d83b1003e051c479872b0b560b64ada8c810baa0fba479c22b07961bec37a85710762008400f822711e6187c7118e2708aa50fc92048ff8bba5ae438d82db0652121c25084510e9e21e41a3834d179a15341e58227238e31cc47f93311e2a29ac2354c7382f60ec400f8147014244249c981a914d6250a625c53d06e10b1e2fb95510682385471382c6979b1c6c8d08d870bb25ab438d845105f25d6ca7a47f583de057238dc71b0caa1c6c17982f508a20d0c14f833f0df60c9417485bf05b60ecc2358499090e10e4100822704364c6c91f960f01960284b37841b1e8e4ee46c480a50fe91c6e24c82f50e360ba43a78e9e8e37126417a874f05e6114414f8293064a17741fa96b922460ba42df82db0766121c33e935f0872089c115821b238e312c0c5833d26365c7c1d8801f004201946e08455272623cc0be85e3179a422c6a38d4b0dc21b7438d834f06aa59d43fd8c7310ed312e14982f304020d244418455233a097c8d24bcd83ca06c4afa471ba606331c9fe873718962f3465b8cc1188e5bbc2f4865f06a61c6a5e6c507179a26ac43486611966213ca5853fdaede330c6689311162d1fd6b6787f4998f331c66a523fa47e1bd430f9546a47f195491f4cc799b6331c9888b1a9e4f07dc79352e3866a4b8a845cf9f211643e452e913c81fb0ca401880fd01694ee65538a3f15564c445574d0d8176012468653719446590299fc1a302593bd699b855312ce211c29a8e710cc610cc33d8ef4a47f48fcaa386cb27094ade95b8ff2a3a70ce48e953378cf2284274fc5532d72448c74f532b919e4d7a877c35f06c243ba983d4c715a12bde57b8b0e943b2874b43530389da13c42798d28a53f00744c78a10a3935d545b850cd8e3e4a7a4c8c9912199287650e89fb099a30ba8aed1c917f507860f08abd26062aaa0f0d15d03c14c0e2698ac6a53b136426f8b70959b2b34239515d89b213345604d7984d235e4576510b81264f92795c53f108903f64c880fc92ab0fd4885464d92aa193228cc3fd0a3131967958c648bff1cdc2ff43ed8e160fb233bc71d22b917ce2f98676a4eb13f4b59521d8e765c2211cc0cd0471265e06a89969ce30834738444983ba1122389c2e10e2537e60fd8df8a3c7077499f4de1876637824d0c361134146fe2b69678a2ff1be48f1510b8dea442a326c6710c9905fe390817e9bab083c6ea515d8e4e4dc2857c2dd260d426625084509f9f17942f387a49a7f53c421b8283138d310e2fb8bdb9e0e45ca5e6cc491356310a3facb9b17a21fd45e048df9a7e2f4c5ed84cf1799114624c845084fb09f475082d712ce237a795c2e32ca93c1e1d094609d3f3a7c8dc4d899e664f9c7754d47a1fe4f9c80a48bba1f24f9c80744bf9e0e3f3c795445182e612fc20a841708a2121c45d845b1b1122ee243817307ea114425f8417213208049af812b0232032caf7814d05d23064044808b2412032c10083b3055257bc50c827905922bb4ae08b8315ad1306ae095c6833328a40cc81971da112fe0b9837b0836114485782e9090e426410083290456447c25f845b025604646a344bf86f64e149af945d277212fc02794290982097445d50af82e60dec228841b05620464095845b0652351a50fd43b0072287a84cc451090e05ccb17841506f604a46c4c2b105d25c0a56bd0c527ce3fa2228c49908a106d64c881b491e74a741e5445182e60dec2288d891fb6306422d88f302e617542e9832915ae0be484c8dc12daa4dbcac591bf2ebd426656b82f91b1211447ed8c1908b623ccae081732daa4cd4aa881d90f665d7a70cc0a516e12b5e6c4820108a23f6c60c848708b623cc40395c102e617542e983291c323704365936f27fa2b5c3148535044208b256bc9490322097456b4e199fb630641fa83b31f9a2b8470c4fcdaa3638ae0ee93349b1311446c4817301623f3447981731b121144058880707ea0ecc1948f1529b22b8484a49f9843a2bb2479c45111e63f6c60c845111e63f6c715845b05b605cc1fa879f1b824dbc82e90c70b5249644fc505da8b6) (ReplayFast.packedGroup 6 0xc6c0588f1500be01240d6930108ca116c20c82c7132636ec576872729d253824c9c3290092310a163c31b08ca10640d381a1065202c478a805f00920c8c0d6930107ea04a422d82c7266636ec4c984c70e4e2bb24c9d4e11a2e1d847068e912d7e4722163c31b08ca106431281a703420ca40588f1500be012419181ad023e04a422d84ad01a617846dd84830e4a0b1ca7492b52bfd18960d381a106520c6c0588f1500be012419181ad2602119422d849b093248d496a871d0e4253a4a3086252ea247a4a734625932608b218dc62506361d6696a85dc863718942df80490172047c18d8a151a1a0774a818129034e06b40d0846708ca02743ac95c12e36360c9e88aad14321224b7d8e9117df302c5328c0526263022556d291023e04a4233846526a23a742a6930d17dd1d662ee8625835a012405c808f1a1a0774a8181a7023e04a423286250936142c3ac87211ba1189623381ad0e0e012405c811f0636023c194845b142a06040948465143a44ec75890f913761fc45568a2a863728540d3811f0342127c24c80490172023c194845b0302540c09481ad08ce1194b4e87070eb20b6c312831b17ce36a4958569d823e127c0d6846708a10b3e167969c8eb33f1c3ac84089327047c094832913265bdaa4ac4dd29290bb6176960eaf575eccb0751658d56163c8b291e8ae035004b8d55f9828e0b424eec8091026202c3eb877313b93036a30975e8d7f1afc1378c0ca4b70894afc51e1808a04348f0918aa3d7154cb8051e98a9a5ae4bd3859a9a6b1c8439591e897df2fc460480df17d106bea5c91eb035d2f9e5f38c01064e2fba5f3c32f066a2f9a697cbdd24b62fda688cd111a5e133469a57a984b608b2bd3c6ab0d3a47a2bd0d1391d62403c27d90f89b5f425c86d868921bd054e7dd8fd71ffa397c80a8daf02a55e762a38638a767039c9d957558b5e5d52bccc55506f65102bcbc12905595e4e14c82d2ab9b5dbc11a82790e561c9cae657918a6a259c11c4e3d9c7a0242501c71f05863462312ca03011a0b04312578f8aa637bc357479d9946326c3ce8b92af170e3c9994def8b5a37ba8e9c4dd23a55dbe0138017046a2bb2881c40722055dae2a793e2aec7152401c8210aebb00dc9fa4839a8664fa4a1b939110724f2abacc5532d5a571c35291a0aeab155420885daabe70594af957498ce21ac2ba0c1950211209e4138108a4c3498441b572d84560ac2b02c3290e92163c2ca9604ae3f036cb0d8a6a9b1b36348dd468d8e821a323acc75929815c26194801900424ffc4e75703a7fe0a3aaaec6cb2ab95b56ba081b6955b2ab40388b34a68f11f49a3506f844209a274fd4b92da91d668e58e9f0eb208f412583f720dd5bde4c282f8add7098411656df8dfe5b3c36396d78d8a2652b6ad1fb03615b4e840918aad4f5a9c17c56d188e62fcc5738c171806161cb2a56cf8aee1bfa96ec72b2b824b749b253a98936476a214c549275208421eac0e7006e157c3a9883f1f9e1e94a1b844507aa032421456b3824a013a998c1d902f64cc2967c1b926de4b3ab49c70726325b9ab44c8fb106d0f3e1e7924a94ff510c53f86d3044a1c74326d1d70c995a1e174951aa49321ac0e392489bef183c0728df6acf3074c4b5566f83e2197c171940e8b931cdc2e496eeacab0b8cb49553583de01c43a082e32dee4daa138c0c717ca09c43ba544facea200c3bd87f92a6a036a952d7492dbd3f76144828b004e513a78bcfdd254a3c5a76dd3191f0d3b367668edb04823b2a840d41b21014e0e9c18cab03e22cca9c1c1f92705588eb588d568ce75d74ba8854d2df619ccb9649f78fae27dab0bc655127d1bbe39d86eea1eb43f487a83fd21f126ee20189baac1f080450c53658e424d92af7d38b18d545be8b780d8abb315346d296faab93198c1618622ab2b2a8c0528bae9e3314d478c94b8a7fb11fc9fe558f839e25aaac5c037293955361a9834f187d294e5d68a53174a236c5c9404d9d72013471d48e38e7e238aa96c74b0baa459266cd52d0b9e3362a93d1f308413d0e71d8f5b07723d0a7ffcfff15d207c45fd54c78dca4fd273dce7b211a0eec84354b18e2e5532a49c55107113d56b5c8d871ea95236abc82492b2951d6a2c8ad6a8e70eb424683b0a8b71bec37a85d320d9512e75b91410772445267ecbaf194233f4bb68d0aa87f327c5d68cfb2eda3422a17c52d236150a680a9143049a3d4a9fec065029941867a6824d201d33662e68cd89e7f0ee479f427f804e09fc6e04fff83e607e45714d81858236020a5d5990296360683081e29a4f5d6469385cb1a4531ee80f83b91ffd304e25883fd18252e2663d8b89064e2e5a63dc32d066631ea629c0371b012bce6298b2102722bca9f0c6fb0bb94ee6126904ca67f0c24bb35331a3d609a2380c74b0e014c762b883ae9c8b151478546939c8a1a4a18cd7b506324aaa981cd0b19460b7c62d529da85e45d292bc64b0baa3a7291fc4152b821eea83cd079048240528e4d0c521b63a2481c931d212d3d561948f54a34b327c8ced25f1a01461e682925f1945025e04b83eea2fb098c70a506792723bfc1dd8d969d3b0ca405f9452926f3a745d5402f926e00ba74ed25f172539de04a8dfd062a3a7249bc937048639da830c095062a513ca7946cfaca2120a077c0ef0d9d3a7e11e824b20cd)) (q (ReplayFast.packedGroup 6 0x914125823d1f0109167bc82451ecd0aee3c1965e842b0d94073950083b7151c990418d82aa05448ca40c98a82183c01b8fd11562596436f86db10120324405407b808a0d7c30780e5080e3f9c45a884923c21b7c36d8809101e079c0c687d3111a537ca7d937f026a4b9433087eb0fde1fa43ef81cd10fa0aec03d859f0429032652e81db03ce1f4ca7d816f29be183c0728209008a0d7c06483070b461e94029910b0ab62462029c05301061d42064c66106a604d40728209008a0d7c3f587ef0fd222b40e6887d2ae203242ad85f90b3e17b203fc16f26ee309c19888c300fe014c0e651af81ce4a728cdc60f23b138d601e8037008a38d2885c77f116655c287cc1eb2819434e0cb81931ebd430e86190d29fa33f4401250ef8dce3eaa7f3c5410c72488445a4fcba87a5cd48f947839f96092c3c14fcb9f9609147f35077a0ee404a7bfcfa31efe3dc2860c55d1ee200dc72f50838aaa5d5422b8d60a103495ca0b5079a3360ac27f0d12507fa44e24fec5410c1a45d441f889f2c1100a601497908ceb19d4b0a4023804627f20eac71d03a93e1e3a5893e94071cac5014f0786de4202535ca6b125f13f44974c8183da32022f8c36321dd08e62f8823883f307e4860430b8a3e0c2a6fcc46327f509f6107827c9a7f468ca724bd9834e37e2518c20f1a7d27f600a8f06836b0ca40da47e38ada1f8a0eac72703a9257e2a9949e8c4b49249a143eb981e29945b48fe1180d0c6e1f8910b07d50c162cb8a30841b1cf439b8d0a82b316c410685d502b21bc4182874b253d0c160bf85d50b62083412f825b02b21954a4f82f904590b1e969975e84eb12148e64159a6da05620e1c1e703d207ac51d415989361d2c0bf849912be25ac0e981e50baa4b542d8820d1f0e1cacb288ea10e060c9436c822f0b7e41e4b7891f31b8228a43dd802708ca115c4fe8a13060a2f6452982c722b205642a493f5042218943d64159a2b23e94847831b01ca44dc43787a7107e1f4c1178613282a09d40ac86c304b6379c99681c297b31b648868b7922b24fd4a254b79a0222f647fe4305965228dc5bc80a50d790b1e52982530f9a20041638305193d41e6381833f05f25ea27c3c74b02fe12647c3895f8baa083439287270d9602fc8f98dc10866007c24283ab04b615ea0bfc499090a4ea44b581d30e96175496a85b1041a05fcaec85270ada257c2b58f1927ca1b24365948328da3704514802708ca08ac22a82b120be37b27c5c02704fe0e1c6e04a29ade25a3a0ccc19914523c7c0c98f8a931f59444c784aca0e708bc996504390262cc2817c1fb139d3ebe71b8e73047e397a79fd0792285157601c80431c95038e07194030ab93c6e73e8d030e8e32826d4c1f7257e5c7a6d3c033016a45626a3c2dd0055152e2a590110a7a3fca2a5c53f0a9643ea692cd470e8a1cec6924d47995a1cdc6584cfd94ca02945b446598a4e146c4b58658990b154c2ec4c7183f631c25c4c2ad2aae4e9a556c3b71c86264ea0388a290f7177417f93ff287202ea1f4d1af07d11af671b8f3f1e9d1ade5578a3f15123aac5534625911a1d7484443239de24fd47ab431ba2a23d8c0ca8fae85db5e1480f41c390de14fc3d487c10b124fa42b090428343420c7b1823f204d061632495b8825b07640e981b081173c6c0ca8f8880c30e3caa8806120e5017e02f80bb08ca30640478419009202243cc84670652070c2ea8185064a5704045906f2e15022e02f8c192be6119c05d8465011e10640c283251326070c194845b06360124045879925a604b464281a10b7e57d45c78b8917162e1435b8b8c830b0ca422d846700be306405d95f308ca023c20c81c306360124045879925a604b464281a1030a0224065809d01fe0c8c312848705d90c6e2ea8089247e1af4b8042ed8b7e57d410082ed1b060c6a312c05f0176119460c808f0832070c2ea85d30342022402495f30196022c233845b065212b422886bd0df61bd4b079199219e18a44b34323883216fc242849912d65d2c0f283ab05da0c6e74891db1b4d0bb65298b8103361e543fe82c7193e2c9c68382e32df10b1e9338c9719422a1c2f4887a8387068402f80bb08ca306404784190b7e116c0c280892be6032c04e80ff2d720b1c24284992e9651cc8f48e91090233f4914943f2c521e7493382e3100600ac3cd81c3026e066c5d342c78342017c05d84651832023c20c80492be61e640458467058e47a42a684512d5a40ba163c05f18320b1c24380bb08ca068422d818501760fd4bd0866d059e237cabc85870e5e43ea163c1a100be02ec2328c192be6116c0c28467095a02ec60c808f08320ecc10d83f5212a22ec6a388df0d123cdc39790108343017c05d84651832023c20c845b030a0224065849f09361224ba583ab034247a4748866d2f41068602f80cb1832122404495f30936012404581a1043a583a0d0c32900be02ec2328c19011e106450595f30936122402492d3025a022404580cb05da5aac2ea846703421af4bd541a1893e0ca48b2405f88ce116c1948049034206b40d3811f063602c41918f1500be189416387072b82201c2e985d513262ab4256883b2dae14ba556c5e10d9d0b1e3128329063602c40248323035a047c094846708ca116c16397232cfe264c8f48e912bfe5e824c9c49f08a10b1e0d381a10652) (q (ReplayFast.packedGroup 6 0x5d5c9e981c087af47ac3788722838325ec2a796fb038214d21cbc08707fa0f5c6f983970882100a1cbc8410ece0e5c6b8443f8aa61bdc2e996408807072c6c843fd88b2384a1fdc17d07a10f5e23180868397119c04341c18b5a1c8a043ce25010e388470b81c11be6100cb8e885d101e1c420e0ce17010e388471281cb1b2213bc1eb89fd03810f5ea6181c08397072c6be804b1c2e021c7108e250dc613bc276845f1c26530c21f83f507fa210c703885b011e501427241cb810e38841268db08383115c709408783960fec0438e251afa381c6f985470381072e1fd80871c4a35f47038e1709de13b41ff81cb07ad0fee0438e251afa0fecbaa8df287f70fec70e8e170082518c40987b110de36c21fdc5af2e8a1b6470b84ef09da518c202880c839720ac416885d087e138c709819508be36420e0c3fb28e20f5a012c547004a143c8bc408789e602742df84ef09da1d640e587190db2070405d83f51b9e385c703808710b2138238cc5dd07ea373c70380870ed62024388cb311b61072e04e85bf039607042ee84171be5072eb8c8df283831c6427781c103961c4427692d52d3635048c78abc8eb313cc71285af13664f34b929723082a46a42ed80190066177417f80bb0a6e1b640c592d52aa2087411387f326ea1d646c58df71ba51d6671287bf0eb23664b6e8dda8f7f38942768d651ab6358c9cd8bfa8eb313bc27683bb115e203c405888d10ba1f0427287bf0d12378a279c5bf013a1d64279808d1b2616c46f98433082a35c48f38db109f63872279c71909e607040e5871109da2ad48c78d308eb302742df871909e613bc0e081cb0e221d6420a84331dda2acc8c78d2c8eb31d6405d4eed8c0e5bc2278c0410a8650aa1cbc4f309e2015c1db8396817b282c05e4ee98bba42743584ed1a3a2497c66c4d89a5ae37043cf4d5f906e574ca5d4d1983ea5b2261bc0a107552f7ea8388e8933b01c40f7886910d61e343bc815f038e2ffa196c1ef014a05bc19680d902ae066a477c5e9254523b633186c90b6511762e5845c83e707cc09b865f0e7a5604b8a92c910d2219402b88ad106a04dc32f81f32e2a4c4439e934928fa286c964860d0b0600dc1ea953c90c30ca44b38dd090bf118c04d45ed9abe1c1a2b9d0cf1a31026e24e809a891b56ac51b43839d9a091c1268f66864741bc71742678a9237da0bacfad1eee093476c409b8e96142c0e9848d07060ca436c809b0ba6104420b81590bea14d4232860908ae456427e83f502ea099c2f6885f0ae60c8a42fcfa727ea3dda2f6d01f27ea45122b9c1951b1221849ef901884cf15cc7d24175a2b213f41fa85ed02ea3e94133886f0f5e217c6c4823f20fd099e805901d145e408a0bac5ed22b213f41fa853b0c72227c45288a70ed6217c3d8886f02ea099c6308f6f1ece4eac7ba45eda2b217b429d8639113e229c41f87b110de3b2c7748eef28123bb22f6cfa51c7e3d647a48ef30bda3d7a2b9d12f1ec64544517914a81371d2c28581d301360e0c19487070dfe35dc19f86c70bea08ec4938099083d12361e4849b07060ca43a5859b2f0615b424684a591da4f92246c3830b3615bc3a595bf2f065d4419492d5091a4b4c78c804b15d912361c1859b0ade1d2c08d86c90d9656fc24691f31a2e005c0138aec891b1d2c1c1859b083e056428581d30be9099e80b81951ee505d62748f75204651fc80b409b87060ca496a874b20d6174c20884170a16073c0e881d3091a15cc1be84a5078611440ac86f5068a026c0ba8267133915ce83592d5082215cc477448da0d6105c2b992d50db2123424d846505f21bbc9c38b6917e22b945ef8cfd08ae30dc8578ed11e465d7478e48ef8dde10cc253ccfd11dd12363a5906b0a16074c0e792d5094a0f2424684a708a2056437a8345045a17d41318e289abf357c37f48ef94ca2fc46059323180915ce477906b0e96142c0e881cf0652174c1c192d521861c0c867834504ce47bc143896684cf433c2b9826712ce0a1c77d50c38dea430a837c1951cc541ae3a586ff0d961c1c96a834491df1d2c96a88ef21860d1436586ff0a16074c0e785d307060ca40ac970d0bea14d4310917d20d608b22fac5f520dd430e194874b0e0e54b4ae0850b03a6056483748ef86521d2c86187072a5a57040bf856f11dd430e1d992d50e960d1436593a90dfd41ae24d82f89fe30ba47e64fe7a77a00e49ea494d82e225326a3c23f1f5e4bcc8354c4f95e6339464a8c4f1a8e2c726e2c0c71b512dee16f8b7a98cb52e4a934c2783ba58725ffc1ef25a12bde0f8930a94ff07d42f480c7289e20da538d4af0b0e52c252ed58926ae241a4f9cf15036d0d6617183588f6b0ba4bba46a1995e2a243da8c4085ab190c3298534850b006414282d48d2f5214ba3401d8a9a1a8434b858f144600748dc49bb876627ca4afd0f507ef26ec89383f7227524662099720916b257c642487d865219c453f46ef97e20ccc5b4452989ae1ae43fe889d0b961bba25fcff1097e371486185288b2707bc2c99232909325ec4cd47e992621eb444686890dc614423c1c6891f491b7e306938127dd1b6e54a82f514c517e653894c88bdb4ef49d894088b3f055cba0455b98ca2bdc5a041c3838658a498344078a7a2ffa198d3b7073504563a29368805b00b40108115139d0c1e3449432848b) (ReplayFast.packedGroup 6 0x233e8b4969b119e47cc16982d10e5638aa1b6c885064a4b5416d83432b4e21f4204962101520db4bba821d144e0bfc1a1834125aa2daca9093ff08aa11ac56a84ac96d74b542568ad5263658b256ac55507925baca844a27910a0c9496a82db0686569c43e834108125884054836d043a483ca8d82d303a20774a79852d252e3f348f98e9f297211948d9436d843a4b545358a2d020a0b4c168872b03ba4cd4117925f17fa1734ac0836d04ad221643e82db25ba22142bad2fb0aea201a442d4d92a363f340e881dd2142221483e4223844657e243ec2db15c21954b224271826e07bc038827085d72e5451382eb24b22ee2175cb9505d6127456a42eb90fa0bac5da8eab09322e8a513cb9505b621f416f82e316fa2b545b58a27093a2ee2513d25f064a2e1c24ac21d28850bae43e8b95092a0b8c1758ad4892b21f424a8bb92d4a2e5224acb9510fa124456a82e30e8207c41ae8495174623ec5dd449590fa12645dc8b95092a13e456a487d90fa0b6c6869259172921f65ca8a2715aa343443e8b7d05ba496243ecbbd1a1a2e5492f8325170e21f45b54d0d9772126c5de44978b964b8a175c497177a124416f8bb916fa2dac33d82eb170e497a641c0c71a3131c683f8f5f047e408a352c84129961a9260cc38b2f4930469ce956f2f292f9e390872b1446479a5d0c45305ad2d5660785cb18152cc60fa941c958f0cf41a196c0958345bcace4abda386276a559c05f08d528863a08d188f5715146ab86e30f55285e33186cd28ed284e1498b54941f00e47234979a1b2437c86b84d71fd123c663892012bee1f6242ecf011ad24b5a407c2ad067a284a26bc04309ad19e675b86e31d69155e50b94951582134456344e9a0123e6c26bcd570f5e1e1c3d3883f27ea45d426b917a8997355c3d6888d0f5e1e1c3d3883f0a92039c30693f5088645ec73f948e87ef417499e8be683130f940c443ef8a8e462a1bcc25f141e09746fe42cb9d1e40aa161c74b0e09050e37e810505360d1437e814306123c02132c47d2a8d022e04590b2841f4cdc014414385361be437981050c3a4b4c146821d266e050c2ab80292bd9050e0a1861d05360414969828d043a0c2437c86f3266e02ec1fa809d041e1b6432886492b0e25e4014859d08565c5c60c8da70182074c5e4850b08b209941618c83021d0b0ead396210e8636a2132cba111e2043a0a1c61d05360414969828e820b1874315818b25aa19241f783250de60d0c37c83412f46521c467828f051603840138143058647cc1fb809d27fe4e4c20983f50182099442095c90cb619ec16586792636471c1f9859d0a3a0de4256811b029e59a40828f7f09962e821bcd2d503161b642508379174259a48f08f7e86f315f4860810f174229ac1bc88f111fa203c42e84e924be543c3a18da91529043e89a9013216e3e8c87e810f1d690fde1f78341058647cc30e8343051e009c14594872f465b540e983f710820b2c13443f78c3a083c91894e10aae25fa161c3ef0c3a0d0c1a0828f0516009c37c86f307ee0b0cae48edb04ca194443043f78c3a0fbc1a1834105160a3c0a183f707de0d0430e8343051e0a2c0a18a21272609741078651236d28861f7861d06860d04147828b02861be43798649144210842ab83f7252a0b2c08d822c94430fbc1a094870c3a0d0c14780190042083c817864908c646cc20492708fe7457c7ef43f79082098c16b43ef8ca20fba082d4d7020a5a7a1f7c9f508c65aa41f78419016602c49b2864925aa187410787f3252209749058da307ee4cccb99839f09591fce30e948723e60a2c6e5933487ef11646dd43ef813a4bec32492d50c3a083c3f992912aba1b2c0bd808d2a061ccc00c804b009241f46e5825b046e288429a96a9051a546c11590cd15660e7c1f783f714ce30546e28c1095671164263943d2da20fde8e594c107ee092c87e47f3a5f61874a43907d0fe6540c00c825b052251ac14b82d68fe74d9497d861d2e0618747f887f2945b1bc437b85750cc627f619489788aeb15d437e89f588ce06da2bac4670aea4f442a994410dfa41f46e586170c924b544309509043a48144fa82290cfa2b8423184872cc651e22bac6fd1b9615d430b872b0652154c2e99199041602ccb28853513fa28b42e2863b297235e2516c5d30aa60ca4b2886170c92466492886f1087e105c1fa81fb0c92195417c8ae12b4642524fed1cd249e52e42fa45758c2e1cac37e83292d3645a442385af0aea11840db84151b1927d668687f3054d259e194896693bb55749554087810e54320c6c0870319032604380c880ff021c03f407b810e01ea4b6c08726091ef604387bc8eff021c3bf48af810e4dea445c087264d073604381cc8ec7021c3b14877810e222a42cc08710ed210637c86f30cc520b61a182b0901b0d0caf3480b83f628b23dfc6cb1b8d1d663a496de8e4701542b089dc8e331b2cad64711aea2479a2d6d50305fe1fca287c57728a513ce11196a089df06b438344eda7a21534b7d8def0ec11396aba834c89c70d9caa589bf19462a1c46989f510ce07144b64397a7260d220e5c54f0c3214d2043c1cb072e0f1c04384418a9e15b49f143fd82ae52820e5ce1d010e36c40e58d9112621e9c41f844107f9100e1dd853d02ae065c5544397872e37fa1ebc40307ae1386194897a8807)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d8a1e9c463078611944c2836b07e2004422b819303ce3e3407384d71e5e43ac0ca8f2a83cf40547f4915907a63ddc29d81e687a75ce46d54193836e0d942aa8389002e456402684c51dde3fac7ba9023203e511c0c980e70c1a14ec3c082eb107e45d422184af08da5d941c790071f7e02041e98ac6898b45641c584c51f1a439c87180e71aae4fd430685490f4e1eb49c7883f111a45d4221948f0d724dcc34291ad1099131626282491ebd13168ac855d098a09243c28f5b0f5a4ef22aec2491dad13168bd83392eb90fc622b913108ae3d2c1e1836b0aaa0e2400b8465130a115c23184c507fe44cc2ae900d1d5e3e74890853f032a4ef42d783f1108a1ebc9b780e50f0e42242cf90b10bbe09244bc45df85260d122aec45707860dac2aa8389002e44842d783f10bbe53a2262c98508ae44cc22b8463226e115c23284c505d606547ce44c5878611940db818b0a76111422b836b0aaa0e2400b8f9d108a08fc072907128a24222222c45720190dae0089013033f2464008c463033e40540cf900f078600443ec851b2a82012c06784570022067c80683c30fb214dc23281e7a1823dc46d58fe8819f28541d680b90176033c9c9419f878600443ec851b2a822614232845708c6067c7ce91371d5e44c489986e3277a1fa43d387ad21621f5c446875d2112079c125897883cf3abc1498227208e50d415991f1048241c20cfc55d0fb2147429b809d0716067c3728fa522823adc07393af2172084442287a7032e20fc86f81e706d650242229129095e46c20f3c7d90a3e0a4c98a81e72252131460941e78fb2146c0f346e5871602743ec8537033e15746a941e7ae4e4e4c922419f8aba3ac489e8f9f04225d7430680e7108a1e9c3d686e5271e079c41f888d22ea110ca47817126e61e5c0cf4011930a119422b8463146241844ff8bb50a8218341268e5f20223dc4aee8fdf2536089c3688fbb200a158400846d181321b44a1e4bb5a02a3e942a2973e958f081460f4a3188ae3d2c126900c93ff3b547a984d71dd5271e76c84d71ec526161e185510ada524c2cd801509124e2a4bfd15509ae3eb248cc463228644ec22b8465226a135c7d148b19d7a393c76484d71d851f8e7a886f70c3210fa0ccc8b103311c9e2ee96b922464fb233ac2290855026e1e4809a8507012c48c409b81364af45da82f50096154419487e30e4e25fc5dc84650946189c33a8283091228c415889c727fa5d2c9c9801f2bd9026e1158bbb0aa227fc04d92bd158e26142cd4ac786521c74392804b2bda48d44788457095a2b1c2f08c272725026e4ff85510b36026c4c2c08d011217d204dc5510fb24e7c4c2846508ae324c5dd89ff02361c7c39997832ea24cbc02589831a1a127404d8509055a0274af6818b067a3a7c31d80c11a821b8c47e4d41864a350451b92a71b7d35067ef90b129563e22686c74f068657b24ffc2f5130a4e7c2a887d908ca19fc22b90c11926150428888a70f624f0472f8fdf1ee227fc80645118a82144431b86e30c1a44c2649ceb5097a42dc7d191350a920ff261ecfed09ae4382608cf8d0dca43ba5dec0391d692eee115925c8fc71f8c2184bb988ae50023f1c4890fc52ed62a895fd2512166a5d0d1d70ec12e26969879915d926169cf92bd2252450c89e9015130a117c89b84b10496437c1148299053e413c84790b9056a4eb24c2cba1273e4af4894913d1f4a2ed41568329217240548a1854500963cfc046825d1d6e10cc1fe913701f62e2401894e313092ed680a804322861514149908f04221e9c41f948b1747115c89b4ba19742450c80a824b21bd2e86b9684171ad617725cac353069e0d4461e4b8783b247da4a8c9511295107620e91b305d52df685e84d71fc50f5e1eb864127e52dae37b866295ab0ca428d852524b529563b1932492ef010401d80471c5d233e1e3976a833306641754885aad259fa394c335064e0b8c649450fa2761b9489e436d86da127c1bcc72906da0b6c1bc86490e92143c2ca869d1fea5812287c6490a1d0de616d836d0c920de42df887c86f30d0c1a0832525aa1ca416d8a6b06da19243a4888506f24e74bca93991356560443588950c0215f48328bf50b675e2c98d437986860d0419487490ce20874a8d88cf06765ecc0e885b306f2478a442c32905b6285443e93d105fe1bd49cf884912d238543b093870cde26ea394c36d0c920b6c96a88850b7e174c2ea832914d637ac505858f0afa3a7439483430bc630444bb92d506da0b6c44285d30c9217541948deb0b32282c11485bf14d615f42c78e9d06861ca42f185f71822538c12f832507ea2e842328a55234a54cc39792b694ab0c945358d852cf62c545488c9d00e23eba442c36d0c920b6c43ec3290eb10db616d887d06da221405980b10652257452a897725f6483c0a1821d05a125de05980b112ed2956194919912ef08744c4488590fa0db44428977144f0ca48cc497785b60db443e897706822214395920f0286087416881dd08a611a4a939334910b0b6c43e836d110a4b545358a2712ee009c00b8341064a569c10e823905a6050c1478a550b7e38542f1925f1b0a2ff252ac51f296e3f348f98c65252a4b0a513c2db10fa0874a8d8a55131125de2ba90a12a3522161a196d90aea53644bb80b12c5d0db616d888506860d0443e821d06da) (ReplayFast.packedGroup 6 0x6411681e72156087490f937511e2127426a4c1397c615549e882ff2b7a304c60fd09d1c2a4262609c3c91823121c4a4867c97c70ca42aa93d11bde5d5400882ff0bb656f436c846500a63764113822b10c238348ac81d903a625ac26481b105d60da437e8e150df6115c5f18381090e35e4bad867c97c70c946708b7928964fd48864bbba632249c00b809925852ee6013808d15d91c26384907680bb2eec7db8fef1cb23db45dc805d086e3daa5ddd6f506ea202440987d70ee62ee47dc93cb1ca12ee672190012876396a5dac65502520d0c1574ba1a8ce2bba5bed6b91b0e03ba5b5d03d2c6243c2591cbfd28ce2baa563c1f503de2c5a53fcbe317f90e0e8b39267070528c68b392671b69282e45b93a51e8d26ce3a68dd68c8f191c94f497792ee509c72c80351dc91e2e3a48a0b0cc51716a0d8ee5007a3db2203c55f080d10be00c801505e60ba40a64063936610548d4878b079610543c582ff0bba5a0c9e6842f085a38549ff80bb035617149c9806326351e2e20a85dd27a24f3499993cd082a5c9caa0842d27263854af1878a8d471a6435191b893ff0da41754493875a124c1d841858e9206124fdc3bb0076150c3dc87d7102221fc1ba85cd2e9d26763b6880927ae02a41ba4985933a4d724bfd799043525e63558ba10d3a4aaa49fd783245d2466167866d0b0e237a0d3cdaf08e503b61949209011a069c018825d01d921362398aeb17fa37d461247e99a72355a3eccd0b1a062ebc9598d0688df15b423747978d120092298c56d0b35148e29885230bb5082e30c820a8f0b1bc45b546e5836e38cc17546e188fa11ec23586550aa61d3c8dc46ad88ca086a342c6012312594a340c0272ede0a3a020c0411fa1177ebc682ea8b4b07e41b38b9a8b13163c840455dade65c52274c41523511316aac909488df0f1caa04443834606a40f14437808a010ca97443195c20be47c44115aaaa2c746728ce7192a337c08a81370cbe59bc3ff862b109e57a423543f18ec2046a1e9c749127d0e0e3a0873b1a9d0dfe1c18ecd1ef208fc7c0436b96ba341c0388ac886634eec6ab42c9a6c606c2162ce2f1c7238fc26b8e2c84933c7c78e8f2309ae3b820f0d7552ce210c20cfd20f0691064e38e850a831b52fca7941819d62443c89c40b78d5a1d3a044cfe1229d014e05d816300a6119483e4053816e089c0b1804b00221194044806927fe012c231816300a6064c23283290112127c24c8457016e060416d809d002200c40478437213206320c9c49f04910636860819f12f206340f086e9197a344492c80c71a9a584468c4163809602ec0c981dd2a0602dc0c0805302c6118c24c848706fe3a6416082c505d20b2450e94f5245a23f2164cdd12a1252da05bc04b0302014c23182c9017606b40c9818b2742115c2508499090e079c74c80b7143a27ec1b697788593118c92e84652742014c0c08499093e115c0f38a1d0493426438340b7816e0ab20f3cf9f216644c475891392bba44f205bc2c90459022604480b6831b063489d419f9f463e947b88f8d298e3e720c0c18108ae0a0cb3f418180965934af1924508ae0602029c46508ae02ec029818b0fb214dc8988f9f2b42403a0c6d0d90496403a029c01108c6119422b80bb031a014c9cf93a10096062ca818a2b221a2de4a2586e329563dfa0cbc4b11f2d06360c587d90a3e147429b939f00961b643838341068606ac0c994b903ba53cc8608f3f1efe51fc6fb9088819f0ee47d040538176033c3ec851f0a6e115c9cf846508c64e840c5907d031a065c02986d921823e8ca3f9142831b4e7c9d080112ac1014e23280cf20fa062c3ec851f0a6e115c9cf93a1032e014c72795a11cc9014e9d0846308ca4e7c22b87d90a6e147c067818b20fa065c029902512fe453a029d3a108ca4e7c22b87d90a6e147c067818b20fa065c1b2846520fa062c3ec851d0a6e4e7c2318011033e0cf4a5c81e71ef240846dc902920063f4c073803728fe18348bd855f00ae081c37086dd06621e04a4e950108de014c3d280850b4a06320f3c039277a1e9c3d687a90ea622343e095a11f4a366c7d58f950c1a4fd431b855f00ae0e649f486e10dba1a042f4896c833f115c9cf846303ce067c8a941e788ca41f419287d90a3a115c9cf809d03ce3de481080372bba2df40b1834726de46c427484b119fe2c8c64d86e102aa494a0f3c18b0fb214dc9cf95a11f56067e6018c0f09a60a0cb3f8c06832f406c7d491491d7a368485d884501c2039484882932301033e3ec853708ae4e7c23284632742012c00880bb0316064c1e9911922923af41dc8707019d064e0d58d7e819f033c1e99119228e453480d8fa922923af42af80570dce36849de888119d21e9c3d487530f82328c1cc8a7f0b11033e0f390ec80230f0c231801108ae11940c9804b273e1f6428d85372a82067c067836b22a63e94876819704910dae0f3836b08860fc47bc81972041110e72781971d850fc60f3836b00720ce49fa43d38492079c1b5c36b1ef2393c60885d086d756848108d8f1cc9092681495a11f49079e8728c3d1f19067e22b80110786064c9cf819f2035064e1e1836b0aaa0e2400a801b032648b49f0931d08fa0bfc9b8419387e20f0c1b5846522b2261422b801108c6064c0f383d32d763e9486980e7021a1e143d6886f0492)) (q (ReplayFast.packedGroup 6 0x1b6433f83290e0e483cb8894b7064a1d6417882f705b608ac5358185013a27746e880c1218213a47bf8d4b1e7e036c77a87770ef237dc3ef880109120d5469741858c9252dcb7386c70e0e0ca49078759044e4cc411582db2e221b243a4871925aa1b648ac81b103a6374447f801f004e51e418894290912061422b83ab17c64fd45bc44e985b61b6c92c8a6c897f199c2b38476859f03fc04e81b6839706c494081b6838310441bc4199aa22350a00ec199003a16440e581c106520b5451685d30175070600e83290a9e16440e584e90b3211646b084990bba0fd425f81c1076618ac2be863f11762b5c167855711be5b8c5ea463f88ce153c6c38c85097e372c33a44bf803a072c27481c1065216442cc83b3033208ac2df854f0c560a6c15286fd1b0e177469a84a108b212646b083f50afa08a425f88bb212a0e14167855711be0b84b7186012c222dfc44982d3115a196c34544bf835606949638d78839706640e0832920f5070600e81990caa39ba00ec199003a0ca4b5c96fb0c7e07020ccc199003a1a9c49f401da3d60ca400e41998792119c11585992786468451686f7065216442a789fd1b3a1e1458681cb1ce21b4c25080bb033212fc20449fd8b3227f48d044ed8a9a56f42764d6b83e25a2ca0645fda9f2200444a87fd0f92200c419877b0666029499187450b9a17f4bb992db2472594c30085e5018613ec9de9183081535963358628877b12741de4d6387ea58fa6adc5e90e864b326a9d48f21ed353e91a84ac98e7421c9e28fd693d70a849e143178b720c5a216d14313d60934639438985de0bc4256428ba79e0a2a0ccc1b70331005600a83410e921bd42b88489075e007c6e08060802b1d2437a85711a9e122400a838f045a0ebc3b0842d17ce032c20d40158e92122437a8571075e00541948d4f0aaa0e242fb878a9a9f34e43a491bf24dd350622181909a7334842bc822c95672acc20d4d218ada5bea689c56b2df5045608a82ea98a7181c93d4b039a0e0b8c64f46d38ba64bea326c33d288609e4ae2822522b61b4c3264af786da49624e9c4df13a51a5e34b93e491f30b8c09a88f9120e2bdc9a98c532991299e32a8f048bbf177c5818a669a230fd405d8f4683c30dec0f04d0daa7e2d7267fc67d23712cc607f83252e7906f60f480c5018e0b8c1ac865f1bea1ffc4018b312a8a01c442781bd2ba24dca42bd28b10ae49fa671c6a72ed6489c2b58569108125ee4bd876099c3023476d4cbdabca0d0c83e48bf893a128c66981fb023e5d846238661197a027454884a1193a33846558ce305e65794097814100a6330448d8c7d20fa0c941a18cd52c221aec2e78ce9241a18ac37588bf1186213c456877b08ee1a2c1dc80d899d30a6c8da4ce3893a2fea670c49d197a0ca4afb8c3d17f5333e02983ca997b127423a8cbd06862fea65ec85308ea32f41798346997b05ec93b4853823e202a23ac11f036d06f6429877b08ea071c0de80da99272a84543802b147931eebbb82f886234c6c1888ff691a303040e288d104d130361948c0c98f30a7c150846a98871a2480a46478e92191a105c6f7041530f617995e4977304f40b5402d803200b2183c53b060d2ce63928b38965f005c5dc45c59e0e17121e9c64907a5283e0a192e8919f15b44674105945a0412023c047141d0a16013828486b307c41ac4ad583b22cba011c02100450f561778ad486cb0d941ea44498a9a4592071c1d1089101f603e80e2984f0ca47364c259aea333a185c5270615304e1b796d2835f3a7c0d7417982f23f6a59cc71f268d2cde3a496ce966b1754a2d4b33865254b2077c32901dd07b60f691d2965f073c73b48d991b2310a596c27905a12c761a68349061a0ab23ecc7d915452c3630c884694cf02945334b03815e177a573c0a9015e296a51fc0a5249625f68f2936091ff097c11d86c70cc5207e26c960c8dcb1ce4aef459380e25eec0e385928b572c341de8b330b560d6c59c445d867207b426e85cb08ba1c54bcd465d8cba21621dec3bd0b562ce459a8a3f161a2f7c2c3849b166d16ae5868b350b564b5417594f9100222543ff88ad0dca2c7424d8485166e2cbc2c389412d8a2be44be860108122cb438a85e30b7e5aa419f80d5266a41cc58146e5893216ae2d582eb16662c3433cc33324bd16ae58692d506da496459943bd89322c721c6c333014a095a181c9391dfa055c1bf404d893e0de4029846508c616aca49845709460c0c5738c03009a01c4533404d809a3abc72f8eb71c9638dc33c964a860716ac2518489292615442be849b08c61194008805306f20dbc83c8325002e4e0c372830324be338c6908d130e76459c3ff881f077a0e349998d0e86074e0c655830319611b96b498f008607497c47f88650fce0c0c78045ab88c6126c029846500220de42d58c1319c516ae2bb96e70b561b94609c6bd2ac209345bc4303855a09ac1179557060631e2372c32524be32522d5c2b1036e1b9460182eb183631ec2d5824d1e852f8e7a5900d049a44d2396c72d045927fea7a879e819f033c7c848f1a38e4cd226ac1b713fd0de62ee8be311e2126c24f97550aaa0ca417f93d11bde56f43b0978f2e921194029838908ae420c251801903ce42ac1bc937509a923c65f197550aaa0ca417f95bd27a211940298c130712118c276908308ae) (q (ReplayFast.packedGroup 6 0xbc41778d8117b20802069c0930456034c3cf80f50e163d1c60140d38456441c1fa80d312ee08ac113879f01ea16c412f80510dde047c9988dfa81a70fd4014809312ee08ac883822701ea034c028ce8921b640e402890c481a71e7c37796bf028a106c514946d2ad24dba049c3290052089c7fb825d26364ccc11a809305d20bc417780ef1b0208041c48bd901a627ca077d5990711024e7fb84330052024c7e584151fee089c98d823504560ca416d80ef28f203d6a46945881df0bcc17a82af095a034c8ea40939fee4ccc034c1d515aa097412f802902d2383c70682950dc212b202ed4cb1c4e383a014c4c100ba00a43a5936d0d52174c7a883290caa561c99b82f880bb00a42a984c107ea5d646c395c705420a8c02e80691b963742034c5532eb25ae46c382a1052e03bc00e8b8328e901762318028805b448c6c385d9170601a49764029898200b442f855522465ae4ae38d872d5a105c02e822710c200a40ec91c10642362202ec46500b901a60ec886080bb04b46e840518e46228a016c4c104360ca424e849b06165ae407c802d053e548417c8347069a106c242845b02f607f491a8117024e4dbc88b871d0e4251844a1946d012652fc5e2402d81f2086c260849b093a0c2cb5c96fb224611ac2429107005a027420a80690a161c74028928724f6038407a82750982142c38e821b09365ae4b7d849d044e10cc1d48e910ace062c192821b07ea0b6c2df82e915e601749e288451f1d017612c8ff300ba1f2c1b9878d0fea324a028c051069101a60e881d303fa0e5c028d2d318a500b6260849d0436126c185912301f21214b5c96fb0b7e106c0bc82e9044e19f4016805103a2074c2848069075e4ccc0c8802707ce49ea0c8cedb25725d7a034c01f00d23b6c030405182f200b41a4849d009e1714883846b090a0c9419483f505b6142c390976f032230b495c844f299a0ea412e803103c63a44028812f14a606d463093c504221e9c3eb81cb014a06544408e9483975a8ca678ef6836b324c0528e2d2d463b4c27d8eca832311ac93d975f01aa220a016c1fd005a0fec93d4179869a07f40e540f981f2130424e821b09360c2c0bc85d90b5e017c20d417981f2017c2608329093a086c24d830b224603e40bc96b92df60fd4242819107523a440da41918982127410d849b0616448c24280f908b60ca40bc85372d725bec1fa8191052a089c98d897705f606d4a2c95792d5e39ec108872f0f4e1eb43e9888d29121d743739100836b120456b419183220ebc9994179893612740fe8129246a049c02f81b502f20be438f91f509e503e610d84c10936127418596b92df6448c1fa85bf08d6121407c8c2d2e7a0ea474884811f1a294c86384a7032a0ba41578f29082a225a07cc48508d6126c93d945d004203e423989bb2e760faa260c49b099217742aa821b093a089c2a984c08993177417f94410e96142c0e988608983132418592d5098212148ed80bb00c23a447028faf256e3bac2bdc4fb1e9d132618582ff09821bd4a208e270aaa15ec14f833f1f1647cc264927a8af7130418594410aaa4f4496a80bb23b61bd4192874b05f20d14a32959904ba097cbb7857b03224c744dd8e05086a358c66e8ce5192a4c8c54c457ba5aa0c2c05d897705f20acc26091db0c6204545f88c0b14ca17f45b4430b8baa217c26091db064a4b540e1832905b616fc1138159220e3fdc2bd872b0bc6259c24295fb061656dc19f8c791d222e542268af314a62e0432386670cd657c41ab87ff100607340638c510d2a33aa335cb95161632646508c9f1936325c61f8c770cbe1cf4063877f0d8621da333ca87147a2a8cb0c9215120259849294647972a56546f380a52be20d5c54e8a8314f2559c3fd430b85f20c2c1a2457b82b259e46e844c1900e57042608b330456089c0ac857b0c7f121403044c18e96309c2aa87111e0a4b5431f82e9098202eca2c91ec8c7f089c3a58c270aaa4f443888f050d96570440392d505f24e1498d80ff090a23b41d48d111d22313a318d5792d5e39ecb249712872b2e4c5d88395175118a6a8984328c47135c7a54577a87641222b3d4f5068e0974444453186f6086a277c4ad002254c2274cb8d17162e145388b8e8983417c365905c878b4c3420b879e862315441e28530830b1bc4323414586220bdc11582f505e2089c0a281850c924b543a4869f0982570470686cb05b64c6ca3c84e92de237040db801f08ca122479344e99ba21e7c02f8dca89834b5453582db0b7e0c9470a85e304be17dc4b384ef0baa1554274916b2af2566c50a963a828b061432492d50e920ca4293852d0a3e19ac3628da50bc6130412f85f70f7e13a4afd95c3028a18a2274c5bf05b629ac19284ef09d22de46a386bc89df4694950967689d30b6c9cf8fc88623061432483290346514c00a83110a4e14b428f82ff1bd608a46d283f504be128c1b690b9214a40cc7ef8e830a922ab484f939f2d010c4632483290346514c0c28343002a1d243df867f109225a4311831109461b641b690b521724214852853b0c1e157c31888a10f823aa42c54311830a1924194897b03471b1c36289950aed06160c2822b0c9221f20c2d2d50c92061490786b105ea047c1b69479044e13bc38396e7034606a41888f0104ba360c2328e90830b4b54324818b0e92) (ReplayFast.packedGroup 6 0x233c999429788c6007420c809683970f54acf4183aab2060a0d7c5e9237a4a120a5c4371ed9045620c8423266636ea04bc14b012e338c15083d72ed615a42b5884108b20a942318115021e0c9476841158296025c67182a10d4e153c1eb976b0ad215ac420856f141e0b4c152975108c618ac2be849d090a045419e81fd035e22f44af921f20a9045619281c3017622dc2d5921f1a4a072c08a86a118ba01c44a24097812e052cbb585690a561a9cba8846720fa0a5c2b784410a9e116436782a3244e4b54256933111ad0a8e2a7976b0a56110435397510a4e119c83e84590d9e15bcaf384ad03fa08ac6ac891b0c760a9a14bc4671b95025e04b84670a9e118c05d8a0b09a9025e0a5976b0a561a9cba885270882118c2a791eb08ce116404b94f127ca4b1418d4097aea20a5c04b87b306350a5e4af80bb09a90a5623082a684ff410403a42758eda1d5c3eb87a916d65084bb8414b82960f242a7827508b2177450583c7079202ec999895f011e17bc4ed42758792052c00e88b7078e4ccc4af91bb011e1c2c45b8329045619d470480bb142a07744b8836c843746ec4af4211a2c63ad20eace9302ae3e3a0e5caaf0d222a220dac16721f906469f390131cbe3dc42a1904102ae24220c1d09f214a3f7c746903282d31cf4302414b878e0ecc0a581690306150c23390c106ea204c3b993e7031f397c7fe8e011ee1060e0b4814b078e0f241d990f11d263fcc02b85452792119c7c74169803a0f241d990fd27ce404a0b3ce931fe640f48438039056a27dc5b5414b803a0f241d9814b04563a0c84f803b0a860dd440987b128423f7a0a5c22b216d045e9c987068217035c0cd40f989b656ea069c78d109e22b402dcd6b251a015c02d408783ee54dc9248e8480ff13648b840698e721364994405d813a4aa202dc73b069e5bb49b9966f0cbe14ec9f4855f0c5a21fc3e087530f4a1ad43e185eb10ed016617c83472e2e5662028c415017500b680891412266135c89c4029882e014a006c00d04361554194822700a251042ed82390856364c5c3800d043615540289441044e176c02c842b03b200b4b3886fb00520d1447a971710f10166028800d0306086a028c531001900b6014800d043615542ee8d872b8e1ab420b879f044e09a4096834c8053003410d8e6f001a089c10d83c307920bd4179865508a20a4c14f911f12fe0e0422b96711af100360148463001900a6113800d1ea200740148e9108ce00b401f84150a9610cc0699759145a1bdc0658eba805b089c014800d003a1aa44f580f48053003400e80290a9600fc1fa802d2eb2017c51686fd21821bbc028403f8bba28b405d402d801a0a8c150855307ea2b5c32a91231b0e12046e5886080530034194907b12ee003400e9759145a1bf43778f291bd2152c028400d844e08ac049800d1f76404472f943b0f7220440148f71005a55e45588ff2805b4e7cbaa8eeb200a403c517844480530034014822b005a0b6c14f947908ca55e2006c2270456024c2a4805d1cd23acc02c8e4b00be38dc758803f04221e9c3d787d70ed620fc40894cf28c60034749975508be3a8c98b8eae80b300a4115805d1d6635bc1138e690126152416d8d570f4e1ebc3eb8787299e003402d80591d6200044228367031e295202ec2270456024c2a4803904221e9c3eb805d2096015410c85150aca158c89c822b1c36152401c82110f5a223416d86390c6e1cd436e808680bb089c11580930a9200e410887af10221e9c41f87d30fae00b4a1d8069206203e412f825d00fe01747bd90490216017c077970f1df1042e824975508be4114a45904680bb389ca6f82b300ba1bd4707407f81f216c401482270456024c2a4803904221e9c3eb943b00d240c43078dc30f5a22343d787870fa600b419285bf05e60a7c5358f7b29f6039417d94b923e6370477c904500f2042c31c8637108a0d8c3ad8735032a01fa07cc2270456024c2a4803904221e9c3eb943b005a40b408b829f047e3be49cf80f8822f00a4113943b205a3fdc115811680d300a4113822b0126152401c82110f4e1f5ca1d802d052601a47fb902d022f08fca1d85bf1df22fbc9cf83bb01dd024e82790152282287c75b4069861201a46e08027140501a612f8e1528d100b60168069273e00a416d85bf01260bdc1778167036e0da4239947916e6542c5b1409380d25d5401484330456089c9cf85550f3e097c12e8d87100e024c0a28e0d0a5e080418b8d82812709740348227005a4e7c01482f9095a11940a581b7040100b60349755005210cc115822705e629ac17482f5273e155416d846508ae06dc6f682af040213a4016879f05021b2c381825d15aa39c46c190cc80d308ac08b80f5022e01a417482f505e600a404982db02d20abc027819115ae488c3cf825f04ba09fc56a84ad2c5e08045c28d83046a2ecc6064169822e00a4049816903230fd43cf870b1e8d05a616d922308361e7c22d8d1b1451045e034805f01f308ac88380d38052430417a80d31e360274179822b044e16fc256846d0dc203e49e283771cbe404493c8ffc81f3464c81e40efa1f640f4a1d8e9281a70bd4179802904563a44256805f0dc101a601480930456441c2df80d3013a017c8608bef2af208443d387d3261a08ac02f97132d5e3a4401496f104ba0beca7d8e7b00d2)))) (q (q (ReplayFast.packedGroup 6 0x1c40434379823e0db21bac00d00be4b5a190c6e90a1d0c6e75b9115202a09248a043078aa2166a144c2c51c6d03c60789577061206a412e8d8105110b9e29c901285cb5314a0a40ef88ca00e2074c01d25e900e67f980e921f63a4c9de87a70fae03a401c906304b603ba11ec1210ffe22b448341d581d2003401c97a920c503a601c9063003a03a433f81d50a9a0c846c341d58072418c07490fd1fe60934799824b218a097c493876081d3007487f80e90ada15bc0ea40e9845608a47498ff3003a43fc84f97630f4e1f5c01c9063047a147412e851f01d243f481e80550b2e0754237821705660ad48438ad503c609347998bd925a652e490495570519075681e8e931fe65d8c0ea87a6847b3fcc749801d21fe166c114903d2ec61e9c1e381d58fae390c87840e99fe6007487f85490072418c2d8974504521b6481e8e932ec601543d387ad0fae223410c85150c7100e67f9831b21fa003484f823d218a03a400e90ff0a9209cc01c96fb04520ecc81e8e930ede5d8c0ea87a70fae0f1c5b582e1056a11cc14c908680730c6c87e823d218a03a401c82738ad615a470a96b880733a4c18d90fd1fe603a400e90ff2ec61eb444680390cfe15242a697a70d561a7436c8a23085218cc30790f72b6a421a074c31b21fa003484f8ff321f603a433f83071f1e24c43d687e505ca0b9c87d8ff3060e3e3c49887ad111a03a433f854b04e643fc3f490f703724dfc84342e785ce0c6c87e800d213e43ec7f983071f1e24c43d687e501d219fc172c2b305c90b9e18d90fd001a3fcc074867f0a9609cc87f83071f1e1fa487b82ad0c4e03ec11e90c5045e4e9c173906508aa181c03192b685cf08f48628273063643f40068307055a3fcc074867f0a9643fc7c787e921ee4e9c19e84a30e9a57d41bc831b21fa003484f90fb1fe60c1c7c789310f521f043d7877101d219fc2a5827321fe1fa487b87a7008608f41018e9303aa2b7417390f124be591c1ba892b1f9e59ea1bcc31b21fa0c5e006822c860f116c87b831b21fa00341398307213e3fcc87d90ff0dbe21ba183c3171fe509ce18d90fd047a431437e85530d4603a618d90fd001a427c7f990fb047a43141838553141e421c0748473054a3e3c74980e5275d03a618d90fd001a427c7f9823d218a0c1c2a98a0f210e43ec22c90f701d2119c7c789310f4e1ebc3e9878704e60b84a4d4307863643f4006822d063643f40068ff321f63cdc87f854b1d264ef43d6888d1aa60c6c87e800d213e43fc79b8ff321f63a4c9de87a90f820c1c87887ad111a4fbc1bad0fb0a9614542c583b30dd908f611e8ff286e7068ca2943218db243fc7f98e932d625d8a18dc2411fe50b960ea82e4862f00e4749430b8d061a1c34487bc858b0034a6942a383e204d4b158a5c852f0d8c9ed424589ae44820c7c01108ca063c20882451d8a3e947568a2f08ae3afa122c01108ca09140c7841108ae0a5c7258eb1145e3aba14bcea71c92135c7524245802211940c784111cba39047318a2f08ae39820c7c4650022105c71d845705890046008805306f23ac471b83ff135e3a8a00dcb792022405434485a7031d004600d801108ca003422b81cba02240548068fdf2bba3dc200dc01108ca0de4029800d0792115ca498017006640548068fdf1dd63dc4807815707fe46bc80284af2ec9004622b801108ca0de4029824500365d540e5402d805a3e8200dc3c92926006c2764245a26244f4306854900221744bb186d90f5a223431b867f227215541e497510bad0046232800d0afa004422b81e6802311941bc801100a6003422b853f052e0914bb186890f5e1eb43d48787111a1f04a4783071f26167c7a042458a7e00e47c48d5709ae09143d387af0f52429c1e687530ee21f041dc88392cf90a5e85c8fa50a7e0ff40ab911b04930ee47f342459f12092426b83ff2159072e0e583ff138e3d5a0e5d12f1f32135c89541bf8caa114438341b59a062ebc33c8ca0835f35cc05396251725064e1e39332832316ec21541838d9248ea0b3ceb51cbe0934120955f1c6d045602580b8821f1a34a09940c812f09147c6401d8306153c3538097003a045411583b308b2118c46783f508ce043c3849055141e08a40c88166822b116423188cf003a045404b418388b2118c467801d012e1a9c2a7976b2ea256fc2b781832666108c20c8b2f07e6064c6dd8268832707640e98193098d05a62f4816883075dac46786a72ea2118c00e80970a9e18ac2be8183084a108c20c809d079a023c1f981cb054606bc0da8d49158a31bc92580c72d6e20f469e877d09162ffc5ac41b58afa06d439992750d92046a0dad37d037e2b220d7c45908c61a9c0c18425119e15f4315801d0652025c20c83cd2ed65d44211808f07e6072c1519533045655649b7854f08ce0a5c04e856f2f060fd40d7873f037e4df453e86612a1e1cbc0f2863b036906be23186a703061094467857d0c56007404b8419079a5dacba88423011e0fcc0e582a304565564185960b035e31b416f8cd08617031c82c42a3854639f41858d01153e031c0d7430b837e315c55086611d1506fe2f481af037e5972151cd071546508c681429783ba2f2436784ac83070a5cbb5856b08b2233c35384670ade153cadf8463003a025c1fa82a3084608ac0c18dbb04d23f345e4855a8547) (ReplayFast.packedGroup 6 0x3c4c12690928213053c0844515a02a397c7b880c91fad129e80992bb22850fbe89f90110496436a1eac57d04590f469f38038872f0934107430787763ad2173c53f05cd0b369dc8fba84f327eca1d420f9c6e09d41b789771dd609e400e82291ea63be4bb180550f4e1ebc3d687d71022223410c8515041d09fe04a81b5060109f62a383b721aa380213cceeb04ea15ec71b42759e66118c7758f531e66119476a8f3308ae188c7a642398c2e21041a3420f86de0fbcbce83f5292222da0cfd1f30aa20f245dd92c30ec2005c166416d88e6550c53888fb14622fea0b3c0a7263d04fe04e80d7036205b40e6409584725d440ce821d036a0b6c04a813f2b6209d41078167033e1cacbc94275833a087416d82392ea2025409f81b52b620ca413c9443044647540cf4167836a0b6c0ce82392ea2025409f95b1043a08ec1079335033e07749aa413f843a04fca8c90c9165a1cac11d9334812b067410e82db04725dd40da82b3002e007c04a938b2b62053c09f83d52a324804b7d83070e562e244bb816704ea09fa107c2db033a02541949775043a5d4400e823b05520ac4030827d0a6e15342a88edf041e01243928982859b5d4411d42cb961628f45938b1f2a76236a0cfc095033e08e616d89490339067e16d819d2ea200748ed82ad04f208ec1568279047207440fe819f2a3508e611c951b05771c7c285423983ae0774b218816812b0b6c0ce8329036a0c0404a872b0e42546c0e8850a841f067415982db05960aec3808e53007615ac81b8217277e1ee204ac19d043a0b6c10782392b9a005c13d8b2f13f247cc04a81d103fa546c168856d170a08b46898551059a0a6482d8c652aa90b3600e8d1303fa483c6a24095833a087416d95cd002e09ec4fc8b2f04720244166819d05b60b4c1cb8095045a00744b583d11a890e5e04a91f305320a749a28b8508b611942b48ab31c090b3638f8725059a3a84116854f0a9a0ab415481290dfe0d22107c21d04f604fca8c81ff0e56083c00b809113f1083ea8c872b043a04fc596820f17850c06a40849d181106d60ce82db09fa3c6c10e81b529024844135832d0dde129caa8822f24be2a1c64f8b931bce4934180924309b631dc64d926d19290cb60da819d29020b6c09f9200836b067416d821d09fa06d4497832d06da15ac8c3858b26360d6c8d283971356325a2c5c33d288515ae1929443248d0cb60ce821d05b60cb41928d7a865b13f40ce82db043a0cb4a21833f230e24dc22e91a4865b13f478d892f09fa141c92f893710ce21ac5438b0b18ee1e543bc832c836b067410e82db027e5464596872b178606d4107c23b2ea208b20dac19d043a546439582db09fa2f0c09f8b2d24022e140da87250e3e053cadb8b2f041e5ea42a7859b24be379a260c11f240906760d7819d1c062ca4260880d2c4913060ce8b29093a19e46a841afa6062ca40d7819d09824b9cb1244c19652169c594849d1aa206741948e03187a57dcb0082bd866a27c20d7c49d1aa1067664f8d73033a4c0c0d7856b1726117464e8ca10902162c2e585ff0f3a325c61696010bba0ade05d826d89be3d720d7c19d194230fc3308b291ae60ca416d88bf023e07ec2d481f71772071c0638111192e157464c419d9652380c16d819d023e32f20cecb29033a58040d78b930b6230fc650899f13462ca46b98c590e7e136cace8ac12b7621a40e280c3018a000c42788c70a06039c50684c0833b2ca46b9856b194230fc3308c591bce327c1368c97093a35440ce881b056e5c54260426d993e2ca46b989a50b6106765c9856b0cc2267c4d1959d158221a4433886b0fbe1e543bc80db038a071c06180c500060af4281826d01ca31dc0ce926d2d1916a6594930305b616a22d8c49d193916a64298b2905b607ec08f8bb91ae607dc1948e03013a01a4b0080b3016226022d3c2db10a5166eacb8f53045238dc775972f1df1162e6f380a516f515b610e9552858f009c163456b83d207d45c945699e4a4f147714567819e0654748810908ae1e1c88688a50c1a28bc9f79124819f444407780cf1c9515960ca8545904e355a2a1d3990b5114e69e280388a57121467b450f9652131227dc85f0711099e0068d38802313ec2878011273e1b640068463055a1554194852b0712174c6f5915908e6379467e85310b0e404489c9141211a3e840ca82668a634584537452b8a1e13ec0068463055a0ea69cf81b7001a4b540a28473273e0c9426a880b28f23ffc1d49543031e01c45388a6c8023143c9cf84fb002206dc0a291da8023003423182ad0a1e13ec008885f0652174c208939f0b7e10cc295825f2bb209cc2c7836908e62dcc5b68b7116ce2da4297c5e92b0914ae19484fb08c600442e9850f273e1e7c8ed86f5132a115c6b2450f88c60dec00844fb8bba105c2aa8d872d5a003423182ad13fd13ceb3f833d23bd13a624d8d2089ab0de4405836c899315243f4413383f636b4abd4131826204cc3af44c189163262257c16f0399118664e8c3f1942238c585445f877600e2227c36f239e150c29e801d227d1116a9984418e5e00e221bd4d507764b7a1fec56d2e6e12242cd43f3984a35b21f5c2351db50dde01d837687cf56cc30043d78b9a4c3a1d7cb5b24be2c6a1d4cae92a462b8a1cbc5cb19150e2623180108703252c4a8894e810f)) (q (ReplayFast.packedGroup 6 0xdbc0778f9f1d6208ac80791391aae1e9c3eb82270aed065e0c595ec800b3e947cf8fa11f3a3dc429d948f113e229c41f87b110de507c002915900725d0c141819686770cec7d042c18582404219dc7831f110b066218fde84374e4c065415d8fbe56243c6813503e21d04459866106a605740af95170d1e23e40728055006e158429d860f00e61db43e98fcf0f4a5e1c3608876829717a457c411583ea295a023d685008e052a019c00d01762854115822700660b0421d8ccf2636045437986f90ae243ca08ac22701760034160843b263600cc1158ccf06864b5450a8325296e2cbc08a90f30a4a086c79042c18066089c1158a1505820a843548347244e121c22c936f199e0cec1d842c18066126405b80530176017c2358033090e0034115855907664ffc50a81a5199e526430f845505820e7c1f442c1864a003430b80390cc64f1433b851482c74e4c2fa8ddd076100ce0b1800d007213cc0198a2b0ad900ce11380bb001a10ec98d803309e6051478d805b00be4304115809d05b6488c2e6895f04361c2c292842b2bd60b02279c2270456285405d81a500be06ac0068e9126f22ce4279843b2636537461b88412f3d13ce05d81ab034a2ce40198a15016e33847fb80610c363aec23d85b72cfe13cc50e4033845602ec96a80530066097432c863f8c7e3a4232cc00d221115b69e29012858359a46a580391f463ad4a5391128067089c05d81ab0a161c8459780b900a63a0424e92d504564ffc02f818b064a027400682db2726374411780331d2250b402d8a2b04ae1f34400934f12be3252019c033001a59a423f954127fa10bc32c82b3058215b4b89957929a239ea2b6ca2b012631cc8cd8fa28a2b14548094329865215b23d5c32913210616194818483470ca40d1464d865219323d4c3291aed1c9e19487268f2b0ca44bd478b865222d216ac32905a91e16194878a8ee70ca44bc476386522df2164c32905911d7e19487e28eb70ca450b4573865215ca21fc329087d02f619480bc894b0ca425247598652481a34bc3290d2d1d5e19488488ea70ca49b1430586520c123a6c32921051cce194898e87d30ca41f4444986521122391c32923ad044e19481128e330ca46f74701865237aa376c32916691ba619495d88dcf0ca478a46e186522f6a36fc3291fa91b6e19491728da70ca4b2846cf86524752366c32929091b1e19495868d870ca486746bd865237e2358c32920d91ab619489ce8d4f0ca46b041118652044234fc3291b491a5619486cc8d230ca4423444b8652112a2c6c3290b191a36194898a82770ca409d46878652258205fc329017d1a0e194895c8bc30ca44ad45b586521782018c329006114d61948534895f52e42da92aa8747486c2bc83a328e50d461a884ae8cd74e4c1a286cb0699199eab1890d095918962e7833511510d660fe817d28bd0d063129538865b03040e393f8837b07dc0f78c9d093a2c2a069c203040e094a02dcc9f00b634040698cfb037a339426692130d06327c02d81bd1a02034c67d8ce5099a484c1928d671b6e07ae16d836d06f248120decaa1193e016c6808359037a02740f58145065a468c40187fb0ef61f9c9b08cef01aa199c643924f068210ec082923e8ccf034c67d8327233e09ac5da8c0a8877493c1a081050e0d06f6550805b1a02327c3a380d319f606f421d83252c5e302a21dc05b23490d6602d8d0101a633ec68484cf193e0cd490941eb9542016c6808c9f0e8e034c67d81bd975a5a5c0b893c680b72a8424d8d070d0e2eb464f805b093a581c87c87ff115a213c3c687fb164e07ac0698cfb02e257c41a7848519ea04dcb378d6b251a10ecb76876300d6031c40c40d38cd6126c64f835919ca2a8433580d31a124b545d680a70d921a34593848519ea341caf88c0b14ce0c940de92a681a71a34335848519ea2a84333849b193e2c9c6838735026e0b8c0698b310bf1199e3468b2706b233945508bad014e199c64f468d893a19aa1acc66b0d1a0d6468496c30d210d6634a868d0cd6121467a86c910be1274533883b0dde0d6234ac66b090a33d419286951a12217c24e849b06b32c9c09b8c9f1a0e581caf8966f06b217e431587ff01fe573c2354695864a19ac348c49d154219ac2428cf50936034a346c6870cd5034e6838735164e07bc4f189e7193e581cb6687ff100a034a343d2d51a12016e24e8b2700b6327a335cc9f233a19ac341c3351a1119ae8ce83251a021b2441d8d0709f22c9c4dc8db68ccf2eb40f8873b0db25b0c8b388031542274c67292a70cce031c677466783e21cec36c96c322ce200c3cd8bad287e30b468084dd2efa49b4643405b83e248743ff88ad109e1e3440289e313ce121467a849b1a0e2c0c02d466581fe054409f4647803a08b231bc42307864cca319d4590b524142318c49f1b99188e3a795468c2f11f45e6461186f600e2303c1350cca216430882b88c0b4f147dd45ef8e5e55e2291c4630e0d13b629184ec88831104abc45178662145c3d545eb9d6a092c72f45dba7ce397a2ebcb911d6917461e4822c8b630034116930d00c637821b9c32906e516a604a94808b4f2e6c52b8bd10b3707d41f3457b85665d322b5c00d017600fc2ba86b102e503b602480ec8ad3003c03c918d0169154609482b1055a0cf4674454f95aa47ec15745379fb2) (q (ReplayFast.packedGroup 6 0x61400e8449003a018c1fa800d1a424ccc00c82b101de119426283890129061603183f5001a06140d480fb045a0e3c0ea85d90aaa13147488039012a176c9f3803b0cfe3ff4203901083ab16bc99d94108353018c2ea85d3001a061437e87010d920fd411696eb071e08741318221086a388c70a85350032130c26386212d3203bc20896572222143a0c2c063001a06a40c185d3030a08b4b75838f043e098c21a820b00320ac408984ac8353448cb5c80fb001a08b4bd4821d1cea4f3c7a8869109864e9c14a411583f204542d241999a9a35240cc8ac4834f069c2198018834f03ec00c85dd266600341e3822d035242641e19107034e0fd489196bd0d9a0f8c20a83df04b6013c37080e103aa1c948ee8285163a062c3ac8ae10862478482941d581f6006499983c3078e5af4006822d073a448c0dcc21d0c4506a624f80fa834f03ec24f801901f61774999845b07860e848d0909915660f8c373834c82e7303c61c8a732d1230020a9d333090a0e3a07dc0fb001a47a4116801902a618c49994153a3d2054c0d381730bb9069e2ee80190aaa105c232812d0855054e8f4800d05a611ca07dc5530d464682076c6f70df61d2484c40258c3a1bc421f4019804a054c00c80ed07ea069c1d980f7001a03ec222801504cd03ee0d383b3004a054c00c80ed0ba603ec37a86fb001a06a446683f10e5a14d20d4c5bf06de069c1d9802502a6006407b8465075203b420b82750a620c94006872b22fa08b42be83fc834f03ec00c80250dea1bec0a980ed0ba6069c1848fdd04be1b0a0d3c1530032009407683f5001a069c96a831f0352425420b9680835312841b641a7804a054c00c80ed0ba60fd407d86f50df61b6407b800d034e5c64969805f007215ccb4293e7212a40543cb8fd12022182427041a7801a083c67e9681093e083c0a98019004a03b425081d5091903b6031887b25aa03b2084c1650352080207dc019004a054c2ea81a700c621ec96a820f09323812012c153003203dc00680fb0a9a155401c81092d0a069c2ee83f527ce405416080252021069e2aa854d0a3e146c0a9800d07663a44a718d54821303ec0a9851f2a4a153428a40fb82a6006407b8d87224617642d785dd2d5a571c192800d069a4a1c08480fb082e5b54429812d03fa19d499a81b903ce150c85540fb82a6006407b8d870bba17642d7834d0212571c20d80b308d606e407d89f8821311940d6841a81ef1bf427640198032018c2ee92d5017603b200cc1090032008624f90988033006407b85550072153489196b907ea054c0d3828d00420eb420241a781ee15542a6800d0212538c748831f13665afc0d340f7a24604240a995c72d5a361c07b828b044a4e7c3cf428b801a42643388fcc844b448c0a996ad1b0e03dc006810929c647a47488a65180a0c7c02d879f018e26cc106809d07ee4a9c5f8401987ea003408481530baa201c16386c5017e1b2c145828f0032009c1128988858f04242df94530e0611cc3a59099063e099c222836f08ca4e7c1d4827506d214c45b68b670a5e2dc2084c1530aa61874276810908c6259c27685d3145a1bdc7a885530f1615cc96782c689db3d442a995c70d5e58da202ce91063e003424e849b0b52415a19dc74b083617720a9c33b093a054a169d05d069a36ba0a9c011080a054c006803905a63f7c9e2800d09263484aac4493801a598a169c00d15c25204a718e912df6344c2b782d2880b126c19d43fd87fa293c53188ef14d10ff630088990ef6166c5b38bf503d25dfa19dc33b02a61014006822d0a9a0ff2202c15300c6004401c831f07ea0e2639795328677054c2bc8011063e08a4748431f8b7e016c5328c0911aa30120a9c1530932121c031837b2af9054e0a9800d003a118c2a58039056a0fd41d9845906e2202484a93e718e61f4c7dd831f20190ad624c806282a70cec1d9800d00720c5c1e382b50bba0fd426293e702a50ad618b83c70a9a0cec01c83b30db2181400383f500c6469c96a8d10800f003401c84c527ce3f5c9569015056a001a19dc00d0ba100461b780ef00210bfe00696fb045907561a2834d050e1b2c2ea85d3144e1bec508853482e70fd4006847302e607520cec2c10fb105ce39782c08213154c01f94410dfa1e7a076c5df041d018e2ee800d02120bfc9e8806301da067400e854d079246a48f394410e321e540b982291c2a1284243867d0cea3d1c0ec81dd24820b448e6846b05321024b40419d8212127c00681090bba03b40ce93d105fe30420cec00d1dd2307a076cbe7001a098c1164063821217740768229033a018c2b5419d821202ec076826104b608a401f8053142a4f4466784330926058c0b940ed807e1774084800d01da017c02983b3045a15342cc950902e607745e4887b03aa0b445708dde821317740ce805f001a02ec0a2818b09da00fc1c481d501da11cc160833b28421ebc3c38109001a08b410e826304265ea4b7585b121a1067610784ed07121774006822d080a13cc9118e05043a05140ce44f38bde0752202c38903aa10149bc81d5080a13cc28a819d028a381228ac00d129113ce00690b2824b2b9c17580a5155d03b600680bb142a0d0c41682a9024a03b42d695c10aea3fc2215c5d92b8e485a1f4c63d0de210fc9994185801a17540c2870087630ec4231913c8763) (ReplayFast.packedGroup 6 0x10679e8ffb047e41a2008c021008200140068011067a05ec8c28f550aaa154c2a840118272018c0108109019a09841318041000a003400881130aa65dd42a841138042001403183f5001a176411485af1bc2106c01c80b30162425445d85b50e624f9c9c98e5f20223dc42018ad68023448c006836f082e24b400880ef10a610cc1148453036e15e414d821d274e0a44016848301c2063c855866f039616a49d780ce8213361c2aa8a28819b008400680cd1a6a08b2066c005001a558c020806304d207640e980d1019a1a341648dcb082e02cc34680cd01a207742258ce90f550086010800500c6003436585d30baa01044c386d302121bd491b40218082018c2e980050baa1b4c08481470df600840b8845b02e2010409481230402018c08c812b123e051c37d87490ba600142ea86d30212261c00681130a4e061433982a9029252920c2c221062d044e3a4872100c6174c00683f50dd208b40c2857902261194262418580c60034116821f0e421b6a0b8c147001a1bec02080630ba600142ea86d302120ac20a3c0630ba600142ea86d30d622844131813909120bfa09cc4870009044e00280630ba61754020898702e23572084c6f70de2284416a404180c6001424380410ba6175400c800d017a11ec1d283a7017e17dc21997750dda1e143af86e9082210541f1848b08d62b8437384932f521bbc31940bda6660062020c0192dca03ea002c0630082001407d801922464ccc05e86cd086502f600280410aa6069a00dc5672895001ebd6961a800b02f402097a7017a193c084867f0082018c006822d2f520e3c003836f082e24b422b8465031e09d48558ccd000a006c0ab85650635001e084800d022608b41c797a9017a193c4cd96eb266a128c020800700c60fd42df84c51d2215449ca848114a619b42714113808200349998433071e16bc7814109893e02f6020800d0e9e042405e91232d7200742a989671b0e46e433e96eb26690426020874f00c60fd40068109071e448cb5c821d2df619f48dc85551d2206bc262410980825ae417f40bd817a0104b5c91230e9e0424abe821d0aaa33fa084c0412d72448c3a7800700c6003408492030226370409c827b0cfa46e42aa93cf0aa20d2209cd6b922460034116854d2e8a34d48dc867517862bb433e81d908a20df478480b32d65044e08480412246001c031802708aa42641a4812926bd04260209123001a0424bb784e10459042602096b922461d3c00681090cfa288c7814109808200342c58b2d1a8a051c36740bd8082448c031800d01aa1a5c2a6822d00c603542fb87bb07c6010489186970a3a008c9998007001a08740dc90990dae0c4c19e8b1d0212044c50c404180c602f409c81d500820cfc98d8433043e0f8c3674041827202f437e81a903c2018c1d986f50df617542e9800d0db2061406a85f7266610cc34b86c3078e105430497a90082128457040419fca414c020977a83ab02f409c81a903c21bec03185d503aa1a5c2fb861e83c30f0c0f041d581aa02f20d4c0bd01aa02f42fb81390dea1bec05e80630baa00341f88c6b086904e605e813900c603542ea85d3001a0fa43808e9d2b825ca209cc0bd02724ccc0308d2103070034bd4413980c602f406a85d321325cc436340bd8032195405e800d0272547400c41718b7e28dc4c6848d2626156a09cc00d00c6174c2ea8019017a04e40df84ac8273192c2c4870081db05c42688500817b018c00c8007001a0c9419f834301da02f408a81390306332c5498cd118fe2e7426889e08307075492f9167100621b400381f917a104561b381148273018c19280190686003407680bd000e04e40c181a915162e5c65a84d1249906a62df89aa830716fc6698b9b196e2a4439e85e9018e30ea09cc325000e16fc3a2926710061fec400879b0fce225492f96ef00320d0c19f8325001a2f046468ab51a5605bc052919f033609ac07f969881db0c9400c83430afa003403185d30dfa1754076818504e614d4adb80070272060c0d481d522ce200c43680070b7e07e45eb85a72b3a29620fcc1f9157e249456141f9814a27440638d2d129a34c20eac7410e8e35220c1cccb19ae2a4c65c8cd1198631244658b9c82730c9400c83430afa06a403185d30baa006413985352b6e15f41a1833f064a16fc30083e7113221b4ac08b9b196e31f46608c471522031c09c835081db018c00c85d50ba609cc29a95b70afa0d0c19285bf0dd2178c0d480ed00b659ecb3b40ed8b7e03b40c141a98b7e0d9c0fc85a68307060c92f8a931972330c3878c48830731b46988ac32b5e34ea076d67b2ade2a4465b8cc12d6e311a003c00703060084003818300c603b4b5c91230aa61a4422c86a681db06a400c80ed0d0d06a632a86c928a642620c1c00700c6060c1e39273001a06a20c1c063000e060c1bd9123079607541824183800e018c0c1911f00c6003493981830353486c1164183800e060c0c980188307018c2e98183067e08ec1148007060a1bf40d4844d0d92131caea952a8353018c14c862726bd06162cc8700800f018c0c2801d045215340d491db04e619fc34a923b2f4e1a7435587951db61824030899700320cfcadb80070532189c261841119d1001e36c83f5001a0ab4008820b01de001c302420b801a0ab40088d952c3e54cc4bb84288353))))) (q (q (q (ReplayFast.packedGroup 6 0x1362448ca7151232ac0fb8cad2b0221ac44a8869109e1df42d5804d0bee127c64a8bff04160cb465887172979013633f8a89195607dc656958110ca20d43a18ca5018e17a46e494bb07221dfcb2e8bed188200e4178804c80ff0d0c05282ea807b024c03f8b67014e2fec01e8425003203e41bd8a6317fa569451f40f997f6298c03f8b6703d22ff401e85e9018e2fc41458c0109ba53aca2a83b9136d029e01e8bfd0bd2298c06380a71802127424c8ae317e2082c4cc8472814f01fc5b38a6317fa00f406385e92355024e531807f16ce07a401e842517fa2fcc0b380a701260a3c0b58c00812701fc5b38a6317e6029c01e8bfd018e2fec3a180f880ff024c24d8bfb042a3004531807f15c607bc01e8bfd0bd2248cac0409380fe2b8c01e8bfd0bd2298c063847304ca1264049426597fa00f42f48215180201fc5718bfb124654e210aca6300fe2b8c0f7803d084a00645fe92d517f60a2c3a18d5b135637141e68401013a4a545f9409393322fc201ec093093e2ff4105803d00fe12a4142403d8936298c5f88ae300e22ff41058c010e6e254c5fd935d010e4b04bd7898510d203fc132809d007a031406182db109e062c10a848917ee114c5068bdd043a2432049cbf517fa298c239809305b609ec5f8858704ea2b8c57080712eea2fdcb798287a6e620741e0427597e201fc999849d04e909ee04982db17ea09ec57081918bee035410e933508665cc498d8191050e165cbd442878a6a0a1c36f427b80fe2d9c24c827b17f9024e04983b308e62ff44a98a63057e2b8c0f782c117f654e41a0829b10d221ac03585830afe213c44a848717ee4c44b1a93730c1a20644d085e529790b0624c8092857f1284049429b923a560438b869284f709ec999409388e62ff45318bf104e6024c57142738b0e1cf4139889b11665bf457c42738efa1e445ff81c72465024e2398bf1093a2ff40498bfa80ff127403f416797e6298c5fe8bf917ea0f3c41a888f02ce1724600416794c62fe45fe8bf317ea0f3c41a886529662fec41e877d25aa059c5b3416b818e4fc203fc07f09422fc203fc11f03f645745fd82730042141c03f8869109e05acb63829b025e05045ee8bf70cd211dc1db82bf00a600e215fc02110a501fe03f829b80420afa03fca630536031c5fa85f701822fcc8ae8bfb17fa10d41c592d908e6082c03f429b97f6298cbd78bfc80ff01fc600428b97e22fec531820b08e645745fe8a7105162b8c1b6807104c90a2e1458bf117f6298c105847317fa5674435889522ba52bc2f1871714e20b6c0a58bf510d2213c160809d09aa0a6a160cbfd17f6298c1968006857f04ec900428f851e082c239428f893a2b8c96a8b6717fa298c14785bf003212646168bf117e6161c0388684851f2ff433f92d5051e1b241618f87057e2fd4616849917e245fc2c380bb1e9d0afe24e8ae3090a2fdc531922509322fc2147ca63051e4b5414dc0a516cd0a3e04e800517f60f4c239828f16ce58cc92a916915c654a45fb428f800a0f4c239915d17f602745fe8a63014e0a3c5f9829b17ea0f7cbd2429b94c617a4a578bf1052b4a541e68d5a851f2ff40c5827517e209ee0c58bfb14c609ec1c58b6722ba2fec0028a63014a0a3c5fa839d17ee0a341f98472851f25f4a5d428d8cbe5c540e3800684eb2d9c1c58bfb17fa298c8ae8275041611cc96c94af00e21c5c57180a5000e071cb8a828b89162fda13ac27516cd0a165b38bfb14c609ee9598c0084eb30045fe8bfb2566298a139c73f0e7211cc1058c0084cb2d9c5718bfd04ca13f400287432a72234c492847318020f4c5fc426590d61de4531823f814a0362112c0bb041d083605d80a9041d082e24d81f9893e07843a480050c92079e0a285ec81db029407641e18c920bd4002887c83b719243a486ff0b1a2cda0ecc1d90c92003438341d98c920dca0eacbf1180a2994bc08b6882735bac2fa40c9908204e2022c0450191059e0f481668397151cb3241bd85c635aa03fc73900fd045e0c2811683730bc43264045808a076a0dbc1f50379019e03383a2835f13ec00241a98b7e39120d3c00d0ead06760c28706831f0614b8840f7853603da0c6c43b030b4b54002417f901e0ac20b9c3370a5105c627e8da882db00ec4ce41598086132a0a4c69b0d4901ee2a0807a828f099433141399c2a21f2095c1590009048e0bf800480fb00f403e41198a925682031c0632269044e149818c8213047c3ac4093a2ba29c2010c3b30042051411582f305b61274002811f0316053c04983250212044c291818b00725c4cabc95912085044e00283f500a64304b8995792cd24e32084c49d07660514049832508e9024e239954302da582c47d835722b900861d982f30042128c231822b093a0b6c0028227076211cc0b9809306421b8cba99542804308ac25182f3093a001408f818b029e033401c8021244e10dc2458a15137503361fa844080435abcb8985452af100466c082bf04d1001609c8005004247a2002c13900425ae4008800500c60fd40068489019a0f942ec874d0aa600e439785ef0339033600680cd02124de4232845708c6079a084c0050916122400880210b7e016c10681092c06120427183948213004401085bf1a0a33e45d589d7153d0336002848b091200440108385123219b42ab80711d65) (ReplayFast.packedGroup 6 0x44a42d0913d07ea0f6c2588ba2805b11940258029005a23f48078f9f0f32062c08c8457226100b6029841307ea012c01480791efe3e5c7b88fa30f32023412d825d0406092c371818b1ef63e349c9868308ae3e74258851905ca15847c1802d013647c203cc05308260fd4025802900f2115c0218d570f5e1e1c2b487ad111a1e9c3b584d7048a44d470885a104960f6c12086e30662145c28883d921ae12cc838875d0c1217a41858a0904ba4224858811305264cfa03cc05308260fd425e90050dc6168422b900d195212c4421882910b60f6c2738079032d09161228f96857341342539425227d0a1e1438c3884fb3eb4812915502324522108c683272503a6074805f07660b0402982b904fa0ae416080bb0316014c04983b3239e00e4108895f285a3dfc0ab8aa885730b0402982b885830ecc1fa837b05824252161d03521462ab485442c186f60fd41d9827c857f0ecc15c836d01760fd413ec03927ce3dc472f8ffd04fa405215cc3b30fed0abe045812c852f0a4ca34428f80421302145d2fb25ee12ba0cac54103290a1e5398c35134a308203bd789102601dc0529590850b29342e58a4884eb05bc2e5805a83733864536416f83722cac0b7849d1a0906e60dc814f02de341424d93a283732a940f7816f1a0a016c0dc8ca30e8a2dd429541b982de34140dc849b1a1506e6552805b19461d14b2a827504f6303c552805b194620dc3ff87df109e1d14035806d13de27b40dc85f92a020394073958926b6316c3da8cf684f7027c0618d1884eb016c2c1857d154a328c41b87ff115a1f7c0358c0f03725e0467985f701aa09d462d8661120e0ae49a996672bb6533a13ac2e92f524cd20dcc12f026a04dc62d8cf70cf65a1a0b7cca324b209ec13a84fd1cf2303c8c384810372491a085c79b02de042c1a8427b894609d65528d0b2b3a21c440281b52346328a139c1f106ba1ffc3c689c326d509c617181372cde4d6c8cb802a84cb1954157424383fa455a11fce4d1cc63ae42648ec4842b118c2f641b1864a06c20f4c07f0b564964a9a8aaa8213560ca6b40b5821202d20cac1950dc637da0eac0bb142a00cc9c9847f2bdd070671f9143049a399a0d8c1d920b9035e17181f115ea035c47d8a9a81af0b8c0f88af510061e6c3ff884f2a6a035c67981b125aa2e9419980a5038207140cd80ff03aa17f432a8cdd10be121423595cb19d50706a9a80d719e606c496a8ba50e8a27420d8c4f919d9035e06b953513b227543a284f913a233b45d281fd0261035e19a85cb2a6a27644ea82e303e22bd440088950ffa22743a281c707ce58f49ec85830c5a3f3c48087a701ae4ef49294131866a172c17181f115ea200444a87fd113a200c3bd8745069e0f9c06d963d26d64f642c1857f0146027c2f286650c5a17e409887a0825b001424d80fb001a0254b40408b803647a431f8004803703ec014855508ca04b40d8808b003506c624d8004825b571c6c39123000a00340fe812d03624cd449a408b893a001200dd6b90bba0fd40e084330aaa361cae381b308ca052c01491e90036022c2408dbd048601c4739408b801a16fc0f48ea90116294a0f4c0fb001a3514246401bad7217741fa81c1086615546c395c70366052c8f4800d15be0b2c754801b030106ce2bc95eb04d105ae04980fb0aa6571c7a880050bba1054b5c800d0d5e1214b5a8e91012a425a07cc32501f212020b3c325053a0c749869246829700a41074111803a5e9c84c91e881f307f44b592fd0365029e7ef96231f11024e24c800481133f847a7808907fe44b203fc07f151203e496a82eb0296024c428877902223254038823e812701fc24c80f90126329c0a580a7195e4d6c21c81670f66053c915838b195a2a2464a8271096a329462080d50bee5e94a1e933482cf01fcac780f882970ef403f40f9814e32bc65887350126329c03f84fd151232b407c82eb117e0ef40888c952d8a161c0388273194a1a8414382db081208741c5858b2ae5044624c807e81f32a240c580f8814f126c03f4093890a01fe053804d809a01fc657404d8b56059c653813719562a240498cad0e8607dc283886b0ef2219441a88690fbe213c3c683b30cfe4dcc0268c41179e1f849a594ed1436015425f881b00da03949b082972495013610e804d151232ac2d58167194e4c4421c8cad0e8607dc2838869109e4dcc1c589ab194a5e943689550809b16ac5448cab03ee044466c836d009a0d0203fc49f01250136544804d0296076403f803c82972a24026809f06da16ac036806b195632b43a181f7134e26a46579539053621a42bf8583115a059c6539311295a286c8cb814b0b8626aa0b3c487012501361b68a890b5601b40358cab195a1d0c04981f7009a32bc0038dc50536071c061947b090e052e2d58cab012632bca9c8869109e0ecc4d389a92456329c3e193b3262101366558cad0e862a240fb8507000e21c40e2804c82232a2417580f98176029410740a78942024e5448c950126029c03884a30b55029e049820b000a336475a409381262a246558c95195e5674435889503ee32b4538814b05b63294999838b014e083c14680bb142a044465340a7813a029442982ea81272a246558c95195e5674435877910d2213c39f81f70b5601c41a08bff1b920b6c5e780c1194a5dd42fb93f72455)) (q (ReplayFast.packedGroup 6 0x2594002809d01465b948098289059a0b9c61181df0ede0154138410f820a30c42e68c1506f630c42e58c350b9a171c08283b314da0444087862b0c9211cc39e803d24c2346406280c7183a4cccb7280390716308c4558908821f041408781119862172c61a85cd182a001404e81b900221082087ca6d186200f441b87ff021e17ec06e822b000a15642e58c350b9a30542e381050766498468c80c1018a031c60e84332e625b942fb803907c21a7c6118909198e11ca087cc310b9630d401e810f03f211ca087cc3114da5b8441b410581ba04146188a6d007a0b149304105981203746188a6d00e22ba417782f717c211cc01e80210cc21cf42c381f5106e2dc491e811d021e1ffc40187fb0e2a178c2a087df0f361f9c83a89d103722f7c11381c5038e23440cd81c929d903765368c31007a01f457480dd08e65a242508c0881bb01f42518ae880fb29b4618803d029e01f49ce88370ffe1f7c3a2827b17c204d406e810500d601b44b285f909ee03d69a995892caa15845e5407d81ba29b407a8a6d03de00f41a78c31022220dc4019775184604dc0e687451a320374082806b12c6259403e85f88223087406e814f2b4e166411640f5818e03d206ec03d18621d1453681ef029e3024a9a807108e6082c61a928f243a2dc43ff88030f1a1dec06e80d9038e02742c9815b273a03fc33884532a35041601e8c3114da07bc0a78e832b4e04143bc880124ce0c940ec88e9186904160a78e83273a29b40f78be501eb064460e40e380224b82067c49d146902fea1d80551ed500961fa80ce802f48449498143241d00563a58017002a217c4b581d103a6009405a8423017e0054242849910be02d42118419011e00944b581cf0e96116437987b301c615c484583e10d8d038e3a58025002a217c05a841912d6073c22c87b30c8219440a192d5002e1294a3688f4817f19ac37f40b5804a00549b6896b002e1d2c96a80190dea02d42fb8784816b0d1437a85d50ba6006400681d1039e0ca499985f70ae21ac40958e28804b00544b581cf002e1d2c24c8485016a006405f86cb23fe1c0c0129332817f16cc00c40b5802a121424c885f0e96106421188dd0e0a4bdc04785b31a2d005600a92d5016a02fc067c0bb116d02fe00a80170e964b5410a40b5802e25ac0f281ff0b5601fc24d8499090a102405f87ff016a345466f9535154d02fea068af51a4502d64568c17180625042394015856a1d2c00b800d0a16074c00c80b50c92076400a8435034e147c05f40b58e96005c006850b03a6006405a8153045902fe8d38432816b1534b95401780a2121405f92d501763c0424c80bf016a50f424d92d501761d2c28581d3093a1b6432a96a9296e1bfc3dd86c52632005c00f8027041e0eac22a8e05019e255420e80a50d6d033ea498b79221a512c0c0964b019d02fe42f8419084625ac0e980e3017e03d4321865310c103d6a5b8dd0817f217c20c84230e964b5402f92d301c6195405f40e38e9647cc19f828a817f52dc90786ff055a3fc490c40b58e960144b0b40a199ae1d0c58c836d143501e66df8afd18e9014e02884228023038c05e801100a6470c94880bf031e023c9ff91c501724bbc05a4053817e02cc1d980790456014a03cc0bd252206740c780bf035a0a0c0598011035606941e580a102c64cac03c40e3817e02f400880e3011e116455e40e3817e02cc0c2801d0506041405e80110e121bcc37c81ad035606941e585710142387c0b140bf830a3c0405ec18d23e500467fb8011030a214c1b68efc802300442cb80bf020a02f492786f323e63fdc07140bf850606142ac4011a6660e7c05f80bd078e004205ec08f0bee4ccc1cf96e500461924082924f23e63fdc47880bd01c61be411c954681c706140f58fc6817b0d0c3a982a68023063c06a811703a217dc999839f017e02f407180110321038e0e881d701aa17dcbb38e0f2f524a4205ec5f726660e7c0c287a90e3e035408b80bf011e008c05a80b90d0617840718696816b02cc92791f305064b540c28707296e483c192803303b600f47e6925f1e42584c7044079830a483c1d981dd04c20b6443c8053811e02e41fa8283016a0db484a4051800a1264025c04b035e118c00d404b801a0014025805300a201e408885dd1d220fd484a8ad7012a2794240407980a20034002804b2666014c0ec874b00f23a4400e854d0e224474689811b02463fc4365923680f307640c2800d012a425c84a8b8507ea0fb46884053817a0146029805100f2012c07d81d9030a003400284fd0dde0c0484b407981ea195403c40f5ad7201e42a98d872246571c0d98691086501e6025805300a2003400282b101de0dbc3fb822d071e123c04a405389d20012028c051035e15544968d872d72571c21981b280a3012c0298079030a10cc02880f480f307641334053819a1772025c005093200149d48053001a01e437e84630bba012c1fa9663212901e60298119035e061403c811307ea37a4112411380a604640d780790072003408941198bba0fd4029800d003600e403c8113a7ce012c7ef4079801a012cb314053800a126c8ed81828097001424d8485093a476c0308e910b51010e01c802988c600a2016cbbd202500a6232802d1f4a00a48a190150086012c9e087a70f5e1dac3c38569005a00a48a180530826) (q (ReplayFast.packedGroup 6 0xf5c8b895bb288a219c0e380c3018a000c38b85e70bca1f2441880eb081e103429e8113079a306423c4087807a02061fa820c807b00f45268015010100f65248a3b007a021c5228a3302e64a2a043ca490102021c6168a410bd200f45198015149a0ce41428a3b038659ea043c081002a0a14526803d146616ac05d85dd015e09b2040ca47007a28cc524808108ba2932040c017000a00f45198a490caa1c1c51d832524d6200c4368a49148e1d0c01e8a331902141a01ec017149200f451d8081149a0a1419a80870d661ae435d8a4514724b2c19e8a410fa204a4b9e8a46810f28ec0408a4d066a0a1401e8a49010e291c53587d1092e290426792731489021e067849b05b6021c5208a49149628dcbba8a432d8a126451e40cf9492021c52085e9147602045268335050a4a82043c1fd02521264242891b0b65020632a818e807b020401e80150bba293452485ab0b9a28ec19a81292e7a43942698a44810300f400a8a4d067a28e435d8a3b069e0c94524873703fa16ac2e681290936292cb84808109a62914242817d07f6290c50a865f12da178c2f48a410932035451e81e30b0e053430083e7266a223c0dd927c8103126c5258015149a292419588c1112a53dc24c8587147900f62d58a4701020d0c01e8a4c8103001404096a9149902062d58a47007b0af451d4017802e00f203ec1f506ba1ffc456884f0f1a04dc94696ed037a4d6c015805700da15fc1cc871b22f5005e00b8499002e01f424d847280fb005c24e808700fa043c60280c7019e17a44ab895901ba19fc3a281f5069e5204572883711ce04746af967514421ffc40187fb00da01ac2c1857f0b82213c3fc9285010209c49c887670d6a1974439410f819e0374087808681bb01f404380cf002e00540b78c212a6a5b145778491185101f600b801501ba021c0b7953500fa2bba06ec0cf010e0374087c58717bd037600b849d010e033c00b801501f603749418c03185a301c42b805d2ed9041604e841e81bb03745b48335002e00542fb8b5517d21aec00b81fd15ca19fca40895712b2033c3a280872d9a1fec3f3801501f60d1c098909b044e234206ec01716d207f4572867f2902255c4ac80cf0e8a021c19a96cd0ffa22743e4880303ea0d3c00a82fb01aa22245aa812f17be09ecb3d93d90b0615fc2f2862d0f4609cc01586650221033e043805b019e01f4575807101ba213400b8015066a30e206ec485002d021e04380cf8936005a043c017019e11cc537808714ca161cb2a803c810f126400b407d893a005e00b80dd00fa00f404384f908e607641ad8c38810f00f403e8017010e19e45b9408780fa2bac00b84a303f6047c01e976114fe496203ec07d01ba04140ec8017007a496492f8333023501f606e810503b211cc0438017023201f45608119002e021c03e8007018a043c0a785cd0b8e2424043801700fa010c1074119821e1284532410f802e1d0c0878119149e5c14438880529f200f208cc10f002e04140c68a6101be00f2087c01701ba04140ec84730b0e0014b71862b0e0d0416043810f002e037453987f1020a04645aa828f16aa29cc3a18aef258201f6127807c8233043c53980870fe204142e685c7002e00141d9837b0232108c99c8039013a0dc4404897512e629ccb74800710d6030c062877911b20364070803b0ea1046604387f1021e29cc00b80051842046404e82948233043c53980c7000e005a043c0870942005c087811914e607dc4d58c211b0a1c5c57780872dca30a409b855c8233037400287070c564bec00b81d908e6046401e84f924b228d4a8c8a5e8233076423981f72b3a361443488710e2e22b440296ff05b60764239803d05be53e408c811b86da2b3208cd51909822d8a043c0dd002e001404381d90e0e11cc315811914ca07dcace8d8510d21c5c45681b52dfd04660ec84730b0e180444c886d127600f2043c1190236043c0b780170e860374539808705b600844c28aee8237043c53981051835021e53984c115de4b0416780868233001489d411780225a6a009c7430a0a51148fe80a922e221a4432886710e21c5c38a85e90bce1794add87e710aa1f2441881c5038e030c0628003081a103c1b183bb0a7a03ac08984b907ba4f74417917702221e8413786bf00261852089c9cb25fe0f72075c203040e0952009c53d07760d8c08987b102224ef412a820705fa004c08b83dd10561dac446880903962ac40754117897210f444f81ca822720bc45383dd039612e2088c7c50f6208cc9de8254821f172c06e800521ba0cd401e4105802e07dc002810516ee172c0878b6d0bfe0174301410f820a2ddc08785cb01ba00149368b65065e4372087c10516ee172c00b81f716de41749a64105802e02949598105185e253401e4105a4e6005c95980a5050d0376192801700fb497c01e4017820a037461a80a305b601f4574800503f2584c10e8016820b037461a80a305b601f4574800503b2584c97d951881bb028c16d807d15d229b401e81f518621d145ef83350b964874b3d87fd0e2a22743758689094611ca051c0dd186229b4113810f007a07d441b96750ffa17a43e48c1d2aa208bc1c68b710146095c19a8327186a06345f540a3986229b401e81f5021e59d42f48c1d106e1ffc42785e50bce48f43a2827b01ba089c08283b312c6) (ReplayFast.packedGroup 6 0x1242de85592bc100c605980b10061013e02f92d304b6088410e82630452089c0068029009e001400a912318a60d22027c049236a1564024830d0b7a5782024c2ad002d0036024825b011e025c0068005002a10544968a250e4e0174131821f009e02e427286db00ce0f2c05a40b983fa1ab204bc049012e104c05c8038821f128402540b9811e096c7bf8049012e104c114966907ea023c02380b904b61cbcabc8001a316204c3c485d702ae000448440b9844e096c82a408f84b602e4002808e8173126400a8049021e0f8c05c80fb043e1b3a087c04904b6043c2bc80b5011f3c04384808f1b2902d600280b5082a24b45128e910259043e04980b984b6017c780409784b63c02024c0eb04b6012405d8f008093098c113810f003a5bac0248227021e007412d8097011e4ffc9c9821d027202e4392871d0de651dc3ad86d50cae0d1a05cc01d027202e437c845911722af424e93fd086902e630c86630d320aaa04bc227021e03ac12d885300ea119c1814049844e03ac12d8e531dbe3f1c04780b90176012404b8157098201d2087c227021e08a404780b9009202ec9ff825b00ba06ac131821d2dd6028c38e80172db60ab49d3863b29d250ba087c25b1e0203ae00280150bb9028e0bf801680eb004c2d5405d8562005a025c04b00ba2d4401e8b5703ee01d45af936710e220144748b1680eb012c02e8b5100ea2b6c05180cf8686005a051c04b00ba2d4403a8adb06da2d5c0ec8b5d2d4a2c5a040d6a9002d01d65ab803d014a253458b405d80962d5c00985ab007a2c5c3a3805d15b6029419996cd10061dec9b08b3f24da037c583405d962e012c5ab805d15ee2d7a02ec03d110e2d5a025cb17002616ac03a8c2d090a00f40fa801516be487440187f9066a1cec59f80c70932016caa78427009601749534075802a2d7c01e8b5100ea2b6c24c81fd00b62b1c58b921d066a1ffc3fd884f0fce48d4242871f0e422d2400b812912362c1c2d99299167e08bc9578ff115f501d600a8b5f007a0294bb68b1680d30a7cbc94013802601a45af807516ae020426d8adb031a2c1c06f8b168103004c0348b5f00ea2d5c040836d1ace2c5a040c01300ea2d5c56d89bf162d01a601e801300ea2d5c0fb80a90dca13642e7806910ce031c4188629167d01d601e801301520fd400a85dd16be173c03a82b715b501d60fe801309362d7400a8b5f0b9e00f40548ac7162e487419a93410ffe200c3fe8b510fbe1dec3e4817d263e095c59f822f0bee0354aa89335090a078c1098c692c9e589c57d40638e6e137c19c89d31132230c9324013807a0204009806300ea063405181fd002e04a448d4079ad9a23a441b832505b601e424a8ba081471cf42e6803d015229ac58a8b5b243a2f7c72b833526821ffc4018b4f109e1dec9b780d90872111c1248471168d01d6031873d0b9a00f40548013014600541b68929125629ac58a8b0504f6498441b9675247a346419380030ff6161c2c180c500ea140c3f3876d0d7e3f3a051c063007a004c1fa85dd2a92028c0678b0515fe2f7c2c384991601033e009806307ea1774aa480a30e7a173401e80a90d76033c494892b14d62c542ff92f9243a2f7c72b93412cf6231406188030afe161c2c193c50bca18b4419840b10ea20a41ee40cf80c60fd42ee95490b9a00f405480cf043a03ac16d931b09320b2ca71820f0b0e44fca77955a81d70fd42ee95490b9a00f405480dd841e437401990b6819f018c1fa85dd2a92028c35d85cd007a02a424c80cf01ba1cf42e6803d015224545858917036e2f7c72b967b24c218942bf8583277a1794316935881bb00f42c3859b29ee121458894db1125033e39e867f007a2b8404a85870b3653dc487891115e2224c44c888f11221984456877b115e1f2434580d90bce179412c862f0c5a4d64bb140a38e7a19fc2e6803d16362c240fa92db2d9a59ec3fd87150bc61f9c468821d044e01e485b40638026018c06780dd16b60db41a180a281bb004c067849b010d033e01e801300c60c942e680a90e6e03745ac8b1903ea4be490e8bdf1cae59ec0e387ff100614fc38b884f0ef6121406c8b4b0006033a06ec49b0e6e00f40098063064a17340548a6b162a59ec97c921d17be395c38b81c70ffe200c29f884f0ef603642448003168e033e464847680c7005c0098063010e076424d8b5a810f2d8400a8b5880c71734009803d00c62d6458c81f5066a4d041ac8b5280c70fd436c85dd0b9a4374009833509362c52009c03d0152033c043806301ba00f42e693131686045c59d84cd002503762e6803d262607dc58f8b0f057a2d0c1b6814514e22d02067c5cd09fa001426c913a80c71734043818b07ea033c2fb84fd000a00f4107843326665c6c14180b9007201242278fa32dd221ac23d889500c618041838520819f021c01e81f7019e03745a6836d01d605145908a71169503ae49085cd007a4c4c04381f70e860ecc08b8b45099a52cc1eb91712b7651144328867038a030c06280030e2a179c2f28855106212ec25c840f0a7a044a06ec2bd1621033e2e6803d07ea0374067884b13bd037627e800503ee083c2199333142a0a0c1c5938b071e3ad401c828d227e413480983bb0a65033e01e80870766033c26c843300225bcc01e81f7051a127c5b040cf8b9a4c4c0fb87430a0a)))) (q (q (ReplayFast.packedGroup 6 0x4ec693806f10a600a4aad845f026644fa040c2f3002d01961928041002e0bcc00086472a3901060028065010201040458071152a025619a8aca81172c6419a8b6080830144020800500ca0dac040808b21b9020602080510101021e66b85cb19b501be0288d271d6901960208e8900b301442f54041808201640008e691d36390c3dc881100a253540288eb50052017c01c8eb12d0a502a02cc005064a01041b5933300b22a5401e8ab703e2499c2f488032cf621b4045893b002a2b1202cc07116325b2c5a0404180de0254032805900820dac11582db064a00140518071163207d41aa87fd113a021c92c8b58810f014400084fd002a021c0458096814701440008a95007a07c41aa88030ffa21b444e893b158a00540458acb012f4f6431582b880cb010403782db064a0014032809700e22a54a918ac4812f2c64a918b5880cb0014192838b00de0b6c020836b002a022c1158051000201940388b1903ea48f41dd803901de118c15c4065952a00f455d81f106aa04dc3ff92a1109e4c2202cc29f01e231ea020c06f05b60e2c002804106de01642428a6b077e208c410880510d634fc66b8a952dd2334a02cc02900a2115c256801508c611940e0817922b208fc14984b700b239947178e41032a395202cc051116209341988e2c8083025412e806f00b201040eb81d100ca005c15082e91c6101062568015012a097412f806f045600140209319012e1c7c98e821b014635040bc40a3853e0ba430f8146812f005414b80512cd2000416c96a72af239ec9cb829f2d5e5c4c9bf93811aad016604a825d04be01bc23d847f08fa121402c884118f211acb53844328c9016612f80010e9e31e402c4041802a08d40208090812b01bc1158005012701446a585d71e020eec021408b8b9634340388aca80df022c000822d06225d4400f80010c8e01440378e83216e0dac2e5805f014e42e2037c001045a5d442be8647000a01445708a3700de01c42eb94b927d6555a045c001045a5d4400f83110afa00140288077146e01bc03894d480ef0144938401f8002558c03095ef003e5124111406f946e3574570832500a2000458c807503ea0f9cb658d0d0ab60cfc632955080cf0144780404f841e049402891f3083d006e31d8048801b014496b4005800a00540b7805b001a15f424d801b154501060fe8348801b00041168005002a09d40288001045600347638e6b1cca14fc037400d801a2a8c002801502de09d402d8051000232840db83350706200444a94f7209a0b9c00c400d89360016002800d007f0bd400b400d800a00340a2827503160144000802f003a00fc024805d002e0cf4020804f1d0640d47c490bf00aa13246ab90bb0f4e15ec9d3404f801a00140a28275005e00740289143001a062c002814504ea00bc01f8051008215f40278e4f278a132474b84571d79013e2a4805100025d8c3d387d7009e3df40ab84f52791013e02d80552cc21dbc10b821905ba158c48e8c9c808301440008e651f863f8c7bc805502ae562a01fc129002d00be000822c80331584a4b400d800a0144000800d045a0bd40d88c2500a200040ec90db1d1209d47f6853320750036028857d003a08ac43e827502de120408a805b00a244ec8a183e70dba32740f68b92800b016c0008d0315460064002800d175e56541a584db0d92339c91d802f045a15f4ba887ed19e2265c936823a805f0b6c92c8ca0801b003400cc16f00322a8c02d857d00372f7c6504019800208b416d816f1a0656a4650400d831a3222002cd03194206d46b34001800a126400280150032096c006862b00020aba00cc25b007d003612d80011e02089c00d800d029610cc017801d012615e47488227003600bc0068433012615e400c800100823b9c00280150bba052c0008ee5003a3bc429e809300b605bc39b83f50b7e119c62585c524f238ba020c01d000a00542a985d90b3a17740a5800d0be20fd412d800104064f9c79c8f312ce614fc2af8f2501ee0a9478685c510de1e9c3d284590c263cd2017c00d000a00542ee843307ea089c00d814b04b60004779804100ce3d1401791e903420ed49f3402f87664f9a00dc001003600bc12d804e805f096c00d8077000a005407d8001001a08a404582a5053a154c2348f510ec6571c2198579005e491c82886af0129022e03b8005002a03ec0008fe5012e022c04a40978936001203bc4990009013e233842c8037096c4f48093012e01dc12d801b0c3a001400a8001001a126c242849d009e154cb5c833b2b8e46e46ea867c809f00040068421009d025e00d8005002a00047d2825b085a3f9402085dd23d224cc1fa81a11826204c3c487b1283e0004638859f1ccd006e00280150002118c00d825b085901de00b825b012e012400e8005002a000403b85dd2d721af203bc001001a46ccb34800106fe419c49c830300ee3bfa04bc4630091013e1818074800b096c002803f9e020006028825b04c2089c01f8029009e0074006809701764e4c0008ddd28ad0006b34805f008e07546f890550072257c0008f7e812f00a40068418807f096c0278029012e00740028015007e05ac04983c51ea203e40b383f6812f096c384404f844e013c047c05f00b9013e1148227001a098c10f821d2dd6088412d804f035a4e4c02480f301461c74014803101d6) (q (ReplayFast.packedGroup 6 0x161402880651fae0224848824d1e1d022626b95a102b23c440528a9280cb00b4002858700960c9407280650fb61f543b487870a261eb408693b5064601c40268a7c80cb183c01680050b0e012c2c283250cfe0144a6f94fb05f647cc032818b06921b6400a8639095a227c453846d0fae20fc3d89389009a4ed4730406581ca08242c28581021a21143c087d7009a39947308e630a323972026c58700e250ec3ee8a92807f0094017846300ce014429b8065002e0bcc14f9159007e039422b809729be53ec17d91f3011201340c5827d035237dc42294a2809b00141928051038629d41a48015083e013204bc0e50fb61da43c387ad021a4ed4176406580a252a48134025804a0192048c02d00a201846f84081886e51ba03ec47f1d21016e02883ee809f083c1418538805b001433f827f00b6014404d802d012e2a1c0db829b009e44fa016c091000a19fc13f805b0e7a00b413a85cd002a488c03e925919da2a7c0db9269106d01f600a805b00a22a1c64b8c9d1ab6031c1e68105000d00b6002867f04fe024404d805b00a200b427e801502de02045438c97036e17fc85b809d00fa3c02040c015010205bc02d8335254102060b7805b000a01442f490b7192e035c19a80810595026e2be8097000a08ac2be805b00a2026a048c0050cfe09fc02d8051012215f4115809701372a1c0db829b216e013e0278c9c812f001402d96e124b2595441b803d093a2a7a048c0012aa2001433f827f012e4964048409788660004aa88025064a001433f827f00b62a1c0db809709fa0a6c01682750b9a02f4911893724e603b464d409780025544002867f04fe014464e807d002a09d485b409180fa5ea2016c57d0002025c0169551004a01f4192822f00b6001433f925f150e06dcb7488670f92095c6f380cf02de2fc49a682f3067a326c8f98884805b016c002857f0e7a19fc0288001005a3ad482680bf287601540a787b9095a20543b8846d073601cc3c98090812f001433f827f00a242da048c0d7192d01f600b80050cfe09fc02d873d004a0c9411782f305d201f464e8a9f14d62c9462a83570fba29d411e8135215e1ffc3fd853b0bf201b4a1d87df0fce1ee43db95890f0e22343b480e52cce53ec972810c80fb009414f82a105d20bcc002867f04fe0c9412f822f0002005413a816f00fa0d2404882570f9e1f1c3e6877b0fce20040908a8718ee06dc35d88d101b502460fe954d000a19fc13f8025064a08bc04e83fb01222c2c5438c3f18ee326c0db813525321fac3f7878d027e057a048c3fb03fa005413a800500b61cf40128325045e014400083570ffa1f2412984851c7a05dc11d852d08aa0ae4458407d802a09d4192833d03860244242807c812305bc13a805b000a2a1c5c98de70f3a17fc0318c97011749cc03f407d800a016c39e867f06ae1ffc3fe8801100a1f2444a80d300fa23ac01e8a7702ba485203ec00500b61cf41c696ef15a601f45d34025804a01be040802e809f005413a404193ea0672012c00d005e01040278237005200bc12f80050cfe014400082f9004a12b4ab587330116541429a85f3007201bc9e290111cbe404c047c2791f7501be002867f095a00a401782db00a201bc23d8dbb12be10640f4408b80be0c5418c8265016d0096027805f002a00a412180bb019a0092037c0510211009613a805109020094874404f80520234017809d05b6097c02891f3047614940378015090a013c20c8275248e0372037c0050cfe00bc03782f90052017c9c28a6b000a19fc017806f05f2023411d85b90a5a00a416d825f0c5619543a784af028e196ca078e9108c101be017804185d2005a002c00509360102002c0050946010201fc05102e9004e02894d4800b01040098005007e01bc3b980510bad01be028825f0bad00fe0028013045601042ca858f003a00fc02889390d561a7412f83f101920faca65808b2f2e0d22002c0410002001417a822c800b000411680050126010401f825f00de532c706406f808200fc12f814900a21d240f34013802e00fc192804100a2000417a822d0c8e01bc78090550136078402f80391efe055c009804b075e1cbca8a406f80820bd4000822d04be191c2c7859500de00fc18487610117068c2dc86951c1501be12e800100820bd4323822d007e0c94002805100924fac0378723034611948f98349088610842378ed12ab501be02082f50002097c3b0822c80bb294492f8a56809f5ad4748403f801a000401f8647011d00fe01f804180a20004020806f009e019412e864700ba55fc96b406580a21c22027c06f00ca0104028800101162f24323804f296e09a2027c06f0082019404580010c8e012411697832ea2097c18494b904761a041a1804e8117017c000822d2ea2019c12e91fb1b6501be040804080cb0104040800101160194323846500b90196045806f00ca01041a4845726de127446f80a3012d022e045806f008200140288001005e0074ba88091069a0d2486480a70612554413480391e0202ec06583f529ba0e22053c70d06990246028805d00be059476f825d0122078c11d81872d220aa400b40a3a4be335c54a924d173d025e0cc8bd2811701040b0806f00a2022c014846310b9022e0378041028204f400280510002191caf7805d1ad2596a037c041000a014490081d703ba) (ReplayFast.packedGroup 6 0x21ac3bc8743029e0014028802f006f37146ad8903013a0f3494a807e805f001424382e105b600ac00f96e910d2213c017935b188a0644659402f800a121c16d802b003e5ba44358895029e29ac1d98001005a32cc09b865f2e2a0e2c40d822d000a00042be83c929ee543c074897727ea3eea016c00505b6012a00fc02b029e0014000802d19ae1cfc01b82db2bae2c8cab1959d198621ac9888779087200bc024801e805f00140008dc512060274052807f173a0decb17802f122500de0028487005a335c39f89c5139200ac0a78a6b198604dc01b807f015256741a0947b262251f46e2817110d201b403580e70186213c3aa882526e500de0a78a6b000a0dec3c780ff003500b692c800105b6519c171959324be037c1929443192100ae002802b15862a4c24f84f9159100ae016802b000900b60278037029e0014029849f15ee00b2029c005093e013c92f84f90129013e01b814f14d600140008a51093e013c16d8a372c420db42c58a97150a2a042e5934d0d7626ac547881f01162a2a027c005093e2a540278a8d11c223941d981f2809f121c00240378cf2053c535800507662394470849f090e2a5454681370cbe5c540f9838b0e865c144358895000a127c51b82db08ba2a5c54a8001002e52d4ab98a8b07aa05a2015c14f14d60ecc54888f70e8a127c2438ac515720b8c09b8b75037a59bc1fc802b00ae1ffc401803700e6213c45687f90eda4d6cb76860d0a760d92011c027022a00141d982db009e008c54883550e8a127c24387ff002e2b1455c878d115a0ba409b8df529925bb453d810329fa1f72027c14f0766334424f84871a9234ec6fa966f0cbe005c48282e90a760024485402385b6009c08a8025000a0ecc011849f090e005c174804f264634cc6948c63037a206c3ee404f829e26f44e08cb719a6330462380c70bd24bacb058353140e5c7cb838391072608643bb87750b8e170c3b287df0c0e1e8a011c0250002554421980990b7647cc027801701aa17dc00095510456001402882e92ada014c93986971992008c32282812a221b3c2a7838719a9014e02880bb00fe17340318f2d067e3352027c0012aa2001421991f305f608bc16d8027022a00941d983550e8a1ffc3fe80170bfa1f7c45687c905ea0ba4128825727ce121c633802b020604049e087a70fa6013c68f871318bd013e3088004804f0454012805d000a043c013800100a65544117825108660ecc027405d800a043c3a1924300c201d402e925f24e62c4a030c4a1000901763a1803d24be37145874053894200f458a932316790136002804b80020126aa881932f51009e3e787cd10da200493380272dd2128458a4027894200f2012c027000a12642508024805b294427c8a5a804f009c05480a505d60274002837b00a5009e0028499004e00b402e80ab007f0004116809d000a0ecc02892df051253f4166402d813a00141d98051000208ac1e383c9003a3a0cb4a8f17239e0b0c126966d2205009e0a7809d000a0ecc00082db045a16641e4848d004e5884adb8305005a02bc01f8bb700fe0b8c092403f80a200041c089390a1a3bfa016ca5b05c62942013c00505b600041168599091a16442cb809d00a227a40528acd083a56dc9054025807a0294010cad924be2b4200dd311003658d200fccb91a624a9469b400780d6055401b8cbb196e32cc4d6829b000e4c44146943701864eca00dc43909fd001600f8017000a0094115801d00be0ac2002c017003e001433f800100be00bc010822b2ea218d400f801b004202ec1fa80cb005200b44cb91f908890086016802104ba024a010c01f0036032c014802d00a2000401095511be253741344021803e006c3cc808d124e005c000822d05e602ec96980cb0052001433f802d0042009c25680151d82078c284931d1d21009e242820103c60c3c0c491fa804301f4217401b802e007c0148051067a006c1158033016202cc01093930b6a25bc0484021803e006c01980b30162005c149822b00be00a4016805104ba03440108df08037000400b801f003600bc19e805f0052001433f822d00925e0cba894b9004e07742a8866705ae1c7c91a4027835609a431d87212ac6353a00dc01f0356005c19e805f000a19fc179806f2f0600745df8bc90035008600f80012aa20184619847b01f9007e00b800d00ce001433f80212ea208ac028800104ba47ec013829908ca36cc03b801f286200fc0e8804b0846487a025d351057601a201fc0050cfe000422182d1007d007e010822b00ee001433f975108de007c221803f891a083a013c0050cfe0084ba8825f003a5e0c115802d00a20124aab823b004e0a4400f819f00a254cc107824d2ab500860128067002e00fc016800500ca161c0108025064a0144000802f2d5e5c4c3448e352cc60bcc1499579009639ec43780e50f4e50643eb804d29a90196010802d00a2020201fc29f2f5100be15086468043019c012802d000a19fc028802f007e0a4ca329469061251347ee8021002a107c277403f804a019c017803f002e00b4002858708c60b6c19282f305d20a7c025806500a207040388a93047a29f2032c45722b200b4002858500ca02247b8886f0f4e1eb43eb888d2cce025c12686e31dad025e02880012a3e393a044c0511f0a3da41268ece80cb00b400285870096))) (q (ReplayFast.packedGroup 6 0x241e383c9003a08ac99980e9239e0034005800f00a2000401c820f049a0b345568ffc801f00241e3822b01d2004a005c051239e00041e8800a801b0144479400b9f8639948019191155a3fe2004c0510012404c00480511d6a0004005846306de002402880ef0571002e005800900a20eccb348019001e00348828f6127ce02a4b304019801201441d993c51d2d00360289669001e50ec00687b9005e3cea007c05100024f1481f400da9fe00e2005c0090002006402883b3005259a400590db1d12432c81d80312875002e1d9800100a200640048029001608b401983f5001a4f9c81f400d80520004116805f008e0ecc02880190012002cb34800d278a4412006c03307ea014400f93e71d2d002eb34822d1fda40947e18ff91cca00cca1d83f513250026028800b001e00340218008801b59a42318f0a8013002c01c800b001e00ac0068001045a01441d983c308c64b7c02894d50ac208140288055287600243dc85130b861dc4107929b1ffa03bca1493d7006a0d847b8809f10e6465c9568a13201900ae0288001059a3b72007c3970016010a006c00b00860032005c019000200b4275800b21b609e47da400b89d600b4028966b000208b400c83b30016015413c800f04ba097c01b834d068e532c015817b1c1e3bc4159974d02d900de150829f0526409c7bb80451fb1003e01683b309420064000822d09d6002c13c805500a259ac6cb805f00663ddc1fa88a310121f5c10b82b3272e409c0228fd9052621e2005c0512cd600047e0803700be00cc7b283f511462024409860b0f1200f47d8800b05420a4c7e280451f65002e2d1809d1b3e00ec1a6834703160bec119800b001e02140419769020e07bc0a8888a807b017c7b282971f6601147e28e87054200aa01bc05100023b741c0802509e2062c40488130fa61e2401b829f05263d944318fb2806f097c12e82470002367c16d8347299651a417d817b046a383c7d982b3006e3d9403d80e51f8a09dc30984591f7900de22181270d0500c63dc802f90220dda016c001045a00641d98e891cbe0e5c01983f527cd00ae01980b30162069412f892704ba084470740198032014400d80292cd20004116832506ea00e402c805b008e00ac125808e80574134809801faaca50ea00dc3250019006600c83c7045603a41074019864a014404e92d680230014008801900a200b403f801b041e46cc05480ad079200fa00dc019005a01fc00880510052257a00cc0310032047c0028011086600540168075093e007a00cc03700a200ac10787f3000a0044219801500a2083c1d980010456456496f94d505ce0b3400480bf003219fc00d402b819e001401b809d002210cc00a800103b2007c0178745007a005c179802a807b00f46418b3c806f001400a836d06f212ac0fd9761101a584a018c00124b20b6c1bc802b002d00be08780048057191c416401f802201440a7802b00060db400d8d491a62031c510809d0152107c68e401b83e2053c1b68d3f10022254401877b0ffe22b43ef878d000600ac3a28007064a0c9c00b801b2dde323469986cb2b8a0a8c631401b849e036c063818d1919001e00f818d0056000c00383f90ffa1f243ff884f0e8a0014000802504e609ec00d806d00d65544026822f04ae09442e385c30406008c4a38bd32caa5b942bf8271178d00b602880e2803f007c0158003000e1d14002827304f601b4035801b022e00b4991809d019e0102016c3f90ff61f9c3ff87df109e1d140008a05140234cc6468d2b2caa467c94c857f0b0609ac11882711a525664631813501ea17e200dc02b000600949918bc10036005a00fc0012635006e0158003000e1d1401292a7038e17e407f932307f21ffc42780050bfa008c0268d331a1e121c32a8d292b964d7a003c745029e29ac00082db28ce0b8c4c6836d2ac652d45e98d3d1716323ca7c928f026e200c0ab810a800700ac0a780510002007c3a196e910e22014001925f127a13e4a7c832528ce001c1b692fb171e56345674007829e01e439440038056000c003820d00fd001e001802f005600140288007013a029431b8b96800f000c017802d0056007c3a1814f14d600140b881c728f603fc00396e5266649cc1e1801b032630acbd0401b853615f400d8b99197e1344bd040078e86053c0b881c728f65ba4435877900920362001c02f005a00ac00f8743029e29ac00280510006004408b8433196a32ec4d883410062107c04e8171038e001ca3d403180a201fc2e684cd2275000e015801f2dd221ac44a877910ce20c43e48743029e29ac00283b3000200dc0b880d90182000c018807f19b258e430085e30bce15f4134822f04ae095419292f1045a005c17488e3278a45b46264031803e1d0c015802d029e00dc0b881c728f603fcb74886b0ef2036400180c3018a1d3c00283b300a200041fa804b2aa2064c2fb84332dca4ccc31b838b07860e841cf80310072187cb3480e106be228c90588090ab21d4431589cd115626d2025c01f0e8600ac016814f02e2071ca3d96e910d61de406c802f000a01264d88007890e001a01bc02b000a014404e80a924c601fa017c02b003e5ba443587790e86053c0028051006d00b600f87430056053c5358005090e00bc662802d197637146e489ab014a055c04380a1173d00be015801f2dd2) (q (ReplayFast.packedGroup 1 0xafa001c49f094200240018325037e005a001c0150022000c01380208007004400a800300462f440038b9a80170024008801b004a083a004c0510766) (ReplayFast.packedGroup 0 0x2800109420024005802900be000c323822d078e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35889 : (runProg 6 (evenMask 217) (s35889,get4 s35889 0) p35889).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h40 h68 h82 h84 h86 h87 h88 h96 h104 h106 h108 h110 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u23 := (R u87 Z1129 87)
  have u24 := (R u88 Z1182 88)
  have u72 := (R u88 (R u87 (R u84 Z1214 84) 87) 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s35889 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,(R Z7262 u82 82),(R u1 Z3 1)⟩,⟨(R (R Z810 u72 72) u96 96),Z4633,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1934,(R (R Z5541 u26 26) u96 96),Z1934,Z1934⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6576 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z201 1),Z3794,Z7486,(R u1 Z201 1)⟩,⟨Z1268,(R (R Z4838 u72 72) u96 96),Z1268,Z1268⟩,⟨(R u108 Z2225 108),(R Z5661 u96 96),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3073,(R Z6817 u68 68),Z3073,Z3073⟩⟩,⟨⟨Z460,(R Z4042 u72 72),(R Z7755 u110 110),Z460⟩,⟨Z1468,Z4992,Z1468,Z1468⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5783 u120 120),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3225,Z6936,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z657 79),Z4440,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u106 Z1753 106),Z5125,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2655,Z6080,Z2655,Z2655⟩,⟨Z3412,Z7080,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3656,(R (R Z7288 u82 82) u110 110),(R u65 Z25 65)⟩,⟨(R u87 (R u84 Z950 84) 87),(R Z4700 u120 120),(R u87 (R u84 Z950 84) 87),(R u87 (R u84 Z950 84) 87)⟩,⟨(R Z1975 u110 110),(R Z5565 u26 26),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u113 Z2953 113),(R (R Z6647 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z256,Z3843,(R Z7648 u110 110),Z256⟩,⟨Z1327,(R (R Z4865 u72 72) u120 120),Z1327,Z1327⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5715 u96 96),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3108,(R Z6854 u68 68),Z3108,Z3108⟩⟩,⟨⟨Z499,Z4097,(R (R Z7797 u40 40) u104 104),Z499⟩,⟨(R Z1497 u95 95),Z5015,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2528 113),Z5813,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3250 127),Z6980,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z702,(R Z4514 u96 96),Z702,Z702⟩,⟨Z1798,(R Z5147 u96 96),Z1798,Z1798⟩,⟨(R u49 Z2706 49),(R Z6172 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3464,(R (R Z7155 u40 40) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3699,(R (R Z7363 u40 40) u104 104),(R u1 Z42 1)⟩,⟨(R u22 Z1083 22),(R Z4743 u72 72),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2105 u42 42),(R Z5599 u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z2997 106),(R (R Z6731 u68 68) u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z300,Z3877,Z7688,Z300⟩,⟨Z1370,(R Z4897 u72 72),Z1370,Z1370⟩,⟨Z2339,(R Z5739 u96 96),Z2339,Z2339⟩,⟨(R u63 Z3139 63),(R (R Z6878 u68 68) u110 110),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4160,(R (R Z7831 u40 40) u104 104),(R u79 Z545 79)⟩,⟨Z1536,Z5034,Z1536,Z1536⟩,⟨(R u49 Z2546 49),(R Z5863 u120 120),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3271 63),Z7003,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4539 u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5168,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2755,Z6264,Z2755,Z2755⟩,⟨Z3521,(R Z7185 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3749,Z7444,(R u65 Z127 65)⟩,⟨(R u88 (R u87 Z1161 87) 88),(R (R Z4814 u26 26) u72 72),(R u88 (R u87 Z1161 87) 88),(R u88 (R u87 Z1161 87) 88)⟩,⟨(R u106 Z2172 106),Z5623,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3025 63),(R (R Z6758 u68 68) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,(R (R Z4005 u72 72) u96 96),Z7721,Z406⟩,⟨Z1404,(R Z4966 u26 26),Z1404,Z1404⟩,⟨(R Z2369 u42 42),Z5756,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3189,(R Z6905 u82 82),Z3189,Z3189⟩⟩,⟨⟨(R u108 Z595 108),(R Z4404 u26 26),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5056,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),(R Z5972 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3326,Z7034,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z755 79),Z4576,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1900,(R Z5517 u26 26),Z1900,Z1900⟩,⟨(R (R Z2805 u86 86) u120 120),(R (R Z6468 u40 40) u104 104),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,⟨Z3578,(R (R Z7234 u82 82) u110 110),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3632,(R Z7270 u82 82),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4638 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1944,(R Z5547 u26 26),Z1944,Z1944⟩,⟨Z2912,(R (R Z6604 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z221 65),Z3813,(R (R Z7612 u40 40) u104 104),(R u65 Z221 65)⟩,⟨Z1282,(R (R Z4850 u72 72) u96 96),Z1282,Z1282⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5670,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3086,(R (R (R Z6832 u40 40) u68 68) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4052,(R (R Z7769 u40 40) u104 104),(R (R Z482 u26 26) u42 42)⟩,⟨Z1478,Z5001,Z1478,Z1478⟩,⟨(R u108 Z2499 108),(R Z5787 u120 120),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R Z3229 u110 110),Z6943,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z669,(R Z4458 u120 120),Z669,Z669⟩,⟨Z1761,Z5130,Z1761,Z1761⟩,⟨(R Z2670 u20 20),Z6128,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3420,(R (R Z7111 u40 40) u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,(R Z7292 u82 82),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4712 u120 120),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2001 u40 40),(R Z5576 u26 26),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2961,Z6668,Z2961,Z2961⟩⟩,⟨⟨(R u22 Z263 22),Z3854,Z7658,(R u22 Z263 22)⟩,⟨(R Z1336 u82 82),(R Z4871 u72 72),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u108 Z2287 108),(R Z5720 u96 96),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u108 Z3113 108),(R Z6860 u68 68),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u106 Z504 106),Z4105,(R (R Z7802 u40 40) u104 104),(R u106 Z504 106)⟩,⟨Z1503,Z5019,Z1503,Z1503⟩,⟨(R u113 Z2532 113),Z5824,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3255 127),(R (R Z6985 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z709,(R Z4519 u96 96),Z709,Z709⟩,⟨Z1812,Z5152,Z1812,Z1812⟩,⟨(R u49 Z2719 49),(R Z6196 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3489,Z7161,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3706,(R (R (R Z7379 u40 40) u104 104) u110 110),(R u65 Z66 65)⟩,⟨(R u22 Z1093 22),(R (R Z4748 u72 72) u120 120),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u106 Z2112 106),(R (R Z5605 u96 96) u120 120),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3003 106),(R Z6740 u68 68),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z315 15),Z3881,Z7694,(R u15 Z315 15)⟩,⟨Z1381,(R (R Z4901 u72 72) u120 120),Z1381,Z1381⟩,⟨(R Z2345 u110 110),(R Z5743 u96 96),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3153 127),(R Z6883 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4176,Z7840,(R u79 Z556 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5044 u120 120),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2550 49),(R Z5869 u120 120),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3291 127),Z7015,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4543 u96 96) u120 120),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u108 Z1858 108),Z5182,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2767,Z6292,Z2767,Z2767⟩,⟨Z3528,(R Z7191 u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3760,Z7452,(R Z139 u68 68)⟩,⟨(R (R u87 Z1181 87) u95 95),(R (R Z4818 u26 26) u72 72),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨(R u106 Z2182 106),(R Z5640 u120 120),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3037 63),(R (R (R Z6772 u40 40) u68 68) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4010 u72 72),Z7730,(R u1 Z426 1)⟩,⟨(R u84 Z1422 84),(R Z4975 u26 26),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2374 u42 42),Z5760,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3197,(R Z6909 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4412 u26 26) u120 120),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5105 u26 26),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),(R Z5992 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3335,(R Z7040 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z760 15),(R Z4580 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1911,(R Z5522 u26 26),Z1911,Z1911⟩,⟨(R u63 Z2814 63),Z6496,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3591,(R (R (R Z7241 u40 40) u82 82) u104 104),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3639,(R (R (R Z7275 u40 40) u82 82) u104 104),(R u1 Z15 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z4676,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1956,(R Z5551 u26 26),Z1956,Z1956⟩,⟨(R u49 Z2930 49),(R (R Z6629 u40 40) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3827,Z7621,(R u65 Z232 65)⟩,⟨Z1287,(R (R Z4855 u72 72) u96 96),Z1287,Z1287⟩,⟨(R u108 Z2275 108),(R Z5705 u120 120),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3095 u44 44),(R Z6839 u68 68),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z486,(R Z4079 u96 96),(R (R Z7779 u40 40) u104 104),Z486⟩,⟨Z1482,(R Z5006 u96 96),Z1482,Z1482⟩,⟨(R u49 Z2511 49),Z5795,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3235 63),(R Z6967 u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z684,Z4476,Z684,Z684⟩,⟨Z1782,Z5137,Z1782,Z1782⟩,⟨(R u84 Z2683 84),(R (R Z6143 u40 40) u104 104),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3439,(R (R Z7138 u40 40) u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,(R (R Z7325 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R u22 Z1032 22),Z4732,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R Z2024 u104 104),(R (R Z5581 u26 26) u120 120),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2986 u42 42),(R Z6716 u68 68),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z282,Z3863,(R (R Z7667 u40 40) u104 104),Z282⟩,⟨(R Z1340 u82 82),(R Z4875 u72 72),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2300,(R Z5724 u96 96),Z2300,Z2300⟩,⟨Z3119,(R (R (R (R Z6865 u40 40) u68 68) u104 104) u110 110),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z513 15),Z4116,(R (R (R Z7819 u40 40) u104 104) u110 110),(R u15 Z513 15)⟩,⟨Z1510,Z5024,Z1510,Z1510⟩,⟨(R u113 Z2536 113),(R Z5832 u120 120),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z6992,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R Z719 u110 110),(R Z4523 u96 96),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1817,Z5156,Z1817,Z1817⟩,⟨(R u113 Z2733 113),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3496,(R Z7173 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z88,Z3721,Z7423,Z88⟩,⟨(R (R u22 Z1097 22) u24 24),(R (R Z4757 u72 72) u96 96),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R u106 Z2119 106),Z5609,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u106 Z3008 106),(R (R Z6748 u68 68) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3885,(R (R Z7705 u40 40) u104 104),(R u87 (R u79 Z343 79) 87)⟩,⟨(R Z1388 u95 95),(R Z4910 u96 96),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2352,(R (R Z5747 u96 96) u120 120),Z2352,Z2352⟩,⟨(R u127 Z3164 127),Z6889,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z567,Z4188,(R Z7850 u110 110),Z567⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5048 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2570 113),(R Z5886 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3317,(R (R Z7020 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z743 79),(R Z4548 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1874,(R Z5187 u120 120),Z1874,Z1874⟩,⟨Z2774,(R (R Z6324 u40 40) u104 104),Z2774,Z2774⟩,⟨Z3534,(R Z7199 u82 82),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z159,Z3764,(R (R Z7468 u40 40) u104 104),Z159⟩,⟨(R Z1257 u26 26),(R (R Z4824 u26 26) u72 72),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2210 u44 44),Z5649,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3051 127),(R Z6784 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4028 u72 72),(R (R Z7734 u40 40) u104 104),(R u65 Z440 65)⟩,⟨(R u84 Z1429 84),(R Z4980 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5766,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3208,(R Z6914 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z622 15),(R Z4416 u26 26),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1733 u42 42),(R Z5111 u26 26),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2632 113),(R (R (R Z6003 u40 40) u68 68) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3357,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z764 15),Z4588,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1922,(R (R Z5532 u26 26) u96 96),Z1922,Z1922⟩,⟨(R u127 (R u87 Z2847 87) 127),Z6536,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,⟨Z3596,(R Z7249 u82 82),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R Z7280 u82 82),(R u65 Z21 65)⟩,⟨(R (R Z940 u20 20) u23 23),Z4688,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5557 u26 26),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u113 Z2943 113),(R (R (R Z6640 u40 40) u104 104) u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3831,(R Z7639 u110 110),(R u65 Z239 65)⟩,⟨Z1320,(R Z4859 u72 72),Z1320,Z1320⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5711 u96 96),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u108 Z3100 108),(R Z6848 u68 68),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u106 Z495 106),Z4084,Z7785,(R u106 Z495 106)⟩,⟨Z1493,(R Z5010 u96 96),Z1493,Z1493⟩,⟨(R u49 Z2524 49),(R Z5808 u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3244 63),Z6974,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z691,Z4498,Z691,Z691⟩,⟨Z1788,(R Z5142 u96 96),Z1788,Z1788⟩,⟨(R u84 Z2693 84),Z6159,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3455,Z7149,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,(R (R Z7346 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R u87 Z1065 87),(R Z4739 u72 72),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z2083,(R (R Z5585 u26 26) u120 120),Z2083,Z2083⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6725 u68 68),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3873,(R (R Z7672 u40 40) u104 104),(R (R Z296 u72 72) u86 86)⟩,⟨Z1364,(R Z4890 u72 72),Z1364,Z1364⟩,⟨Z2318,(R (R Z5729 u96 96) u120 120),Z2318,Z2318⟩,⟨(R u63 Z3127 63),(R (R Z6870 u68 68) u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4144,(R (R (R Z7827 u40 40) u104 104) u110 110),(R u15 Z531 15)⟩,⟨(R u22 Z1520 22),Z5028,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2542 49),Z5856,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3267 63),Z6998,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z723 u110 110),(R Z4532 u96 96),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1828,Z5161,Z1828,Z1828⟩,⟨(R u113 Z2744 113),(R Z6225 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3505,(R Z7179 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3742,Z7433,(R u1 Z100 1)⟩,⟨(R (R u22 Z1102 22) u24 24),(R (R Z4765 u72 72) u120 120),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5615,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3013,(R (R Z6754 u68 68) u82 82),Z3013,Z3013⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z3996 u26 26) u72 72),(R (R (R Z7714 u40 40) u104 104) u110 110),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1393 u95 95),Z4917,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2362,(R (R Z5751 u96 96) u120 120),Z2362,Z2362⟩,⟨Z3177,Z6898,Z3177,Z3177⟩⟩,⟨⟨Z582,(R Z4383 u26 26),Z582,Z582⟩,⟨Z1629,Z5052,Z1629,Z1629⟩,⟨(R Z2593 u82 82),(R Z5956 u68 68),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3322,Z7026,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z748 79),Z4559,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1894,(R Z5191 u120 120),Z1894,Z1894⟩,⟨(R (R Z2801 u86 86) u120 120),Z6428,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3559,(R Z7224 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z194,Z3771,(R (R Z7473 u40 40) u104 104),Z194⟩,⟨Z1262,(R Z4832 u72 72),Z1262,Z1262⟩,⟨Z2215,(R Z5654 u96 96),Z2215,Z2215⟩,⟨(R u127 Z3062 127),(R Z6791 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4034 u72 72),(R (R (R Z7750 u40 40) u104 104) u110 110),(R u65 Z450 65)⟩,⟨(R Z1443 u96 96),Z4987,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5779,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3216,(R (R Z6925 u40 40) u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z646 79),Z4424,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1737 u42 42),(R Z5116 u96 96),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2636 113),Z6052,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3395,(R Z7051 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z768 15),Z4616,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1930,(R (R Z5537 u26 26) u96 96),Z1930,Z1930⟩,⟨Z2860,Z6564,Z2860,Z2860⟩,⟨Z3613,(R Z7255 u82 82),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,(R Z7263 u82 82),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4634,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1941,(R Z5542 u26 26),Z1941,Z1941⟩,⟨(R (R Z2883 u24 24) u40 40),Z6580,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z206 1),Z3797,Z7487,(R u1 Z206 1)⟩,⟨Z1271,(R Z4839 u72 72),Z1271,Z1271⟩,⟨Z2241,(R Z5662 u96 96),Z2241,Z2241⟩,⟨Z3075,(R (R (R Z6822 u40 40) u68 68) u104 104),Z3075,Z3075⟩⟩,⟨⟨Z470,(R Z4044 u72 72),(R Z7763 u110 110),Z470⟩,⟨Z1469,Z4993,Z1469,Z1469⟩,⟨(R Z2477 u44 44),Z5784,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R Z3226 u110 110),Z6938,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z658 79),Z4448,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u106 Z1755 106),(R Z5127 u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2658,(R Z6104 u82 82),Z2658,Z2658⟩,⟨Z3413,(R (R Z7100 u40 40) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3660,(R (R Z7289 u82 82) u110 110),(R u65 Z26 65)⟩,⟨(R u84 Z951 84),Z4704,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5573 u26 26),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u113 Z2955 113),(R (R Z6648 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u22 Z259 22),Z3847,Z7650,(R u22 Z259 22)⟩,⟨Z1330,(R Z4866 u72 72),Z1330,Z1330⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5716 u96 96),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u108 Z3109 108),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u106 Z501 106),Z4098,(R (R (R Z7799 u40 40) u104 104) u110 110),(R u106 Z501 106)⟩,⟨(R Z1499 u95 95),Z5016,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2529 113),(R Z5814 u120 120),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3251 127),Z6981,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z703,(R Z4515 u96 96),Z703,Z703⟩,⟨Z1799,Z5148,Z1799,Z1799⟩,⟨(R u49 Z2707 49),(R Z6176 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3465,(R (R Z7156 u40 40) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3701,Z7369,(R u1 Z43 1)⟩,⟨(R u22 Z1084 22),(R Z4745 u72 72),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z2107 u42 42),(R Z5600 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2998,(R Z6733 u68 68),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z302 15),Z3878,Z7689,(R u15 Z302 15)⟩,⟨Z1371,(R (R Z4898 u72 72) u120 120),Z1371,Z1371⟩,⟨(R Z2342 u110 110),(R (R Z5740 u96 96) u120 120),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3140 63),(R (R Z6879 u68 68) u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4168,(R (R Z7832 u40 40) u104 104),(R u79 Z550 79)⟩,⟨Z1545,Z5035,Z1545,Z1545⟩,⟨(R u49 Z2547 49),Z5864,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3272 63),(R Z7005 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4540 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u108 Z1846 108),Z5171,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u22 Z2757 22),(R (R Z6265 u40 40) u104 104),(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3524,(R Z7186 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R (R Z7446 u40 40) u104 104),(R u65 Z128 65)⟩,⟨(R u88 (R u87 Z1162 87) 88),(R (R (R Z4815 u26 26) u72 72) u96 96),(R u88 (R u87 Z1162 87) 88),(R u88 (R u87 Z1162 87) 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5628,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3030 63),(R (R (R Z6760 u68 68) u82 82) u110 110),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4006 u72 72) u96 96),(R Z7727 u110 110),(R u1 Z411 1)⟩,⟨Z1413,(R (R Z4968 u26 26) u96 96),Z1413,Z1413⟩,⟨(R Z2370 u42 42),Z5757,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3194,(R Z6906 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u108 Z601 108),(R Z4405 u26 26),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5102 u26 26),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2607 49),(R Z5979 u68 68),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3327,Z7035,Z3327,Z3327⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4577 u120 120),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1901,(R (R Z5518 u26 26) u120 120),Z1901,Z1901⟩,⟨Z2806,(R Z6479 u110 110),Z2806,Z2806⟩,⟨Z3582,(R Z7236 u82 82),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R Z7271 u82 82),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4640 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1947 u40 40),(R (R Z5548 u26 26) u120 120),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u49 Z2917 49),Z6608,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3820,(R (R (R Z7614 u40 40) u104 104) u110 110),(R u65 Z225 65)⟩,⟨Z1283,(R (R Z4851 u72 72) u96 96),Z1283,Z1283⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5671,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R Z3092 u44 44),(R (R Z6835 u68 68) u110 110),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4068 u26 26),Z7773,(R (R Z483 u26 26) u42 42)⟩,⟨Z1479,(R Z5002 u96 96),Z1479,Z1479⟩,⟨(R (R Z2504 u104 104) u110 110),Z5788,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u63 Z3232 63),Z6945,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z671,(R Z4460 u120 120),Z671,Z671⟩,⟨Z1765,Z5134,Z1765,Z1765⟩,⟨(R Z2671 u20 20),Z6131,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3432,(R Z7114 u110 110),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3666,Z7296,(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4716,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2002 u40 40),(R Z5577 u26 26),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2965,Z6712,Z2965,Z2965⟩⟩,⟨⟨(R u22 Z264 22),Z3858,(R (R Z7660 u40 40) u104 104),(R u22 Z264 22)⟩,⟨Z1337,(R Z4872 u72 72),Z1337,Z1337⟩,⟨(R u108 Z2288 108),(R Z5721 u96 96),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u108 Z3114 108),(R Z6861 u68 68),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u106 Z505 106),Z4107,Z7805,(R u106 Z505 106)⟩,⟨Z1504,Z5020,Z1504,Z1504⟩,⟨(R u113 Z2533 113),Z5828,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3257 127),(R Z6988 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z711,(R Z4520 u96 96),Z711,Z711⟩,⟨Z1813,Z5153,Z1813,Z1813⟩,⟨(R u113 Z2727 113),(R Z6200 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3491,(R Z7168 u110 110),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R (R Z7380 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R u22 Z1094 22),(R Z4749 u72 72),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u106 Z2113 106),(R Z5606 u96 96),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3004,(R (R (R Z6741 u40 40) u68 68) u104 104),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z318 15),Z3882,Z7695,(R u15 Z318 15)⟩,⟨Z1382,(R Z4903 u72 72),Z1382,Z1382⟩,⟨Z2347,(R (R Z5744 u96 96) u120 120),Z2347,Z2347⟩,⟨(R u127 Z3154 127),(R Z6884 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4178 u120 120),Z7841,(R u79 Z557 79)⟩,⟨(R Z1551 u86 86),Z5045,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2551 49),(R Z5870 u120 120),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3293 127),(R (R Z7016 u40 40) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4544 u96 96) u120 120),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5184 u120 120),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u22 Z2768 22),Z6312,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3530,(R Z7192 u82 82),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z146,Z3761,(R (R Z7454 u40 40) u104 104),Z146⟩,⟨Z1235,(R (R Z4820 u26 26) u72 72),Z1235,Z1235⟩,⟨(R (R u106 Z2187 106) u110 110),Z5643,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3045 127),(R Z6777 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z429,(R Z4011 u72 72),Z7731,Z429⟩,⟨Z1423,(R (R Z4976 u26 26) u120 120),Z1423,Z1423⟩,⟨Z2401,Z5762,Z2401,Z2401⟩,⟨Z3199,(R (R (R Z6910 u40 40) u82 82) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R Z612 u68 68),(R Z4413 u26 26),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5106 u26 26),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),(R Z5996 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3341,(R Z7041 u82 82),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z761 15),Z4584,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1918,(R Z5528 u26 26),Z1918,Z1918⟩,⟨(R u63 Z2820 63),Z6504,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3593,(R (R Z7244 u82 82) u110 110),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R (R (R Z7276 u40 40) u82 82) u104 104),(R u1 Z18 1)⟩,⟨Z917,Z4680,Z917,Z917⟩,⟨Z1957,(R Z5554 u26 26),Z1957,Z1957⟩,⟨(R u49 Z2932 49),(R (R Z6631 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3828,Z7630,(R u65 Z233 65)⟩,⟨Z1315,(R (R (R Z4856 u72 72) u96 96) u120 120),Z1315,Z1315⟩,⟨(R u108 Z2276 108),Z5707,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R Z3096 u44 44),(R (R (R Z6841 u40 40) u68 68) u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z488,(R Z4080 u96 96),(R (R Z7780 u40 40) u104 104),Z488⟩,⟨Z1483,(R Z5007 u96 96),Z1483,Z1483⟩,⟨(R u49 Z2514 49),Z5803,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3237 63),Z6968,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z688,Z4482,Z688,Z688⟩,⟨Z1783,(R Z5138 u96 96),Z1783,Z1783⟩,⟨Z2687,(R (R Z6144 u40 40) u104 104),Z2687,Z2687⟩,⟨Z3451,Z7139,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3677,(R (R Z7336 u40 40) u104 104),Z35⟩,⟨(R Z1049 u23 23),(R Z4733 u72 72),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R Z2027 u104 104),(R Z5582 u26 26),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2987 u26 26),(R Z6720 u68 68),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z291,Z3864,(R (R (R Z7669 u40 40) u104 104) u110 110),Z291⟩,⟨Z1341,(R Z4878 u72 72),Z1341,Z1341⟩,⟨Z2303,(R Z5726 u96 96),Z2303,Z2303⟩,⟨Z3124,(R (R (R Z6866 u40 40) u68 68) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z517 15),Z4120,(R (R Z7820 u40 40) u104 104),(R u15 Z517 15)⟩,⟨(R u22 Z1514 22),Z5025,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2537 113),Z5833,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3264,(R (R Z6994 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R Z720 u110 110),(R Z4524 u96 96),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1818,Z5157,Z1818,Z1818⟩,⟨(R u113 Z2738 113),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3498,(R Z7175 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,Z7424,(R u1 Z89 1)⟩,⟨(R (R u22 Z1098 22) u24 24),(R Z4758 u72 72),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z2125,Z5611,Z2125,Z2125⟩,⟨Z3009,(R (R Z6749 u68 68) u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z344 79),Z3886,(R Z7708 u110 110),(R u79 Z344 79)⟩,⟨(R Z1389 u95 95),Z4911,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2356,(R Z5748 u96 96),Z2356,Z2356⟩,⟨(R u127 Z3165 127),Z6891,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z573,(R (R Z4377 u26 26) u96 96),(R Z7851 u110 110),Z573⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5049,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2572 113),Z5890,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3318,(R (R Z7021 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z744 79),Z4556,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1879,Z5188,Z1879,Z1879⟩,⟨Z2787,Z6411,Z2787,Z2787⟩,⟨Z3553,(R Z7200 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3765,(R (R (R Z7470 u40 40) u104 104) u110 110),(R Z164 u20 20)⟩,⟨(R Z1259 u26 26),(R (R Z4825 u26 26) u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2211 u44 44),(R Z5650 u120 120),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3056 127),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4030 u72 72),Z7739,(R u65 Z446 65)⟩,⟨(R u84 Z1434 84),Z4981,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5767,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3210,(R Z6916 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z630 15),(R Z4417 u26 26),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1734 u42 42),(R (R Z5112 u26 26) u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2633 113),(R (R (R Z6004 u40 40) u68 68) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3359,(R Z7047 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z765 15),Z4592,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1923,(R (R Z5533 u26 26) u96 96),Z1923,Z1923⟩,⟨(R u127 Z2849 127),(R (R Z6543 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3598,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R Z7281 u82 82),(R u65 Z22 65)⟩,⟨(R Z941 u20 20),Z4692,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5558 u26 26),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u113 Z2946 113),(R (R Z6641 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z244,Z3832,Z7641,Z244⟩,⟨Z1321,(R Z4860 u72 72),Z1321,Z1321⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5712 u96 96),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3101,(R (R (R Z6849 u40 40) u68 68) u104 104),Z3101,Z3101⟩⟩,⟨⟨Z496,Z4086,Z7786,Z496⟩,⟨(R Z1494 u95 95),(R Z5011 u96 96),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2525 113),Z5810,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3247 63),(R (R Z6975 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z692,(R Z4502 u120 120),Z692,Z692⟩,⟨Z1789,(R Z5144 u96 96),Z1789,Z1789⟩,⟨(R Z2694 u120 120),Z6161,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3456,Z7150,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3686,Z7351,(R u1 Z39 1)⟩,⟨(R Z1074 u86 86),(R (R Z4740 u72 72) u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2095,(R Z5586 u26 26),Z2095,Z2095⟩,⟨(R (R Z2991 u26 26) u42 42),(R (R Z6727 u68 68) u110 110),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z3874,Z7676,(R (R Z297 u72 72) u86 86)⟩,⟨Z1366,(R Z4892 u72 72),Z1366,Z1366⟩,⟨Z2319,(R Z5730 u96 96),Z2319,Z2319⟩,⟨(R u63 Z3128 63),(R Z6871 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4146 u96 96),(R (R (R Z7828 u40 40) u104 104) u110 110),(R u79 Z539 79)⟩,⟨(R Z1523 u26 26),Z5031,(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨(R u49 Z2543 49),(R Z5857 u120 120),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3268 63),Z6999,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4536 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1834,(R Z5162 u120 120),Z1834,Z1834⟩,⟨(R u113 Z2745 113),(R Z6228 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3506,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3745,Z7434,(R u1 Z102 1)⟩,⟨(R u88 (R u87 Z1156 87) 88),(R Z4766 u72 72),(R u88 (R u87 Z1156 87) 88),(R u88 (R u87 Z1156 87) 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5616,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3018,(R (R Z6755 u68 68) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4000 u72 72),(R (R Z7715 u40 40) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨Z1394,(R Z4918 u120 120),Z1394,Z1394⟩,⟨Z2363,(R Z5752 u96 96),Z2363,Z2363⟩,⟨Z3182,Z6899,Z3182,Z3182⟩⟩,⟨⟨(R Z587 u44 44),(R Z4384 u26 26),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1630 u24 24),Z5053,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2595 49),(R Z5959 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3323,(R Z7031 u110 110),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z750 79),Z4560,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1896,Z5192,Z1896,Z1896⟩,⟨(R (R Z2802 u86 86) u120 120),Z6439,(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩,⟨Z3560,(R Z7227 u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3773,Z7476,(R u1 Z195 1)⟩,⟨Z1264,(R Z4834 u72 72),Z1264,Z1264⟩,⟨(R u108 Z2217 108),(R Z5655 u96 96),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3063 127),(R (R (R Z6811 u40 40) u68 68) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4036 u72 72),(R (R Z7751 u40 40) u104 104),(R u65 Z452 65)⟩,⟨Z1447,(R Z4988 u120 120),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5780 u120 120),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3218,Z6930,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z647 79),(R Z4426 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u106 Z1749 106),Z5117,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2645,Z6064,Z2645,Z2645⟩,⟨Z3397,(R (R Z7061 u40 40) u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z785 79),Z4620,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1931,(R (R Z5538 u26 26) u96 96),Z1931,Z1931⟩,⟨Z2870,Z6568,Z2870,Z2870⟩,⟨Z3614,(R Z7256 u82 82),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R (R (R Z7265 u40 40) u82 82) u104 104),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4635,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1942,(R Z5543 u26 26),Z1942,Z1942⟩,⟨(R (R Z2884 u24 24) u40 40),Z6600,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z211 1),Z3799,(R (R Z7571 u40 40) u104 104),(R u1 Z211 1)⟩,⟨Z1273,(R Z4848 u72 72),Z1273,Z1273⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5667,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3082,(R Z6829 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R Z480 u26 26),(R Z4046 u72 72),Z7766,(R Z480 u26 26)⟩,⟨Z1470,Z4998,Z1470,Z1470⟩,⟨(R Z2478 u40 40),Z5785,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R Z3227 u110 110),(R (R Z6939 u40 40) u104 104),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u79 Z659 79),Z4452,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u106 Z1756 106),Z5128,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2661,Z6112,Z2661,Z2661⟩,⟨Z3417,Z7105,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3661,(R Z7290 u82 82),(R u65 Z27 65)⟩,⟨(R u84 Z952 84),Z4708,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1977,(R (R Z5574 u26 26) u120 120),Z1977,Z1977⟩,⟨(R u113 Z2956 113),(R (R Z6651 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3848,(R (R Z7653 u40 40) u104 104),(R u22 Z261 22)⟩,⟨Z1333,(R Z4867 u72 72),Z1333,Z1333⟩,⟨(R u108 Z2285 108),(R Z5717 u96 96),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3110,(R Z6857 u68 68),Z3110,Z3110⟩⟩,⟨⟨Z502,Z4100,(R (R Z7800 u40 40) u104 104),Z502⟩,⟨Z1500,Z5017,Z1500,Z1500⟩,⟨(R u113 Z2530 113),(R Z5815 u120 120),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3253 127),Z6982,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z705,(R Z4516 u96 96),Z705,Z705⟩,⟨Z1808,Z5149,Z1808,Z1808⟩,⟨(R u49 Z2713 49),(R Z6184 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3467,(R (R Z7157 u40 40) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3703,(R (R Z7370 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R u22 Z1085 22),(R Z4746 u72 72),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z2108 u42 42),(R Z5602 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3001 106),(R Z6737 u68 68),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z305 15),Z3879,(R (R Z7690 u40 40) u104 104),(R u15 Z305 15)⟩,⟨Z1375,(R Z4899 u72 72),Z1375,Z1375⟩,⟨(R Z2343 u110 110),(R Z5741 u96 96),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3151 127),(R (R Z6880 u68 68) u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4172,(R Z7837 u110 110),(R u79 Z551 79)⟩,⟨(R (R Z1547 u86 86) u96 96),Z5042,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2548 49),(R Z5867 u120 120),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3273 63),Z7008,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4541 u96 96) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1847,Z5178,Z1847,Z1847⟩,⟨Z2765,(R (R Z6268 u40 40) u104 104),Z2765,Z2765⟩,⟨Z3525,(R Z7187 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,Z7450,(R u65 Z129 65)⟩,⟨(R u88 (R u87 Z1165 87) 88),(R (R Z4816 u26 26) u72 72),(R u88 (R u87 Z1165 87) 88),(R u88 (R u87 Z1165 87) 88)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5630,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3031 63),(R (R Z6762 u68 68) u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4007 u72 72) u96 96),(R Z7728 u110 110),(R u1 Z414 1)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z4969 u26 26),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R Z2371 u42 42),(R Z5758 u120 120),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3195,(R Z6907 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u108 Z604 108),(R Z4407 u26 26),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5103 u26 26),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2609 49),(R Z5983 u68 68),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3328,(R Z7037 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z758,(R Z4578 u120 120),Z758,Z758⟩,⟨Z1905,(R Z5519 u26 26),Z1905,Z1905⟩,⟨(R u63 Z2808 63),Z6488,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3585,(R Z7237 u82 82),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4644,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1948 u40 40),(R Z5549 u26 26),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2920 49),Z6624,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3823,(R (R Z7615 u40 40) u104 104),(R u65 Z226 65)⟩,⟨Z1285,(R (R Z4853 u72 72) u96 96),Z1285,Z1285⟩,⟨(R u108 Z2273 108),Z5683,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3093,(R Z6836 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4072,(R (R Z7776 u40 40) u104 104),(R (R Z484 u26 26) u42 42)⟩,⟨Z1480,(R Z5003 u96 96),Z1480,Z1480⟩,⟨(R u49 Z2509 49),Z5791,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3233 63),Z6961,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z676,Z4464,Z676,Z676⟩,⟨Z1770,(R Z5135 u120 120),Z1770,Z1770⟩,⟨Z2681,Z6136,Z2681,Z2681⟩,⟨Z3434,(R (R Z7121 u40 40) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3668,(R (R Z7300 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),Z4720,(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨Z2015,(R Z5579 u26 26),Z2015,Z2015⟩,⟨Z2966,(R Z6713 u68 68),Z2966,Z2966⟩⟩,⟨⟨(R u22 Z266 22),Z3860,Z7661,(R u22 Z266 22)⟩,⟨(R Z1338 u82 82),(R (R Z4873 u72 72) u120 120),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u108 Z2293 108),(R (R Z5722 u96 96) u120 120),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u108 Z3116 108),(R Z6862 u68 68),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z506,Z4108,Z7815,Z506⟩,⟨(R u22 Z1508 22),Z5021,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2534 113),(R Z5829 u120 120),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3258 127),Z6990,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z714,(R Z4521 u96 96),Z714,Z714⟩,⟨Z1814,(R Z5154 u120 120),Z1814,Z1814⟩,⟨(R u113 Z2731 113),(R Z6204 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3493,Z7170,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R (R Z7381 u40 40) u104 104),(R u65 Z70 65)⟩,⟨(R u22 Z1095 22),(R Z4750 u72 72),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u106 Z2115 106),(R Z5607 u96 96),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3006,(R (R Z6744 u68 68) u110 110),Z3006,Z3006⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3883,(R (R Z7698 u40 40) u104 104),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1383,(R Z4907 u26 26),Z1383,Z1383⟩,⟨Z2350,(R Z5745 u96 96),Z2350,Z2350⟩,⟨(R u127 Z3162 127),Z6886,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z562,(R Z4180 u120 120),Z7842,Z562⟩,⟨(R (R Z1552 u86 86) u96 96),Z5046,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2568 113),Z5871,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3296 127),(R (R (R Z7018 u40 40) u104 104) u110 110),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4545 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1871,Z5185,Z1871,Z1871⟩,⟨(R u22 Z2769 22),Z6320,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3531,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z152,Z3762,Z7458,Z152⟩,⟨Z1247,(R (R Z4822 u26 26) u72 72),Z1247,Z1247⟩,⟨Z2189,(R Z5647 u120 120),Z2189,Z2189⟩,⟨(R u127 Z3049 127),(R Z6782 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4012 u72 72),Z7732,(R u65 Z434 65)⟩,⟨Z1424,(R Z4977 u26 26),Z1424,Z1424⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5764,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3200,(R Z6911 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z618,(R Z4414 u26 26),Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5107 u26 26),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2623 113),(R Z6000 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3351,(R Z7043 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z762 15),Z4585,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1919,(R Z5530 u26 26),Z1919,Z1919⟩,⟨(R Z2829 u23 23),(R (R Z6508 u40 40) u104 104),(R Z2829 u23 23),(R Z2829 u23 23)⟩,⟨Z3594,(R Z7246 u82 82),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R (R (R Z7277 u40 40) u82 82) u104 104),(R u65 Z19 65)⟩,⟨Z937,(R Z4682 u120 120),Z937,Z937⟩,⟨Z1960,(R Z5555 u26 26),Z1960,Z1960⟩,⟨Z2935,(R (R Z6632 u40 40) u104 104),Z2935,Z2935⟩⟩,⟨⟨(R u65 Z237 65),Z3829,Z7633,(R u65 Z237 65)⟩,⟨Z1317,(R (R Z4857 u72 72) u96 96),Z1317,Z1317⟩,⟨(R u108 Z2277 108),(R Z5708 u96 96),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R Z3097 u44 44),(R (R Z6844 u68 68) u110 110),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z491,Z4081,(R (R Z7781 u40 40) u104 104),Z491⟩,⟨Z1490,(R Z5008 u96 96),Z1490,Z1490⟩,⟨(R u49 Z2515 49),Z5805,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3238 63),Z6971,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z689,Z4484,Z689,Z689⟩,⟨Z1785,(R Z5139 u96 96),Z1785,Z1785⟩,⟨(R u84 Z2688 84),Z6148,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3452,Z7143,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3680,Z7341,(R u1 Z36 1)⟩,⟨(R u87 Z1063 87),(R (R Z4737 u26 26) u72 72),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R Z2028 u104 104),(R Z5583 u26 26),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6721 u68 68),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3866,(R (R Z7670 u40 40) u104 104),(R (R Z294 u72 72) u86 86)⟩,⟨Z1343,(R Z4879 u72 72),Z1343,Z1343⟩,⟨Z2313,(R Z5727 u96 96),Z2313,Z2313⟩,⟨(R u63 Z3125 63),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4136 u26 26),(R (R Z7821 u40 40) u104 104),(R u15 Z518 15)⟩,⟨(R u22 Z1515 22),(R Z5026 u120 120),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2540 113),Z5834,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3265 63),Z6995,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z721 u110 110),(R Z4529 u96 96),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1821,Z5159,Z1821,Z1821⟩,⟨(R u113 Z2739 113),(R Z6212 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3500,(R Z7177 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R (R Z7427 u40 40) u104 104),(R u1 Z91 1)⟩,⟨(R (R u22 Z1099 22) u24 24),(R Z4763 u72 72),(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨Z2135,Z5613,Z2135,Z2135⟩,⟨(R u106 Z3010 106),(R (R Z6751 u68 68) u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R Z3976 u72 72),Z7710,(R u87 (R u79 Z346 79) 87)⟩,⟨(R Z1390 u95 95),Z4912,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2357,(R Z5749 u96 96),Z2357,Z2357⟩,⟨(R u127 Z3166 127),(R (R Z6894 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z576,(R (R Z4380 u26 26) u96 96),Z7852,Z576⟩,⟨(R Z1627 u24 24),Z5050,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2573 113),Z5918,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3319,(R Z7023 u110 110),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z746 79),Z4557,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1885,Z5189,Z1885,Z1885⟩,⟨Z2796,Z6412,Z2796,Z2796⟩,⟨Z3555,(R Z7201 u82 82),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3767,(R (R Z7471 u40 40) u104 104),(R Z165 u20 20)⟩,⟨(R Z1260 u26 26),(R (R Z4827 u72 72) u96 96),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2212 u44 44),Z5652,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3057 127),(R (R Z6789 u68 68) u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4032 u72 72),(R (R Z7741 u40 40) u104 104),(R u65 Z447 65)⟩,⟨(R u84 Z1435 84),Z4982,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5776 u120 120),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3212,Z6917,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z634 15),(R Z4419 u26 26),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1735,(R Z5113 u26 26),Z1735,Z1735⟩,⟨(R u113 Z2634 113),(R Z6024 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3392,(R (R Z7049 u82 82) u110 110),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z766 15),Z4600,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1924,(R (R Z5534 u26 26) u96 96),Z1924,Z1924⟩,⟨(R u127 (R u87 Z2850 87) 127),(R (R Z6544 u40 40) u104 104),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,⟨Z3602,(R (R Z7253 u82 82) u110 110),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3652,(R Z7282 u82 82),(R u65 Z23 65)⟩,⟨(R u87 (R u84 Z948 84) 87),Z4696,(R u87 (R u84 Z948 84) 87),(R u87 (R u84 Z948 84) 87)⟩,⟨(R Z1973 u104 104),(R Z5562 u26 26),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2947 113),(R (R Z6643 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z247,Z3837,Z7644,Z247⟩,⟨Z1324,(R Z4863 u72 72),Z1324,Z1324⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5713 u96 96),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u108 Z3105 108),(R Z6850 u68 68),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z497,Z4088,(R Z7791 u110 110),Z497⟩,⟨(R Z1495 u95 95),Z5012,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2526 113),(R Z5811 u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3248 127),Z6976,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z693,(R Z4504 u120 120),Z693,Z693⟩,⟨Z1796,(R (R Z5145 u96 96) u120 120),Z1796,Z1796⟩,⟨Z2700,Z6164,Z2700,Z2700⟩,⟨Z3458,(R (R Z7152 u40 40) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3688,(R (R Z7355 u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R u22 Z1081 22),(R Z4741 u72 72),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2102,(R Z5587 u96 96),Z2102,Z2102⟩,⟨Z2992,(R Z6729 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R Z298 u86 86),Z3875,(R Z7683 u110 110),(R Z298 u86 86)⟩,⟨Z1367,(R Z4894 u72 72),Z1367,Z1367⟩,⟨Z2321,(R Z5731 u96 96),Z2321,Z2321⟩,⟨(R u63 Z3136 63),(R Z6872 u68 68),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4150,(R (R (R Z7829 u40 40) u104 104) u110 110),(R u79 Z543 79)⟩,⟨Z1532,Z5032,Z1532,Z1532⟩,⟨(R u49 Z2544 49),Z5858,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3269 63),Z7000,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4537 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5163,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2750,(R Z6232 u82 82),Z2750,Z2750⟩,⟨Z3517,(R Z7182 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3746,(R (R Z7437 u40 40) u104 104),(R u1 Z104 1)⟩,⟨(R u88 (R u87 Z1158 87) 88),(R Z4767 u72 72),(R u88 (R u87 Z1158 87) 88),(R u88 (R u87 Z1158 87) 88)⟩,⟨(R u106 Z2170 106),Z5619,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3019 63),(R (R Z6756 u68 68) u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4002 u72 72),(R (R Z7716 u40 40) u104 104),(R (R Z378 u24 24) u40 40)⟩,⟨Z1400,Z4919,Z1400,Z1400⟩,⟨Z2364,Z5753,Z2364,Z2364⟩,⟨Z3183,(R Z6901 u82 82),Z3183,Z3183⟩⟩,⟨⟨(R Z588 u44 44),(R Z4392 u26 26),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1631 u24 24),(R Z5054 u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2596 49),(R (R Z5964 u68 68) u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3324,(R Z7032 u110 110),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z751 79),Z4568,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1897,(R (R Z5510 u26 26) u96 96),Z1897,Z1897⟩,⟨(R (R Z2803 u86 86) u120 120),Z6444,(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩,⟨Z3572,(R Z7228 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3774,(R Z7484 u110 110),(R u1 Z199 1)⟩,⟨Z1265,(R (R Z4835 u72 72) u120 120),Z1265,Z1265⟩,⟨(R u108 Z2223 108),(R Z5659 u96 96),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3068,(R Z6812 u68 68),Z3068,Z3068⟩⟩,⟨⟨Z455,(R (R Z4038 u72 72) u120 120),(R (R Z7752 u40 40) u104 104),Z455⟩,⟨Z1452,Z4990,Z1452,Z1452⟩,⟨Z2454,Z5781,Z2454,Z2454⟩,⟨Z3221,Z6934,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z648 79),(R Z4428 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1751,Z5118,Z1751,Z1751⟩,⟨Z2647,(R (R Z6075 u40 40) u104 104),Z2647,Z2647⟩,⟨Z3399,Z7066,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z788 79),Z4628,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1932,(R (R (R Z5539 u26 26) u96 96) u120 120),Z1932,Z1932⟩,⟨(R Z2880 u40 40),Z6572,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3615,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,(R (R Z7268 u82 82) u110 110),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4636,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1943,(R Z5546 u26 26),Z1943,Z1943⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6603 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z3810,(R (R Z7590 u40 40) u104 104),(R u1 Z213 1)⟩,⟨Z1274,(R (R Z4849 u72 72) u96 96),Z1274,Z1274⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5669 u120 120),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3084,(R Z6830 u68 68),Z3084,Z3084⟩⟩,⟨⟨(R Z481 u42 42),(R Z4048 u72 72),Z7767,(R Z481 u42 42)⟩,⟨Z1471,(R Z4999 u120 120),Z1471,Z1471⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5786 u120 120),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R Z3228 u110 110),(R Z6942 u110 110),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u79 Z660 79),Z4456,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u106 Z1758 106),Z5129,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2664,Z6120,Z2664,Z2664⟩,⟨Z3418,Z7107,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3663,(R Z7291 u82 82),(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4710 u120 120),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z1999 u40 40),(R Z5575 u26 26),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2958 113),(R (R Z6652 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z262,Z3849,Z7654,Z262⟩,⟨(R Z1335 u82 82),(R Z4870 u72 72),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u108 Z2286 108),(R Z5719 u96 96),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u108 Z3111 108),(R (R Z6859 u68 68) u110 110),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u106 Z503 106),Z4104,(R (R Z7801 u40 40) u104 104),(R u106 Z503 106)⟩,⟨(R u22 Z1502 22),(R Z5018 u120 120),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2531 113),Z5816,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3254 127),Z6984,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z708,(R Z4517 u96 96),Z708,Z708⟩,⟨Z1809,Z5151,Z1809,Z1809⟩,⟨(R u49 Z2718 49),(R Z6192 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3488,Z7160,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3704,(R (R Z7377 u40 40) u104 104),(R u1 Z45 1)⟩,⟨(R u22 Z1086 22),(R Z4747 u72 72),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u106 Z2110 106),(R Z5604 u96 96),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3002,(R Z6738 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z309 15),Z3880,(R Z7693 u110 110),(R u15 Z309 15)⟩,⟨Z1377,(R Z4900 u72 72),Z1377,Z1377⟩,⟨(R Z2344 u110 110),(R Z5742 u96 96),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3152 127),(R Z6881 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4175,(R Z7838 u110 110),(R u79 Z555 79)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5043,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2549 49),Z5868,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3274 63),(R (R Z7009 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4542 u96 96) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u108 Z1852 108),Z5179,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u22 Z2766 22),Z6272,(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3527,(R Z7190 u82 82),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,Z7451,(R u65 Z130 65)⟩,⟨(R u87 Z1168 87),(R (R Z4817 u26 26) u72 72),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5639,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3035 63),(R (R Z6763 u68 68) u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4008 u72 72) u96 96),(R Z7729 u110 110),(R u1 Z415 1)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z4970 u26 26),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R Z2373 u42 42),Z5759,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3196,(R Z6908 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u108 Z607 108),(R Z4408 u26 26),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5104 u26 26) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),(R Z5984 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3331,(R Z7038 u82 82),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z759 15),(R Z4579 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1906,(R (R Z5521 u26 26) u96 96),Z1906,Z1906⟩,⟨(R u63 Z2811 63),Z6492,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3589,(R Z7238 u82 82),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R (R (R (R Z7274 u40 40) u82 82) u104 104) u110 110),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4648,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1950 u40 40),(R Z5550 u26 26),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2921 49),Z6628,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3826,(R (R Z7617 u40 40) u104 104),(R u65 Z227 65)⟩,⟨Z1286,(R (R Z4854 u72 72) u96 96),Z1286,Z1286⟩,⟨(R u108 Z2274 108),Z5703,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3094 u44 44),(R Z6837 u68 68),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4077 u96 96),(R (R (R Z7778 u40 40) u104 104) u110 110),(R (R Z485 u26 26) u42 42)⟩,⟨Z1481,(R Z5004 u96 96),Z1481,Z1481⟩,⟨(R u49 Z2510 49),Z5792,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3234 63),Z6965,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z678,Z4468,Z678,Z678⟩,⟨Z1773,Z5136,Z1773,Z1773⟩,⟨(R u84 Z2682 84),Z6140,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3437,(R (R Z7130 u40 40) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3670,Z7305,(R u65 Z32 65)⟩,⟨Z1023,(R Z4728 u120 120),Z1023,Z1023⟩,⟨Z2016,(R Z5580 u26 26),Z2016,Z2016⟩,⟨Z2976,(R (R Z6714 u68 68) u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u22 Z267 22),Z3861,(R Z7663 u110 110),(R u22 Z267 22)⟩,⟨(R Z1339 u82 82),(R Z4874 u72 72),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2295,(R Z5723 u96 96),Z2295,Z2295⟩,⟨(R u108 Z3117 108),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z512,(R Z4112 u120 120),Z7816,Z512⟩,⟨(R u22 Z1509 22),Z5023,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2535 113),Z5831,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3260 127),Z6991,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z718,(R Z4522 u96 96),Z718,Z718⟩,⟨Z1815,Z5155,Z1815,Z1815⟩,⟨(R u113 Z2732 113),(R (R (R Z6205 u40 40) u82 82) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3495,Z7171,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3719,(R (R Z7382 u40 40) u104 104),(R (R Z87 u68 68) u82 82)⟩,⟨(R u22 Z1096 22),(R (R Z4754 u26 26) u72 72),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u106 Z2116 106),Z5608,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3007 106),(R Z6746 u68 68),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z341 79),Z3884,Z7702,(R u79 Z341 79)⟩,⟨Z1387,Z4908,Z1387,Z1387⟩,⟨Z2351,(R Z5746 u96 96),Z2351,Z2351⟩,⟨(R u127 Z3163 127),Z6888,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z565,Z4184,(R Z7849 u110 110),Z565⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5047,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2569 113),(R Z5872 u120 120),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z7019 u40 40) u104 104),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4546 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1873,Z5186,Z1873,Z1873⟩,⟨(R u22 Z2773 22),(R (R Z6323 u40 40) u104 104),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3533,(R (R Z7198 u82 82) u110 110),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z154,Z3763,Z7466,Z154⟩,⟨Z1254,(R (R (R Z4823 u26 26) u72 72) u120 120),Z1254,Z1254⟩,⟨Z2203,Z5648,Z2203,Z2203⟩,⟨(R u127 Z3050 127),(R Z6783 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4020 u72 72),Z7733,(R u65 Z437 65)⟩,⟨(R u84 Z1428 84),(R Z4978 u26 26),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5765 u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3201,(R (R Z6913 u82 82) u110 110),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z621 15),(R Z4415 u26 26),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1712,(R Z5110 u26 26),Z1712,Z1712⟩,⟨(R u113 Z2624 113),(R (R (R Z6001 u40 40) u68 68) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3352,(R Z7045 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z763 15),Z4587,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1920,(R Z5531 u26 26),Z1920,Z1920⟩,⟨(R u127 Z2846 127),Z6512,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3595,(R Z7248 u82 82),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R (R Z7279 u82 82) u110 110),(R u65 Z20 65)⟩,⟨(R (R Z938 u20 20) u23 23),(R Z4684 u120 120),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1969,(R (R Z5556 u26 26) u120 120),Z1969,Z1969⟩,⟨(R u113 Z2940 113),(R (R (R Z6639 u40 40) u104 104) u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3830,(R (R Z7636 u40 40) u104 104),(R u65 Z238 65)⟩,⟨Z1318,(R (R Z4858 u72 72) u96 96),Z1318,Z1318⟩,⟨(R u108 Z2278 108),(R Z5709 u96 96),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3099,(R Z6846 u68 68),Z3099,Z3099⟩⟩,⟨⟨(R u106 Z492 106),Z4083,Z7784,(R u106 Z492 106)⟩,⟨Z1491,(R (R Z5009 u96 96) u120 120),Z1491,Z1491⟩,⟨(R u49 Z2518 49),Z5807,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3241 63),Z6972,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z690,Z4492,Z690,Z690⟩,⟨Z1787,(R Z5140 u96 96),Z1787,Z1787⟩,⟨(R u84 Z2689 84),(R Z6156 u110 110),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3454,(R (R Z7145 u40 40) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3683,Z7344,(R u1 Z37 1)⟩,⟨(R u87 Z1064 87),(R Z4738 u72 72),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2029,(R (R Z5584 u26 26) u120 120),Z2029,Z2029⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R (R Z6724 u40 40) u68 68) u104 104),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R Z295 u72 72),Z3868,(R (R Z7671 u40 40) u104 104),(R Z295 u72 72)⟩,⟨Z1349,(R Z4881 u72 72),Z1349,Z1349⟩,⟨Z2315,(R Z5728 u96 96),Z2315,Z2315⟩,⟨(R u63 Z3126 63),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4140,(R (R Z7822 u40 40) u104 104),(R u15 Z519 15)⟩,⟨Z1516,Z5027,Z1516,Z1516⟩,⟨Z2541,(R Z5835 u120 120),Z2541,Z2541⟩,⟨(R u63 Z3266 63),(R Z6997 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z722 u110 110),(R Z4530 u96 96),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1822,Z5160,Z1822,Z1822⟩,⟨(R u113 Z2743 113),(R (R Z6220 u82 82) u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3503,(R Z7178 u82 82),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,Z7432,(R u1 Z92 1)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z4764 u72 72),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5614 u120 120),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u106 Z3011 106),(R (R Z6753 u68 68) u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z354,(R Z3978 u72 72),(R (R Z7712 u40 40) u104 104),Z354⟩,⟨(R Z1392 u95 95),Z4916,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2358,(R (R Z5750 u96 96) u120 120),Z2358,Z2358⟩,⟨Z3175,(R Z6897 u110 110),Z3175,Z3175⟩⟩,⟨⟨Z579,(R Z4381 u26 26),Z579,Z579⟩,⟨(R Z1628 u24 24),(R Z5051 u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2575 113),Z5922,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3320,Z7024,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z747 79),Z4558,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1893,(R Z5190 u120 120),Z1893,Z1893⟩,⟨(R Z2800 u120 120),(R (R Z6424 u40 40) u104 104),(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3557,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3769,(R (R Z7472 u40 40) u104 104),(R Z167 u20 20)⟩,⟨Z1261,(R Z4828 u72 72),Z1261,Z1261⟩,⟨(R Z2214 u44 44),(R Z5653 u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3061 127),(R Z6790 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4033 u72 72),(R (R Z7748 u40 40) u104 104),(R u65 Z449 65)⟩,⟨(R u84 Z1440 84),Z4983,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5778,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3214,Z6922,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z645 79),(R Z4420 u26 26),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1736 u42 42),(R Z5114 u26 26),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2635 113),(R Z6036 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3394,(R Z7050 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z767 15),Z4604,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1929,(R (R Z5536 u26 26) u96 96),Z1929,Z1929⟩,⟨(R u127 (R u87 Z2852 87) 127),Z6548,(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩,⟨Z3603,(R Z7254 u82 82),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3654,(R (R Z7287 u82 82) u110 110),(R u65 Z24 65)⟩,⟨(R u87 (R u84 Z949 84) 87),(R Z4698 u120 120),(R u87 (R u84 Z949 84) 87),(R u87 (R u84 Z949 84) 87)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5564 u26 26),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u113 Z2952 113),(R (R Z6644 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u22 Z250 22),Z3842,(R (R Z7645 u40 40) u104 104),(R u22 Z250 22)⟩,⟨Z1326,(R Z4864 u72 72),Z1326,Z1326⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z5714 u96 96) u120 120),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u108 Z3107 108),(R (R Z6852 u68 68) u110 110),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u106 Z498 106),Z4092,Z7794,(R u106 Z498 106)⟩,⟨(R Z1496 u95 95),Z5013,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2527 113),Z5812,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3249 127),(R Z6978 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z695,(R Z4513 u96 96),Z695,Z695⟩,⟨Z1797,(R Z5146 u96 96),Z1797,Z1797⟩,⟨(R u49 Z2701 49),(R Z6169 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3460,(R (R (R Z7154 u40 40) u104 104) u110 110),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3697,Z7360,(R u1 Z41 1)⟩,⟨(R u22 Z1082 22),(R Z4742 u72 72),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2104 u42 42),(R Z5598 u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2995,(R Z6730 u68 68),Z2995,Z2995⟩⟩,⟨⟨(R (R Z299 u72 72) u86 86),Z3876,Z7687,(R (R Z299 u72 72) u86 86)⟩,⟨Z1369,(R (R Z4895 u72 72) u120 120),Z1369,Z1369⟩,⟨Z2338,(R Z5738 u96 96),Z2338,Z2338⟩,⟨(R u63 Z3137 63),(R Z6873 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4152,(R (R Z7830 u40 40) u104 104),(R u79 Z544 79)⟩,⟨Z1533,(R Z5033 u120 120),Z1533,Z1533⟩,⟨(R u49 Z2545 49),(R Z5860 u120 120),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3270 63),(R (R Z7002 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4538 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5164,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2753,Z6256,Z2753,Z2753⟩,⟨Z3519,(R (R Z7184 u82 82) u110 110),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3747,(R Z7440 u110 110),(R u65 Z126 65)⟩,⟨(R u88 (R u87 Z1159 87) 88),(R (R Z4813 u26 26) u72 72),(R u88 (R u87 Z1159 87) 88),(R u88 (R u87 Z1159 87) 88)⟩,⟨(R u106 Z2171 106),Z5621,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3024 63),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4004 u72 72),(R (R Z7717 u40 40) u104 104),(R (R Z379 u24 24) u40 40)⟩,⟨Z1401,Z4920,Z1401,Z1401⟩,⟨Z2368,Z5755,Z2368,Z2368⟩,⟨Z3188,(R Z6902 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R Z590 u44 44),(R Z4400 u26 26),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5055 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),(R Z5968 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3325,(R Z7033 u110 110),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z753 79),Z4572,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1899,(R Z5511 u26 26),Z1899,Z1899⟩,⟨(R Z2804 u86 86),Z6456,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3575,(R (R (R Z7231 u40 40) u82 82) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3793,(R Z7485 u110 110),(R u1 Z200 1)⟩,⟨Z1267,(R Z4836 u72 72),Z1267,Z1267⟩,⟨(R u108 Z2224 108),(R (R Z5660 u96 96) u120 120),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3071,(R (R Z6814 u68 68) u110 110),Z3071,Z3071⟩⟩,⟨⟨Z459,(R (R Z4040 u72 72) u120 120),(R (R Z7753 u40 40) u104 104),Z459⟩,⟨Z1456,(R Z4991 u96 96),Z1456,Z1456⟩,⟨(R (R Z2475 u40 40) u44 44),Z5782,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R Z3224 u110 110),Z6935,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z656 79),Z4432,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u106 Z1752 106),Z5123,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2652,(R (R Z6076 u40 40) u104 104),Z2652,Z2652⟩,⟨Z3410,(R (R Z7075 u40 40) u104 104),Z3410,Z3410⟩⟩,⟨⟨(R u79 Z791 79),Z4632,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1933,(R (R Z5540 u26 26) u96 96),Z1933,Z1933⟩,⟨(R Z2881 u24 24),(R (R Z6575 u40 40) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3616,(R (R Z7261 u82 82) u110 110),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35889 ok35889)

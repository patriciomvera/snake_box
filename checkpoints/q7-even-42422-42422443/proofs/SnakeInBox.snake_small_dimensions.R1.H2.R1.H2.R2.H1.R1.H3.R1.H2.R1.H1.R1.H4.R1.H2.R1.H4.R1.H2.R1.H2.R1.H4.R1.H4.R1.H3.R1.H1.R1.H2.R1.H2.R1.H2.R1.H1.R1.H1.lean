import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s38700 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 974951) (lf 16577511494) (lf 57349)) (node (lf 8191210140627843104918) (lf 3219847) (lf 8117414153830718210074) (lf 8191210140627843104918)) (node (lf 68723839311901) (lf 1008923977362178134) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135030266232471708) (lf 8264979101420431556638) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 1171595) (lf 140204578824383) (lf 1044916484389896204) (lf 1171595)) (node (lf 125906229469349) (lf 963877533110681628) (lf 120957688315946) (lf 125906229469349)) (node (lf 869299194305118368) (lf 9150287705672744402968) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15504007331) (lf 9372080988917983051816) (lf 15504007331) (lf 15504007331))) (node (node (lf 10671562903) (lf 3408153) (lf 1044956066809085964) (lf 10671562903)) (node (lf 34637904994347) (lf 1116985075893731368) (lf 15972810832) (lf 34637904994347)) (node (lf 1513271053890756680) (lf 9372026936926361485336) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132506789404841) (lf 9150593969139103825978) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 18143888236557) (lf 3547567) (lf 8117306064141126238228) (lf 18143888236557)) (node (lf 93696104730989123072213014) (lf 1035930178205564986) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 48933972287513) (lf 9298023790048298139676) (lf 48933972287513) (lf 48933972287513)) (node (lf 62129856913489) (lf 9150621006130030886998) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1204363) (lf 136905641238745) (lf 990866690986311688) (lf 1204363)) (node (lf 10625756967207516225564) (lf 711652313336627224) (lf 8560262112390119358490) (lf 10625756967207516225564)) (node (lf 16980123837) (lf 1080987068958376032) (lf 16980123837) (lf 16980123837)) (node (lf 140202699612375) (lf 8855446048566051340318) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1163400) (lf 70927023611969) (lf 846764694902669324) (lf 1163400)) (node (lf 15503515811) (lf 878294296917508126) (lf 103362683437104) (lf 15503515811)) (node (lf 7896134315035445444742) (lf 6862945483724127797272) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1099008067021611234) (lf 8486529190285791756334) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 84628054144109948558278664) (lf 3211553) (lf 87970459942926) (lf 84628054144109948558278664)) (node (lf 1071952929991475342) (lf 963877534318641198) (lf 990910671452045392) (lf 1071952929991475342)) (node (lf 12544308438262711230484) (lf 6862945485923151052828) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 9150634525732254580904) (lf 9150539929242110165056) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 51129237020685) (lf 3408215) (lf 7969840197942238478356) (lf 51129237020685)) (node (lf 1515577) (lf 1008911878976176192) (lf 1515577) (lf 1515577)) (node (lf 119311441666201) (lf 9298122869240100470812) (lf 119311441666201) (lf 119311441666201)) (node (lf 1007733) (lf 9298276037806919712880) (lf 1007733) (lf 1007733)))) (node (node (node (lf 1006706695) (lf 17114816747) (lf 8560027915313891016712) (lf 1006706695)) (node (lf 15100813469) (lf 963853892469833752) (lf 8117414157129253093408) (lf 15100813469)) (node (lf 8523341871) (lf 1144039662764933220) (lf 8523341871) (lf 8523341871)) (node (lf 53332690018385) (lf 9150395800859894513704) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 29138736029701) (lf 3195139) (lf 393228) (lf 29138736029701)) (node (lf 89464347826477860678582280) (lf 1035914785042776094) (lf 990910671452045360) (lf 89464347826477860678582280)) (node (lf 12101532535098593320968) (lf 7822257240352062128152) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 9076870068535266394310) (lf 7896071253637961613364) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 119309428007061) (lf 3309867) (lf 8117459183229922230286) (lf 119309428007061)) (node (lf 483379) (lf 878304193998700596) (lf 1044956068419797084) (lf 483379)) (node (lf 52232641372183) (lf 8486285986010308657180) (lf 52232641372183) (lf 52232641372183)) (node (lf 15906726117) (lf 9372081002112122585152) (lf 15906726117) (lf 15906726117))) (node (node (lf 846764701413228692) (lf 3490145) (lf 81372451045396) (lf 846764701413228692)) (node (lf 12953526425) (lf 963880280748900424) (lf 12953526425) (lf 12953526425)) (node (lf 9150593986187843141784) (lf 9298239962830412316700) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2023603) (lf 693635714461679636) (lf 2023603) (lf 2023603)))) (node (node (node (lf 22541666164743) (lf 139104664527037) (lf 78068546912268) (lf 22541666164743)) (node (lf 1351717) (lf 878288799225069596) (lf 103365099356196) (lf 1351717)) (node (lf 70922862583857) (lf 1144050654123114616) (lf 70922862583857) (lf 70922862583857)) (node (lf 106390194929471084095537184) (lf 9371846801737359360040) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 117110136316053) (lf 3293449) (lf 14764703756) (lf 117110136316053)) (node (lf 163831125229611) (lf 864783496760524840) (lf 8560280145480326545468) (lf 163831125229611)) (node (lf 1925339) (lf 8855392002071987912728) (lf 1925339) (lf 1925339)) (node (lf 66528037642341) (lf 8265006138411358617658) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1270046982634954770) (lf 3408183) (lf 7969687075554907602964) (lf 1270046982634954770)) (node (lf 134702591025317) (lf 1116991672963498036) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061472918) (lf 7822257242551085383708) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140203907735787) (lf 9150666034429723279432) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 88521357615255) (lf 3260783) (lf 90170288537626) (lf 88521357615255)) (node (lf 138001528610971) (lf 963886881576763476) (lf 138001528610971) (lf 138001528610971)) (node (lf 68725987057693) (lf 7084333437505344225310) (lf 68725987057693) (lf 68725987057693)) (node (lf 7852564565) (lf 12013879338) (lf 7852564565) (lf 7852564565))))) (node (node (node (node (lf 286727) (lf 2023655) (lf 2023504) (lf 286727)) (node (lf 1318945) (lf 3441021) (lf 10335420442) (lf 1318945)) (node (lf 11658900736126696718364) (lf 1035945575126450262) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 69825498701855) (lf 9297996769550045495326) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1171471) (lf 1148555360443547838) (lf 765696601867108364) (lf 1171471)) (node (lf 125906229436549) (lf 1026927927893983260) (lf 891806190077001770) (lf 125906229436549)) (node (lf 1630403) (lf 6420178589958019465240) (lf 1630403) (lf 1630403)) (node (lf 13134604257418583777378) (lf 7822257252446690033710) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 14429642899) (lf 3522841) (lf 5682263785514463297550) (lf 14429642899)) (node (lf 61026184060943) (lf 1144006673658003496) (lf 127557845188696) (lf 61026184060943)) (node (lf 14698586323) (lf 6641539521041959993372) (lf 14698586323) (lf 14698586323)) (node (lf 136905372803301) (lf 9150611983537613340730) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 33537051025429) (lf 3457353) (lf 765693305882492948) (lf 33537051025429)) (node (lf 1515671) (lf 1116994971498381370) (lf 1515671) (lf 1515671)) (node (lf 66526963769369) (lf 8855337961075482624028) (lf 66526963769369) (lf 66526963769369)) (node (lf 62129856716849) (lf 9150666047623862812768) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1597587) (lf 1121531563521933496) (lf 6051198663690790535176) (lf 1597587)) (node (lf 10805829789) (lf 783709907374686232) (lf 990876589007536154) (lf 10805829789)) (node (lf 139100905971869) (lf 1135030264486920288) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202699579551) (lf 8486529181489698734110) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1543675923) (lf 70926889525345) (lf 87969520418828) (lf 1543675923)) (node (lf 1384489) (lf 878300893987373086) (lf 14764703792) (lf 1384489)) (node (lf 1646665) (lf 6862972505321892069400) (lf 1646665) (lf 1646665)) (node (lf 1099008067021611172) (lf 9372026949020989390894) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 84628054252200188107194376) (lf 3195173) (lf 765690007347609614) (lf 84628054252200188107194376)) (node (lf 35737416622121) (lf 1026927929101942830) (lf 999920069864292432) (lf 35737416622121)) (node (lf 121510599237781) (lf 8264898035527627112476) (lf 121510599237781) (lf 121510599237781)) (node (lf 16846266603) (lf 8412724209487914467392) (lf 16846266603) (lf 16846266603))) (node (node (lf 85837127663781805736280084) (lf 3539287) (lf 108861583835156) (lf 85837127663781805736280084)) (node (lf 8120639541) (lf 1035933476740448320) (lf 8120639541) (lf 8120639541)) (node (lf 123709622493337) (lf 8855446047466539712540) (lf 123709622493337) (lf 123709622493337)) (node (lf 1007715) (lf 666607519627640840) (lf 1007715) (lf 1007715)))) (node (node (node (lf 4764852231) (lf 16846119099) (lf 8117414143935113560072) (lf 4764852231)) (node (lf 123708011454617) (lf 1026927927625547800) (lf 118757993938976) (lf 123708011454617)) (node (lf 12953575583) (lf 1135033559263707238) (lf 12953575583) (lf 12953575583)) (node (lf 53332689952801) (lf 8412553059507934543912) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 83418980732527781374738436) (lf 3293443) (lf 120952453464076) (lf 83418980732527781374738436)) (node (lf 101716168319113) (lf 1116979578335592478) (lf 1071984262045827120) (lf 101716168319113)) (node (lf 128107668906121) (lf 8486340027006813945880) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870067985174806694) (lf 8265042163909842763828) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 119309428007049) (lf 3211569) (lf 78073916162062) (lf 119309428007049)) (node (lf 1532083) (lf 900827139937992756) (lf 1532083) (lf 1532083)) (node (lf 122610110882003) (lf 7084360458003596869660) (lf 122610110882003) (lf 122610110882003)) (node (lf 16980517101) (lf 8855401035659521736776) (lf 16980517101) (lf 16980517101))) (node (node (lf 990895282853224596) (lf 3457381) (lf 8781641052375011262484) (lf 990895282853224596)) (node (lf 16711622809) (lf 1026930679290298440) (lf 16711622809) (lf 16711622809)) (node (lf 16846135515) (lf 9372080982320913285148) (lf 16846135515) (lf 16846135515)) (node (lf 1859795) (lf 990873289868673044) (lf 1859795) (lf 1859795)))) (node (node (node (lf 9740205152082650513412) (lf 1139548161054703804) (lf 78073915621388) (lf 9740205152082650513412)) (node (lf 10773348921001831055364) (lf 878297595318222876) (lf 120957285662756) (lf 10773348921001831055364)) (node (lf 70922862567457) (lf 5829873772398985314328) (lf 70922862567457) (lf 70922862567457)) (node (lf 123709890961569) (lf 9150593959243499175976) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 7822122132367603810436) (lf 3244301) (lf 15972810764) (lf 7822122132367603810436)) (node (lf 8633913991695749628042) (lf 954855489308098600) (lf 13288210502) (lf 8633913991695749628042)) (node (lf 761937) (lf 8412679151501408124952) (lf 761937) (lf 761937)) (node (lf 66527500738601) (lf 8486403096093294919738) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 102814874558611) (lf 3522871) (lf 8781343814799604269076) (lf 102814874558611)) (node (lf 6936804533563976614036) (lf 1144013270727770164) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526426882133) (lf 8486340029205837201436) (lf 66526426882133) (lf 66526426882133)) (node (lf 140203907735759) (lf 8265105231896812109908) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88521357582479) (lf 3482023) (lf 7969759136447480545306) (lf 88521357582479)) (node (lf 9224227824150620029082) (lf 1026937276360065108) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218715) (lf 9150368773764572102686) (lf 139103322218715) (lf 139103322218715)) (node (lf 16712114405) (lf 93467078713386) (lf 16712114405) (lf 16712114405))))) (node (node (node (node (lf 1138821) (lf 70926621024345) (lf 15973376110) (lf 1138821)) (node (lf 35736342749209) (lf 3383707) (lf 127553684439066) (lf 35736342749209)) (node (lf 12685107381) (lf 1117010368419266646) (lf 12685107381) (lf 12685107381)) (node (lf 1576329145255452702) (lf 8265042151815214858270) (lf 1576329145255452702) (lf 1576329145255452702))) (node (node (lf 148437157003279) (lf 70927023841393) (lf 891797393312530444) (lf 148437157003279)) (node (lf 6912548903) (lf 1080971123422527516) (lf 93467078950954) (lf 6912548903)) (node (lf 56630687899719) (lf 7822131139562495524888) (lf 56630687899719) (lf 56630687899719)) (node (lf 13134604257418382426148) (lf 9150422825756193669166) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 7895918115861830975622) (lf 3326235) (lf 8559955861018387841038) (lf 7895918115861830975622)) (node (lf 91277957943850287122169894) (lf 837765197531136046) (lf 14899216478) (lf 91277957943850287122169894)) (node (lf 14698569875) (lf 8264852999531353325596) (lf 14698569875) (lf 14698569875)) (node (lf 136904835899561) (lf 9298239979323086733370) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 51131384569883) (lf 3244369) (lf 846758097833033748) (lf 51131384569883)) (node (lf 1466519) (lf 1144016569262653498) (lf 1466519) (lf 1466519)) (node (lf 123709622509781) (lf 7896161312436369653788) (lf 123709622509781) (lf 123709622509781)) (node (lf 70926084153393) (lf 9372063005305799114848) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 1409359877) (lf 2056315) (lf 8191020976244990836744) (lf 1409359877)) (node (lf 106113677910169) (lf 837753102903230488) (lf 8191120068630932701216) (lf 106113677910169)) (node (lf 4362592315) (lf 1035953271707844708) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918371161194654) (lf 9372026940224896368670) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 14161191059) (lf 70926621089857) (lf 90165322481676) (lf 14161191059)) (node (lf 31339370061861) (lf 878307491057238046) (lf 108857020432432) (lf 31339370061861)) (node (lf 57730333745223) (lf 7896017195049270280216) (lf 57730333745223) (lf 57730333745223)) (node (lf 108203214782563847118798886) (lf 8264979113515059462196) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 88520954929289) (lf 3375401) (lf 990869989521489934) (lf 88520954929289)) (node (lf 1369129474381430824) (lf 1080971124630487086) (lf 122054381387856) (lf 1369129474381430824)) (node (lf 990910679573217428) (lf 9150341751067296202780) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16040943787) (lf 9298167925027583557696) (lf 16040943787) (lf 16040943787))) (node (node (lf 121506840682651) (lf 3211615) (lf 127553281785876) (lf 121506840682651)) (node (lf 3825541145) (lf 1116998270033264704) (lf 3825541145) (lf 3825541145)) (node (lf 136904298930377) (lf 8486529180390187106332) (lf 136904298930377) (lf 136904298930377)) (node (lf 111830139851395718072385586) (lf 1466380) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 11208302727) (lf 70926889361469) (lf 118756383326216) (lf 11208302727)) (node (lf 2885984291) (lf 1080971123154092056) (lf 10738466848) (lf 2885984291)) (node (lf 17114325179) (lf 1117024658312331376) (lf 17114325179) (lf 17114325179)) (node (lf 53332555800609) (lf 8265006128515753967656) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 99516071190675) (lf 3482023) (lf 8590327820) (lf 99516071190675)) (node (lf 828755251310133384) (lf 1144001176099864606) (lf 120958896275516) (lf 828755251310133384)) (node (lf 1044953874296258696) (lf 8855301930079440338968) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 57731273498697) (lf 8855446060660679245876) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7969822186296669536392) (lf 3326257) (lf 1044913187466313742) (lf 7969822186296669536392)) (node (lf 33538661720085) (lf 1008905281906409524) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 8264952078723155656732) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826572574823) (lf 9150593976835685220424) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 52229017165847) (lf 3408231) (lf 720660605996105754) (lf 52229017165847)) (node (lf 34638576050203) (lf 1080973874818842696) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070875) (lf 7084306415907579953182) (lf 14967070875) (lf 14967070875)) (node (lf 2007157) (lf 98416626106394) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13490004103) (lf 1139544861982818492) (lf 81367081844748) (lf 13490004103)) (node (lf 99517145063587) (lf 878304192388087836) (lf 1071946878650286116) (lf 99517145063587)) (node (lf 96718788228421268288241696) (lf 6862891440528599253016) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 123709958062240) (lf 8855464068462118993960) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 7822230220957885309060) (lf 3211535) (lf 120952453726220) (lf 7822230220957885309060)) (node (lf 15906349221) (lf 1008898684836642856) (lf 127556637229126) (lf 15906349221)) (node (lf 892941) (lf 8486511163792654336024) (lf 892941) (lf 892941)) (node (lf 62129453998121) (lf 8412670162993851039802) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 120409073868947) (lf 3506491) (lf 87970862596116) (lf 120409073868947)) (node (lf 9002857884217955877012) (lf 900822189384204346) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348761) (lf 9371783744745506291740) (lf 53332287348761) (lf 53332287348761)) (node (lf 8855513644349823500462) (lf 9298167936022699835476) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 122608365609119) (lf 3375481) (lf 10335158298) (lf 122608365609119)) (node (lf 35738222026805) (lf 1080980471888609364) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218709) (lf 7896017198347805163550) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980549845) (lf 12013142064) (lf 16980549845) (lf 16980549845))))) (node (node (node (node (lf 1138823) (lf 113643749955258445950943288) (lf 16576938064) (lf 1138823)) (node (lf 53328528777241) (lf 3309953) (lf 8560181047596826542106) (lf 53328528777241)) (node (lf 12953559221) (lf 1026943869671735392) (lf 12953559221) (lf 12953559221)) (node (lf 140202833862871) (lf 9150548917749667250206) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 7600842271574514024582) (lf 70927023808609) (lf 999883785980035084) (lf 7600842271574514024582)) (node (lf 11342766243) (lf 1135014318951071772) (lf 1044928580629102634) (lf 11342766243)) (node (lf 127007486189767) (lf 8486213926217247342616) (lf 127007486189767) (lf 127007486189767)) (node (lf 130307497681061) (lf 8855446057362144362542) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 48930482233365) (lf 3408159) (lf 693632413309550606) (lf 48930482233365)) (node (lf 131403384938639) (lf 900815592314437678) (lf 1044943972181082182) (lf 131403384938639)) (node (lf 12544308438262711230546) (lf 9297870667660967264284) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136904835670185) (lf 8855337980866691924032) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 33537319477261) (lf 3375445) (lf 999880487445331988) (lf 33537319477261)) (node (lf 1368215) (lf 954868683447631936) (lf 1368215) (lf 1368215)) (node (lf 123709622509769) (lf 9298113862040845713436) (lf 123709622509769) (lf 123709622509769)) (node (lf 132507124990184) (lf 9150666049822886068324) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 2483200005) (lf 17114833147) (lf 8117261021547782684680) (lf 2483200005)) (node (lf 10805813401) (lf 900803497686532120) (lf 10737811488) (lf 10805813401)) (node (lf 4228341807) (lf 1117018065000661092) (lf 4228341807) (lf 4228341807)) (node (lf 1843297) (lf 8264925063722461151272) (lf 1843297) (lf 1843297))) (node (node (lf 1220629) (lf 116061638510497148122693696) (lf 93463857414156) (lf 1220629)) (node (lf 57727649128457) (lf 963857191004717086) (lf 120952453726256) (lf 57727649128457)) (node (lf 48933703852041) (lf 8855247886883911794712) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407277777095) (lf 9150422829054728552500) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 101715631349909) (lf 3162411) (lf 120955809267726) (lf 101715631349909)) (node (lf 11216124835161333678120) (lf 1135014320159031342) (lf 990910673867997272) (lf 11216124835161333678120)) (node (lf 1098999269854716052) (lf 7084333436405832597532) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 1639378441600868452) (lf 9298239982621621616704) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 103914654638229) (lf 3318163) (lf 972858889278717972) (lf 103914654638229)) (node (lf 12416622761) (lf 1144019867797536832) (lf 12416622761) (lf 12416622761)) (node (lf 9150593986187843240136) (lf 8855473069064303984668) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 2007251) (lf 16576937996) (lf 2007251) (lf 2007251)))) (node (node (node (lf 13355835527) (lf 139105067180253) (lf 8560181037701221892104) (lf 13355835527)) (node (lf 15235063971) (lf 1135014318682636312) (lf 1044923083070963744) (lf 15235063971)) (node (lf 9371810785588751483038) (lf 1144046256076603504) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 53332287299617) (lf 8412616109902717845544) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 117110136283283) (lf 3178761) (lf 103362683437068) (lf 117110136283283)) (node (lf 1044936279962452104) (lf 810740301231980584) (lf 130854501072956) (lf 1044936279962452104)) (node (lf 1925327) (lf 9150485864056349065240) (lf 1925327) (lf 1925327)) (node (lf 62129454243881) (lf 9372026952319524274228) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 32437673631771) (lf 3473717) (lf 693635709696950292) (lf 32437673631771)) (node (lf 93091568007182266614972436) (lf 1035926879670681652) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122609976533143) (lf 9150395794262824747036) (lf 122609976533143) (lf 122609976533143)) (node (lf 1648386740367253606) (lf 9150611991234194735176) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 52228882915343) (lf 3309929) (lf 8191075029336124031002) (lf 52228882915343)) (node (lf 94905178124558541550665754) (lf 1135017070347386952) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 8855193846986918133790) (lf 1810525) (lf 1810525)) (node (lf 8121131061) (lf 12013830180) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 13490135177) (lf 115457138711704186634747966) (lf 81369229328396) (lf 13490135177)) (node (lf 125906229436579) (lf 900827138327379996) (lf 93467078688810) (lf 125906229436579)) (node (lf 106115691421857) (lf 8264843990133075312664) (lf 106115691421857) (lf 106115691421857)) (node (lf 6913024035) (lf 9150620980841263448104) (lf 6913024035) (lf 6913024035))) (node (node (lf 2080563207) (lf 3227925) (lf 990910671452045324) (lf 2080563207)) (node (lf 129754989936804) (lf 1035920282600914984) (lf 14764703824) (lf 129754989936804)) (node (lf 16040845519) (lf 9371954879332323426328) (lf 16040845519) (lf 16040845519)) (node (lf 136904835916005) (lf 9150548933142830039098) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 8043618171440365453450) (lf 3375425) (lf 8781370836397368541204) (lf 8043618171440365453450)) (node (lf 417815) (lf 963877535123947578) (lf 417815) (lf 417815)) (node (lf 53332287332425) (lf 8265006121918684200988) (lf 53332287332425) (lf 53332287332425)) (node (lf 70926084202605) (lf 9372081013107238862932) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 122606218043535) (lf 3473785) (lf 999883785980215322) (lf 122606218043535)) (node (lf 68723570860085) (lf 1135023667417153620) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030266232520916) (lf 9150395795362336374814) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16443416757) (lf 16577429564) (lf 16443416757) (lf 16443416757)))))) (node (node (node (node (node (lf 155653) (lf 974935) (lf 655411) (lf 155653)) (node (lf 8191210140627843104910) (lf 3375485) (lf 8560136011600552755226) (lf 8191210140627843104910)) (node (lf 68723570810909) (lf 1026938372113596502) (lf 68723570810909) (lf 68723570810909)) (node (lf 1826911) (lf 8412553054010376405022) (lf 1826911) (lf 1826911))) (node (node (lf 1269899) (lf 140203773386943) (lf 1071938082556772364) (lf 1269899)) (node (lf 12148056197) (lf 1008892087766876188) (lf 127554758180906) (lf 12148056197)) (node (lf 106115624304800) (lf 9297861658262689251352) (lf 106115624304800) (lf 106115624304800)) (node (lf 8634112179769926238370) (lf 6862999539014284247086) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10268893319) (lf 3424537) (lf 120954869743628) (lf 10268893319)) (node (lf 26941189349391) (lf 1116999921246863400) (lf 1048656) (lf 26941189349391)) (node (lf 1728595) (lf 9298275989428408090648) (lf 1728595) (lf 1728595)) (node (lf 136904835915977) (lf 9298167921729048674362) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 33537319477275) (lf 3162439) (lf 8191093040436098662420) (lf 33537319477275)) (node (lf 1515699) (lf 1035935129162006586) (lf 1515699) (lf 1515699)) (node (lf 66526426865689) (lf 9371810766343270563868) (lf 66526426865689) (lf 66526426865689)) (node (lf 62129856913457) (lf 8855464099248444571744) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1335435) (lf 136905641107641) (lf 1044909887320064008) (lf 1335435)) (node (lf 10625756967207516225560) (lf 878288798956634136) (lf 972862190498021402) (lf 10625756967207516225560)) (node (lf 139101174472861) (lf 1117015862219309152) (lf 139101174472861) (lf 139101174472861)) (node (lf 122610245099679) (lf 9150593953745941037086) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1310862) (lf 70926889590897) (lf 10737680396) (lf 1310862)) (node (lf 15503581351) (lf 783713205909569566) (lf 13288128560) (lf 15503581351)) (node (lf 8486430125394151096454) (lf 8264898033328603856920) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041039229092) (lf 9150620984139798331438) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 84628054252200188107210772) (lf 3277089) (lf 720654014295048206) (lf 84628054252200188107210772)) (node (lf 1071961176664260750) (lf 1008901983371526190) (lf 999917870841004112) (lf 1071961176664260750)) (node (lf 121510599237843) (lf 7084306414808068325404) (lf 121510599237843) (lf 121510599237843)) (node (lf 9150666052578913616040) (lf 9298113881832055013440) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 51131384569877) (lf 3424599) (lf 8117414150532183326740) (lf 51131384569877)) (node (lf 4362543157) (lf 1008913531800387648) (lf 4362543157) (lf 4362543157)) (node (lf 136903762043033) (lf 9371909845535072895004) (lf 136903762043033) (lf 136903762043033)) (node (lf 958563) (lf 9372063014101892137072) (lf 958563) (lf 958563)))) (node (node (node (lf 4764803079) (lf 17114816731) (lf 8560054936911655288840) (lf 4764803079)) (node (lf 123708011454621) (lf 1008889888743620632) (lf 8191201133424225517600) (lf 123708011454621)) (node (lf 8523341855) (lf 1080990367493259366) (lf 8523341855) (lf 8523341855)) (node (lf 70925010329689) (lf 7379535391378320605224) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 46732801155093) (lf 3219847) (lf 108856349163532) (lf 46732801155093)) (node (lf 92919941079177) (lf 1035935127282958366) (lf 999920069864292400) (lf 92919941079177)) (node (lf 128107668906183) (lf 7896044216647034552344) (lf 128107668906183) (lf 128107668906183)) (node (lf 9076870068535266394278) (lf 8265006135112823734324) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 101715631349897) (lf 3326251) (lf 8560181040999756775438) (lf 101715631349897)) (node (lf 417827) (lf 864790093830291508) (lf 417827) (lf 417827)) (node (lf 103367511432038939215151126) (lf 9150368772665060474908) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980484331) (lf 8855392028460266979400) (lf 16980484331) (lf 16980484331))) (node (node (lf 990879889489084564) (lf 3514795) (lf 8117540251321749930004) (lf 990879889489084564)) (node (lf 16711688377) (lf 1008916277022687304) (lf 16711688377) (lf 16711688377)) (node (lf 9150593986187708924056) (lf 9372026939125384740892) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 2056419) (lf 81371846803476) (lf 2056419) (lf 2056419)))) (node (node (node (lf 40134926082057) (lf 139104664395965) (lf 9529573388) (lf 40134926082057)) (node (lf 55528894308389) (lf 756690508633669660) (lf 8117414159328276348964) (lf 55528894308389)) (node (lf 70922862583841) (lf 1144050657881211000) (lf 70922862583841) (lf 70922862583841)) (node (lf 123710025212121) (lf 8265096200508301541416) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 117110136348821) (lf 3326217) (lf 14898937868) (lf 117110136348821)) (node (lf 163831125205026) (lf 878307491728326696) (lf 990895280705208380) (lf 163831125205026)) (node (lf 1794187) (lf 9150539907251877609496) (lf 1794187) (lf 1794187)) (node (lf 62129454227529) (lf 8855301948771138011194) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1270046982769172498) (lf 3424567) (lf 8117261028144852451348) (lf 1270046982769172498)) (node (lf 103915996881045) (lf 1116999922052169780) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 7896044218846057807900) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507192090799) (lf 9372026963314640552008) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 88521357615247) (lf 3285391) (lf 738675006653104154) (lf 88521357615247)) (node (lf 138001260044443) (lf 1008922874092453972) (lf 138001260044443) (lf 138001260044443)) (node (lf 8389369941) (lf 7895990176750040891422) (lf 8389369941) (lf 8389369941)) (node (lf 7852564533) (lf 16577282090) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 286739) (lf 2023639) (lf 15570722920) (lf 286739)) (node (lf 18144022470681) (lf 3473789) (lf 118757591285786) (lf 18144022470681)) (node (lf 106115557187765) (lf 1080981567642140758) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825364418591) (lf 8265006123018195828766) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 25840603750407) (lf 1148553160883421374) (lf 84665616777228) (lf 25840603750407)) (node (lf 8412526037914533249156) (lf 1035913685531148316) (lf 8117459198623085019178) (lf 8412526037914533249156)) (node (lf 1728707) (lf 6641539518842936737816) (lf 1728707) (lf 1728707)) (node (lf 107598678076773038304280612) (lf 8264979110216524578862) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10671546503) (lf 3162395) (lf 5903624714399380570126) (lf 10671546503)) (node (lf 25841409253391) (lf 1144021519011135528) (lf 14496563288) (lf 25841409253391)) (node (lf 14295916691) (lf 6862900449926877265948) (lf 14295916691) (lf 14295916691)) (node (lf 132506789388489) (lf 9298185936127558189114) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 51129237069845) (lf 3490121) (lf 8117333085738890510356) (lf 51129237069845)) (node (lf 2023609) (lf 1116999922454822970) (lf 2023609) (lf 2023609)) (node (lf 66526426767385) (lf 9150485866255372320796) (lf 66526426767385) (lf 66526426767385)) (node (lf 70926084186161) (lf 9298240000213807661152) (lf 70926084186161) (lf 70926084186161)))) (node (node (node (lf 1597603) (lf 1121531563521802424) (lf 81372987424776) (lf 1597603)) (node (lf 106113677910173) (lf 878297595049787416) (lf 1044919784536080410) (lf 106113677910173)) (node (lf 16980091037) (lf 1144037459983581280) (lf 16980091037) (lf 16980091037)) (node (lf 140202699514015) (lf 9150611968144450551838) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 1812111379) (lf 70926889525313) (lf 90163174998028) (lf 1812111379)) (node (lf 57727112241189) (lf 837756401438113822) (lf 15570108464) (lf 57727112241189)) (node (lf 48933703852103) (lf 9297942723055982067736) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 7379535397975390371892) (lf 1892455) (lf 1892455))) (node (node (lf 88520954929301) (lf 3227941) (lf 846754799298150414) (lf 88520954929301)) (node (lf 62125695688745) (lf 1035923581135798318) (lf 1044956066809086032) (lf 62125695688745)) (node (lf 134704738771093) (lf 8412471988117571960860) (lf 134704738771093) (lf 134704738771093)) (node (lf 15906726059) (lf 8486511185782886891584) (lf 15906726059) (lf 15906726059))) (node (node (lf 85837127663781805736280076) (lf 3227993) (lf 9932767252) (lf 85837127663781805736280076)) (node (lf 4362543145) (lf 1035935129564659776) (lf 4362543145) (lf 4362543145)) (node (lf 136903762026697) (lf 9150593952646429409308) (lf 136903762026697) (lf 136903762026697)) (node (lf 1007699) (lf 9127223304) (lf 1007699) (lf 1007699)))) (node (node (node (lf 4764917767) (lf 9372081034554964132026) (lf 8560136001704948105224) (lf 4764917767)) (node (lf 15101075617) (lf 1035911486507892760) (lf 120957017227296) (lf 15101075617)) (node (lf 17114341567) (lf 1135033563021803622) (lf 17114341567) (lf 17114341567)) (node (lf 70925010329633) (lf 8486340035802906968104) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 83418980840616371656237074) (lf 3318163) (lf 122052099309580) (lf 83418980840616371656237074)) (node (lf 128105521160357) (lf 1116999920575774750) (lf 108864268189756) (lf 128105521160357)) (node (lf 127557845983430) (lf 9150422813661565763608) (lf 127557845983430) (lf 127557845983430)) (node (lf 1908841) (lf 8855337974269622157364) (lf 1908841) (lf 1908841))) (node (node (lf 6789122479188201341064) (lf 3244337) (lf 972855593428254734) (lf 6789122479188201341064)) (node (lf 1466531) (lf 954862086377865268) (lf 1466531) (lf 1466531)) (node (lf 119311441748167) (lf 7379508363183486566428) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980484325) (lf 9150548940839411433544) (lf 16980484325) (lf 16980484325))) (node (node (lf 1302559) (lf 3506533) (lf 990873290472652820) (lf 1302559)) (node (lf 9150449853405299277976) (lf 1035937874786959432) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14832853147) (lf 6420223629252828135454) (lf 14832853147) (lf 14832853147)) (node (lf 1859763) (lf 1044916485397217300) (lf 1859763) (lf 1859763)))) (node (node (node (lf 9740205152083657170950) (lf 1139548161054572732) (lf 693635708220506124) (lf 9740205152083657170950)) (node (lf 10773348927598900822020) (lf 810733704162213916) (lf 127554355527716) (lf 10773348927598900822020)) (node (lf 70922862469153) (lf 6198808653873847435288) (lf 70922862469153) (lf 70922862469153)) (node (lf 123709958095064) (lf 9298167911833444024360) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 7822230220957885309074) (lf 3260685) (lf 1048588) (lf 7822230220957885309074)) (node (lf 12684976293) (lf 954870334661230632) (lf 118760544075846) (lf 12684976293)) (node (lf 893009) (lf 9150548914451132366872) (lf 893009) (lf 893009)) (node (lf 57731139051561) (lf 9150485882748046737466) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 120407060603027) (lf 3359035) (lf 693635715065659412) (lf 120407060603027)) (node (lf 9002857885867424759972) (lf 1144021519816441908) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106603545) (lf 8855274910680699322396) (lf 48934106603545) (lf 48934106603545)) (node (lf 140203907735727) (lf 9150548947436481200212) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 122606352326807) (lf 3359091) (lf 8117333089037425393690) (lf 122606352326807)) (node (lf 9224218816401005428890) (lf 1035944471856726100) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709890977949) (lf 6862999530218191224862) (lf 123709890977949) (lf 123709890977949)) (node (lf 16712114389) (lf 135802302988336) (lf 16712114389) (lf 16712114389))))) (node (node (node (node (lf 1204357) (lf 70926621024313) (lf 16577839214) (lf 1204357)) (node (lf 53328528793625) (lf 3408255) (lf 10335813658) (lf 53328528793625)) (node (lf 139100906021045) (lf 1135024763170685014) (lf 139100906021045) (lf 139100906021045)) (node (lf 12913288357932668993566) (lf 9371846796239801221150) (lf 12913288357932668993566) (lf 12913288357932668993566))) (node (node (lf 1215997190170861574) (lf 70927023841377) (lf 84667764260876) (lf 1215997190170861574)) (node (lf 6912532515) (lf 1116978478823964700) (lf 972870986591043626) (lf 6912532515)) (node (lf 1468229559387750471) (lf 7895918115857467949080) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 13134604257418583777316) (lf 8855301942174068244526) (lf 13134604257418583777316) (lf 13134604257418583777316))) (node (node (lf 1253401) (lf 3440925) (lf 8781316789903305113614) (lf 1253401)) (node (lf 96218744414351) (lf 878304193596047406) (lf 130857453863016) (lf 96218744414351)) (node (lf 8043744303020015894674) (lf 8412426952121298173980) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905372803273) (lf 9298276008120105762874) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 18143888187405) (lf 3260753) (lf 9932505108) (lf 18143888187405)) (node (lf 1564839) (lf 1144021520219095098) (lf 1564839) (lf 1564839)) (node (lf 119311441764553) (lf 8265096193911231774748) (lf 119311441764553) (lf 119311441764553)) (node (lf 62129454063665) (lf 9372081019704308629600) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 2483101701) (lf 8523849851) (lf 8559955857719852957704) (lf 2483101701)) (node (lf 12953329823) (lf 878304192119652376) (lf 8781415878990712094752) (lf 12953329823)) (node (lf 4362592303) (lf 1080989264223535204) (lf 4362592303) (lf 4362592303)) (node (lf 9371954918371161129118) (lf 9298275992726942973982) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 10403111059) (lf 70926620958785) (lf 990882084149297164) (lf 10403111059)) (node (lf 26940786647049) (lf 900806796221415454) (lf 990900775847247920) (lf 26940786647049)) (node (lf 48933166964745) (lf 8264952076524132401176) (lf 48933166964745) (lf 48933166964745)) (node (lf 108203214755541699262988326) (lf 8412553066105004310580) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 119307817394327) (lf 3424553) (lf 78073915899918) (lf 119307817394327)) (node (lf 11216124835161333678120) (lf 1116988374428614702) (lf 127551939608656) (lf 11216124835161333678120)) (node (lf 9003002018649834406036) (lf 9297915703657241051164) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 15772442795) (lf 9371954901322555981888) (lf 15772442795) (lf 15772442795))) (node (node (lf 103914386186389) (lf 3244383) (lf 130851816718356) (lf 103914386186389)) (node (lf 8120639529) (lf 1116999922857476160) (lf 8120639529) (lf 8120639529)) (node (lf 123709622395033) (lf 8855464061865049227292) (lf 123709622395033) (lf 123709622395033)) (node (lf 2023669) (lf 974860) (lf 2023669) (lf 2023669)))) (node (node (node (lf 13355786375) (lf 114852675792889672658419772) (lf 120955406614536) (lf 13355786375)) (node (lf 87650737709102135901454371) (lf 1116976279800709144) (lf 8560181050895361425440) (lf 87650737709102135901454371)) (node (lf 12819226783) (lf 1117024662070427760) (lf 12819226783) (lf 12819226783)) (node (lf 70925010313297) (lf 8855301938875533361192) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 117108257235091) (lf 3514795) (lf 12616957964) (lf 117108257235091)) (node (lf 1044936279962468516) (lf 1144021518340046878) (lf 122058407919676) (lf 1044936279962468516)) (node (lf 127557845983368) (lf 9298023787849274884120) (lf 127557845983368) (lf 127557845983368)) (node (lf 57731273498665) (lf 9298167918430513791028) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7969822190145161576584) (lf 3375413) (lf 5903651739295679725588) (lf 7969822190145161576584)) (node (lf 93089501971846011145191444) (lf 1008913530995081268) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122609976631495) (lf 8412526031313100505116) (lf 122609976631495) (lf 122609976631495)) (node (lf 62129856897071) (lf 9371954905720602493000) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 52229017165839) (lf 3424615) (lf 6936696432321592819738) (lf 52229017165839)) (node (lf 67623924883483) (lf 1117002668079775816) (lf 67623924883483) (lf 67623924883483)) (node (lf 14698569883) (lf 8264898036627138740254) (lf 14698569883) (lf 14698569883)) (node (lf 8389599349) (lf 1112511164086730778) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 11342520453) (lf 2089087) (lf 846758097832804364) (lf 11342520453)) (node (lf 125905424130211) (lf 864776899690758172) (lf 8560280132286187012132) (lf 125905424130211)) (node (lf 96718788228421268288176160) (lf 7084252369413516525592) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 123709823844512) (lf 9150611973642008690728) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 1237015) (lf 3244303) (lf 122052099571724) (lf 1237015)) (node (lf 12617859236) (lf 1008913530189774888) (lf 130855172161606) (lf 12617859236)) (node (lf 14966972615) (lf 8855446045267516456984) (lf 14966972615) (lf 14966972615)) (node (lf 66527500509225) (lf 8486457139288823463994) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 6862900449933387776138) (lf 3178813) (lf 720657309608706068) (lf 6862900449933387776138)) (node (lf 516153) (lf 900827140340645946) (lf 516153) (lf 516153)) (node (lf 66526426882121) (lf 7379562406379015110684) (lf 66526426882121) (lf 66526426882121)) (node (lf 9372026984762365821102) (lf 9150666041026793046100) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 87421577519247) (lf 3408249) (lf 84667764441114) (lf 87421577519247)) (node (lf 35738222026781) (lf 1117009265149542484) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890928797) (lf 8264952079822667284510) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980549813) (lf 8590352432) (lf 16980549813) (lf 16980549813))))) (node (node (node (node (lf 1204359) (lf 113643749955258445950812216) (lf 693629111150673928) (lf 1204359)) (node (lf 53330676293661) (lf 3342721) (lf 990876586591518746) (lf 53330676293661)) (node (lf 106115557138589) (lf 1026943873429831776) (lf 106115557138589) (lf 106115557138589)) (node (lf 123710025162911) (lf 9298122870339612098590) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 10805698697) (lf 70927023808577) (lf 1044919782924828684) (lf 10805698697)) (node (lf 11745435815) (lf 1144000076588236828) (lf 12616958000) (lf 11745435815)) (node (lf 127008023060679) (lf 9150296712871999160344) (lf 127008023060679) (lf 127008023060679)) (node (lf 134706081112293) (lf 9150593962542034059310) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 48929945329673) (lf 3440927) (lf 7969687072256372719630) (lf 48929945329673)) (node (lf 131404458745999) (lf 954858787842981934) (lf 8191327255104513048646) (lf 131404458745999)) (node (lf 12544200349672429731860) (lf 9371657643955939688476) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 9150666052579048063176) (lf 9371846814931498893376) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 51129505521677) (lf 3391829) (lf 1044916484390125588) (lf 51129505521677)) (node (lf 2023591) (lf 954870336271843392) (lf 2023591) (lf 2023591)) (node (lf 136904298930391) (lf 8265105201110486532124) (lf 136904298930391) (lf 136904298930391)) (node (lf 16175186156) (lf 9298276031209849946212) (lf 16175186156) (lf 16175186156)))) (node (node (node (lf 10000343173) (lf 16980599019) (lf 8559982879317617229832) (lf 10000343173)) (node (lf 106113677893785) (lf 900827138058944536) (lf 990879885126139936) (lf 106113677893785)) (node (lf 4228341791) (lf 1135032459752079460) (lf 4228341791) (lf 4228341791)) (node (lf 53332690051161) (lf 9150368779262130241576) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 29138736029715) (lf 116061638510494949099438144) (lf 999892582073188364) (lf 29138736029715)) (node (lf 89462576903014139050622984) (lf 1008893187278503966) (lf 122052099571760) (lf 89462576903014139050622984)) (node (lf 57729796874249) (lf 9297969744653746339864) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407277777063) (lf 9297996781644673400884) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 119307817394325) (lf 3195179) (lf 127552879132686) (lf 119307817394325)) (node (lf 1369155863667154984) (lf 1144009972192886830) (lf 999917873122754648) (lf 1369155863667154984)) (node (lf 1761367) (lf 7822203199355556839452) (lf 1761367) (lf 1761367)) (node (lf 132507057873125) (lf 9372026958916594040896) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 121506840682645) (lf 3342687) (lf 990873288056635412) (lf 121506840682645)) (node (lf 12416622745) (lf 1144021520621748288) (lf 12416622745) (lf 12416622745)) (node (lf 8265118743802991411352) (lf 9150620974244193681436) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 2007219) (lf 16577052686) (lf 2007219) (lf 2007219)))) (node (node (node (lf 13355901063) (lf 139105067180221) (lf 8560262102494514708488) (lf 13355901063)) (node (lf 11476983971) (lf 1143997877564981272) (lf 93469494558756) (lf 11476983971)) (node (lf 1581121) (lf 1144046259834699888) (lf 1581121) (lf 1581121)) (node (lf 70925010280481) (lf 8486403086197690269736) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 99516339658901) (lf 3211529) (lf 13288128524) (lf 99516339658901)) (node (lf 1400875) (lf 878300894658461736) (lf 12617515068) (lf 1400875)) (node (lf 1695883) (lf 9371846792941266337816) (lf 1695883) (lf 1695883)) (node (lf 66527500755017) (lf 9298276004821570879540) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 32437673615379) (lf 3506485) (lf 6936669407425293664276) (lf 32437673615379)) (node (lf 93091568025196665124454420) (lf 1035935128759353396) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571270) (lf 9297969746852769595420) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1648379043718676526) (lf 9371972920119112007752) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 86440483642843358226989070) (lf 3195245) (lf 8560009910810986151962) (lf 86440483642843358226989070)) (node (lf 103916399583387) (lf 1144024265844047944) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057749) (lf 9150341752166807830558) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389566565) (lf 16577232932) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 13490266249) (lf 115457138711704186634616894) (lf 972858889278226444) (lf 13490266249)) (node (lf 12148088997) (lf 954848892238331932) (lf 108863060230186) (lf 12148088997)) (node (lf 106115557171361) (lf 8412417942723020161048) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504023779) (lf 9150666016837537234984) (lf 15504023779) (lf 15504023779))) (node (node (lf 5838725143) (lf 3277077) (lf 999917870841004044) (lf 5838725143)) (node (lf 15839232164) (lf 1035935127954047016) (lf 14898937936) (lf 15839232164)) (node (lf 14966972559) (lf 8486529178191163850776) (lf 14966972559) (lf 14966972559)) (node (lf 128108608659625) (lf 8412724206189379584058) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 8043618172539877081226) (lf 3408193) (lf 720657312829931540) (lf 8043618172539877081226)) (node (lf 516119) (lf 1008908580441292858) (lf 516119) (lf 516119)) (node (lf 66526963769429) (lf 8412580074508629049372) (lf 66526963769429) (lf 66526963769429)) (node (lf 62129856946257) (lf 8855446079352376918102) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 122608365592719) (lf 3506553) (lf 1062934181702926362) (lf 122608365592719)) (node (lf 68723570860061) (lf 1144030862913814612) (lf 68723570860061) (lf 68723570860061)) (node (lf 1008927827197329564) (lf 9297969747952281223198) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9298276040562678857908) (lf 1112511166368432188) (lf 9298276040562678857908) (lf 9298276040562678857908)))))) (node (node (node (node (node (lf 286725) (lf 2040055) (lf 1466448) (lf 286725)) (node (lf 8191210140627843072142) (lf 3391869) (lf 8781496940485470027802) (lf 8191210140627843072142)) (node (lf 11658630518499585720348) (lf 1026938375871692886) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 69825498701911) (lf 8486340030305348829214) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 1400971) (lf 1148555360443678942) (lf 81372450553868) (lf 1400971)) (node (lf 15369412773) (lf 1008913529384468508) (lf 130853293113386) (lf 15369412773)) (node (lf 106115624272032) (lf 9371648634557661675544) (lf 106115624272032) (lf 106115624272032)) (node (lf 1876069) (lf 8264952088618760306734) (lf 1876069) (lf 1876069))) (node (node (lf 14429659287) (lf 3473689) (lf 1044957166320730124) (lf 14429659287)) (node (lf 61026184060971) (lf 1134999474403246120) (lf 120960775323736) (lf 61026184060971)) (node (lf 5839167571) (lf 6198817663272125448220) (lf 5839167571) (lf 5839167571)) (node (lf 136904835915945) (lf 9371954898024021098554) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 51129505521691) (lf 3227975) (lf 8560027921910960783380) (lf 51129505521691)) (node (lf 1564857) (lf 1080966174479351866) (lf 1564857) (lf 1564857)) (node (lf 66526963769417) (lf 8265042150715703230492) (lf 66526963769417) (lf 66526963769417)) (node (lf 70926084202577) (lf 9298185957018279116896) (lf 70926084202577) (lf 70926084202577)))) (node (node (node (lf 1597579) (lf 136904835801273) (lf 5460875831733246869512) (lf 1597579)) (node (lf 10625756967207516209176) (lf 756688309610414104) (lf 8191345245313766752282) (lf 10625756967207516209176)) (node (lf 12685058205) (lf 1117015865977405536) (lf 12685058205) (lf 12685058205)) (node (lf 140202699612319) (lf 9298167906335885885470) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1310856) (lf 70926889590881) (lf 990879885126008844) (lf 1310856)) (node (lf 15503515783) (lf 878297595452440606) (lf 655408) (lf 15503515783)) (node (lf 8486466154191170060422) (lf 8486258962213521129496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1062977070778040484) (lf 9298194936729743179822) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 84628054252196339615170568) (lf 3326241) (lf 90169483231246) (lf 84628054252196339615170568)) (node (lf 1071961176664227982) (lf 1008913530592428078) (lf 1044953867785797712) (lf 1071961176664227982)) (node (lf 121510330785941) (lf 7379454319987958022172) (lf 121510330785941) (lf 121510330785941)) (node (lf 16040960235) (lf 9371900858127027437632) (lf 16040960235) (lf 16040960235))) (node (node (lf 51131384569869) (lf 3473751) (lf 8560136008302017871892) (lf 51131384569869)) (node (lf 3825639465) (lf 1026926277485690944) (lf 3825639465) (lf 3825639465)) (node (lf 123709622493385) (lf 8412724189696705167388) (lf 123709622493385) (lf 123709622493385)) (node (lf 958547) (lf 9372081028500401651824) (lf 958547) (lf 958547)))) (node (node (node (lf 1543626759) (lf 17114816699) (lf 9127198728) (lf 1543626759)) (node (lf 12953329817) (lf 1008913529116033048) (lf 846764699466301472) (lf 12953329817)) (node (lf 12953575611) (lf 1117019160754192486) (lf 12953575611) (lf 12953575611)) (node (lf 53332690018337) (lf 7896044225443127574568) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 46732801187861) (lf 3227907) (lf 5369102348) (lf 46732801187861)) (node (lf 128104447402149) (lf 1080950781316562974) (lf 1044956066809086000) (lf 128104447402149)) (node (lf 119310502125705) (lf 8264979098121896673304) (lf 119310502125705) (lf 119310502125705)) (node (lf 9076843046387410583718) (lf 8855301945472603127860) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 119307817394313) (lf 3359023) (lf 972855590743834638) (lf 119307817394313)) (node (lf 417811) (lf 878307492533633076) (lf 417811) (lf 417811)) (node (lf 103367511405016791359471638) (lf 9297942725255005323292) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 139104396091621) (lf 9371900862525073948744) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 990895282853224602) (lf 3375461) (lf 8191345242015231868948) (lf 990895282853224602)) (node (lf 12416524441) (lf 1008916280780783688) (lf 12416524441) (lf 12416524441)) (node (lf 14967087323) (lf 9298275991627431346204) (lf 14967087323) (lf 14967087323)) (node (lf 2056403) (lf 846758101792555028) (lf 2056403) (lf 2056403)))) (node (node (node (lf 9740061028098481635332) (lf 139104127525053) (lf 891790796242665484) (lf 9740061028098481635332)) (node (lf 10773132748219717271556) (lf 878294296783290396) (lf 108862657576996) (lf 10773132748219717271556)) (node (lf 35738221944865) (lf 1144052853146370172) (lf 35738221944865) (lf 35738221944865)) (node (lf 123710025212065) (lf 9298113868637915480104) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 117110136283269) (lf 3178765) (lf 15570108428) (lf 117110136283269)) (node (lf 1342104577880973346) (lf 900812293779554344) (lf 999902479959965756) (lf 1342104577880973346)) (node (lf 1925259) (lf 9298113859841822457880) (lf 1925259) (lf 1925259)) (node (lf 62129454227497) (lf 8265042167208377647162) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 102815008792731) (lf 3473719) (lf 8191048004439824875540) (lf 102815008792731)) (node (lf 134702859460757) (lf 1135006071473012788) (lf 134702859460757) (lf 134702859460757)) (node (lf 1777753) (lf 8264979100320919928860) (lf 1777753) (lf 1777753)) (node (lf 140203907735783) (lf 9372062992111659581512) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 105014166282395) (lf 3309935) (lf 93468823470106) (lf 105014166282395)) (node (lf 7010609527555859234970) (lf 1008922877850550356) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718556701) (lf 8264925058224903012382) (lf 68725718556701) (lf 68725718556701)) (node (lf 7852433461) (lf 98417699848234) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 1161947396767268868) (lf 2039929) (lf 15570231400) (lf 1161947396767268868)) (node (lf 35736342749213) (lf 3539325) (lf 120956614574106) (lf 35736342749213)) (node (lf 12953559227) (lf 1080981571400237142) (lf 12953559227) (lf 12953559227)) (node (lf 1576329145255452758) (lf 8855301933377975222302) (lf 1576329145255452758) (lf 1576329145255452758))) (node (node (lf 148436083138566) (lf 9408965512754617893054) (lf 846761396367736844) (lf 148436083138566)) (node (lf 1368103) (lf 1035935127148740636) (lf 999892582073499690) (lf 1368103)) (node (lf 1859779) (lf 6862900447727854010392) (lf 1859779) (lf 1859779)) (node (lf 13134568226422340206628) (lf 8412553062806469427246) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 14429708439) (lf 3195163) (lf 81373390077966) (lf 14429708439)) (node (lf 61026049810447) (lf 810743599766863918) (lf 127558113624156) (lf 61026049810447)) (node (lf 14698602707) (lf 7822131141761518780444) (lf 14698602707) (lf 14698602707)) (node (lf 132506789388457) (lf 9150620990736868098106) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 33537051025421) (lf 3178833) (lf 8560054943508725055508) (lf 33537051025421)) (node (lf 1564851) (lf 1135009370007896122) (lf 1564851) (lf 1564851)) (node (lf 103972048137830297584173128) (lf 9298059818845317169180) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 62129722499121) (lf 9372026976508780085344) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 7158066364012550996100) (lf 9187586568371679461560) (lf 666607517010395144) (lf 7158066364012550996100)) (node (lf 123705863954589) (lf 810731505138958360) (lf 8117306070738196004896) (lf 123705863954589)) (node (lf 9298023808194401697948) (lf 1144037463741677664) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9371954918371161194702) (lf 9150620975343705309214) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 10134659219) (lf 70926889394241) (lf 846766893925957644) (lf 10134659219)) (node (lf 26940786663433) (lf 878304192522305566) (lf 15972810800) (lf 26940786663433)) (node (lf 57729796874311) (lf 6862999526919656341528) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029942616135) (lf 7822257255745224917044) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 84122774184073) (lf 3260709) (lf 9529851918) (lf 84122774184073)) (node (lf 62126769446959) (lf 1035935128356700206) (lf 120954869743696) (lf 62126769446959)) (node (lf 134705007206549) (lf 8486258964412544385052) (lf 134705007206549) (lf 134705007206549)) (node (lf 16040943843) (lf 8855446067257749012544) (lf 16040943843) (lf 16040943843))) (node (node (lf 85837127663781805736230924) (lf 3277145) (lf 120956211920916) (lf 85837127663781805736230924)) (node (lf 4362543129) (lf 1080969473014235200) (lf 4362543129) (lf 4362543129)) (node (lf 119311307448473) (lf 9298167905236374257692) (lf 119311307448473) (lf 119311307448473)) (node (lf 1007667) (lf 16576282636) (lf 1007667) (lf 1007667)))) (node (node (node (lf 9597689991) (lf 2072701) (lf 108860778528776) (lf 9597689991)) (node (lf 8265006124671624773784) (lf 1035935126880305176) (lf 122056528871456) (lf 8265006124671624773784)) (node (lf 12819325103) (lf 1144040758518464614) (lf 12819325103) (lf 12819325103)) (node (lf 53332555800657) (lf 9150422822457658785832) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 83418980840616371454885892) (lf 3416479) (lf 127550328537100) (lf 83418980840616371454885892)) (node (lf 128104447385737) (lf 1134993976845107230) (lf 12617121852) (lf 128104447385737)) (node (lf 118760746303624) (lf 9297996766251510611992) (lf 118760746303624) (lf 118760746303624)) (node (lf 62129454243941) (lf 9298059832039456702516) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7969714099905612644488) (lf 3260721) (lf 990869991937769486) (lf 7969714099905612644488)) (node (lf 1466515) (lf 954870335466537012) (lf 1466515) (lf 1466515)) (node (lf 122610110881991) (lf 7822230220953321111580) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135039063399416036) (lf 9371909869724328706120) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 18144022454287) (lf 3539301) (lf 8560289130689348747284) (lf 18144022454287)) (node (lf 1531963) (lf 1035937878545055816) (lf 1531963) (lf 1531963)) (node (lf 14967070931) (lf 6641584558137745408030) (lf 14967070931) (lf 14967070931)) (node (lf 1728691) (lf 98416625844250) (lf 1728691) (lf 1728691)))) (node (node (node (lf 9740205152083657170948) (lf 1139548160517701820) (lf 720657306387382284) (lf 9740205152083657170948)) (node (lf 10773348927599102173188) (lf 878300893853155356) (lf 130852890460196) (lf 10773348927599102173188)) (node (lf 96716463925156082222497824) (lf 6420169582758764707864) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1013431976714764448) (lf 9371954888128416448552) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 7822230218758660702340) (lf 3293453) (lf 990900775847247884) (lf 7822230218758660702340)) (node (lf 15906201765) (lf 963862688562855976) (lf 120959567364166) (lf 15906201765)) (node (lf 663565) (lf 9298122867041077215256) (lf 663565) (lf 663565)) (node (lf 66528037642313) (lf 9298059835337991585850) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 120409073885339) (lf 3391803) (lf 720657307461222420) (lf 120409073885339)) (node (lf 9002857885867424759956) (lf 864793392365174842) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348809) (lf 9150422815860589019164) (lf 53332287348809) (lf 53332287348809)) (node (lf 140203773452463) (lf 8855446078252865290324) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 105014166282383) (lf 3391859) (lf 765696607638601754) (lf 105014166282383)) (node (lf 9224227823600260169882) (lf 1035944475614822484) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766869) (lf 7379508364282998194206) (lf 139103053766869) (lf 139103053766869)) (node (lf 16712114357) (lf 1466416) (lf 16712114357) (lf 16712114357))))) (node (node (node (node (lf 1335429) (lf 70926620893241) (lf 122057803939920) (lf 1335429)) (node (lf 53330676293663) (lf 3178881) (lf 891797393983979546) (lf 53330676293663)) (node (lf 12685107357) (lf 1135024766928781398) (lf 12685107357) (lf 12685107357)) (node (lf 123710025195735) (lf 8265096195010743402526) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 11745353871) (lf 70927023841345) (lf 972862187813158924) (lf 11745353871)) (node (lf 6912598055) (lf 1116999920441557020) (lf 8191345254109859774506) (lf 6912598055)) (node (lf 1468220762355195910) (lf 8264852997332330070040) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 130307766132963) (lf 9371846805035894243374) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 18143619768341) (lf 3490077) (lf 666610818766503950) (lf 18143619768341)) (node (lf 105015105904783) (lf 864786795295408174) (lf 15570305128) (lf 105015105904783)) (node (lf 1744981) (lf 8486213928416270598172) (lf 1744981) (lf 1744981)) (node (lf 136905372803241) (lf 7822320312737077985344) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 33537319477269) (lf 3293521) (lf 81369229557780) (lf 33537319477269)) (node (lf 1564823) (lf 900825487919087680) (lf 1564823) (lf 1564823)) (node (lf 136903762043093) (lf 8412670146501176623132) (lf 136903762043093) (lf 136903762043093)) (node (lf 70926083956785) (lf 8855473108646722584676) (lf 70926083956785) (lf 70926083956785)))) (node (node (node (lf 1409392645) (lf 8389615675) (lf 5903651732698609958920) (lf 1409392645)) (node (lf 15100813471) (lf 864774700667502616) (lf 765699906173485088) (lf 15100813471)) (node (lf 4362592287) (lf 1080989267981631588) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918370892693662) (lf 6641611585233067819048) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 14161240211) (lf 70926084087873) (lf 93461709930508) (lf 14161240211)) (node (lf 57727649128485) (lf 954849991749959710) (lf 1044943972181000240) (lf 57727649128485)) (node (lf 57729259986953) (lf 8412526029114077249560) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407277777123) (lf 8486340042399976734772) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 119307280507017) (lf 3457321) (lf 846754803861651470) (lf 119307280507017)) (node (lf 1369155862660497448) (lf 1116999921649516590) (lf 8191345279398627213400) (lf 1369155862660497448)) (node (lf 1098997070630109332) (lf 6641611578635998052380) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16846250155) (lf 8855464081656258527296) (lf 16846250155) (lf 16846250155))) (node (node (lf 121506572230805) (lf 3277151) (lf 9933160468) (lf 121506572230805)) (node (lf 8120639513) (lf 1135012668542779456) (lf 8120639513) (lf 8120639513)) (node (lf 136904298930329) (lf 9150611967044938924060) (lf 136904298930329) (lf 136904298930329)) (node (lf 2056437) (lf 2023436) (lf 2056437) (lf 2056437)))) (node (node (node (lf 10134610055) (lf 114852675792889672658288700) (lf 127552476479496) (lf 10134610055)) (node (lf 11208532131) (lf 1116999920173121560) (lf 972865489032904736) (lf 11208532131)) (node (lf 17114325167) (lf 1135039056821846128) (lf 17114325167) (lf 17114325167)) (node (lf 70925010313249) (lf 9371810772940340330536) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 99516339626131) (lf 3547567) (lf 972880879511109644) (lf 99516339626131)) (node (lf 1044928033423917192) (lf 783718703467708456) (lf 127555966140476) (lf 1044928033423917192)) (node (lf 1695939) (lf 7896107267041817853976) (lf 1695939) (lf 1695939)) (node (lf 66528037642343) (lf 9150620987438333214772) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7969822190145161560200) (lf 3391797) (lf 6051225691885624573972) (lf 7969822190145161560200)) (node (lf 93091568025198314593337380) (lf 1026919680415924276) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976631447) (lf 8486313007608072929308) (lf 122609976631447) (lf 122609976631447)) (node (lf 69826572574767) (lf 8486529204579442917448) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 52231030448159) (lf 3457383) (lf 87971265249306) (lf 52231030448159)) (node (lf 94902964506261946789871642) (lf 1117002671837872200) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16846119067) (lf 8412471989217083588638) (lf 16846119067) (lf 16846119067)) (node (lf 8121131109) (lf 1112516661644951578) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 13490004101) (lf 70927023726687) (lf 9932275724) (lf 13490004101)) (node (lf 12148056227) (lf 878307490923020316) (lf 11408900138) (lf 12148056227)) (node (lf 96718788228421268019740704) (lf 7822122132363240767512) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1859683) (lf 9298185926231953539112) (lf 1859683) (lf 1859683))) (node (node (lf 2080579607) (lf 3293455) (lf 127550328799244) (lf 2080579607)) (node (lf 15839084708) (lf 1026913083346157608) (lf 13288603718) (lf 15839084708)) (node (lf 16040714439) (lf 9150593950447406153752) (lf 16040714439) (lf 16040714439)) (node (lf 108807751488355205487591464) (lf 8265105217603160948794) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 8043492070650799079562) (lf 3309885) (lf 8117288049742616723476) (lf 8043492070650799079562)) (node (lf 466983) (lf 954865384912748602) (lf 466983) (lf 466983)) (node (lf 48934106505241) (lf 7822284264148849655836) (lf 48934106505241) (lf 48934106505241)) (node (lf 9372022478413690945710) (lf 9298239993616737894484) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 105014032031887) (lf 3424633) (lf 972862187813339162) (lf 105014032031887)) (node (lf 68723839311931) (lf 1117009268907638868) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218653) (lf 8412526032412612132894) (lf 139103322218653) (lf 139103322218653)) (node (lf 16443547861) (lf 8590909488) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 1335431) (lf 113643491687329514818043960) (lf 74770012012552) (lf 1335431)) (node (lf 53330676293657) (lf 702645114081869848) (lf 84670985928730) (lf 53330676293657)) (node (lf 139101174472885) (lf 1035951072684589152) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202833862863) (lf 8412724190796216795166) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 10738581640) (lf 70927023743073) (lf 84670985486348) (lf 10738581640)) (node (lf 11342766215) (lf 1144021518205829148) (lf 990895278289027120) (lf 11342766215)) (node (lf 127008023044231) (lf 9297870665461944008728) (lf 127008023044231) (lf 127008023044231)) (node (lf 130307766132901) (lf 9298167915131978907694) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 48930482233353) (lf 3490079) (lf 8117261024846317568014) (lf 48930482233353)) (node (lf 855780147877691534) (lf 954870335063883822) (lf 8191345269503022563398) (lf 855780147877691534)) (node (lf 102762974726248130400632852) (lf 6420223628153316507676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9150666052579048063144) (lf 8265096213702441074752) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 51131384602653) (lf 3490133) (lf 81372450783252) (lf 51131384602653)) (node (lf 2023575) (lf 963875882702389312) (lf 2023575) (lf 2023575)) (node (lf 123709622509721) (lf 8486466129995403804700) (lf 123709622509721) (lf 123709622509721)) (node (lf 16175186152) (lf 9150666050922397696102) (lf 16175186152) (lf 16175186152)))) (node (node (node (lf 11074084997) (lf 16980599003) (lf 8117288043145546956808) (lf 11074084997)) (node (lf 123705863938201) (lf 954846693215076376) (lf 87969520549920) (lf 123705863938201)) (node (lf 8523341883) (lf 1135032463510175844) (lf 8523341883) (lf 8523341883)) (node (lf 53332690051153) (lf 6862999535715749363752) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 29139004497941) (lf 116061638501487749844697152) (lf 93467078639628) (lf 29139004497941)) (node (lf 89464347826477860678582308) (lf 1008913529518686238) (lf 127550328799280) (lf 89464347826477860678582308)) (node (lf 57730333745161) (lf 7084387477402337886232) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407143526599) (lf 7379562419573154644020) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 101715094446217) (lf 3244331) (lf 130851414065166) (lf 101715094446217)) (node (lf 1466419) (lf 1144021519413788718) (lf 1044953869396541528) (lf 1466419)) (node (lf 52232775721031) (lf 7895990175650529263644) (lf 52232775721031) (lf 52232775721031)) (node (lf 139104396091627) (lf 9298276011418640646208) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 121508719763613) (lf 3375457) (lf 999880487445594132) (lf 121508719763613)) (node (lf 16711622837) (lf 954873081494143048) (lf 16711622837) (lf 16711622837)) (node (lf 9150593986187843240088) (lf 9298194926834138529820) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 2056439) (lf 98415820800014) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13356032135) (lf 139105067049149) (lf 8560280116893024223240) (lf 13356032135)) (node (lf 15235113123) (lf 1144021517937393688) (lf 11006246948) (lf 15235113123)) (node (lf 35738356260913) (lf 1135043454868357240) (lf 35738356260913) (lf 35738356260913)) (node (lf 70925010214945) (lf 8855337967672552390696) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 117108525703317) (lf 3227913) (lf 655372) (lf 117108525703317)) (node (lf 1342104577880973346) (lf 837761898996252712) (lf 891816088902877244) (lf 1342104577880973346)) (node (lf 1794243) (lf 7896161310237346398232) (lf 1794243) (lf 1794243)) (node (lf 66527500754985) (lf 7822284280641524072506) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1270031589472165906) (lf 3522869) (lf 84672327663636) (lf 1270031589472165906)) (node (lf 103916265447573) (lf 1080962875944468532) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571222) (lf 7084387479601361141788) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1648386740367253550) (lf 9150620998433449492552) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 86441664369572614550798358) (lf 3162479) (lf 720660611364814874) (lf 86441664369572614550798358)) (node (lf 138001394393243) (lf 1144024269602144328) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555767837) (lf 9297915704756752678942) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389566549) (lf 98417297195044) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 110512261243017) (lf 115457138711701987074490430) (lf 990873288056143884) (lf 110512261243017)) (node (lf 11342749829) (lf 954870333855924252) (lf 11409162282) (lf 11342749829)) (node (lf 869299194305118368) (lf 8486204919017992585240) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15772459235) (lf 9372026945722454507560) (lf 15772459235) (lf 15772459235))) (node (node (lf 84023517438318590189256710) (lf 3227927) (lf 118755846455308) (lf 84023517438318590189256710)) (node (lf 1433647) (lf 1080956278874701864) (lf 15570108496) (lf 1433647)) (node (lf 16040714383) (lf 9150620972045170425880) (lf 16040714383) (lf 16040714383)) (node (lf 136905372803303) (lf 8486511182484352008250) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1286173) (lf 3440961) (lf 90169885884436) (lf 1286173)) (node (lf 319511) (lf 1008913531397734458) (lf 319511) (lf 319511)) (node (lf 53332287332377) (lf 8855301932278463594524) (lf 53332287332377) (lf 53332287332377)) (node (lf 62129856946225) (lf 9150593984532266614870) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7010483411371519295630) (lf 3539321) (lf 1071941381091885082) (lf 7010483411371519295630)) (node (lf 35738221977629) (lf 1144030866671910996) (lf 35738221977629) (lf 35738221977629)) (node (lf 1135030266232520860) (lf 7379535385880762466334) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 991351) (lf 1112516663926652988) (lf 991351) (lf 991351)))))) (node (node (node (node (node (lf 155655) (lf 2089207) (lf 974928) (lf 155655)) (node (lf 8191210140077751713934) (lf 3416479) (lf 846761400931418138) (lf 8191210140077751713934)) (node (lf 11658900736126696767516) (lf 1035945571368353878) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 53332690001951) (lf 9150422816960100646942) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 147336437276676) (lf 1148555360443678910) (lf 720660604922314764) (lf 147336437276676)) (node (lf 15369281669) (lf 1026906486276390940) (lf 11409555498) (lf 15369281669)) (node (lf 106115490054304) (lf 6198817661073102192664) (lf 106115490054304) (lf 106115490054304)) (node (lf 59930430971941) (lf 8486313017503677579310) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 10671546515) (lf 3490073) (lf 122054381387788) (lf 10671546515)) (node (lf 61026184060967) (lf 1135014319756378152) (lf 122060286967896) (lf 61026184060967)) (node (lf 14430150867) (lf 6420178592157042720796) (lf 14430150867) (lf 14430150867)) (node (lf 128108608430249) (lf 8486529196882861523002) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 15944730714125) (lf 3260743) (lf 6936741465019331723284) (lf 15944730714125)) (node (lf 1515687) (lf 1080971125435793466) (lf 1515687) (lf 1515687)) (node (lf 53332287234073) (lf 8412616103305648078876) (lf 53332287234073) (lf 53332287234073)) (node (lf 70926084202545) (lf 9150621011627589025888) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 1335443) (lf 1121531563521933528) (lf 5682263782215928414216) (lf 1335443)) (node (lf 88521357631641) (lf 878294296514854936) (lf 8560280126788628873242) (lf 88521357631641)) (node (lf 16980091061) (lf 1135030260728823904) (lf 16980091061) (lf 16980091061)) (node (lf 140202699579599) (lf 9371954882630858309662) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1204243) (lf 70926889590849) (lf 999887084514967564) (lf 1204243)) (node (lf 8486285992611741450374) (lf 810734803673841694) (lf 14496235568) (lf 8486285992611741450374)) (node (lf 8486466157489704943750) (lf 9150341748868272947224) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1099005867797004452) (lf 9150666020136072118318) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 84628054252200188107210760) (lf 3457315) (lf 93468018163726) (lf 84628054252200188107210760)) (node (lf 8781505959233624260750) (lf 1026916381881040942) (lf 118755846455376) (lf 8781505959233624260750)) (node (lf 134705007239381) (lf 7822176177757792567324) (lf 134705007239381) (lf 134705007239381)) (node (lf 15906726115) (lf 9298122889031309770816) (lf 15906726115) (lf 15906726115))) (node (node (lf 85835946946058649289785356) (lf 3490135) (lf 846758102396534804) (lf 85835946946058649289785356)) (node (lf 3825639449) (lf 1026927930309902400) (lf 3825639449) (lf 3825639449)) (node (lf 136904298930389) (lf 8486511165991677591580) (lf 136904298930389) (lf 136904298930389)) (node (lf 958515) (lf 9372081032898448162936) (lf 958515) (lf 958515)))) (node (node (node (lf 2617368583) (lf 16846250171) (lf 103363220307976) (lf 2617368583)) (node (lf 15100813465) (lf 1026904287253135384) (lf 10738073632) (lf 15100813465)) (node (lf 12953575599) (lf 1117019164512288870) (lf 12953575599) (lf 12953575599)) (node (lf 70925010329681) (lf 8264979106917989695528) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 83417800140907063963435012) (lf 3260675) (lf 118753161773068) (lf 83417800140907063963435012)) (node (lf 128104447402121) (lf 1080971123556745246) (lf 120954869743664) (lf 128104447402121)) (node (lf 128106595147913) (lf 8412553050711841521688) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 9298023803242437673012) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 119309428072601) (lf 3178801) (lf 1044913185855504398) (lf 119309428072601)) (node (lf 1482931) (lf 900818890849321012) (lf 1482931) (lf 1482931)) (node (lf 103367511432038939215052822) (lf 6862999529118679597084) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16175177957) (lf 8265105225299742343240) (lf 16175177957) (lf 16175177957))) (node (node (lf 990895282651873428) (lf 3391845) (lf 8560280123490093989908) (lf 990895282651873428)) (node (lf 16711622825) (lf 1026930675532202056) (lf 16711622825) (lf 16711622825)) (node (lf 14832853203) (lf 9372062967922403770396) (lf 14832853203) (lf 14832853203)) (node (lf 2056371) (lf 12013699092) (lf 2056371) (lf 2056371)))) (node (node (node (lf 9740205143286557491204) (lf 1139548161054703836) (lf 78070694395916) (lf 9740205143286557491204)) (node (lf 10773348927599102173218) (lf 783712106397941788) (lf 11006509092) (lf 10773348927599102173218)) (node (lf 70922862567473) (lf 1144052856904466556) (lf 70922862567473) (lf 70922862567473)) (node (lf 123710025179297) (lf 8486511172588747358248) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 6641530511650192507012) (lf 3195149) (lf 15838576652) (lf 6641530511650192507012)) (node (lf 12550791339) (lf 900827139132686376) (lf 8781695117560772362300) (lf 12550791339)) (node (lf 1053962173398139018) (lf 8265105198911463276568) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 66527500738633) (lf 8412616119798322495546) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 120407194837147) (lf 3506487) (lf 8559982885914686996500) (lf 120407194837147)) (node (lf 134702322458773) (lf 1135014320561684532) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348821) (lf 8412553052910864777244) (lf 53332287348821) (lf 53332287348821)) (node (lf 132507192058031) (lf 9372081006510169096264) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 122606352326811) (lf 3342703) (lf 765696604417376282) (lf 122606352326811)) (node (lf 9224227824150620029098) (lf 1026937272601968724) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890978005) (lf 8855220868584682405918) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980582645) (lf 1112511165160472618) (lf 16980582645) (lf 16980582645))))) (node (node (node (node (lf 1106053) (lf 70926621122665) (lf 16577790056) (lf 1106053)) (node (lf 53328528793629) (lf 3359103) (lf 122056126218266) (lf 53328528793629)) (node (lf 139101174472891) (lf 1117010364661170262) (lf 139101174472891) (lf 139101174472891)) (node (lf 1576312652513853470) (lf 9298023791147809767454) (lf 1576312652513853470) (lf 1576312652513853470))) (node (node (lf 148437156880390) (lf 70927023841401) (lf 10334978060) (lf 148437156880390)) (node (lf 3154452519) (lf 1080949681804935196) (lf 1044928579018293290) (lf 3154452519)) (node (lf 1630279) (lf 7379409281792660979736) (lf 1630279) (lf 1630279)) (node (lf 13134604255219359170596) (lf 8486340039101441851438) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 14429642887) (lf 3277083) (lf 8117234003248553295886) (lf 14429642887)) (node (lf 61026049777679) (lf 878300895061114926) (lf 127558247841886) (lf 61026049777679)) (node (lf 14430134419) (lf 7895918118056491204636) (lf 14430134419) (lf 14430134419)) (node (lf 136904835899593) (lf 9298194943326812946490) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 51129237069837) (lf 3211601) (lf 765693309103718420) (lf 51129237069837)) (node (lf 1466535) (lf 1135014320964337722) (lf 1466535) (lf 1466535)) (node (lf 103971162662587912732344344) (lf 9371846795140289593372) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 70926084153425) (lf 9298276029010826690656) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 872488965) (lf 1121531562716496056) (lf 8117233999950018412552) (lf 872488965)) (node (lf 10805829785) (lf 878300893584719896) (lf 93469226123296) (lf 10805829785)) (node (lf 1564735) (lf 1035953267949748324) (lf 1564735) (lf 1564735)) (node (lf 8265145767599913156766) (lf 9298194927933650157598) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 10403094675) (lf 70926621089889) (lf 11006148620) (lf 10403094675)) (node (lf 57727112241161) (lf 864777999202385950) (lf 1048624) (lf 57727112241161)) (node (lf 44535120453641) (lf 7084360455804573614104) (lf 44535120453641) (lf 44535120453641)) (node (lf 108203214782563847118798918) (lf 7896044232040197341236) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 119307280507029) (lf 3309861) (lf 78070694674446) (lf 119307280507029)) (node (lf 62126769446953) (lf 1080959577409585198) (lf 1071978764487606352) (lf 62126769446953)) (node (lf 1098999269854716114) (lf 8855193845887406506012) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16846282987) (lf 9150593972437638709312) (lf 16846282987) (lf 16846282987))) (node (node (lf 88521223397525) (lf 3162463) (lf 122055723565076) (lf 88521223397525)) (node (lf 8120705081) (lf 1080971125838446656) (lf 8120705081) (lf 8120705081)) (node (lf 136903762026649) (lf 9371954881531346681884) (lf 136903762026649) (lf 136903762026649)) (node (lf 811091) (lf 417804) (lf 811091) (lf 811091)))) (node (node (node (lf 10134560903) (lf 70926889492573) (lf 9127460872) (lf 10134560903)) (node (lf 1335331) (lf 1080947482781679640) (lf 127554087092256) (lf 1335331)) (node (lf 12819325087) (lf 1144040762276560998) (lf 12819325087) (lf 12819325087)) (node (lf 70925010313305) (lf 9297996775047603634216) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 83418980840616371656237060) (lf 3449251) (lf 130849266073612) (lf 83418980840616371656237060)) (node (lf 128105521160329) (lf 1135014319085289502) (lf 118759872987196) (lf 128105521160329)) (node (lf 127556839325832) (lf 7822284261949826400280) (lf 127556839325832) (lf 127556839325832)) (node (lf 66527500755045) (lf 9371846808334429126708) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7969822190145161576596) (lf 3309873) (lf 999877191192526862) (lf 7969822190145161576596)) (node (lf 1482805) (lf 963869285632622644) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 7896017197248293535772) (lf 122610110881943) (lf 122610110881943)) (node (lf 1957999) (lf 8855446071655795523656) (lf 1957999) (lf 1957999))) (node (node (lf 52229017165851) (lf 3359079) (lf 8781650059574266019860) (lf 52229017165851)) (node (lf 33539064422427) (lf 1080973871060746312) (lf 33539064422427) (lf 33539064422427)) (node (lf 16846151899) (lf 6862945487022662680606) (lf 16846151899) (lf 16846151899)) (node (lf 9224480056518695862450) (lf 846761400327438362) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 11342520455) (lf 9335178535360133824700) (lf 738671705165299724) (lf 11342520455)) (node (lf 11342749859) (lf 837755301926486044) (lf 972867685371740196) (lf 11342749859)) (node (lf 96718788228421268288241712) (lf 6641530511643681980440) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 123709958095008) (lf 8486529186987256873000) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 7822230220957683957892) (lf 3162383) (lf 118753162035212) (lf 7822230220957683957892)) (node (lf 15906349227) (lf 963877533915988008) (lf 122059079008326) (lf 15906349227)) (node (lf 761869) (lf 8412724187497681911832) (lf 761869) (lf 761869)) (node (lf 66528037642281) (lf 9371846811632964010042) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 120409073901723) (lf 3440955) (lf 6936696429023057936404) (lf 120409073901723)) (node (lf 9002839869819446395028) (lf 878307492936286266) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769431) (lf 9297996768450533867548) (lf 66526963769431) (lf 66526963769431)) (node (lf 9372026984762366017742) (lf 9150593983432754987092) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 122606352326799) (lf 3252619) (lf 846761396367917082) (lf 122606352326799)) (node (lf 1548349) (lf 1080980468130512980) (lf 1548349) (lf 1548349)) (node (lf 121510733455517) (lf 7822230222052832739358) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980549861) (lf 2023472) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 1597573) (lf 113643749955258445950943320) (lf 127555362160720) (lf 1597573)) (node (lf 35736342732825) (lf 3277185) (lf 7969885237237047148570) (lf 35736342732825)) (node (lf 16980091067) (lf 1144031962425442390) (lf 16980091067) (lf 16980091067)) (node (lf 140202833862875) (lf 8265105202209998159902) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 13892837519) (lf 70927023808625) (lf 990876586591076364) (lf 13892837519)) (node (lf 6912532487) (lf 1134992877333479452) (lf 990885385100558378) (lf 6912532487)) (node (lf 1468229558448218118) (lf 8412426949922274918424) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 128108474425509) (lf 8486511175887282241582) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 18143619751945) (lf 3359007) (lf 6936669404126758780942) (lf 18143619751945)) (node (lf 131403384971407) (lf 878307492130979886) (lf 15838740588) (lf 131403384971407)) (node (lf 51133264076821) (lf 9150296715071022415900) (lf 51133264076821) (lf 51133264076821)) (node (lf 132506789159081) (lf 8412616123096857378880) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 51129505521685) (lf 3342673) (lf 990873288056373268) (lf 51129505521685)) (node (lf 2023615) (lf 900827140743299136) (lf 2023615) (lf 2023615)) (node (lf 119311441764505) (lf 9150539909450900865052) (lf 119311441764505) (lf 119311441764505)) (node (lf 132507192107241) (lf 9150621013826612281444) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 2483134469) (lf 8523833403) (lf 84671522357256) (lf 2483134469)) (node (lf 123708011454623) (lf 878307490654584856) (lf 846764694902800416) (lf 123708011454623)) (node (lf 8523358271) (lf 1117018061242564708) (lf 8523358271) (lf 8523358271)) (node (lf 9371950412022486253726) (lf 6862972514117985091624) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 7748434236364146507923) (lf 116061638510497148659695680) (lf 11408850956) (lf 7748434236364146507923)) (node (lf 57727112224777) (lf 954870333990141982) (lf 118753162035248) (lf 57727112224777)) (node (lf 57730333810761) (lf 8486313005409049673752) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108608643271) (lf 8855274923874838855732) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 88520954912905) (lf 3522857) (lf 9530114062) (lf 88520954912905)) (node (lf 1369155863667154990) (lf 1135002772938129454) (lf 8560280160873489334360) (lf 1369155863667154990)) (node (lf 1098999269653364884) (lf 6862972507520915324956) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1941613) (lf 9150666030031676768320) (lf 1941613) (lf 1941613))) (node (node (lf 121508719730843) (lf 3293535) (lf 8781541973183208931348) (lf 121508719730843)) (node (lf 12953526453) (lf 1135014321366990912) (lf 12953526453) (lf 12953526453)) (node (lf 136903761928345) (lf 9298185919634883772444) (lf 136903761928345) (lf 136903761928345)) (node (lf 2007267) (lf 135805256138764) (lf 2007267) (lf 2007267)))) (node (node (node (lf 11208351879) (lf 114852565098911132447113276) (lf 9127854088) (lf 11208351879)) (node (lf 11476967587) (lf 1134990678310223896) (lf 8560280130087163756576) (lf 11476967587)) (node (lf 17114325151) (lf 1135039060579942512) (lf 17114325151) (lf 17114325151)) (node (lf 70925010280529) (lf 8265042157312772997160) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 117108525670547) (lf 3383707) (lf 990895278289027084) (lf 117108525670547)) (node (lf 1044936279962468488) (lf 878297596123529256) (lf 129754989428796) (lf 1044936279962468488)) (node (lf 1794255) (lf 8265042148516679974936) (lf 1794255) (lf 1794255)) (node (lf 62129454243913) (lf 9298239976024551850036) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1269787) (lf 3424565) (lf 6272586620770541846548) (lf 1269787)) (node (lf 93091568025198314593337364) (lf 1026927929504596020) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 8855247889082935050268) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826438291503) (lf 8855464086054305038408) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 17044242358287) (lf 3539303) (lf 8117288053041151606810) (lf 17044242358287)) (node (lf 94905178124558541550665770) (lf 1135017066589290568) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029675162) (lf 8486258965512056012830) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121131093) (lf 87964353167392) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 11342651529) (lf 70927023595583) (lf 891794094777597964) (lf 11342651529)) (node (lf 15369281699) (lf 900805696709787676) (lf 93463857463338) (lf 15369281699)) (node (lf 96718788228420168508112928) (lf 7895909108658213191704) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 6913040483) (lf 8855473075661373751336) (lf 6913040483) (lf 6913040483))) (node (node (lf 5838675991) (lf 3326223) (lf 8590589964) (lf 5838675991)) (node (lf 15839232170) (lf 1026927928699289640) (lf 14496235600) (lf 15839232170)) (node (lf 13893165199) (lf 9298167903037351002136) (lf 13893165199) (lf 13893165199)) (node (lf 132506789404901) (lf 8486466146488078221370) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 8043618172539944263818) (lf 3350935) (lf 8191075026037589147668) (lf 8043618172539944263818)) (node (lf 466967) (lf 963872584167505978) (lf 466967) (lf 466967)) (node (lf 66526426882073) (lf 7896071240443822080028) (lf 66526426882073) (lf 66526426882073)) (node (lf 1974385) (lf 9372026969911710318676) (lf 1974385) (lf 1974385))) (node (node (lf 122606218076303) (lf 3449251) (lf 990876586591256602) (lf 122606218076303)) (node (lf 33539064504349) (lf 1135023663659057236) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053717661) (lf 8486313008707584557086) (lf 139103053717661) (lf 139103053717661)) (node (lf 16443547829) (lf 12617932860) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1597575) (lf 113643749955258445145505848) (lf 9126903816) (lf 1597575)) (node (lf 10625756950164884652056) (lf 878287699444989976) (lf 8191327230915257237530) (lf 10625756950164884652056)) (node (lf 12953559197) (lf 1080987065200279648) (lf 12953559197) (lf 12953559197)) (node (lf 140202833862815) (lf 8486511167091189219358) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 10738581640) (lf 70927023743041) (lf 87964151709708) (lf 10738581640)) (node (lf 15503532199) (lf 756691608145297438) (lf 999902477677985840) (lf 15503532199)) (node (lf 8486466157489772093634) (lf 6641584554839210524696) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 134706081079461) (lf 9371954891426951331886) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 84626873552489231146975240) (lf 3178785) (lf 693632416530776078) (lf 84626873552489231146975240)) (node (lf 1071961176664260774) (lf 963865987097739310) (lf 8560289158177139441734) (lf 1071961176664260774)) (node (lf 12544308436063486623764) (lf 6641584557038233780252) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8855486620552901755048) (lf 8855392024062220468288) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 33537050976269) (lf 3359063) (lf 103364025614356) (lf 33537050976269)) (node (lf 9076653869361316282518) (lf 963877535526600768) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 136903762043081) (lf 9150548916650155622428) (lf 136903762043081) (lf 136903762043081)) (node (lf 16175169768) (lf 9298276032309361573990) (lf 16175169768) (lf 16175169768)))) (node (node (node (lf 11074183301) (lf 16980598971) (lf 90169080578056) (lf 11074183301)) (node (lf 12953329821) (lf 954870333587488792) (lf 103364830920736) (lf 12953329821)) (node (lf 4228243487) (lf 1144039659006836836) (lf 4228243487) (lf 4228243487)) (node (lf 70925010329693) (lf 8486313014205142695976) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 46731190542357) (lf 3162371) (lf 103358119936012) (lf 46731190542357)) (node (lf 89464347826474012186542088) (lf 1026907585788018718) (lf 130849266335792) (lf 89464347826474012186542088)) (node (lf 12101532535098123534344) (lf 7379535382582227583000) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 131407143297191) (lf 7822284277342989189172) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 119307280490633) (lf 3260715) (lf 9530507278) (lf 119307280490633)) (node (lf 434227) (lf 837768496066019380) (lf 999920072146010204) (lf 434227)) (node (lf 47834326425623) (lf 8264925057125391384604) (lf 47834326425623) (lf 47834326425623)) (node (lf 16175177963) (lf 9372062987713613070400) (lf 16175177963) (lf 16175177963))) (node (node (lf 121508719730837) (lf 3440993) (lf 1044916484390387732) (lf 121508719730837)) (node (lf 12953526441) (lf 954873085252239432) (lf 12953526441) (lf 12953526441)) (node (lf 9150562459341049888920) (lf 9150666010240467468316) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2023635) (lf 78073916481550) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1122313) (lf 139104664527069) (lf 666610811518697484) (lf 1122313)) (node (lf 8338730055520019054755) (lf 711654512359882780) (lf 90165322580004) (lf 8338730055520019054755)) (node (lf 35738356162593) (lf 1135043458626453624) (lf 35738356162593) (lf 35738356162593)) (node (lf 106389051217826615441096736) (lf 9150485872852442087464) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 117108257235077) (lf 3260681) (lf 14496235532) (lf 117108257235077)) (node (lf 163830319898658) (lf 878304193193394216) (lf 8117540273311982485564) (lf 163830319898658)) (node (lf 1925315) (lf 8265096191712208519192) (lf 1925315) (lf 1925315)) (node (lf 57731273269289) (lf 7896071256936496496698) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1270046982769180699) (lf 3359031) (lf 693635711844433940) (lf 1270046982769180699)) (node (lf 101716973625493) (lf 1080971125033140276) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 7379535384781250838556) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13503584177088541540398) (lf 9371981927318366765128) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 86441664369572614550765582) (lf 3211631) (lf 6936714446720102334490) (lf 86441664369572614550765582)) (node (lf 105015911211163) (lf 963886877818667092) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389402717) (lf 6641611579735509680158) (lf 8389402717) (lf 8389402717)) (node (lf 8389566517) (lf 135800692539428) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 7379454317793297612932) (lf 140204578824415) (lf 999880487445102604) (lf 7379454317793297612932)) (node (lf 15369314469) (lf 963856091493089308) (lf 118758665027626) (lf 15369314469)) (node (lf 106115624304824) (lf 8855139800492854706200) (lf 106115624304824) (lf 106115624304824)) (node (lf 15772475619) (lf 9298275998224501112872) (lf 15772475619) (lf 15772475619))) (node (node (lf 10268893331) (lf 3375385) (lf 999920069864292364) (lf 10268893331)) (node (lf 26941189349415) (lf 1080971124227833896) (lf 15838576720) (lf 26941189349415)) (node (lf 1071978770998018190) (lf 9298194924635115274264) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132506789404873) (lf 8855446063959214129210) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 18143888236565) (lf 3522881) (lf 738671708118220820) (lf 18143888236565)) (node (lf 974871) (lf 1026922978950807610) (lf 974871) (lf 974871)) (node (lf 66526426865737) (lf 9150449837458353291292) (lf 66526426865737) (lf 66526426865737)) (node (lf 70926084202601) (lf 9298167937122211463254) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 8191075032088930599054) (lf 3187075) (lf 84670985666586) (lf 8191075032088930599054)) (node (lf 68723839311925) (lf 1008923973604081750) (lf 68723839311925) (lf 68723839311925)) (node (lf 1135028616763703452) (lf 7822257243650597011486) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1040503) (lf 13289021510) (lf 1040503) (lf 1040503)))))))
set_option maxRecDepth 524288 in
private def p38700 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc8c45a8b85165e0a3c354544587920f0c1c28805146a292c520859b26ef290c9f388b51142293c52d88390eca221a580c02100220ef41e480ed07860e141c1808501060a4458086a926ee510e1c28383010a020c5bb83ed108a20fc60b88951825510600c80111496301c56080c30b3e01fc5e5943f80c640929f4c02100220ef41e480ed00324fa45258c070186167c03f8bcb286b018c81553e9804200441de83c901da0f0c1c28383010a020c1488b010d524fa49bbc59b26ee28c49f3883f07d94dde0619376a7d30e241c2838309c6136c042808301022ddc1f688450c5a18dc33381fca6ef0f241c28383010a020c00c80110b3e166c03f8aed17862dc445083ed108a2f6a580c3c9078600640088b9d146a167c061807f172a2bb603186df20651aa63f2833f0792208c1e183a108620fc41c0895f11ae254c1ab8355018609841318a41148e166c9f3874b0d51151e9e98085010615945808805286a2bf4a1f8af126ee2b849f488a10fce2c24414883907060e141d083c9077a222444383ed144a2b64301876b0eca2b7410e833f15aa2be42188801052a151c57685950c522ba454f80c301ea048c9b9c38126e623fa2a3c8010aca03dc1c0896711a6269c9b1854715d212442d58ae4a6ef50fc578943515fa20140428083004600642b283c310521ed43dd87d10fd21f9c3f587ed15ea2c145748ad911260cfc584844b1112221c1f686030ed61d9456e8af9054e20d44008677073e03cc2a78aed0a0a4ddc9b1543f803200442da85b1287b01fc9ea543b85461d9c3635439920627dc4be5435900a0064008943515e216d42d8807f286e50e457083c310521ed43f393bb160a22445845439900a22ac44f8b0516121f9c41c8829070a2222a1bc0810cce027aa1ac805116a22a45708b05078650ce3f38828a863112c41c942f99c62222a16c19b22a550ae04094298496028aa13c8b5113a2ee2211c423038950963e3839ea8470ec41608127120b24d44f48904a8434d1446a89d6a7b7008400c854f03d60442818c8390f9d409e00c801127b5338e27184db010602040128023003200443178ce3046207f2812c0830102409481881d9204d507e3f7941d8e96219aa0dc019002250662649417828a01fa191ca4318322d445e18263064550560fe862ea82701fc04f54118102028aa07d40f116a22a45da540f974222ac613540d976222d4611540b82220e7aa04c2a7073d501e8a9819b20d55016a01906d030a41f2a01c18f030245d280dc17f0326406a8dbc491236d50064568c1ea7ff234c48353fd98ba4f145c453fb8c52081a9fcc5a10b664fde61184e309b62ec49d488ad100e317441c8885110e115c31753f58692201c42287cea7e70e343e753f1868e0daa9f7c34706dd4fb621581c0a7d7021401180110516109c17b53e9960a2b844568af0a7cf290c52b88ad14694f9609f807ea7c73174630889517614f8641a83d786820f5a9efc8ad18b94f7602f80a0a7b7132403f53d980fe02829ebc08127ae02829e9c081003200449e993d500fe4f5e0a280a2a7ab020405053d38102132405053d191422eb29e7ca11133d40fe41c88868647018c81f432186420e4c1914151878a04140a853cd84aa0a9a47dc9e311f54f2e2838534a793172c0ba53c783ca07840bc834907ce1ef41cf4369868e0da2438c8710f6a21b29e2c349107e0faa65cc80b020a141c2ae4c7f99a232e41fe8c7ea7871f0c35153c186920f92437c7f110dd4efe219847507024dcc4bc53a3900a4e8a352c80905421a0436144878f6a1f1429941558d4a1edc354414d82aa0e240a64483890e0e1424153bd9e663e344588f909f433cdc7d088951f454eee2258888a7730f1416b49d98a9a1282465c8cb13b14ede1df82d7276b0e4c23f53b39006151a9d8c3c3105d4ebe4fb8962a75b122425153ab900a0f1c41753a998c2308c4508bb08a73202c3b084e70a1a1884421855d072a2222298c5310f7214e29d3c7b50f8a14ba16cc29f0d8d0b5616a838705b1338e08080ff0c5e138c0164cdf99be338c675856719e94e961e4882ea7470f244164cdfa742339c2b48cdea74315bc2bd8cdca73f0a8c33d86c2a73b1fa4413539b95ca1b745e55399821a18a422b855d0f8a22229cbc8e7140225229cac4b526fd24ee4ff89389187230c49d82dea72701240464941919625029c8c72509cd24be4dc892ea71f17343e7538d90be1f3a9c5d36905bd4e26500893aa70f01249c2c309011d4e0e0479369a6d224ea9c0c5d109cd4dfe0218068a6fb0c1416f537b8fce20aa9bcc3c109094dde3d889a113db281c4f6498393fe260a9bac38112a64dce508895ea6e324e44ff88e4a6df0124047536188ae20e49b0536d93fe23ba098c131073d4dae4ff890aa6d32804478492b93de24aa9b3c37706f611c29b2c5db0fba21524e0c9c313814d8e2828542a6c3201c30f8888a6bf202414f839e8623201c22883ed110e0b6c3a78310a6bb114442283e8a6b713f404c5359878a04142cb855f26960544279805300fa128a9abc435042a11d29aac8070eda4d4e15186c89f3b4d4c7ce86e51cf14d4e36686d31cf54d4614f86c2a69f0a7c383849b0d894d3611c81c8a69704142ae53499002200c7c0534787460fc423753458cee1ac29a1c26f04fa00b240bc7fd102d) (ReplayFast.packedGroup 6 0xfc431f93c116f540a64018b99174228d428287e5018603dc09288ff1202235c466899f13364d8c31f851ca04b50d42d585b10792208c1e18389070e0e141c18547074a0d3c19f8323100a4f4c0428083004600442b290290516409426286c50f860fb48c18b99146a2e943f280c301ee098c092835928033f0c4805183804200441a780ed074a14ec27184db010602049bb80f7280250f4316820723062284a07cbfb0fca030ca24518389c614ec26d862d17c630646158abb0186098c3059182a80350045f18c1f1832030c3728263230950061d2833f043a22d40938bef186624043f280c304c623344aa8358a05319ec350874b0e8e503c62a94011759409629d80250042138c2898011069e03b41c483850706008c1459029099e4ddc81294430d7a1d943e78839281e500462a5443870e0e1444387c30d85409627184db010602043168207288622845f190251575510e5fd8ad1204b030c8125029804200441a780ed173228d45d280c304c640a2a1fc67b0d8950f63b286c6a0b31b7c2489058a86b006400883c928793f0e503895497830e241c28083010207f43338206969f211444446a987120e140418081041208440fe8ab486ff0a441478beb16361b1ca1d876d17de227c5fd437b874a0cfc15b82af26ea0d621bcc8d712be0e02191c8050a8e4f4c010801900220c8c41483c9077a0de42d3859b0b6203b45ef8b4f14822f0403f8aec86f34f4c402832310521aa41bd8379077a0f241e183a1070a151c1bf85ab0b3e2f7c5a78b9d14822ffc3f280c3288622b445a88a1043a0fc46098c0b182e0d5c41c8955110e23343b5897b1f850dfe9e98805064620a4354837d06f60ef41e483c307420e142a38019002201fc1bf8595169e2e745208bff1782510c45688b51142087403183f11826302c60b8839110e1dac3b28b1f180e0ca436f846d058224ce4be89f712650dfe4028829077a0f24010801101da0dfc5a88be314862bb45e1437f900a20a41e485bb077a0f0c1c4838501060204a1f837f168628b445080f516d24fec553437f802200844028829077a0f2407683c306fe2e6451a8b9515db030ca1a437f802200844028829077a0f24076837f06fa0dec1c483850106020445a88a1288a03d45768ab527f62feaa22c8a1116a0f241d08385070620140428083288a28e45278a5b0dbe20e41f68887111228c43a7876b0a9218a451487cf14420fc41948675042a11b43588979289b28444e74aed81ea030c576943517b52bb641c8887111218a45598ac515da1d94560543f8042004407684e3010602049f385f901ea233c9f480c3287e2ed456688a1040e18a4632543f915a176ca1f8b94a7d32fdc4568b98919f2d944568b428647151c9e984e3003200443f487e70fd61fb41918b4b169e2d545b2859f0b36168c03f8b4716a217e451680630dd6176c82e432380461fb400887e905161fac3f3854727a6138c0108019119e167c2cd85a300fe17e4076832327d2410651e8be7177a098c03186eb20814fa69f48263148e30ec5e380c30bb650fe031902ea7d34fa45238a571472176c3759272a7d3030c8c090290bb6018c5eb4fcb94b6224c52b4fa98046006444388890ed61d942a79408919f008c3f680110fd20a2c3f587e70f6a20142a393d309c62f7c6018c1304c6233c5ff85f9115a22a444985db173a302c60b927308961b4c4438765180d233e3f48c0304c61fac5ef80230fda00441458021003216d42d880ed148201fc5e080c300c640a2354c8050a8e15941c283a107860f247d486a90b5616542d38bc1173a2904a218bff00c610c41f888b5115a228410e8c0b1826305c09388391206221c467876b12fa3f0e7e18b1e8d53151c7d483c907860e841c28383100a021404185650d5228f45ef8b990b3e166c5de8be300c622d445688a1043a2fbc5fb8bfb024e20e448183ed110e233c5ba876b12fa10c41f88b1b1f870ca42364fa9877a0f241e183a1070a0e0c4028085010615945168b43169e167c2cd8b4716a2018c45a88ad114208745ae8b6516d2049c41c88ff07da221c46b8b3f0ed61d944af834108622c345ac828f160320041c046a9804200441de83c901da0f0c2a393d3003215943f286a9100251140618fcb1602167c03f8fa905723f0a580c33f07420e241c2808301022e74a2183f106ae255446689010246082410881fd15711aa61e18387070a151c9e9808501024fa45808b9d28861aa41478b1f064e1d9c3b68c0b113e305a580d3d30a8e4fa458094450186008400883bd079203b441183c30032167c03f943f172a018c81986f10dd62eb45d2944b8cf6511e3a386a0a87f004400c83c90b3e01fc2cd93d30a8e4fa4580944501861f9401083bd01da0e841c48387070a201426d8083010200942b294470f861b1436189d9040e50fc45a88ad288220e43b28c54a87f2f0ca1f8abaa88322b44509449107e31929f4cb01004200441de83c901da0e241c2808301024fa41039440a88f0e141c1808501060fb42cd93d30a8e2c04a2280c30fca0e841c380810aca511ca248c2b16f6227c3548c1f051e2c8c3b38326a8930cfc450821d1722048c1f8890706ae234c4ad5447870a0e0c042808307da004400c83c90b3e01fc2cd83bd104620142a393d30046221c44487650eda15243e7867b0516)) (q (ReplayFast.packedGroup 6 0x2e247f38ac908760d043e1880b0a9a153c43f86c1073e31141468b009fcf020c040810d27f53f4e1db87f9068e4612188c3231f963144611834709c6136c04280830a760c441cb87bd100e0fb43168c6127522e24449860518ba3f9c7e9841d079e3fea7e5cc230ff20d1c454889d281a317463083b7083a20e41b6852910d50c461918c230ff20d1c2a393d306220edc7e58c61112631748c2c41d06da14a4820c74910e140a61a083b1076e0d1c14784390702257c46b88ff083212041b682090172048a7e5c44b128b1064354c3b708fd0c4629d8c230ff20d1c5d893a927ee22b43b2876b18ba3114599883905220ca421986a90622294c070842706d90c463b58b3308660ca43b28c45052220e429d84db004a006425383ab1006308c0418565022603dc10e85c119c6049c47f88d7128a257c188838106822e22671c05f099d1aa61d588030a76308c1a384e309b602140418081070a0e241dd83ed1112294c5c4862f01ee08741a081fd0702257c46b897908da0fcc1bdc22915250c8e2a393d309b6009400c8011100a0c8c29d837b06fe1aa42d585af0fd6169c2508b47145a01fc4148b5100c60e1c1e1905916862d6445a88a10d8e2d743b28b688d534f4c1bf837b064614ec402854709c6136c041808119c62d447e587e910520e141c483c31686233c45a88a116ba2da43a2883910ce21a444486a928293f2e1bf8b51169614ec012802109c6144c40284e5004615945aa8fcb0b6e28b407b902910520e0c1c283c31686233c45a88a116ba2da441c87cf110e1d943415029900620143da87e7119e2d94454889316ba2da4225888711121d3c3b2860316b24d8c14886d3268a26964d289d593d227527e5c37f16aa2d445a5880509c616ec5a383c90dd620a43f38b650bf2176c9864ce386fe14ec26d8025003200442da85b100fe12845168b4700c641645ac8bc315da2d525e1c8050fd250fc1c3882895db1bac82a437f900a1fb41de882886f720142a393d30046008400c8011069e0dfc41487e90fd60a2c1bd85b50b6203b403f90411786291c5768bc69787098c8c183d314710dee011834f00224f4c402837f10521fa414587eb0fce1f443dd87b50a8e0e9419f832310060214041837b1786338c5fb8be71152224c1318bef17f6112c1f6888716ea1d3c3b283f917d60d5414886d328422572671d3d30a8e0c8c402837f10521f443f487e70fd6008c1a7801105162f0c1bd87bb0f6a14ec00c8fcb187622a44498c33187e112c44388890eca1dac67182a7073e4f6c2424fcb89c617e429d88050aca098c8c18fcb0b6e2f5c4498bdb089650ba7e5c263074a0d3c010801101da40a452b8fcb0bb6112c44388a924e6293c3698765149540a619f880301ee030c1ac918112a618fc46b9376978700441a7802117c630641319183178616dc0768a4307a7030c8be437b80220e941a7833f100600842b283d320522f8c60c8c2704c60ffc1aa8955119a24048c18bc30b6e03b49f380f701864614091812508c60dea814c3d3074a159445693e91876098c81493e70b6e2f5c8c1c6eb24d540a619f80f7018608741ac9025a802048a21eca0712010f4e27185f917322e845d28bb504c6176c934437f8a8e0e941a78323100614ec40293d309c6136c0418081004200442b28383070a0e241e18823079250d42d885ab01da0dfc1e98b99174228d43f280c301ee40945b6843d177240a441c88890c0618bc9b181fd133e082446b911191fe048a814cb990fca2e842718085010617e45da85db238e458c8c583d106f510f6401853b09c6136c4398605087a18b41bd91cca04b021404183ed107e21145da889317710f4e29d80250042138c2898011069e03b41c483850706200c81280f720522f8c28287e501860f4c3e1911116f620fc9fa8c27112a30aa888c7e5074a0cfc4018083010210c41f8837b06ae44448b3895311ae267c9b1860303b2081c55d43d3874a0cfc042808307da1f3c5bd867508620fc41bd8357231a459c4a983d313d7235c4f587b0a05303dc1c48387070a0e0c1d288030a760214041821d116a2284814918307da503c5f78bfb0eca510aa07c21d01ee200c3f280c30246512447f888911ae180c9bbc99f26c5460e07b88030f864ddc36285050186123c0918545279e23fa814c8a1004a00842718513074a40a43e193770fca030c8c193f528814dde9f4883917f5460e456821d074a0cfc3f280c30246512447f883911ae31245c6895f05225112814c4db004a228401084e30a260e9427280850106008c1f687cf0d0640a43178889281d40a6456834f010602040fe9029171a4fa421883f10fca030c114837b085a4692814c4e3205221ac11485faa0535074354c4e30d514096012802109c6144c27284db0106020401193e714864ddc8c1437f864614ec012802109c650d42d585130b620f2441183c307120e141c18547074a20149e984e509b6020c04080230032159481284a720520dfc9f38a43230722d44508a4f14b620e43e788890d0618bc3a281fd10ce21a4354c1bd0bf50dfe1c3838507060e9419f8803010a020c07b918317c60dfc35493e91142049c5fd88ff1072235c1f6895f16ea51162188380a30703dc19f8803010a020c28287e50186049447f890111ae23344cf895513364d8c1ab851d07de) (q (ReplayFast.packedGroup 6 0x40a4077903b88560712814c08303862a4c062940522cd16e615d83230a8e4f4c81d8c23245a04ec2dc85970b422f4c8c1902927863144122940ca05331744568bb1047640a29e1c7ef0e8a1a843e18866a3072d840118011186e0a2c13191828b7348b40a2832327a6151c15d903b09b6009400c8c0f048a2ec4a0693a927ee31443b2876b188a129c5998329256a133c2dc52b58b5a2f4c24886df2569338e60780f71846136c01280190aca2ec4a0693a927ee22b462887650ed6317462284a7166620e43f882910652338c43394230e8a1b4c61b522d864615942a382bb27a640ec9e18a931846020c0108011245a08fc5d888ad18ba20e421581c710d614ac07653fd8b262f4a916c23f275108ae115922ca787294c1048b61074a05f405e902f23b225544668901024603dc07a8c0f159208cc916d3a91fcf115c7f351d987de0e9419f808506a60d5c13082630fbe30dc62e874b05e940ee1048b61074a0cfc1208a93048e294c05e902f07de40ec48088cd12aa0d4c1ab826104c61f443ef8c3718ba1d2c9e18866a0771594094812300c603dc5e98599181d40be5498b61010a020c817840307ee4ff2817ca9316c2020c010801114a6039c05e90730623456c0c791a285770c8c041902f15260c4415d81c3038e10a420d8c5d176222b41208c2285770c44191902f15260aec1a384e3207619a40de85f90fe60db41db940ea077020c81d4311864640bc549831117a60aec5f985470102159405c80db14a60ec491685d9037e06ec8ec85990bea303c62e850501ee1f7428e899b284323344808125282b017c04f51d989c6021404185f90fe64f145c491d9281f50349d48c5124af20e4918c74910d1476661184e309b6021404183b70902112c2248c610c662b243048213248647641e79230a45b0c8c8178a93245a06e4120823f24ad50263f9886aa7f70f3c5c4525798462ec49d488ad18ba1fcc41c886aa45b020c21281c4a16726a4236903d91aa25fa817c32306222f4c15d8bf30a8e4f4c2718083004200440be902f01d204fc09d85b3184617ec2ee903d244e40e415c91f6a07b42cc0c0818d24ae40f492082b706c648b2859d0a5220240840c182b721ae0d8c859502f82fa0aec2718081205e17ec9fcc669014540be191831117a60aec5f98083205e461482e918d24e7064c0bf9096a31b020c8c65185810649ca817c32306222f4c15d8bf30a8e1594104902f0bba308c2d9859914a6303c1d880bf01ee048c47f88d7133e4fea817d18506460c445e982bb17e60d1c2a393d300460064811902f14a616cc1dd85a10266503c11893f9281a4ea4628880708ae1d943b59408a81f303c61184e309b6020c564862f0c0e4714912818721fd40be05f902f0572465a8c2c32306222f4c15d8bf30a8e4f4c041856500be4614104814514a60ec405f812911fe235c4cf93fb2046465c8b1907d0f220ad40c68c512302468ca03c2f10f3d4fee2b285dd0bca308c62e8599046a1fcc6078ac9100603dc9b1860b18c24dde41c8930a30b020c8c292738bba308c2d98a53017e4736a029406a30b020c82e9185184616cc52980bf231b50148b15185843201e4529505d810642948ba818723ad4166456889317623184825c44b09090c4619193d30a8e0aec1889043a7ae294a81dc425038140ce271817d0bca17fc811502995262fcc271808318ba17fc2f2920d21c2061c8d650238106471c913818722012bb637886df18a231143a2867b0d410c4600884a9010a020c00c811300c601fc2e1831115da40ec821905d1fa62a4c212904b10a20f3c9fe4aed80c62bb461b87f70dbe311433d82850d4d3f2ea1c8126960327dc4814311810219a404f42bb868e0c8c2a393d309b602140418025003200442b287f9062216a42d2859114a62f4c250807f181e03dc031880320b2311415d83b71f960db429480e315263f4c5808b891ff711141f24fd3810640ec811818f20b93f2e03187f90106159420d840b15262e24580903b2046061c0c790330a524172580c8090de21bac6288c37287650fc599839320510aee19193d30a8e0c442c88c0f0b4a2f4c26d8019004a128400885a900fe294c0319059188a202440180f70ff215945d88b0118c2227c44a843718a23174a1d85f116660a3c19482bb1263109c43542bb90120ec43e1883f0d8a2e241c383410702257c46b88ff1262049415d80b904c24fba580c32317624f4c2a38591181e16945e984db0032009425080110b5201fc529806320b2311440480f70aca2c047e58765110e1f0c3604fcb8aca4f4c2a383230b52294c2d28bd30b22136c00c80250942303c07b801100fe018c82c8c4517622c044048c511156317441c943711112c0640480630726115422b943d16662b24628832b051e0844378942286231fe41a383230a8e15946118fcb18a20c44607880b0b26165c2838bd314a6018c5808bb1275222b410e8c5d10721f3c7e9845508ae2ccc564828f065203d4a1186df0dd6311433d8c369fa7018c4058fe7110e2b243b2876b01ea311459982910dbe0ca4a114b018a8e0c8c1888c0f0b2e294c1d8859317a6018c4058fcb18a2308c3fc834727a615941db8fd318ba224c630844b1f5221145c48fe7159203d4109812711fe235c4af8b0111161d943b58c45166620048144b01908a) (ReplayFast.packedGroup 6 0xf4443581c7170a1d2c3f98a8f051630cc5ae83f704c642b2a02c42110d54ff62a3822b27ef108482053ed818a17740ac91628a8f080c4598899115e08ac4068021002215941558bad15c22ee43a483b3107221b4433842b084e1fc407385bd0a8e3f9c12653d3977222cc615531f92fa4ad64fb89f4a4e7115c2a4862ea4c703dc07a8bff1fce2aea921d2311856223c6135231914a226463251df810a02047fd51d9804600643b2876b054d46068c08c1f114a31528c0c8a3115e309a8aacb8d11462e12837c083230245540c7906ea15b020c93191df031e42b21e8c021002220e443587f10fe603b217ccc1f112e30aa115c20309c6008400883d10bf60be40df81bb01da138c2fc87f30906495c1158ba1185622c441c9231183d0be610183d109c617e42fd80830856070411f808523b208ae0428023002208ac3f987ef10be0a2c17c4869824e16869ff89fa86e30d1c1b843d18406159429485270b4221a40de83d110ca1084126924324af226444d8ba0a487080c406808524ae2e8461588b11fce490c60f52578406203404288af11662eb45dc8fe724870bd49f585c1245b1c2c3cf4ffb8ed60c82576c08501060d247fd4869810a21a457682ab23b32e844588fc5183d2bb604280230022460c17982f7051647343a38c271146307a434c4e3115e229444c822b23062bb40be85fd230e20e443491cd810a008c00882f3231b1d2c1455187810a3f1462c5183868e0edc1b6422ba30608aa576c08515da17dc5478fc58e920bda576c0850046004462a82f305ee1d1c14545a189c6021404185a1038217f49e28fc515da120c8c14aed810607045a88a4315062dec05e83f715da41cc0c0915a9f8b020c04293c5038202041a3836d070a0e241db81fd2306290c5418b7b17422aec10b83f31f89460e457889911662ee492b8baca0b31d144344fc582b2474a576c08320da454c0c6916e8b430f442fb85a115e222cc2108ae08b43109c2d08b5114862a0c05e84211742085c8b845a18766226445984210a8f0fbc041808116862ee451a8a73067e1f6420b80bd04322db41ab915312aa05644668aaf1202115c0fe80f302450f4627185fd083e0aaa1a9cb51114a2d92191c81d06aa0aee7e189f2855708ac61388a7174108ae45288b31769080e041854706460aec5b083a50b42080c11582ab06a6308c1e885290bee070462e88ad083e2ec21e8c4e30106008400880ed27da17e21a9ca5316c20cfc0418081004200442b286630bea17cc0ff8c5d17e603b456487df0186070407a83ef06ae50844aa42ab8a8e0c8c15d8b610b42080c115808301020aac0e0813f013d0aae101841f06460aac62e82bb0a8e4f4c5d888ad1156308c62885b317a6460c3a3879e8557080c21583230106080c2a382bb16c2168411581c1027e020404f422b847219a46118a530456030c5f985f7055508ae3348c2304560aae62e88ad047e2ec2115ca53037a19a410483a5067e02142b285f717e616f43f2822b159203d40918901119a25541ac826104c630dc3a582f8840716842a3832305762d841d293d309c6159454982032822082433485fb0bfa149c82c8a53017a0aac8ec8955119a2404091812901ee018c9fe8c0e85572d8405e83a5067e02140418565278a2e241fb91a51f8a461c8ad8aed07a22f4c2c98c0f01ee048c47f890111ae23344af895507020aac1a950598b42138ca0886690bf6149c1918c230a8e4f4c26d80250032165c2d68c0f09422f4c5768245045e50349fb93a9159218bc62887650c0e3114248931e84070084008852901dd07fe0ff839504052bb637886df0dd63144622944b186d16e68ea81872145168619182bb16c2020c2dc85a115da070c5498ce3017a294c2d48c2320b2461682e81a122cf062c8435059810619549394ce3810647348c64aed8b4216e419182bb0a8e020c5768bd319c640ec2a38323057616e42d08aed17a6338c5b093d309c6136c042808301020094010801900222a4c07385a90b2e04bc6118c0f0942459c82c84210c5a31849e281ff0c0a2e2456483f7041e490a8b3c597181e16a45d8940d27ee4ea4628876b0eca2ccc622832925694166403943099c72d84010801118ba1f7c67180e70b52050482c8c2299c702e41d2833f010602042b281c501ba0fbc529835700c625544668901024a03cc07b80f5181e2b242c881fd1fce11249d44aed8b4216e42a3832305764f4c0418021002216b407381c5083e16b452985a51846164c5d8821d19c516862dc854706460aec5768b61074a2fcc81480830042004407781c50b4210ac62e50298106070c54980c5230a46322d0cb6117e61f9419f8083004200442b291670386071405c80ed07de16cc2d083571846303c4ad85db0a0a234c4ce851c95db0c8c15d8b6117e61f942dc8547074a0cfc9e98083004200442b28bd323062bb462e90290de21b7c6288c45101219eca2387b50f76459c0e181c5017203b40a083ef06ae256c469899d245a16746118893115a31845d8844b1f5148b660785050a3d459e5f98b610042004454980ef018a17948c6502980222d845f987e5067e020c0109029017203b407781c507de0d5c4ad88d3133a1594927851f0a42141432a8c0f0b3a308a576d3d30a8e0c8c15d8bf317a600448c185b916c2020c01087ef15da)))) (q (q (ReplayFast.packedGroup 6 0xcf6101822b07a2159404f833d0cce504257ec083038629cc1058af9a30a338a574c4271685104e5a5906f14d50cf641c880727762224217845108ae11541878413067a28d44588a4e88272b844588afc867b03d41da941f06790dbe539842916850cf63fe836f11621bbc5b68b15174a0d04147833c86df1ff45c28b2f18660d0414786e9067b1f54918430f955e22c4562409f9072201c0118011013e19a43338889110a0e343b2830f0fe61fbc1458749010a0bd2187c30f09ca138c04080250046008400c801110ce1d1434187cf0a2616649ec430f8102006400885a527b1027e41c80830032004482e833d013e1f443ea87d70fb20c3c43588670e8a2e9457a8abf148e2f9c5aa82110b4a10a4209807f178e2a1c5bf806302b240d2187c839100e008400886630bea17c444480e917ce2d2c1c2838d050a0dba04fc33d20ba20e44038083004200442b2809f0cc617d42f88889110a03a4217845108aa1d941878ae9146a28845148a31143a0ca40ac820d23a12ba65748aaf15462ad452f8329042e02fc8b64ae995d208441058a7295d303d43cc8c0706822be457480bf1731301e53780bf16e92be607a808306822ba41f98159017e02f48e9842716952ba61d987fd14ce2a2c14786dd24611e660418081221645dc0ec9152861f008400880e9010628945708add153e298c574821102b202fc8a9409f867a417441c88070ffa0214040856515f210bc22884551f5222143018619013e28945708add15aa2a7c1da8547068208448e6891712be077c1c0830b061e48ca04fc839100e2be47d488850c321154228842f067a41743fe85650766301c04f881d13e2235c4af8799144228a4520828f01f60e023ccc839100e221430c905d0a8e1e627d4c8830cdd1e661d98455085e41743fe80810aca027c40e89f113f6235c469895f120e0e041478b15154608447d4409f8726201c04086cb0de61b7437487990e8a2f1c617809f098a50f2603c34116da3f5c5184af9867a417441c88070ffa15945e0888711121d3c3b2876b0c06186481983b50a8e2be4603834116da3f5e5888aab065208447eb4af981022b8456e8ad5153e2be41a0843104220a541c0895f239b235c47f8fa9a82a049a19ed05d0eee20e442688072776198c8e6940f100e4eec30c856523be112c5e08603110e1d948198547076a1d3c603833d067e3ea41db93f6980f1ff42b2941316562e04603828f08720e044af896711ae234c4f889a7103a4d8c3798beb0b4a4e6aa09c7fd0dba0a4440e89f111ae257c4cf89cf07021ac43d7854316ee10ec55c53f78ffa2c345ac8b3f051e10e436e834124630e0440e895f23b328444f851cd8fa21f543ec886b10ce10743a28b54a0671ff45128a211452292c5188a4107660a3c21c86dd068203ec1c0895f12ce235c46989f1134e20743d2854287a308ac81983d10cd25042819c2032066461e8c388a711462eb28c3cc5511622ed28c0c0810aca017c0318b950b4a166404f8b99173a082412080f7024602fc539493593d224d2819c22b0406020401080190022159405180a10412090402f941b00fe1e7c3ce85a50e8e1d943b580e920662c1452b90ad166e31245da8329051e1b74a115033914e2b845398b99174a1ba48195155890a0e1c18e506f817e338a82ec0830102187c0ff4fa9900e008400c888711123ea48ec861f28152f06042808310db0d2442283ec87a308ac0408021003200441e88419083e039c4368a2d143a092c67180c5147a2b662d2941290db004401083d10832107c073822b04062b645e0886d152e228c5474bc196ca228c5ae4ad98022008420c841f01ce10341f7844b0106477c56c824b090a2f048378b3f154e29ac105815919c641740d09086a0df0ed43fe8565067e1f648378a6714de297c147843901ea0e044af88d712a627c41ab881d01861bcc53d85a514ed41be05e8ce295b3004401080e715b2298c436c0bd0496338a1e8c44b040641bc1e88b05114621b457e506f94ae228c527886d8d520d4a1e8c203089621b4115856507a20edc12584808a8f03dc07a8ab887a30d4c2a3828f07a203dc07a90ad1146302c7f38ac490db0214040831d070e11fa2a3cb2f11462cda1a9c08506a60bda1e8c3b315da1ff40419155068210e41c0895f11ae254c4f8824b038a0f4462a8b5d151e1f4c1fc80bd06ad0f461d987fd11461bbc5b287d910390d4e042802300221d1c14582f28457080c0428023002208ac1e88af114860ecc2a3926310da0aac8c0844b23be2c8c147835305ee0bcc23f8747076e0a2a1a9cc270fa60aac3fe83ef0832107c206835315062dec19f80bd08724dd41ab486d8a8e290c57880230042004441c9187174222c460f874910da219c213842b0fde2d4454180e70516306405e826320dd461e210887110d61fcc8e64547a48630ac44b925727ee307a1e8c22b040622bc45288990a8e503c1e892310842461aa07cb0527ee2bf21e8c5470896080c452822b0ffa0214041856507660f448c08a5723be2cdc14790ad27fa503ca1088ff11ae257c1c08439171a0d2420683e4a843020c09381250412086405c81c3152d503e0428083067a0cfc1a08353171a10641f253fd81024f72856c0f701ea304c7f38acc87a3151c10188af0456020c011801110724ff42108aed10e2) (ReplayFast.packedGroup 6 0x20a2a10c8052865507e6288c61113a308a8a9c341087605643fe83b501ea454aa0dc54d0c5d50560a2824ca8270f140a5c07702954fce9f99256a81f148c3e75233884248caa06c44909094fde14d831ca7e74fcc3f8809f27b21c5c9eb85c286471ff41d48322a7e700942728023013e1c34380868327b24fdc1c583bf27e641ba9fbc09f0e2e4f649fb8397100e202c83785c1048a12129fbc09f27b248cc9fb842120dd4ff601080110276039a9fbc02509ca008c04f870d0e021a0c9f9d3f724e720e4443927327e54fde0408085013e1e5c8ec82f4a4e720e427184db133249cc443432788aa1dac14d8326a7b320141e387e70e2a20a29e9c71506fd4f461a383b90fe64e6e13d836aa467027c9cd8805078e1f9c9198828a75f22244cc93a988aa1dc2919c08524654e6e04f8fc517420efc9d4939b184622748c08c60a737027c7e28ba1077e4e6a9d4c09f1f8a2e841df8c512737460417c4ba19742307c62888b317592e86a06939b115e2e829cdc8b11166307a82cc7ef20b13f160428fc4a4af1d243cf506fa0de4ea217cc2f9115e226462c5233a4660bca8e6d257174247346155257a84e4f4462c52338102476616680a0a3a3201c1e388290e2a1c1438886830f9e0e341c78887063a1dc28e6c89f183d469604282f6a30b0efc8c0c44b08fd45de2108482a2db1ff43eb9363103a47644cf5165883a120a8a9c1dd07024ebc48d507f81f64d8a837d25727a540d65b480c517f5406e0d291a49faf068c84b4ce39506229454b42038406338a04fd3d7013d3f4e4538b3695c32c144538ae0978311445e0495d867e1f6440e82bb06ad235646a895c98ab0cfc1ab4c13892215124ccc80710722212115c7fd010602043eb85050a3a266446b899f224208ac8ea4b0997f6226c5cc4af981061e6457c907f0302459257cc0830102074c0e791088837281c4cd433d94e622c4547422b81f607649b142038172020c8c2808315f1027e10180810456027c19e8c130836226c44794291769106e7eb83b50ffa020c00c80110aca2c2463288a70fa62ee420d85a50b2240d403f8bdb182e018c37980f7103a27ec4698907024e082462a8a9b0be6070a62ac0832035106e5fd8c55018602fc5b4841b153531560418c550486107c0e04c5597f631942718083010217fc54d85e519c6458c8878667046e47140ec8ad08837020c121841b0381304e101809f067a3f5c1158021002202e46098b0918ca229c3e98bb918aa3f4c81ac3b50ffa15942d2859117b6305c03186f301ee2074819c5a1024931560418021002240ca609c203013e0cf47eb822b0106008400888971136223c62a8bb5182640ce07380ed0be6090c20f81c4982700840088c131fa703a4121841b0905304e58280b9076a1ff400c80110aca16942c8852901c601fc5eb8c13152e018c37980f71fa6049447f890711ae234c4cf89fb103a1e943ea85451876124437b8c489faf295c4478a5a884717d4121842295f3064c0bf8197212d2b6605e8aa6867b0cf4a0847a7868e10741db87f306d9108e0418422867b0cf4125822a867b027c11582030ffa00640088565067a082433487a71162226c1d78c591612296c57c8bfb0b4a164403f8bdb182e1bcc03180f7024e23fc56c88d70f4a1f543ec899f0a8a30fc5b484910e8a313443886f708523f4c54d4af9875e19a410485650fae4ff456c8129024e02fc07a8a9b045a2b4256cc7fd0aca241c46989fb103a1b2c3748877a78630fa3d3cad904560cf43348209013e080c3fe8565177228d45708897076a2eb43d38b9915d221dc0319181172a23fc11a859911ae2abc5ce8547133e182c9b148778fae0ed43fe887702522e9448386e911a627ec40e4ae9810602fc1b781c714e521de3eb83b50fde1d14438886707de20fc5b6834106de04a448088cd12aa0d5c574436f817e030c1b747a7912e2eb41da87fd09b6009400c85650b4a16442508b95173a1bcc03180f7024e23fc48388d711a6257c4cf89fb103a1e943d387d50a8615145d2887709220e045d4828d10121bdca1f4ad984560cf4334809f04061ff42b280b915b22ee451a8ae1112e0ed45d68af90b4a16445ca8b9d0de6018c07b812511fe241c46b88d3133e27ec40e87a50faa15145d2849127861bdc5d44af98042004457c4ad9845619a404f820300420044458889b075e31645848a5b15b22be612080e895b302e43fe85650b4a16447eb433d813e08ac10187fd0aca0cf456c80b9180e16942c88af91162226c1d78c591612296c7ebcbdb182e1bcc03180f7024a23fc48388d711a6267c4fd881d0f4a1f542a28c3f09224f0c37b8c4c95f32ee451a8af915c1301e0418021002203a4076842903892be61da87fd010602042b285a50b222e545ce86f300c603dc09288ff120e235c469899f13f620743d285430c06182c0ff8aae95b30cf40418081003200440e183d114e628d467180bf15b22e621e8c0830386226c52d8a9b042e2be219ec0830102008400886630bea17c40ff80e9061e226c52d8a9b17f6301c568430f804200440748083010207fc5398b99146a2d2c557409f8456080c0108011100e0f4441c809f067a19a433185f50be241749dd80e9061e3f5c5398b99146a2d2e1058b4a9faf008400880e91162293c5478bef180f08445a5c0bf0f31)) (q (ReplayFast.packedGroup 6 0x8400880e914b61e9c1da80bf16d2207419f89f3119a25541ab83ef07ee4f145c8430f8846139427184db010a02040108011061e072c3a9876f15fa0c8407487a708261c642cd863714ee29045fd8bbd0ef22f7a53bc4db09ca1dbc2118a7715361de453f4a4181062ba457c8209165629048af878522d129060ec8a409657473c3c291bc95d302fc0628a2c94830204885905f0cd2063c8874413804200440748083010231845f98a9314a6104c59580bf22d2444c0ec91ce8ea700442118083010200843828bf315261d4c0748a53082602fc8d7915d03b244323a9cc610396138c26d80830b3a092460786370c16483c871818124990c3e0418081061e1c145648237089207fc0fe810108250c3e008842309ca136c042808100421dbc1908afd01d21e9c5208b3b14b62da45fd8c4d0ea60c3a520c42315fa2cac57484a90e36166c3bc8021002203a45208a7f17be02fc8d94b2b8eaa1d445954afd8b6a16cc38d4ae98846020c0408021002203a43d38ae90b622b24209823703fd2ba6010801101d2020c5a38bbd14ee2acc51c80c3046e45e4841818122d11de626d8025003214ec253801108460084254871b0b6a03a43d38ae916562d645f58a4b0eaa0c3e06191b2842f085c8e6809f09ca136c0128019061e1de455793611772225c5d887190e0a166c5ca84a117521dbc5ce8ae989221d449794779861e085c8e6809f09ca138c26d80850102009401180210032072c3bc8bb10e321c142cd8711172a12845d48b9d23a212445dc86370c164bba3bcc30f0d96085c8e6809f0aca1ff444b8bb910721de43f885a90be221ac51a83ef076a2ba433391210df62e943ea8427085620745a18a7313e602f4466895518a92ba62d48a350be21fc4435802100222bf481d8931884e039a3bcc8390d9615945cc8779173a03ec57486030cc645b41d48b430fe624c2814c6950f9d2ba65cc8779173a1414012802109c6144c3eb880d0ffa1b2c0418565224248cc38387f30b7e2d0c1d4881d13e623344cd85190a3e176405c80c514e608f40e147798fae20e440387fd0d9615942ce8619146a22244cc9121076a0e5435c881d0ac627cc28188cd1336146428f85d901722ba2187c217239a027c01080110aca1b5c5d887fd112e2ee4403883926c22abc18787b70fa21fc43f987ef17322d0c5d283a90dc220744f888d7133e1de4444912107261b142478545173a167451a895d81da1e6606191b08a8b03ec28285448ef3180c30c907f17390c3e9b08aaf17822db441c88070dae2ec41878385078a222451a86630cce1de457e86ed180e16945ca430f97822db441c88070dae2ec4041830f172a1bb43bc888907261e642fa8a7302b248423bcc7fd01061594331866710d60fbc3bc8a73038610a405c8b43075225725a5c2bb18a91de6041815923b6426c0cd9226861f16942d98a35061e198c3338c0715f90c3e2d285b31072201c44483930f3219a42fa830e8daf20148144217a39a027c2b288b10ef2201c41c8bc1042e40a45c484310dae16942d9859917e6294c60783ad01ee200c2828413111244841c9845708aa2b24599821116960cb43db87f30d8a2d8424783f121661512209c0830cc6199c60384129697201c8148a5317e620e4010801111120e141c987990cd217d454980e916951e6641c92188daf201c10b902910721b5c14f87990cd2199c444838508ae2b248a1921990d6219c17882d2a2872f4c04180810fde30dc371905da42244ec0ec930e8f331b5c5e98bc1171220e440384db004a008400c801120ba2b248a189d9094222244cc85910b3a152c1c686bd17e6294c3e782110fe62d8407680c30f31450e041943f186e1b8c81d8a93041a05648ed503b810617d481d46d7a242199c30c861f0dad40a61e394328daf006426d93ad010602045e98c45181e2b2436b849124a648640e69142842f20e410b87ef0df64484331941c8827080ca1142179072020c10b85b10b4a16cc3838bf314a64484331866724e6301c0e187f32052104a890c839100e139426d93ae842f139427184db010a02040128023004200648e88705042e276435c8998842f2f045c48431068220e410b87b70f721f443f887f326aa2d8459983f1065a509c89086690bea218c82e8a93247e08345645427900e186444483950ac544861d18bf30106159460785bf0a0a44844aa895b119a234c4bd899d08da146428f8209032e02e4a11c1c3152544861d1808306ae0314549823d2075085e61b88390aca44842d485f10b22294c4358c0f075a03dc1f7842708562d8454987e3042e4fce05e91d5a04a3152890c839100e138c0418081004a008493988892466115c22a851315922ccc2ce832d14a608449f98669224247540ec924ca7e72fcc010801110d6109c21580ed16c2464c0628a92a4e7008400886630cce21ac213842b01de080c54952339072201c4448999071a1ad43e751d190721c6c3f385a70b36144c8e84779913e22c48e6809f09ca136c00c856518c220141e387e710521c6438285b50b4e166ca1186cb17b64eb43b78c4d14b62fec60b8c3f100219dc3f08505092203dc2a292f3133e1de446b89c50d1147369f99233239a136c04f93f324662e841e388050fce20a4382802509ca008ca118683010a0204939877108aa4fdaa11c8050e22) (q (ReplayFast.packedGroup 6 0x82433486670496091c050805f00f62f4c10b8b9514720dbc3fe889b075e03d45e38bdb024e0c9c4cc876511fe2c643a78bcb11ae0a5436789cf26890c3e14d831d070a0b4a116c4530639085e5ca8bd31566226c9b08bda8387473404093f9045a004404f814b27b247340108217061e070c549820327ae03a20e1c08303864f5c603430f84822fcc549836b061e091c05f8a52861f020c8d690750493063c8ae4217845a00448e68021042e0ed41d783a904920c3c2118483083a03bc1018a6a86df1c349e1424984920c3e9eb8a34849309241874217a39a085c1259176842f473443b859d101608b40418217180e080c0e18a7307a220e430c88891f52266210bc7c710ee08b4254814b239a027c26d8083003215941048667097e2e6410b93ad0e024f0c5d286e7261a4844872818f048229ca10bc7d710161ff410b8ba50dce20744f989fb119a234c4cd89c7120e19d44338ba90cee1a2439b887106de048c28f80f30a06158a25fd1cd0cce1f1c43b880b045a052c04f8565113616a458486af13e627e446688d1138e262425f85b91262085c61f49318fae139426d808501021b9c33a8867189a19dc34487370f364fdc3ba48678e0208aa33ac6750f6e1f0c344873710cd16e625484db0106020400c93ad0aa21c0410393c315a230fc373905c897f226c25484db00320e141c985b9091e4eb438093c3187e1b9c25f805f05ad16e61ca880b0ac61ee43e285b88b53199c104880b0952136c00c856510724d844448999070a0e4c1ca8765275a158c2d487b913f6219c4698797120e0b5c02f8129024e090407a8a5f017e2ad23e3d1cd10ee1674405822d0952027c0a584db0032159451e87d7061e28d444d8a5b107218644448999072a1d949d68a4b0f8e158c2d487b913e6219c10b88cd0e6e291c4e386770d110c3e0108011084603a41878a1c90ef12a4116809f02964f649eb85be8b531ff435788390b521f1c40e87d10faa1f5c433874517cd1f1e36593c30f8d1abe3fe8bfb0fae207436586e710ed16a640387010eca0b62116c09f02964f648e687f10b5217c4a08824b045a28d4529889b0d5e296a116d1cd2822027c0a593d90fe217c42d2824b045a2e545e9889b17b61abe41c85b98e92219a116d411239a159404f814b27b217c42d285910412136c00c80250942085c11a85470102028402f82410496199c1168c0f176230dc40183ad024e23fc46b899f139e16e462284910cee1b4435793b30e9e21d44cc8c608b731c0492b422d84121fc42b283b5024e23fc48388d711a6267c4fd85b9045a202414f86c50f861f24435853727fa0ee41b182d2845b1ff411687c78db61b9c61745b98ffa1b2c380822d903a1e943ea8c2f1826300a115c29f0d89085e3a2870d0f3d052e8e6809f0296085c5d6822b0b4e1fc42f88c511136316441c886b085608b211bd40118a908b62d48a4f26c22b145e08b850fe217c441c886b151e056411687c7017a109c5ae422d8fe217c441c886b0b52008400889308457052c04f91cd042e2eb40418081004200442b28bef045a176433486630bea07fc5478ac5041a08dc05c80e90b6a1674628822b181508de041808103fe2b142dc8af8845b052c5f7809f239a085c5d680830aca08dc57e81c3038e0824116823d07de10a45628a4f16ba0eb407a87e50186475257ec2370296027c8e68217175a00840088afd047a06e49e880ec95fb02e45f780830aca071460383ef085216745ae8c0b07461f9462a850512b6234c4ce851e846f052c04f91cd042e2eb40108011151e08dc10180e901de16d43f98c5111364ddc62c423782962a3c042808306d608dc5c28a77882e4f124aac97b08d908de8e6814b17de08dc3e38159046a2b123e3c08322be13b48354413920e0f64469897086d70084008813b01d108de05f8247149d085e0428083004200442118a8f042e2fbc1b593c5170a25542098249046e293c0748ac5017e1e9c0ac8b5d07ee456a209c3bf004200442408203071a03bc3f98a7686d72fbc2118a8f010602040108011083a03bc5ae80c50496080c33181ff15f22b1210bc423151e008400885a90be20dac10b430f8496080a10bc5a90be21fc42118021002221ac3e287c714ee039c29b414ba39a027c0108011042e108c0a585a70fe216a42f8830f082621ac3e287c714ee039c5204ae9888e4fda53bc3bf273529062f887798fe214da209c4230ef20084008836b883a092c0738202861f20e4a02414b813e085c1df91cd0296201c41c844b2776199c242414b813e085c1df91cd02961b5c18783470fe610749cd430f88461de4041808100420044077830f0cd2198c0ff836b112e40d457c8ad086d7020c04081ff17e62d8456480c515f10c3e0108011084603bc3bc84e509b6021404082030cce092411b830f17e640bc564847914824fdc3b9430f84920084008842301de159444b8413206a1e3c3c891948297473410b8423013e008400885650d960c3c388836b01de052c2108a77205e225c2094a77a39a255633484828ef32a4c44b8a9a8297027c10b91cd04920efc242839502950dae3f783bf068e1074140836a861f1b2c04f8217239a108c01080110aca0c3c44b8a9b082609243bc916501dd1de604187a7206a1d4e8b8907503024572209cbfb0fae2a6c3fe80850106) (ReplayFast.packedGroup 6 0x3a453d8a6b0bb6030c8cb4a0f900a20ac4148715013d27d64fa8931255e11e423d824b09c608fc2fe8233048a0f5404184db141e201c5148a250bba193c31f85e117ee295c5668b8d02b23f348fa91f927b618bc1cf8595051a454c62e4a258106004401090c923ee061c51291969453020c008802115762dec0ac908b23ee06848ac8a258832039a507c9f512624abc12584e3047e17f411982450106004426d80210c66490c5078a25157630ac6118b7b1122056460f908b23ee47e40d0884f10ea45648fd91fd01ce1e5c1bf4a258106224c2f08ad1172205648fb4a0f9262092c26d84e3046618cc0418c27159a2e3463281590c1247e24fac931255e11e412584e3047e17f411982450106004426d808500420d245e083ed081618cc3e287b501ce27d45078c27152e295c5b2863f017a4662507c0110042039c95788d10bc2179429b8be293eb020c0409131219247dc961919703b2061c52f49db89da47ca4e7c187031242fa4cfcad91441262603488dd93de23724bfcce3152520be40283c30e2620ba4b5c805105d257e8f7908b034a47da4abc31d05461dba498c3d52471241e50089da920720149bd435781060214040835691af0e6418e48d387924dea468ca8311262a6a467c5c10b7623363f588778e2a128a438c0850102111c8aa43d9868205641ec47c786820f62357c08301020e241c281fc8ceb25e42dcca11141d151e1558bb0894720141e38828884707640ae4413872a12121bdc23f09050d5e229831d073207f20ebc98513de23ca0e1c1c3013e075c86883d506ae48f433484ef258d075e0e1809f0aca0f548ef837b1782076c271841316222b541a083f5106a0eac238897d12f227dc5088957120625ac1ec81d714ce05645518fe7163e504411a822f0bfa2c8c51485e101ee440c0c3812283af2f048ef8b110682020421181d7154608a405141d78102075c05180810472128c5144423810244d48918425047208a45868a2915461f7c1aa80f50566049a209c0810652108c56e834107ea20d42a38a9f0b7205645318239144a0eb4238897d12f227dc508896312d60f5c17f83031f7e104c1c045b981060214040911f060647b22a3c4e3010a020411482350bfa298c57885e1097f45341819296882703d40ac8a250472298a1bdcb0506522cda1abc1c3013e020c040913323fe48f41bd82290826075c1ab8acc8827070c04f923d06f608a411c808123be15942098b2315aa28a455183ab26ae25f44fb89030947028402f81268827070c04f923d06f608e47fa808524f202048998ff30616104c9df83ad14490dee04181c3013e47fc86891df09c617f4963818f14c6104c53343578386027c91e808323fe020489991df06ee075c1bd8aa306ae2c8c25180f71451104e1d581c3013e3fd491e808323fe02048998ff3051e4efc0eb837b215a2b341178a5686f7070c04f80812266020c8ff81d7247a2f041ab841324c603dc2518aab07ea0dea1abc4e3047208bc2fe8a5f06ae2aea1bdc0850386027c93c883525420204899808323fe075c5e091df03b611d44bf8981141a25f44fb89f51fea48f422d85650826498c07b9365094609342a38ab5084a1654553837b0fbe206a251c4e304523f9c2fe835714fd104e2718a21148608a450e85fd06af1784963432792fe260450641c381020c9c1e881c2864f020403d80a083870d5c01281c30e2a201c1e388290fd600443f4837f01020214193801909b600849eb879d01da1d942518413097e2c6451c8b47018644548ce8303231d12fe98192f5095a4c52209c08501022c6c5de8be717d61b44955915106064a621b7c9f712ad0d5e0e18715100e0f1c41487e90fd61f441bf8bc10102021419381db0022008405193d701421e74076805f00f61d941ab836f0d5e28c21b7c3f506dd0d5e010801101da116c5e085650b720eb435783410cea104c25f8127106a241c5b28bf71386030c4ad83568ceb116c45688cf27d22f5c61d867518911abe5b88b3f16ea2dfc5c0867581861b448d845b9a7ce28e45258a4704821b4421692d4897f0d0422d8bc10aca0eb4209812711fe241c50889c312d6256c1ec85b9046a090425f45b997c62d442d4c0c318a912fe1a08085085a0bcc1308355154e05645354413a4c6166c11a854683872f040408085064e076c2b281c3171231741a083f5106a0f5425f88ad18464f5c05180a114a608d4120805f075a2b2454980f502b2104c0934503942225aa25fc081227e0f540408085064e2ccc5e08b8903b60dec1eb896d140e25ec23883ad20850dee21185650106020418190d123fe11cc4be89f712064f5c0508a5300be0eb4093812901ea061c1bd8ac8884702140409123246a0c0c91e43d581020f4610480a2838702040e180a286df02141f783f116ca085e13d82f283b710c42198b108387070c10483af1782159404093d70142017c03d81db13ea27ec4fb89c312fa241c10b8a3114ae10c41fa8470842f2f0409380f726ce42b407a83f516ee3f9c55541db8ffa207c40d86cb0fa61e745eb87650db631220e1c209075e1ff40408085064e116c5e08565114e0aac5c68b3727ae08d412083410862028452b8acd152e017c856815907e6049c47f8a1112be245c4b5838103b60c2c1ea414b813e02140408565239a052c9ec81c32822))))) (q (q (q (ReplayFast.packedGroup 6 0x1ffc43c435b867e0d6a1aac33f06a90d6619f8358939310c49a349c3835e2bf24c0c349168d25de0428b80926f260449b49099302242247ec9f711f9250e4bb8942922325dc48848f792ee23da460ca01118124a65008928934f270c4d3499d938626724c5c9c3131524564e1891484a727a412949c793d227224dcca07140926be50389c692db281c4b649179422245a4d6c9b9143125d64dc89749357278c50b498593c626b207ec9ef01f923164f788c492cf27bc4d5496593de261245fc9ff117d258e4ff89dc92c327fc4d7438192ce0e02493c965070123f64b18380918f25841c04253924e094a07ec8fd01f90036463800c9183230400648c991920032462c8c5001922fe45f800c91a72014469422b901208aa433c80910cd28962878a24a07f201c81f4bc382664f6a37cc6f91785417604193c8a087201c9cc503b900a4e9281ac805273940be40293b09feb20249cf42d990120b620bbc08302ed05ce041817282f3020c0bc417b810605ea253c489094d127e244849e9fe702049ad409981020262442c80711090fb61a483ec87d70d241f5488d900e2232443c807110d0f9e1a483e685d302141744175810605d2289c48b0a2520b6402882c905320144144827900a209a445c807111502de1a680b690572014415436d868e0db2362c8090d893fae40493528d93202436446c190121b027f3c80926a11b0e40486c28d8f202436344a589121292250c48909411a0e246868284bf0d2c12f4fcd90164d3a5b2c80b2695156e405855a8ac7202c2b1455d901615722b0c80b0ac11f2e0428b648f831f043e54cb98b2e32e27dfc7fd26913eb64f089b593c626d27d4c39f02720d7c0734e8189ea139a626c5c9189939fe01e825700592bf60408afc99c7135c2fd49e593722792632c8750eb92a9e27d85c50cca2a9a630c04f00a20e7a57cc08515f127b627c85c50cca18ba033c0310236019a471c97711c51ec61c087b113da258262cc2cb073d07ce0f9839e989b171c3e742cf859e0e7a4b4c381130225a2486ca0112192d963998b64988b3114850908d030a435a622cc450302066c9004c45a482063c8e948e79402239a609c27f05a9303e24584e6973300bc5cc4af181062bc25fdc34926b92c660428b1897e72fcc87f819121312fce0c681a524492bf60f18afc97d7210c4444bdfa72e0cea5ebce7f1cd622647404315862a0e7a1f4c349089e0fa25e5cbcb0332060c0ce909697972f2c0d28191210d2f2e852818d23ad157e40585070b26157a5dec34907d12ee6405855e976b119419b4bb18e6a1f3a4e9c9f713a525464bb89509753141c3e74b9d8a5217ea5ccc2b927292e5690e83cf252124764e1891c972315dc6bb406d90fe1f3a035c01f09cd0006036800100d511f61ca847c91f327bc47c49bfa56a26fa4d1c9f713452e06246873309cd2dde39a87330f9d242e48589ff123d276e2e289da924b25dc4924b7589ce2dc6397872d0f9d266e2328220887b10f44cd4b698052139a5b2c25d05d12d664418632969f29841198a74968f20fc1f34b3b891a1f3a595c3c108f92c7e1df847e963704f41cf492393c6248a49cc93913fe251a58cc73105d200ac2734b118b8a18ca584c04d01492c160418afd815e4f2257cc73105d12bc605785d102e92b764a7899495b3202c403863695ab202c403862c8f970e3c3e586c2921f278c4874ac584ae0bea55ad0a30cb2437a557c34d069600b2555ca5b26b5253e4dc894e954f07bc317463b954e18ec320864d267d18ee553932d0c764cc2553c6430cae193c9944a9f859e04f403f4a9b8e56139a52dc1e903da0e7a31ac291268918c631a84d70c61294e26c84e10c5d292e3b4876109cd2896084855c93eb201c2288b4e9113201c44449cf878e0b5a4cfc34701b60eec1b6495f810602141f2c34907c907fe0088021010205f44af899f03fe0d740738139027a02720ffc1ff139e24c495789f5144a056451e8bc116da2e344538b88947b4f8c51e8bb5111e2ee24fac1ff133e257c0be8011004220144fa882b06ca1fac07749f5933e273c0be893107aa292c4fa813b06d6169c1264a4b89c614a42ff4a3d9136229c6324a29a30e2ec462e88ab18a107fe4e781ff1452432427490c49453063c27692b891df23bc4ff88d88a8f28a4155c54705564f7c61149f5a13e063c91d41ff82fa138c04085fd03fe199405141ff89c605f42fe8083010208d40ff499f939e05f449883d509c602044fa909f1f5a4184838818b219217f42ff86690cca432c95781d9133e28a251cc389070a081a4cfc08301021fac4158389070a0ef410383c9133d28a611a8a25955e2b344538ac893eb273c0c384ed2329276e33285fc939f020c4e7495f8106257c4e7c9db2115257e1ea895f213e063491b43e5889e0f924afca2902fa138c2fe8665139e24c4040823512be063483090cb03b22abc2008acc92bf138c2fe8247046a4abc33286690bfe24c40088021010244ac7f5929f23220764073852d155e2b344538ac9077a20aa498c4e31262092c11f85fd13ea28944af8a29945206440c790be945343240c6929c92bf020c4af4a2593ea24c411f824b255e2a5c4bf88d1141f0f0c8c049f59262092c271823f0bfa0914008802108f64abc4fa8a83152e338c50e8a9311522a3c50787eb0fda) (ReplayFast.packedGroup 6 0x33563fc93ee942726e450942c188660ca414782c08adb15b466a8ceb19ae15bc66c4ceb8aee15c47a84cd58ada3d1c66a85891e9515b62b68f7d19ce16146754f7d8b16161c7be456d8ada15cc2ba8cf4937b16e44de545189da436aa27d449289713ac72cc4ed21cd1a1e3438e58a8934bfca23c4f121b9511601d80a0a18713b48615443896a4ba2a20c4ad09764132776c40307ee3bb2a1fcdb71aa60fe46b3543da5f6076489b543b9aa2359472ec3f91b591bc63788e5ca65b1f64996543991aa28326dcc6dd1b7150de97e84ed21c950d640488070edd4d3e02080689ed7016c9d64f69807e039a7accd191a120fe46854cdf866e4d8c9b749e999be27a47ac85710ad63dba7accf6b0afa3df24f4c58313d215dc7b44f57807e03ac0748347269d1bc67ab8f590de21b8c7394f599eae39ec3758f989eaf1bb437986e71ce1397e630807e9cbb397472f8f570dd23d8272fc6e50dde3d6272ece5d1cbe1b8472c4a9b8aba158c24d85c2892f012424b42df86060cdc4a4894727124db454d82de87bf0f7c1f18886a86720fc1f4543182f24e0c0ba542f90ea1842a14c1b120b9509e29e849580921252868d0d102e9508e021849485830eac160541d898a01fc2d184a0a80b0d64a008124a8070a4436982bea7f31d9c15186c2a7ef03dc1d3812311fe24049e78fc30a861e9462a53e98ba205da499c5070b2e2ee2160c2c1126611d29f3c0f50426049a41dc83b107a139a9f2c22f012a0812220c44110f14f8e36789e2a7bf168c48153db860a0b8254fc4c700a62a7a9e4c7d910392ef62228bbca78f20cc43c53c38fba0eb41ff85a8a77f11543b5903ea77710dc23853b18f6a1ee430c855d072a22229d7c76511154e9621a8470a743292c44344298852267a7aec57b10353d56061812287d305941f44e5b9eaa397c72d86cf1cb13d567ae86e90dba3d527aecf5d0da63d629cfc91711fd4e7641c8888a737171427c84e6a7331364529ca530c5a115c443538d8e4a1d329c5c93512b14a869508138a707113c4c053818b9617ea0a3c4e10bf504ce0a38133073d443688688d8a6f7201438e5377a59a4dc627690d2a6d323dc4cb48e391c6265a134c25104d14d964b28990a6c74db44a34b7589122dd29aec4f327594d6e00d807ea6b3174410247318e6242ca9a9c7250ee52bc60fb8af0a68f1fdc9a3535185920b0c9a1934f815a0e7a39ac5cf0e6a139a9a5c96913f94d262a884a0a68f0a149f84b7589ea2dd29a2c053091213144ec533f84a20c0c9c5915aa65b0ea440c53298bfa17ec3f8883b0f9d4c3e2618a9ea5df02ac92652c7908a114444352a1889e05e294fc30d13674e0c84349b19372214a167c1cb043d0b1e33185f882930b1c1674135829204d41cf47ef8fde1a8a0aec181039e183c4d889b3121a25940ae800709294a761dd836ca52f0c6418d839e862b14948e7431386260c520fcc1f903f60e7a93cc1b5015e05e2939c4fb09cd498e05892578aa6144a13cc2790059494e4a98354a49b073c0ae405580aa015e02b839e83e707d40f949a18a0a150c28e841b1341490e228884507cd48f612d839e82830074145412f828204bc1cf4091861a421c9b48090a3df12248f7523b80764f9291bc12d073d074e02e839e811b074c0465233815e489e01d92258a5204fc074521990be14b42ff520f8e4a42ce04190b2a3ff097434151fd856e4e528fdc29b063d2a7e27a8a9ea3f30c0c04751ef8e4a3a028f6c7ed077a20aa8edc1d90121474e04180af01ce09c401651d181ce1fe407451cf8e521c9c3e751cd81ce03a43fc93f0a37b116c19d51b38a7a1252843c251210d46be27385fd0e524e328cecc4d0f9e1ca42735199810213f48cac7970e4a1a748ca40f18dce34c2075c0f1002603aa8cac697230d46460f18098a31f174c3e751878e9a303e42f8859189a303c3e751818d361a5462685fd0bf62164a07510b830e442a8bcc1d9011945de2e787cea2e300dc128808726e24df2895c30322b623c447393892256021a8b6c84d0e9945a61148098911b1144422888ca0531a6c81451658cf61b0a8adc30326dd45564ea8926a2a7141c2ae4131828604c28a8c5590221450e2a88110a2671fc4435513193062362895c00505bd448642483e8a227041c085802ca21b4db4046510b81560572868c1e502f20f9c4c087c50f6a17f42ff86690a69024e9c58092a1971fd429b50c584a20b7a85fc6b9093d42ce27c9380a15b014c016509f879a0ba25a3c30327062d1a84dd3ff024d1a5e12c8696a13306bc09c5087861a0b7a841c25500592e060d78b809f5300fc7d4507f8d5a125a09cc0af02e904ae0958139073d417e27a84a08d2f1a5c35a86829cff13dc02c8098970302bc0744b5980f21282562cac515f12d1e18182e095fb0b3403f442383b2108c003808c9557009c0734a9f8d724eb254dc009012528660428053091239fa50bc083278d28460408aaa8a731da429c4a078a0e4d62502c20b22a50c8e3ec83228ad315a48b64a01810a2a6a4ffc03b153d27de27c8b588a8b200c2a24635900218d24f7c1872805276627989d893d316249d049e390024d12359c8010d651ac640086b08a87200c2a149dd90064d8a40dc7fd1035207e3fe881e90331ff440c481d8ffa207243dc7ff10f521f63ff887c90f3)) (q (ReplayFast.packedGroup 6 0x82410693eb964e25561ab8abe90f3080c5d281db186e0b0404091d90f3d0b060428af52a2630cc3a493eb05e9076e1018ba50106008c0088085004202048f68b5510f2076c48188d308560e1c1c283c7148e2a1c073831d15ea0a2c05e8b2705ea0ca4432919722b2063c83841db84062e948f68b550746543c0418023002202140408c3b2856543457a828b05ea0b04413903b12d61ed43f58a4728220e1c1c28be704120fb418e93c303b62c9c7e1832912a90b0657a80110032021404086cb0e261e5c19080a301422c9c104805f00fe0b0412388ad183150ae8f684e50046004404280810e9a0bd414591d9162921e68f684e50046004404282f705e60a2c58a83c70e2a240c3a6420389ca008c008808529ae21e461b9505078640bc41587eb04060bdc179874d0e2a0a2a101cbe718762d54271808300220084206841f16fe2a1c07785ff0bca031410191630466056455f4879a9ae2d54a8788790842103420f8c3b16fe20d4a158a8718761f641d484e3010630642fe88a50bc2440c9148855030e53e45044879a9ae008c008808505e6120c576828b04962dfc58f844b10f1535e8f694d7076e106461b8b7f08fe120c225824b10f1543e1f79515174a120c1bd8aed049609145438b7f1832291c1fb8b5529c647b4a87551587de540c5aa91ed042e30dca8a8af4aa070fc4a815515810a0fbc17b951318661d2461d83f5114e2dfc95794d306522c9aa89c32f11624abaa88cbc1187e29dc61d808505ee0bd41f7840d082209845d28b55086e0e8c3ef83551f8625ec1eac3d508e1543e2c48c36a43f098461d921f084a2d541d187df06a9487e22d8a8703fe10b4197827b15e920de3ef8c54888320dc21880850102110243ccc3f1832138c04184db048a08fc1198a47150e2afc319858902b2182490f4327875e1f4c1fa883508e20c9c4294441888221e4593874f0641543638a93aaaa171f641aa5509876e541e3f993f0aa0b0f0c481550387fe2dfc53b8c3aaa031624a45c7d9291553fe0ac8a86a9fb1f9c41354fb8106020488f9069030e4452220c755113e20dc22054f986de3152a69c083010a534aa7bc8350f8d53d622a888aa5cb44d40ec92e4a9e711343b94b15804600448f693ab051529de041808514ed2c361f78083010a2cfc9e0844d162a2c341ff8b36967f2cfc5b64aa383b22a8a59fcb3f07fe2e32a78c69d0e9953be49d82e0a9db206ca75c85529d326e44f954e3a9c6437a7e9c18d033e4582599ca29147a477c58a8fd31665507e53186ef15250be617c941ea9cf1fe49e554e587721fdc14093ee946b0ec41d58a34a9c713b497b54e1962a08fc53354db8fda536a023c045008e23f2a6fd373024d53761de836ca9b70ef441654d9877a1fb49f8433d867a2a4a10bc085042d535e2058aec984f2fdc61385e517c553562769320a9a711349e054d1831642525fbd4d10bba17845fb54d194f6176c54b4ab98c0a182455c54cf866e4e5c043507f8b4628da0ebd3870092075c83f475f8ebe3eb430648f791ee26ea14fc29f05a5533620f8482a5ff396497f522580764d6c91254cba6c60cdaa64c25126f9531e43187ce87b7172c0db83daa98b0acc19d43db87b605da171c25105c5530e18191f929834d8c19a54bf86060cd2a5ec4df0ee9101e2338406a9770e6416854b987760da2461c251066a230c4a4549d80b25272a57d4af011d52de26f802ca96b112c27d888aa96716d481d505d815e42642e9905d2963474429780e8a95f23d44f2875c803b007435293aca3fb00cc8fe54ad8eb652ae4a189e6a953014c9d654a78cf61b029cac043096a4e54898907e880f214420341e1816607840ba54a587720da2a51c1b315e15286056812d01d9527e34f86990f9d527627b8995131a27944b086110c1a072c29d8099094e0bf4355875ea93708d404c549987520d62a4bc341087625a2359c2910d65525612a8fa88d6719dc359549389fa016435e93ac96d31e4c28043dd810617541ee8b68a923119419d548f89c21cf42ff548d88d6196c1124ff58b2215723d2c6f71fe914862e28a008a3714843d2851a9eab0e9c7aa49dd81f62772094c5db0fba1482090c12906ee0482a45c3a91035074e02d81d2a913108c472548793fa207278ec4671e3a15fc2bc8f2e9e43195c2804f1d9e3a161479054859aca35e41f88d50a907009c00a80eca903182c4d0547f8a0a1472a36d38b06b1333ea368ccf017e51fa471c8e30a0151fe05e8ebea8fb1e542804ccf999e31ca740c4891d0151ee37482ad2461333e65780c5199d1ec614886770f6151e602c84f7094142fe27a90bea8ef010c8d94b6996d205e2007c00f028151d615d8358a8e700fc0769471804e0a2aa37c71705a951b66398d49018635d2a35c19f010d51a60df80eaa8cf16d446954658c3e115c445535d97724d742ae54638aca15744f4510d808244340345461897212cc97452eba5d6517e25792f6a8bb0cfc1fb8322a8b7181c4d0544381f615a266ac0e119a9040e08180ff00595106a209443209d1a8635082ed0d4d108e9b5936d084551664878992a8af01ec16a54558d2a3132a29c8e7010d442e0ec8cd9806a33627bec109005909761a5825d18993d4627692fa9e8f13c427692fe99d71af42534cd9a216061c48788eb010d335e40488070ee9) (q (ReplayFast.packedGroup 6 0x4bbe18d8e7ea3ff13dc8ff52eb944a00b2972c3050eb94b8e235864b044131661628c58a5bb172c2ff5287832a089235dc6bb27991d7e43a875ea4f3073c30741b3815e06cc7b452458b9605da920d32909cd1d6e182875aa46711ac19d4863a44a17ec4318c4ca44b17f430085271899487e0cc8220a3af172c93c51738332067c8b949ef8102013401e8aae851327bc14481930342475a144c9ef285a458a13cc28904f1481e0fb8ff3003605ea8ffc80910160164253517583c605da8b7d175034a06848b75175a482067c8ba51d38b2a46de283852ea34f20242534ff58a0e3fd2309c1cb0c2546963a684e10bf1463e0e7815ea2a30d341a48178820f041c0808f68a29f17548c749439286265a8a6c4fb013144fe3da87c30d4d44d6405810d073d448e404937aa24321940de89da979704245e5505d835e417288fc3a72809445601f91d2864f229c19350d980a650725a3c049168d281e4058a0685770ea415d4c2782fa309a58ad035162942fea3092eaa10712cca2f4f5d8fae3d727e5c45327c9016e02d915084a70d0c1294323867e0c8a33ac5670ce93f1601d94a08d671b4c3594ceb8fb2526266ac4f519d531161d493c8987f0f249ef46358da618d261dc4fb03f6115404c441d883a5422399c73323fd24ce1dd8cd488531fcc214472d820a24ca34bc72d0d2d28964058a24986f06d49194c338b9606c42fe4c2f88d60cda60cc7b91055300e4328b5497cf258430848c5918a23ca5e5c1050aa2155ca584bc78256039a4ecc48913b12f0601d813717012e969d4876e8e6b021439a4b9d8cca17ea5bfc4c524752c160da8b04858f17141634b558b9606dc2ff4b3b826a01fa593c13f2449087e32c8119043d2bd627984e695db17a42734ae98a9a130c85f4abf80b24c3a4bbc9770f9d2a1e2458b3a94ef05fc9774a478fd6209a0b7c16f2241105e20b82e7146b11344c042bbaa160aec9964a13815e05ca4afc48900ba420a4abc54f0c5d25560828597029d21e641a885490e31f8c62a46a99796311233ac60713b916e63fc80e1253910de3ea86e908570ecc40c43d587661bbc40f43578a520db210bd3cf1405076e27284db010a02044ab83208387076c27280110032136c04280210102085c04f814b1876070c61f8891112a223c4498c33174a30dc60c8ae9077e4f4c38a85b50b62169c2cd8b2716aa20a45238bc717ce03b460184a10f6e030c4338c2f0eea1d5c8db41c383b6085c0a5809f010a02045e08b7f03862ba41df844b164e24c42428c3b09c6020c0428081047e08cc1258a87157e30642fe81590bc2447418191ea8387076c10b814b18762e9445581c318650c3e1258482842f076c271808309b602041ea92af061e0fbc1ab8217164e0c0c88f8879079e2a1c5bf8bc112be30fc55f8241183218cc304914e842f021418783ef05e64abc01180110102534c5bf8217174a2ba422386a90515085e1f7950307ea2d5461d82171f8a2bd41978c3286af0c3c1f792af07aa020c0408483174a119489191dd06060f3c59394d316fd0c3e0418081086e0c3c1ab9069223e06048914357861e10dc95783d506062c9c4388357174a2afc1069250861f10dc50992af07aa13940428a87084a10aca668b5518762e941d187df0cea0c0c5938357157e16e41aa826105ea1cdc187874c8b7310545bf8431084a2d541d189531f86140c4bd85b912aa4e9233ac081227d10de50981db0106020421b9069223e19d443c8a870372336488a48798102020c88f9069002200840be94fb031e04ec0748529229919d60408083086e447c509867510f2107ca7f8b7e8ceb020410481db0aca2e9405093d700be19d4523487d8276093221bc08127ba4abc1ea8303164e076c21b8abf0412284c2b2808327ae291c33a8ba510f208fc20c8b7f150e2d549fe8159017a45aa33ac0f5075a3f2c9d24437810a02041908083045a114c1cc829b040e2bd4301874f041208cc1178ba5146a0cbc619876b187e10dc238867510f9284e95783d503b6138c0418081226a481c86c8303164e25549228a13045208d4543818f030e4b8c5ce91a69427020489a8083240e0f549578303164e255492294d316fe43640ed84e309b62afc0ac92e52256199ca0d92dc92ab08240e6895490f3103457645b9882a10ac5bf94f71875110607b812287ab021494342c18a064f8211bc0f5040702f411b811e83b7543c1018ba503b630dc1d782c11876229c220951116fe10c42dc897d07a916e6042950f04062e940ed8c37058230ec453844105ee0bd4a8887d3075e0dbc95a921f103230cc365879e8883076c61b8203174a0b0461d88a7255e1f4ca8784e5010a020439b874d061e2c9c2198441187e2f045bf83d1064d11063e9883310a6280c2dc93c7060a4a1a187c08501020c848ef874f187e10dc41993c71426214a160c203174a076c61b83af010a020453b8b7f058221e417a82f30e92109c6198b5511621f64957832d164e0a6c187831d0d96115440c8c3f13e216e4220487984062e940ed8c37058229dc5bf8431075e543c041808104c209ec5aa950b1f8625ec43c82f10e9230cc45892af226a481c238832d041207349f54879aa1e076c61b8203174a0ebc13082c104f62d54a858fc312f629dc5bf8431234a10ac5438879186622c49578471065a) (ReplayFast.packedGroup 6 0x1a8e2e581b50bf5087e0e7821f121629da33ec67d0d4557ae27c879f0ee157a62e8808315eb122457a542983ce50a20fbc1f70c65579e0178086a29b01348a6468185421a0436255e581ea162ca4b9486abc731540d4891512b557863848828abbf02f467555dd8dde4cb2aedc5b523d95766150802ca7a7229c9e955d784224e929c5c35527160afaaeac3a701860d628e8c6fd104e25ac3db83870d851efe3849034836714c4057813d01061ecc3dd93a7007a31840d980e1025a0e7c08a8255051600b43fa8a86836714c405780830f661eec9d391d1036614bc5438509005a05e412b83e68f671ecc3df47bb8f9a1eec29755d3aba65754797889f1f21575644e88b51e7d574e45888af112e3cca990d321267218f499353218c7e191c99053238c764cec9918653266957463938682ab9f16542d584a0a5cf4b6c3c792e6a6d31e249c2861da6d214020a0c03d028201fa30bc61d0c2e139aae6c18d010d143e2878109016d572e3f5882aab9356ac80255c7888a212aae2c05909ee4eb2ae1c1bb0276570629480ea80d7020427e806b1fe556fe3dd87cd068e0d3407380ef027614baadec34b068e00fc145515183624542addc7252735549e09b9526ab730e9ca6f55b7a6fa0c14adac93906692c265848ff295bb2b7428055b3a6c60cc2ad8c167038956be5af83f1170d56b62d2852ea8bf1194a2f421f82fe087a75bc3ff07ea3ada135c251007209aaad5c4ed1f6142b61a5834d091242b2ad4c48906960d3401d90ac9abb36041fc8d5cab4f00ec09f9526a2a3172c8a855a581d20eec07755458d364672828d051096e4152975c4bb09724c2200ec05909ee12240409545003a4baaad1c3cf24f95686086855cab3f17f47fa85fe8cff19fc3614a538a96294aa2ac69b28a9567627490e0ab3713ac873559985da49f2acbc4d70bfd55de27491ac94a702d4abb454989b2198c2a48a52ab2b13b4851559389f61482ac8d04f2b1f13b480f49878a7a51dc43a89872b1b26d4306539580664e52ac5c4ef25f14e5615b939485cb002c17242cf8c720b3aac4c3f925b5561e27690e8ab0b13b48044911922229daac1d45125d126ee27690ae922349e448889baa95b42bc2769266a18b52b4862544789d6511a063c039032a0d44063426b86a209aa8bec037006a45f2188c311031a06948b15227837e489aac0c729110d0d8e4328362a98f186c2ae485d90ba531aabfc263064550966bc8dad112a36ba3dec7bd284955f629280b101d106e60dc88652a69125e366849696ff014c5bf557b8ba218b29acd35902f155e621280ecaaef148c28952e7a5ce1e1496d4f6f9ede228c7b6557580a6131403f84a30b8555ce3f3886a942f285c0ba5571804e0054a41823901dd55be01d822301de0d341cf4b9d8b8a06ec5ce425b84b60ba2ab6c0af035e039aab5c4c709412c9e2648b268f7f1efc29745558aaa18baa17c1d9285d053e1e485b5029d55a68f6882b0fd20a2aab3c44b0ee545ce8b992ccaa4f0d34a935565816a1f3aab1ca470795558615b8268aabf240c41587eb0bfd4e0e58291d727064b72aaec0f71341556e4af81f2aab31ed41b8555786920d2c174521b834a063490d554b835e552a94ec6bd0e651fde3fb929c894b014c25255558d6e1cca2acc1d30ab2129aaa9c58310394b860cf92e0a037406c8e35551804e0054077554f8cd2548aaa6c19f034a472a8c7c13b037614a48c79534aa9702bc7d45549a29e05eaa13c8f312ca509aaa3c5f9281f149ca07554580b21282aa1c1812a83073c97143638b9606dc2fe41b386c606ca96ec1b525b92ec617487cb176154fe3558720a79319149e4553d8c8a266aa9dc3cf29dd54e614d89cea40f17449034af1836a2bc2a9bc1b12489528605694a0aa6b19a42948600aa6706ec30042538526094a20ec13b0cd206ec300824d083a03aaa98c1b10b9645d2a97c0ad0ac5544e09d85292a2554b615c9394aa5707cc73f5529891a09640165527868e03b27eecfdd1fbe0522a92c3171fe536ce0e08600937b1ba46d9487b90f626f43305523837a1802a90c1b10499547e058852eaa3b19942e289f6aa370f3c9ed551989f607bc04c55178ed61db438e551586be03aa2a6c0590a99544e0dd80e88a9b15340f786670c62129c3b68098a7d713dc9f5551183c650a2a87c29b05a5542e223847eaa1320142e05503900a16f28c7d50701d5060e0c1918f12164ca2a0dd37d1272506aa7fc0271ed14a1e08c9286a9f7248c4a654f98896222aa6bc53b2845211e42383eaa9a721d40e78610a9631afc253518f879e463aa50c0af040150aea1584d2a9330964341415f879e057aa30c4652835517e1e781831ab950b62358875117150ae2a684a6a83b21fc425511f81ea447aa0dc305066d50164ea89f8a7d7130c9d653e5a89a4f1e4f8881c827b04f49e34afd807a132457e53df872a0e6418f53d387fe0aea617c387063d1506059802c88bf0d1c1a5828a860309ec1dc842506d1032647d80c885ff2b7419a4223807604b405680e884431e5461741d588be075411080bf0445045616482c3073d03f63ef911e81530bfc18088c6809702a402581150a8203f29e6c4c924754f2629e9278a78f0d7c7b44b3b89922cea9d4c12d015a0442994c1cf26514dee32c8500a653060c4cd41fb83f6)))) (q (q (ReplayFast.packedGroup 6 0xb9c1f6563b8afa03d41098f54824b03dc2b58124a8db1f8c131946d057d05a628580d702d202da14ec29d268558e63ee8c5512b623544ce8a0d0a3a1eac42a44b38c8612ca4c3c5f10a5d12ce25989868c2b18547fa55ef9e7a57bc7a04b1189f619940f78b10ac6f13dc02c94790dfe129aa96c02f2a5916d62da882a88571f4cb11888f126e27f42154e9b911e224c74d56358e92223c5db5633807a117ab18c467066d3fc6ad58ff0927325ec1b9433392720ccab17c309011d5896024808eac2b2be417a4fe58db630e23e6c7cd094d0d2e1a5834905fa2be47de83031fc9532e966936f08ce532ab09c62908ae043444487c50ac5561621f80f506f119563298655248d52de3108beaa8831dc444352b39e020564711528bab0a3ed28a0d2b322820b7c9454dc1891617f429b473b8e7636acb0a8da88e771cec6e288a91b7d1cee4578dc08cfb1cec33e459d8b3a19ca6ccd6250fa636628b3c44709090a262258888830b0a240c2909720fa05fc852506b90864e3a48cc0fb0c0e077448d8919134625b42a187ab07b13996a209612830b06148b3906c830b065c0c2906a883727e44f989c708361a3c3d785189cc7399473185e10bb6349a732ce651cd617746994e639cc634a2272c4e5296d58b627184dd005953460268098a397172c2e380b6a1571bc4a1b501da03a433415b90aa90f713b4883418b90f6063c0c5908490f7440c0c391ca906741eca6890f88c1320cc304844310f50f6621d83d8ac570fec43c48178af6205c4dfc9bf0cc143d6b1590f51b6958aeb148d2b0d9e34b2b14c6dd0dd236c2a5ec4d52979589e34e871cac4b1f5c3ee8dc4ac470ecc14782beac4322944498dc69ce74b3482384af259503c673996210dd603c2b10cdb50de634aa824c4e9251939ce7398d86a07336ac6d286e91a51408681c9021031a4122845d29b034a06448454e639cc61794735561f87f63ff299cc57b114a4ce2b0ecbf325a54d6696d92d30c8e4b32991c3bb01a24d6231dc63b2645372644c8dc8ac3736ac6d6888f1b5d52c602e84f5296137064528dc0ac2b228cb0a49d393a61ac210bc5db042e215a7fec8a525b53f562e585f89f6f3ff47ea818d1f6d36166c28d8b114a3632188c31125a2434c0d0919eac33414497e5617a4224b540c690e48e471a7439156159b8a22bc6d650ff89da43fab09d05525e212bc97e4db9ac2636e469686d51a5d36e63778db8ac2734c46df86d91b753f5e09d813709a53e666af86db1ad139de7cc81fc9ce31a1473b8e7086230c447eb906b032241f27ebc1891fad0c460cf8310ac23223c7364e739a4a1ba46c54e5b9ce6396a9acc36d0f7202da531ca930dd2298a739ce730da21bac3738e789ce74d6436d86df1ce54d6673786f31f2d4b7e329865725bd43d66dd86d31a6135c66b28d6d113235c27cecd330dd237127ccd35902e539de37486e115fd39c65818c530dca30e26d1ce711f3a3e6473b8f969a3717942f08be48f1b1e3427784e921e91e3699584ed22011df63be878d1b36182c6d7478d8c12181c6d1477d9a22343c3028d1a8ef71df4956877b25491df63c6877d2601583e24d8bb885330a7414c54bb878a504c03b94baac1b1dac18f560b8e5e139ab04c7671cfd581e96684eb25ad58162948b9cac072e949ce5601904e40d43f3874c888315dc2204299853200b2affc3f7017a21c2afec84111094e4604084fd2721557e1e1955e93631f6499689b113e509b6019806484cf09b40028266abf74a0c1e79210a3c349848f083cf24b5558676983f11e613e5601995609cef1b647394e71abf63e5473886cf1ced3e5637486dd1f2957ee37786d50dc239ba24eca25005a12740878560abdb4b6c91583cf25314fe6131926aa21b076488653d3861a3a629b2c37f0b854c869b28500a46b149c163431b86363fca8eec6e904c64f4a615c3b92a0d0d5e8f683bd06ad305e91a83cf23b92ffe37e93f895a30d1c1dc839e88ef10ec9f0447384f653621b9c47706e611ca55ccab918562ffc3058aba95732ae460b860715a118ee301863b26413e8679e8fa12bda3ceaafbc4ed21a9575e02c951901494dfe01982b326fd56ce15982b924d5066e0cd819323453cf64398f3ca5d7226cad943ad875a575a828d2eb20a11536279854c883b14a420e46bb858a1aea025c1d100950c9e2188326abc31a64afb55d587865782950c0af2541562e3f295d4aa4f00eca934a538ba6294a931c5cd24c55476276958a8cf307c4a8e42538cf2094aa9ac1bb2a694ea602793a8a7d701649f551d38fd6474a7e5c1011f95186e086861aa8f71ff4a3d55f99082139aa3bc4b328ed551625881d680d300cc15980688d2b1a54aa255f784b21af4ae855f592360772adbc7832b6d3de63b78ba517d53dde23592da89b313643a64f738f2248ca3d2c7670f491fbe3a287ee8c37186c7fa4ce19e8633842c58f729eeb3dd47bb8f2511563de27bbc891113e3c8a7bacf751e3e22547bb55f38ed657c622a88868f671ecc3dd8114abdf57b47d08fa7abda3e9a79ecf3d1f4257b4af74f3d912e227c4488f3c9f4f22ac7d355ed9162226caf655ef912e223c79c55ed914e3e92ad9c88f11323cc23e6c3910f9a1572a60c3bf2a15023ea60808e9f5b0c0cad991f880cf12cc02194772262019a485cfad0eb1) (q (ReplayFast.packedGroup 6 0x38046858c8d1c121b742018df484bf1d3c24f825f1bd6381c7018d0b191a18d413189d11f86577a12fc25f052220043a785c11e123ae46658e910c6a0cfc07a8ac48b831d3c2e08eb1195a3acc2c486350faa4f922e0c29110021d3c19f88b701ea170477d8e8b0c6a2b1621f9154916f0a44400874f198e32a45198635087e292c4eb862112d21ebe07d8cc28b830cfc14888010b1231144f8944d2b0a18d4746449f9002373c6508e471c9a392471e8e370fb21624367833f052a56149e3425f8dba1b4c7844075889625148c2837b06a6120c1228233158657cc44387610eca1d3c44493e90c0611fc1d083870712092c1048a0f100e21ccae4845b192e22dc562874700ea2a1c525906b29321ccc179407591122b0caf988870e92276c3a3879704121d3c64b87610eca4fa4ae4807505e60ba400a87b70e8e1d2414887650e9e180c013802b04be039c52582db0622188487a8c9f194e1eba03ac7fb0fa2276c148874f27d213e44038261196a188464f849f001e3fcc050805f00ea0a2c0138fa90622354c87a943f2715127e2b685c10282396c24f933d20b6488485f81591b0932d627c862f23de01ac2af814101412b162258945230a0dec24195f3110e0d4c1198ac3158a0bda48ec8a508064b6a3d7ccb508760d0440080f512d20e044eb89a9123a1ac40ee87af02b2353c6a885710a85329e21d83411002329c07a8969070223f44eb89fd123a25bc35881dd0f5205641eb83f91b5a37146d0856f1889329e21d83411002329c07d8969070223f44eb891d12de1ac40ee87a902b20f5c1fc8c82994f339c6748c770fea4fb466e4c9f8522200431a89d7292e03d407d8cb10c6a27444d786770da6098c3f1868e916f10ec1a08801193e22dc67d8d311c76329c14a80f526ea57fa67dc43b068220043678cfb18d6347469480f50b120a54b3f4cfb87ee056490187972c0d327e68f8c9f1c8233ec71a48b78eee241c96d929b0676253468289ab1a6239a465388b702b21784a0d4d058e7234a46518e3919f70a54502490787ee0fe469990591a551ce63bb92db2536229419d8949120e1ce496b87490e8e39d264bcc971a0a376c6e68dd3190e0fdc96d8df5114a1b3c6ee90591ba9325e67d8dd7192e326c6f48e2b1a2e02f421c874720b20fdc7198d13106d325e3ec86dd192e344470e8c951bca0fdc3a39059017a10e47128c551a27254c28193e105b60bda64bcc971a264164714cd191eb23ff264bc3f725b622946fa8c9720b232726fac7d90b1202f45a5cb4b1889375e6fc8df31bea342482c8db1ac3e37ea67dc6d30c6a2744a268fc313e233ec6458df91be61f54696c589103933ee3f1826306aa0fdc6888d1718d216246224ca5910e1d9444493e90c0657cc3988ca51c5a32646eb8e1f1bee345471486e90b12098ca2e4ca599f6399c6968e3f1cf232947378589017a57fc07a902499f732dc7438f9719f63a84b2f8db09d0f10ec1a08e871d4636ec67e828f07ee0564aff80f51f9e4dd2743c2630dd23a1c6788c7d07ee4b6c191865725993a1e3fe843b068203d47438da71a821624147967fa6963112743c3f7140a0c8c14785891d2d32de7438ed51aaa32dcb2fc28f14091cc63988eb519923c346b48e4b1dfa03d42c487d9017a593409188a512023c3c7e1883920b20d641318f06958721144fa8bfb110e597c2e8802914951cc65618e05108a27d49218bfb0e62221ab3ec6190511506e05e87df0806578a839c70b099525de3b782a30ee5065e0cb819d20e51cd639a89768f471c943cb876e8d27119ca0d468d8d1a1e8c349567ba5560c0c941567986060c24942550990165422b3bc72509fa50d45438c4d272159d6b339390ace70ad4b375671860a3192431cf891f16229c79646bd898a1af4a54485da44a218c291885cacdf0c0c4615241989a4902b36c80b1012127ab17c4ed030e4822906c7872c5d3e460c381a124193cce7c88f93114e3cca8b0d1c3031e4582b35c0c518a959a606285dd2bc555e6abc80e8accf171c27184d70d2959961db83bf0515218626f84dd10962eec543888f0fda2eca42dc85b10c22a1ab31c7f306d901061598033008156861c9838505ad188e31195a0acc3030c19f80f7076a1ff4147838112d20de49ff89fd12a6049462282b72b1552e606d94b8a63f10ec3e381dd123a25c2304c57d0c1111d62248204857b0a3c19482bc855f1ff4157837912f227c423a82b9103d0abe15682af08ea4c7c40f565f8ba205d2b2ed5f72599596e02984c700fd596641a83d8acaf0efc168c29b05a13fee04a8ffaacab154c253565389da491a6e3d6531b8e22846d55653913622cc6d755b580ba1afc9d6534f860a4312477d5b529910106020934f11de4e12b28c4b70a01593e19f843526ea5912304c5db0426224c304564d8b1202f409185a12915592e2f084030af60314b1c54ed876a16243e994ec841b08349d25649878620a2b23c44b17d55606add95810c2d59163ef83ff06a9590e2d58a46ac83169c52345af8fd60f242d7882aac7f1fac2ca882a8f57562ca008f548f43173c316451d8f421eac28e54bb878a52ec03b941304c20e6415d86cb05ad16d61e485b4a9bb1fb4a6e427d82ca0f92081c2392976504c137827d02053df63ea858b1039043e0878f7cac7b1fac2d3882a87db) (ReplayFast.packedGroup 6 0x35947008cc51dfa082c07c428d80ea0fbc206841f084220c4150844b128a082414685df1d6235947008cc501ea205c2c58ee50e7301ec38b940728dd177e104883107de1ce46b78c71114a177ca76473990621ed43e288c1195a33343ec88a50bc2592c42a8cc114120dbc95a8837291602e42b2853485432dec5188b8d04a629ba146c2091082210c3e187fd00ea108420f840d07de112c4a285a105423bf47588d651c02331437b833f0fb202f414682a318aa3a2c25fd58512a50a861048841108620c43e187b50f8a0fbc40395c90e7223046648ccd0eca4ebc37b88a50bc20a8c15082a5255e1e6ca8c8ca91762448425f48c18b12094c7048ebb01ea205e3ec93f28e73210442187c30ffa351c6b78c711ad2342c19f88a50b121bdca45828d054627444f845a19062203403a8421083e10341f7844b128a127c07c825f1a8e35bc6388d210fb222942c480f50dba4abc40c82bb13f60acc84d425f84be32846568ccd0dba1f6445285e129d6206212fc0f5102e3aec129c8a50bc253b207cc84110861ff403a8421083e10341f7844b128a3ac46b28e4716fa3314781833f017a0a4436e80f50b4220dc2bb89531dea5614745876b29f202ee31384e680eb112c4a2877708b6120c23f8a0f230a0dec1a9820904960914119838707422b0c03a8831108620e40bb825f100203e439c849f01763ac46b28e47198a3c0c19f80bd05221b7407a84030b4220dc94d858b12a656149668add066d02ee4008777123a351c6b78c711a420cfc3ec88a50b1203d414886dd255e206496d85a113e227e406080bb06a2561449a82bf1a6e0cdc030876b063e252416d825311812476562891d1959127e24f8dce958b162407a88171c7a3aec36e87d3114a207496d89fb27fe048c0c49212902f162405e964d0b42229436e8e4e8e733ae46658f011ada3c4c05e87df0bc2100c345c83712b6235448a8a0d035a13c442b40f984be01d441c884110861ed43e2844b128a46141bd8353090609141198ac308fe0e841c4824b141e03e434594f90ed2139c74085fd0052005c612856301ce18ec6e085bc8d17210c41c88310412180c43f880102ee1e6c3ce87370e8e1b2c2fe87391a62345c6da8d5919020a4413186770fc62bd44e6868a8e73205c39c8e23256633d4427c0f5263d205e1fd83f71db51ce696d92cd18f6194c0ac8e2b1bf2326c71987e32bfe50e442b40f984be112c8c2894506a611fc1c380750f86210c42086f7107220c43da87c506f6120c122823307420e241258a0f08b61ce4a7c8603158605dc10485fd102e189c27d879b0f3a0c943a386cb0e4212a44278ac5193e4b6c94d80f9192a229464e40f9a59a056498f9205222e31ec07c9368993f0fec1fb8cba98f74b6c966865324012b166358c7b18ee320c63c8c6f04c615bc1fc8322909f0d04400884f158a1624714843b01ea325c1bc89f1103a31143ea8d52992f0a4414a8d1c95eb03d4a4b4ac5900234fc6cd8d111aa20a54ac2857713e23112427c84f140a2b146f98e1707ee02f42bb93f6958b36c4483c3f71be9213e1be8291052a38e471a8589017a168240bc6031002082431784e7091200a400b8bb901ce15946e0879b0f3a1d1c3658907102e2b141488b0714ca213c56d48179492296450f8a3f0faa229468d8816958b2b145678b4f109e2aa2562c0f5140a525c6cc9486920f2af45798a85148a0a4450247399072210442187b50f8a1dac3b4887f09ce3a042fe8029002e158c0738dc10b7a518c398863b16a62af45228b2518022f9421d96608e632c1c5798e6326722baa12fc44b230a25141a9847f070e01d43e1884310821bdc41c837b090609141198ac30742092c1048a0f04be1cc439c876909ce311c57d8c310dd2241a39cc44b128a283c8c2837b090608241258245046611fc1d0835315860e1c03a87c31086210437b8731107253e4301879d0d96241c273862709f60c9457a8739158a4b6c9668f871b7633f47c08657017a4fda57acdf7196e38fa562c73925b62b1467888a519fd2b1639c8ac5114a37d46de4ac59c3e399c74b965f1b4d241e5468c47183a312c5268b5b109f0fec6fa46f78eca4ebc57a86c884bf112c4a2918506f60d4c241824504662b0c23f83a1070e092c1048a0f04be1cc43b286f722c9097e3a380751072210c2258945230a0dec1a9848304662b0c1258a0f0f3605dc3b28a4b0bfa2a346238c4b07f6213a03ac44b128a46141bd8353090609141198ac308fe0e841258209141e116c44495f3110e180c9f4876500ea1cc465286850e8e41644ed825f120e3e1c76a8dbb19fa38b47cf85e10e721f7c0ac80bd2bc5241e483884f07f60fe46aa484fa5b64b5c42788a52402387c0ac8da6920f36f47178ea52cbe33fa39cc3f707f236f212fce671c7e39e4483873880eb112c4a2918506f60d4c241824504662b0caf98887111211fc1d0824b0412283c400807504be1d1c82c922d158a390c6e78ca11c9a38f471b86db116f0a5445b4ac590020a4424f8ac51dd63ae46658f011d22018c2c3833f01ea10fca6f4ac58522200436e8ac51d5632b475d858b00c603d43e9886910392b1645b8cc518e2247648e8ccc916f0cfc07a88b70b1231142d089f1017a2746ac28d36916f359477280bd0b83162c2d0cc450b42048a24fcdeb1c0e))) (q (ReplayFast.packedGroup 6 0x17f46e085bd13d203f45b18a55152a317c6088bf5017a1f7c68d955c81fb0fbc398879b0e8e06145368a892c5255fa039c0fd00e608cc22584850d5e0efc1d0838904be01d4210841f081a0fbc4a2821910820a341028201012e0f72146c44b00e608cc24286af070e1f0c42188410dee03f41df83a104be01d420f840d07de251430f887f01f22b7c5be8b8314662d0414e8a708433222444386250c3e18a410c8a331495086630182a11a8e3ac47578589043203dc14642a18eca1f6415082a5017a086462a8e471dfa3bd47e186dd0aee27cc62242a18eca0a84152ca7114950a863ec80bd18aa256c9ff84411dea391477b829d8dba37d207ec44b00e608cc24283c304be01d420f840d07de251475c8ccb1ada02f407e88890c06187c3148f011df2084e10c81ad8ae24fda07ec075089601cc1198485078610345c586af1086292c07cc841108608cc22584850d5e53e431584e680e701d4210841f081a0fbc225894501f201cc07e8eb91716381c6b68f1317120cfc1d3820b01ea02f441b895312b64ffc08f805f035a1f0c4218841041e3a440948f0d275e1bdc1c382a520965464050420f80ea1daca7c879b05de49cc19041adabe6221c74887651e1a04a6400861681fb01cc225825f00ea108420f840d07de25141e1904b0412092c07e81290fa21ed43f587e9111257cc443860101d6180c3a781ad01ea083c6a38ebb1d623acc75685e1017e15f44d091c31d5e20842cf91c70da23aaa107c0f50786412c1258075083e10341f78213041e0a744a9895b289a4ffc4f182951d1658ec744429d874e31542d480bd1ac1083e1e1904b041201d420f840d0d96083c2b2902e84270e9c19f88011de23a342d48295097d083e1f786d30da2084c39c820e835b1fac3e88deb1c02342c7048dff074e178405e85a90afa256c48a89c1035a13b432f41298786412c12580fd2c92575443b86cb0e2604a41be837701ea37ac6e78d0b1bfa380c05e806328d904a61e1882b0aca592438986cb10ee5754825824b0412112c0948e3d1a8e3aec7588eab1d660ec42f080630fb6049c47f8901289a26e431a874f110e20c442b87370f3504a6109820f02521f8c3ef8f0a841f0e9c6af820f1dcd084e1d38d211c92083e05e902510e104a61d3829100c6049c9c5890104c63f0c6b38f0b017a20da07ec3c3089604a4b2495d510ee20ac38986fd1c9615947748eb51c0a35a47878f0700c6098c05e80f501f904a63e887b50fd6221c3b28efd1d6a381477983a70b525004b1d407381f2112c12f8075081a332c0398cc90eca1bf444387b52c9101ce03a840d0896097c07c8ccb0786412c1258cc5128a32b4646841f18e2108466687df0bc2083c65f821307de01cc30186070512330c3da963f10ee33040948ca0842715942bc882b0fd63302039c075081a112c12f8945195a323407c8ccb083e31c42108ccd0fbe0f0c825824b198a17841078cbf07de201c039963f0f5e084a039cccd18e233142f08a31146632b4ae4860101d6330406291c3238a16ec9f4854f0a1e0e7c0948ca10e2a0a6414e807305a904a606287df074a59ac4ad899d0251084e1e187eb2c7e575443b8cc3198e328424886b3134a4eca107c82f0aca167c2d58cc3198203ec30380c5134103e6225825f00ea108420f840d07de251407c88892be6221c301874f0eca084c104824b054232b46388ccd1952332466283a9114a178414a843f197e1ce4650820f0dba0c8a21fc6db0b0a26fc99642a18ffa0fbc1da843f0e720a847cc8d471ad2342c45b8d3685430ed41508589051a03d46f58e051bfa1b6c6fa42a1876a3ac47008efd1dca02f407a86db0b810a361da88171d763ac43e988a50bc226fc40d42138896097c07c88870ec21d94af9888900ea108420f840d07de251424283a1077e168421f967d2822084c1508b79155a15dc146443f8ffa127c71e8deb1a8e3aec7418eb51d6203d43e9828f087e1b7410788a50f5a4d2c40c449f8ffa0cfc24f8d6f1ad2342c6b28d211a6e325c36e88a52b0a27c4996449f8fb20cfc3fe80bd18aa254c24f8e4b1b9e38dc30bc2952b09127e3ec80bd18aa254c19f87fd093e381474785df851e561224fc7d9017a31544a9833f0ffa203424f82910dba56146fa8e8a8b431d943a78cad146631c46668a3119523324650828f0dba0a84662820f114a0c8e3d4932d280a1ac2150c7610c2d097e122937881f301d4206844b128a03e41d483b5195903e642088430f8601d4210841f081a0fbc225894501f2092c2429411070e0efc37b821304be32846568cc914661b7415085650ce619c4ac0887f0f350a8651988430646098c663874714961e6a12fc84104be0a346f58dcf1c0a1f6405e86dd16950a3610580f5102e38f475d87d3051a3ad436e8909290d0a365a08123024e02fc0318ead1d56169430b867084bf15942bb86730ce2186443f8b792b021e6a109cd4718e235a46858d2105221b7410985650aee19c430c8d6284271f6419f87fd103a0c8c4f882632b0a359c69b87470ed61e6a07cc841108620c43e180750842107c20683ef08962514150828d090a0e1c1df86f701f2083c6388d691a16084c2d0420f8bbe3234664820f04bd177e10c88c081f3112c03a83ef081a107c2108831054221043e18843051a12141c386f7077e) (q (ReplayFast.packedGroup 6 0x30c29b8d3a841f112c4a2807507de103420f842100e603e407e829d23be083a185c7e30fbe1f646db95d51b890b7e2258887108220c43da87c529f2180c02b894500ea0fbc206841f084201cc07c80fd053a11ec125820904be0b7c01080111262297c07385fd01ea0c2c47f963b0a6e29ea185c4390a06245c1eb830303bd0b7e1d3860304120fbc3cd879d2242139c31384fb0142017c15282df024e4f9c07b8d0e85bf1b2c1d388ff120224247e189fd0b52315462280b90a6e365c68686fd00b90a962b285890ae220ac6cf405d81ea10e41a08503122e04a41eb81df1b3a0c2c401958480af112c4a2807507de103420f842100e603e407e829d049608241a0825f00ae2a0c63c8d111b5a354405480f5074e34fc02e80b90186364c152856505be017c09388ff0252369c3b293af110e1e6c3e287b5224214da16fc075083e03f4125805715061084225894507de103403980f9053a0b7ca7c88871082139c27d80a085bf2a0c52542a595064e840d3c5fd090d01761d3843b01ea0d04035895312b63f0c281891702524ffc23b8da702461d949d7856523a2180c6d581df0ffa0c2c463405780ea03f423d824b041203e403983410896097c210841f081a0fbc4a288072b92015c05c80eb034e2aec64a8df31c4a02a41d387df00d620d46f2895312b63f0c21c850327fe27cc3e382a52b964acc2208e170a0e0b7c079839f0aba2ee4313805d1cfe0c8c70893ad0b164d7c09080631ba50c8e07585071772017439c960f288a2aac15342df82461ff42c588c71c220a3c39c8dd2834f112c12f894500ea015c05c80fd04960824039842107de056416f8cf71da603d41918913034e13bc0d44323874e0dbc5808c552bfe048c3ec8f850aca1efc7c742df80e60564225825f128a01d420f805701d602e407e824b07de59644b7836f064632cc3ef883706b60ea416f8cf486470dbc03988350896251403a841f01720fbc206842101f203f414e824b041203d498f860329f201ac5a88a4a80d70e9c41b405780d601cc02b81590896251403a83ef081a107c21080f901fa0a74125820904be33dc41a8a430896292c9d094f91082180c273931f0c4e03ec67342df8fd6575443b8cef04c6328a035c07300ae0564225894500ea0fbc206841f084203e407e829d02ee092c10480f505be456403594f9110e180c418931e80d71dac3b0876909ce2c640358b2322ae0c0c88442df8896251403a83ef083e108403980fd049603e4206805701ea056414e8209017a3b4c5a88835263e180c52594f880af015c225894500ea0fbc206841f084201cc07c80fd053a11ec125820904be2aec64a8df31c4a38541d380bd106a1f7c41b895312b63f0c28193ff13e602a46f284390f8e0a942fe8abb090e4e82152c5650246048407b805f1c2e58fc2c992b31c22207437380630d9638746098dd28153112c4a2807507de103420f842100e603e407e829d0151015e225894500ea0fbc206841f084201cc07c80fd053a05dc23d824b04be21cc3bb845b0a2a18041528abb192a37cc71280bf074e17948cb883712a63f0c28180571bca02a6af98841041d015e7e48341100e57243bb82fd08724f8418282df0152472488780f30ed2015c04c42a5868205641528cb319ee03142f29162854b02fc8b1915922d63f042f28ed311720e9c3f28a1b18aa25444a9833b0bbe0cda14ec1770496112c12f845b0052005c07385fd053a53e444387b5106237041528a45157a2a146148be5017e056468d9162854b180c2fe80170052039c0bb820905420a942ee8323159e288c55487df017e15f41d3883712b623544e08a0d0cbe13ac42b43238bba4fb40ac8a2f017e458a152cab7147e056442742a1943e2d3c5368a9914fa0e9cb1d80c3280220da14ec5fd002e00a4073801f09aa05dc1a0874f0eca1dac58c8ff3053a0a841528a8d143e2d3c5368a6910020a5421d80f5074e4dccb1d42a58bba0a9406280bf145d0a968b1910f2316465c0ac830315490a8614e80170052039c1508acf14c2288c55b88351b82094c3f58aca8543005c01480e705422a3450f8a6d14d229f44008295074e370457a87eb0fea275c54a93e315110a862fe80170052039c0ac82a1054a296451585e1223a47ac18191f6854b02f45b38b4d106a370412987eb16c50a868b1915922ae44242f0830316710a761a08a45183a2af45a98a8518522c9407a8801052a10ec1d380bd051b4dd441b4219a67e499a109ca6514da098c54440fd889612141c380f900ea029405180fd29f21e6c8a682ef063d03f63b58b0881f301d420f840d089608cc24283890d5e03e407e8e7708ea00a43128a4a81fb03e43b587650466112c24286af07860efc1d0838900e6097c03a8421083e10344a280fd1112189430f8629240e3efc10c821282ff1d4cb17817f214508663b587650682292c2fe8029002e039c0c28a8d14ca2a0450f8a69150a325c53686dd0ae203dc21c967e8427112c4a28075083e097c1198485071203e407e88890c52187c31286030d5e0f0c1f78a4b16c6295454a8c25182202f41094201802a00f4b0a417f82fe423a07ec7690ec221fc1ee820081f308cc22584850d5e0f0c1df838704be01d4210841f081a2514a7c888728ca03e430186250c521ed43e188410052005c37b817901ce) (ReplayFast.packedGroup 6 0x1d94b2386030c4203f4125820901f201cc12f80750842107c1f78945001a34546aa8dbd1b4e31f46ce83a7106a15c402e8322801b01cc21c8075083e015cb2386210896210c4438765042e180c07e847b0496082407c834104be10841f78945052a0a741528c79190631bc63b87df01f608dc1bc88c711fa0e044a9896d1236269c41b835508ee077c33a82510072022ca7b815b0192003211bc44b04be01d420f894518de015cb23862101fa092c1d483a5046e320463583d7205d0a961528d511a9e15c41ad83b50762356468f950d07af1ce4467435b82520c8e47f93e6854b03d41d3812911fe049c08f856501860a946cd8d930aee572c6d542a58ae216241528d910fd6367a14ecd111a1e31a4684857101ee56e20d3c07501fa11ec02b884301f257cc0d3423787520e94640871518d5085e40088031b39083e0e984a6840735042488d3c84031594817856c80af015c8ef80a880af01d407e80f908f6015c0d3c0bb01410046010801101cd02ee22588072b9201543b494b480af083c02b844b128a01d41f7840d083e108403980f901fa0a740bb824b04be02ec3ce879f0eca1da43a385fd1496008400881c301ce069c10181590356178410b8c49166e0a5410042178c7e18f490e420395922b34510883504a508060ac81ab0bc231745028a56834f112cb24902f0f6a1fac4448c270c5e408c2cf81a702b206ae8b1962f212d069e55986d1158102ee07e8807089601d423d95c918c2083c02b894507de103420f842100e603e414e824b0412097c10183230402069c05d882a834f0fbc1048177042e017c0d3815903561784b2c835b12e106ae6818f9b074e1f8c0d54201ab921d1c386922d0f36080472f41ab835608dc68141ab82b21784b2c95e312e258bc48a81aa834f0fbc1048177042e017c7198c9b106a17843ef83a7017a31544ad88d527fe283409088570aca1cdc0d342178d960ea43ec8907042e32742f088a52c5653a440c42178d960ea448387d9100e57240ac966907ae59641ec8ce51062222444387690f2e085c5d4862e87af1f641d4896f12e20dbc95a891518aa3114996962f0c9e06aa191c44b128a0fbc2068421041211ec10188072b92318420f80bb06450d6e48a81a92c5e06aa16fcc8b04a637ea05dcafd089625142fe80bb05be1da43cb8b1905e90b7e22588072b9253e444387c510820b7c29b862727fa139a05dc4c90896170c2dd8877204e292c9d094f9108202ea191c41f081a05dc23d84210896251441581a70e7e1e5c2fe94f9110e4e9c075825b13d2189c2738b610b1228b212dc8332c5e45820d3c8072b9231843cd87610ed22a7c10b81a7073e096c35d82f4834f0c8c3e2887f0c76156ca9193a9034d0c8e40388890aaa1f3a10bc7cb06b5080e365805f100e57243dc87d10f6a222444386030e9e1d943b48797153e18bc100832301e6255c101821707ae0c2c1da83768617322c1858cba87af3b6c1858df8842f5724a8687131cbd080e10b83a70405085e1eb84410872085c14a83a9074a11d40ac828903ba1ea44e9891a88eb326ca868c86888332241858caa887f20d498f43d799fe3264185c8350513056498f421788720d04400829512d223f41bc89d712de254c35883550f5209841eb82db05e9083e02b844b128a01d41f7840d083e108403980f901fa0a7423d824b04be116c10782170f6a2224144830b143a292a185d5c9100e1dac3b480550fa20e9c18580a10ec21dac3b282090682017caf5873714962a5ca708a5f151620d407a812911fe280c09388570c9e214a185c3a72b92201c3b5876900aa18bc3e887b90eca1d3c10483410d961e5c18580a100be2a7c100832301e60ddc6dd8d431a2e200414a812915ea23fc4eb963b13c6365c3fa8db486ef16244348d2c864705245dc84c91cbd015602a809886171e5c10487eb06450a265358a4a842f112c4a2807507de103420f842100e603e407e829d041e1dac3b2824b042e0a244188377149603f407c80730682112c12f80750842107c1f7894508b6021450e8a6b29c2297c54582f5074e0c2c130812924a50dde3b287370e8e1e5c525964914d62a5c5458a9312fe070c36789b0842f112c4a2807507de103420f842100e603e407e829d041e1da43b0876b0eca092c40395c910fe18bc10b85070f9e1f2c1bb87472ba2008c525437785ea1a5caf5421781f203f4125820f00ae112c4a2807507de103420f842100e60a74104825f042e0c8e1918a4a86b71a5c17a4323810a28745358a5f14f60bd407a857d04c21eaa10bc6010eca1d1c3cb8a4b2c92070c5458bf7152625fc3679340841f015c225894500ea0fbc206841f084201cc07c80fd053a11ec12f88072b9253e444386030f8a1ed44188841041e28746418c6f18d21f7c3cd879d0e6e4484273862709f631dc0508c6105be31d42b38216841f112c443884110621ed43e294f90c06015c4a2807507de103420f842100e603e407e829d08f6201cae4820f1a12356c535879b0f3a1cdc3a391211aa6139c3ed862709f60a946a780a118c2085c6a682df8a6e14bc9d481492799085e10b89dc841f112c4a28075083e03f423d83ef081a108403980f9053a015ca7c88870f8a1ed4420820f06460c2c16f43238c0608241f78d3514ce1e6c89084e70c4e0a9469e93f70172)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f547ad87d31ece207c36583d50dba3d8c7af867b050a1fba060cf1b075e3d4c45980c102923982060cf1b075e22cc7ae8f4501c253947ad87d5103615942b780c11e9902ee7b28f1b1ea622cc1d7816501763d747a240bb9eca3d4c78d88b302ca522c2b78f4d101615940c58cdb02061f641d7850719721cb427980c90176398406080b901ba31546c78fc3043624e2060c07702a102ee7b2932d0d961f641a783af17ba2f6c05d95dd0dba3d6c7b18f5f0fea19ecae487a50f9e3a542e780c112fa0dbc1aa82610cfa139a064cf651e363d4c0c58cdb11660594a45856f1e9a4cb408187d9075e069c7e188d512f62834064821b0ca2363c0698f6710f24b6c20a8eee834f1b2c5ee835518aa098415a80b91cc20f1414f8a0681933c6c0c58cdb020622cc1d793a508e2384c217843308623a547778349045e0254064838705ce0c720b2cf651e363d4c0c58cdb02061f6445983af13e627f47e1903d18aa02e40b28d8f043608341b984711c2610bc21984311d2a3bbc0808bdd045e504c04a8fcb1cc207f41978f6305ce0c843b190b282cb27f481e8f650316336c08188b3075e069c060935706e611bc4e48e951c2608242178eef020205920d3cf65075e1f6408189f31f86315405c89fd207a062c66d88b3034e082410a8e13297639841948e95012a028a0d3d3a508e2384c21784330862089c0808e951dde05960b2809503f9062e08187d911660ebca80821d13e627f47e1903d18aa4e9423880bd1c2610cc2188d8f1d2a01cc777410391660ebc5ee8bdb07de0ff41ff83f11b1e3d9c7778417107e50cc74a8e1301a627cc4fe8fc3207a4d5c194832d1cc23d8c3a482fb04c233ac05c810319b6562c7a285f710dd034ea808f5d2916336c7a285650ade03742fb87f101a5056e45689031ecd05267ae84371e8a3d6c14289328243109c9e84073882a01ca07cc27b2949037e1d983291e36106418783b71ea64d1c7ad86e90faa2514241842f088a112410482451dde384c66d834101ea1624a3d837681a714cc2838f4c81930ea45ee8bdb29163d742b285890ade3d1466d8f4d12aa1cb440581050a0e037c06981d3073e57649ae40c1886611ba05dcecf04c63d9437487d5076647747b380c901760302064cf651d9e47747b382630dd21f541d983ef01830d5415d8959116224d47b18057057a3d7c74a87670e921e6a05dd1dd1ece098c37483b307fa0fc46c78eef082e3a5415e893713fa10dc45988b11ea63d8c2fa904081170af477784171d2901ce173827c80bb1fa4aea4057875619dc13187e306aa25644e3868e801b112c4a2807507de107c12f80f901fa082412580572c8e1884301800d0172022c02e8d111a1e31a40d68d0880bb01d420f80572c8e18842258843110e1d94045821704be251400680eb017257cc30180fd08f6092c1048073068210841f7843b00ba320c6378c6d18fa31dc11b829501f60a3202ec0bb106a03046a88d351a9e15c402e83b50762356468f95cb0b56233a02ec0f500ba4442060c835074e01ac4a9805d1a7e06b469e40bb9b5a356c0d68da08117112c12f894500ea107c00680eb0172015cb23842101fa276c23d824b041203e4039840d07de032404596470c0618842258945017638946fd81ad1c3502eeae488070896135cb2386211086221c3b2820f2be602ec30189450eee116c41a80c102b637dc6f882df0bc237e4ae585ab0fd637b483584910f964502060c8352c8e180c3108341074e0304035843912a6140c9f082db0242387c70b8801052a03dc1bc412180d6235450687df0896210c44396470c06188440381ad0bc2094c42b8e190e6e1fac17a906b0d2e5922064c44b04be251403a841f001a03ac05c80572c8e180c31080fd0496082407c807308420fbc0648121192a32742f088350fbe1a2c1d483a519362334643412180e6022e0ac800d2b92201c225807501fa11ec02b84d72c8e188442188870eca083c07c95f301761744270824b04be107c206894508b6511405080e718c24ea4013839f05d20a9c15487390292233c100911b23ea485c8f480491f590036ae48807089601d407e847b00ae135cb2386211086221c3b2820f01f257cc05d8603083e10844ed85d104960824039825f07de25140d3805f001a022c0648121192a327464c8c930bc206ac0c588a5193607748dd84ed20f90776b1780c521da324424895cb0b56323a090c1590356048467385e119d904860ac81ab087603ec144883519ee077448c962f0c9e4272064ccb1191603ec185408b8116056c064962f017e04840ac81ab213a194c84941219bee37c46fd8def0ae220d42f0825304b643b46fc84910b5637b2064c1dd02b237c46ef8dfb0ae210e42f08121232e443c06488fe83bb06ac8b5865322bd056e6f98ed302b203d421f408b868202f41d3808b018210e40ad8e171c4a387c40180f700d60a549ba415b887202f40d68e1b0bc201ac8cb910f12a6032618182c0818337940d68de281170e9c05e843b02b203d40ee939f023d003622580571086221c3b295f32c8e180c31080fd0496082407c80730682097c03a8421083e0fbc4a28217001a34d469f8c6d1a0e35146a08d3d074e03d421d88350ae24c7c9fb93e702b6030447f8917279e0de40ef93b305260a5c462936e801b112c02b8843110e) (ReplayFast.packedGroup 6 0x494a0494d9107208da14ec65525f219749254299844e315c62988a7175d0a4e1499052851b0a346128c291146308214bca991522228c54a429389124be425792ec851b0a3462b88af18bd0a3645488a518a50a0e5e28bd911522f42129c23718b6226c629424996a622845b54237846e227c4588c62847708ec44f88ab18cd08ee62d889518ad08de5dd8897176508c60318a58844f089c5db88a31765089e45888ab18bd086e00b801f20764eac03f42178daa1b645814125824a4c0a105cb6f14ea082c1fb93d11689085640483970736201c18e87748017002c132420d86064a42105ca7516de0fec5db41fd89f602042e7960a83ef04b402d41df84ea0a0c01641dd8712104a0d6c0532ad506ae6ae81a987e20ffc6b741a7a19a13b495e419d8106172c8f7419b8bf2038c2fe419781d6547c073418b8aba57a45dc416589321b02069cf91049246b2060c0d3018206640ce819520f9056ea8e90dc82af1734a4f4151a0a2413c25e92f682934ab4093d6792279049627690ea824713b4981410da5a213bc86941038d4a4594145410181da55e4a6c40e58386039437186e117a503965e786e718a103862fb913281bf0efc82540dd848a2caa069d16f018241b40d190a481932ce44538b34818303040cd819721ad03068b790a0809f020c027854081170ed4819808a813b174427d81f681171f5caa940738a0a049421e851e80d70e9c05e87df08064752030c7ed1d9e1fac7a28cdb018601843f38f670fa21ee40358f1b2786254c4ad93cf133a02740458072813b082410e82111ea60324709408b878e39841c487ed1d9e1fac7a287e71ece4f0c4ad89c127fe254ca2680610fd23d6c3dc80bb1e9a15745dc8603091e1acc7af808b1c2602747a9857d0bb622b4330408b8fda3b3c3f58f450fce3d9c9e18fc312f60ffc1d387b7086a0eb423688ab06523d8c5ff8e9480e701ac78d8cdb00c225ac03980c11c26084404540c18fda3b3c3f58f450fce3d9c9e1895b133a254c9e780c300c21f443dc80c1043a3d4c064c09d1e9a15ac28280f70a8651fc30185d90cd903063f68ecf0fd63d143f38f672786256c9ff80610f7202ec7a6809d1ea615f40ad9254817715ac07b8f54813b0434a63407380c225ac3f687eb19b61f9c0358f1b0f6a08240458e13045208247678f4519b63d9c78d93c31f8625ec4ad891507fe0e9c0618d8f01d617940d4815700e610b48d182350c01022e3f68ecf0fd63d143f38f6727863f0c4bd895b27fe0ffc1d380c300c21fa47ad80f5086a0eb408f846d11563d8ca8686fd1cc23d7c13182ad1002593a039c2091e36113c1f68e95086611c445682351ea501ae3f68ecf0fd61f9c7b383c300e601ac709844904661212035cecf1e8a336c061806b12b64ffcb1d8f530496022c20f830e8117336c7678f45018601ac4ad89151b1e03ac2f2820b0352055c0bf407387de0fe42018eef1b1e111411f848080c31fa47ad87ed1d9e1fac7a287e71ece1ed42b2882300c2336c0458f1b013a0fbc1fc84031dde363c22283e909022c7c70982091cc201cc13187aa81171fb4767806119b60e9c3f58f45018615943f38f6707fe4f0c4ad899d0116166c7a985db115a58e2030c8210fda3b3c3f58f450fce3d9ca5985a31ea63d3405d8e130cea26a481e80c11e360e8c21a83ff00c2085423840c18fd63d143f68ecf0176384c3f38f67104252cc7a985db0aca168c7a687d100e6516c0628d8f0476533205dc82301763c6c2248231090902ee3f58f45017604043f38f670fda3b3c3f48f5b0fa20e8c1ff964510e259ac13180b91b1e398411394128177168c7a685050fce3d9c41094b31ea6176c2b287d112b6267428c409d904215943f68ecf1ece1f7466d80c3074e31544ad88d5133a2834045859b1ea6176c28e963910ae22a439b879f1ec5022e2b287dd1e9a178ca3f407381ea03ec66d85a31e9901861e494b328423d4c4568f6680633d9478d83af01763b3c06089f9126a00c41dd806107de4d1c7ad80731ece10041fa8d8f1dde036c4cf830129721ed473082610dd20af474a844d05ce0f9a039c3bb07de4d1c7ad83af08520484a838d8f1cc209841f986e90115018605d8ecf00620eec7b280c11ea601842148121084e363c73085b9268e541c7a28f5b04c21f5c2bd85dd0dd2106a030cf6501763b3c06089f313723c6c7a988b31ece1f4c96d8411084a3bbc6c785e110f100c606980c91cc23d4c78d8cdb043a3d942c480bb1d9e03044fd93ff13f224d445992af08ba037c1978e951ec600c407a8e1300c23bbc1fa8f670e920272030c41700e63d9c2008d8e80633a541d78127024600c4157806106860d041a288c91dde250417382dd1fd102761f783af08ba037c74a84171dde0d041f98d8f05f609841428f5b0dd202741578126813b0df407a82bf1c26017c04a82290139034e7a98f1b19b608747b280bb1d9e03044fe903d11660ebc23884311dde104496d40c981763b3c13d80bb1d9e0ee47a98f1b19b608747b28589018227f481e89fb27fe22cc1d780c907de0da49f895070ff23d9c7a285c30bb64ce4a999254819311c49b38433024e3a5402f82d081833c6c7a988b3075e2f745ed8f5d1e8a030466d85891036207c3ea86cb1eb6032473094e507720a0406c80e505320b4a064c3af1036)) (q (ReplayFast.packedGroup 6 0x1dc9848b9f146e16442cd86192c262e6c5d989f515621f741da95e516dd086e030822b0f3a4bf43bb80bb2556402c8078125003e00a4a5e829b05ae0d2404d9297249e11ac32e8bbb176e2e8c447807700f602545d9821b0b3604421a4c2fd09124bc4955962522750afe59c8b3d111e2cd2115c0bb00c24aac092801f09aa2c1c115835b055e2b8c41482dd115a119c3da95f315e64b541778ad70692526c15f435b845602ec03092ab024a049c23f879d06921dac585889306ab092c5794349a016403c015801f15ae0a9c508913b05de59ea093cafb09be00ac00f84d5088e112c224844515ae2c2ca5e809905d21d5c093422b817601849558125003e1354927846b15c6120c242904b22ce112417794bd15ae026415f40bb824a123424486ab0d8208ac362838707260d2458383550eca02ec16e848500e50d560928aff05760b064518b0281770b04246848904560d2458386c505462b5c36086ab00c2049400f84d50eca02ec44982ef15e659eca4d913a8583123424486c507260e1c35580612556049496a847f05810d2635580612556402c807812510b60d2496a82c188ce01ca030c2c10e9201821a4c48d09122024362885b02030e1c9da40bb891a1224627822b161501ce2468489175608ac571406180c20b0408086cb024a123424480bb00e61b04362876506920d543748c3d111e31021aac393070e049462f8c63112a224c5d98c25069f092c24243498e8e0b021a2d0c109de4aa2039c6cb024a122462382ad1896204c408880f0dd21bcc44788a518622f346278c1d20e6112c2d984cf0b4a1664526805f17da30241258073090a030c1db8b5a8177018416081010d96049405d8c47055a312c57d888f114a0efc6278c1d0687092c82540bb891a1224360848d091208ac3b28b03160e223c585406185821b2c09284dd091a00ac00b802909120dfc05d86c104561b145ff87650df20a2c1c38393284220a44b587eb00c20d0c242847f2a9e0fbc206841f02f203bc1aa834515b62bac1a78a64868b1bac1a28bd916ce2fe42db834914b10d5600b802901de2fa45ab8a89069f034c0629074868b005c01480ef09ba05e4375834f0b6e0d14119889305422b4c5fe8b6b27da2e4a1a7cb49177e29e413185e524d10d162d885b716a629141a48be486872edc5718ba717761bac4498b970b622e8a030c6cb06fe005c015828b024a0b740308c3d16720ca492e826316cd01863658125115a22546168c41296616c4375806085bb2c1c44a8b0a81770b043a486cb06fe04045ad8125002e00a42448c4b0fbe02ec627889511262eac60e902f296659042d8859b0aca29340768bed179a30241d380c3235212d403940bb8202312c16086cb017600345d540bb86fe2d6c3ef8125002e122c0148489074622b41ff8c1d2966590452680ed17da16a4061895b23264ffc23580bb18120b1e2cd86190ab50b06092834f024a1b2c1608101091a1224621822b0d8a0e3c1c38393057639c41638baf090a11fc42d821784960a32080c10106860d1416e8125042e0d3e3c8878f25490b4613f82d2842f1b2c0808343068a085c3558c3518a62ebc1df874b024a137c26a8c5704fe223c89f82d318b60e4c14d94408583137c26a943505a1085e10b82c118a50d1636582bb06160f0c5d786d915c50d0e08086cb024a137c1a1960106160d141a786d911562bdc3a58b06869f0d1461a8aff0e961b7c62b8bd1115a16c461043458d9a1b4c57f434382020b1c16ec6cf0d9a314a163c45b024a0b1c16e430b878e0aea16ec2990e9630e2163c45b024a203445882990e9630d20a7c839150d0406080830b0e8e1aac36581250e920bc40a786cf187a229c3ce8323174d053e18587470d960b1c180814e858f0b74185810104f60bc43a48747024a1224a8682c7187a2d5c45683ff18364b2c96685b1095a2f22163c6cb0616128c3e882dd020209ec3a482610e8e1cdc36886770d22273446a8301058e2d241d1964485bb1aac185810105e21b2c3ce832304f609843a38bb3174e1b4433b82dc864753048c294bc85bb1cdc26f84d5094654343e887eb0d22273446a82dd141e53043ba42dd968a2e5c5cd958b0b6e28da163cc3d0da22f62080c6cb06160b543a3810100f6053a06fc4df09aa037c1df91670ee9053e0a78fe51791053e36882dc82030c2c3a386cb078e0b4c1c983992a1e543425187eb0f6a4f641bf82d50d56049400b80290f3a52f444482c706860d141a78b57029e04041918a48829f051409f814f053a306a1a7c6d116920d2451d8145027e053c14e8bc48693005c014811302020c8a1a2cbbf0da22fa21a1c6cb28ad0c8e061957723550c2e3a386cb09121d2419186d30dba1b7c61e8c3917920dfcb218b5717d20e943ef84cb099e15942cf85b700be30141858a4886471b2c015801709122bdc36886cf15ce2c0cb21837f05162b6c2658aeb160e137400b80290b6216dc2fc8af30202289c2ed80c323590c2e06180728603122403d84ce85eb0c140a440c981922c5a157c2af160d0b7e3f486a685bb1b3c5ea42d1891212343609001201e404c356877f18850b0636e8afe857f4c4c941830d22750af65988b3511462ce215dc4df284220a43f4874c855b0ab462542af95c6229c58142ad988e229c5d542a5972e2f544538bd8853f) (q (ReplayFast.packedGroup 6 0x22cc2bf8c21188a4d8430c89f1158e30349e789dc81bf137445888b5065a2d8c612929b24ba4d8406f83512132464a160c2ef09be00ac174812509aa2c5c1858b3d17f60f7c3cb83228177024c039812501760b0458b82f50416032217ac12506160bd459e432396621dc4458870516690c2e44f889b16621c5459a42c18176024c039812509be135416082f50616201438a885b0ee63fb47f0830520210c2e2468489046e0b2c5d78bbb2b921e5c433885b17561d5c80942f5900e0b46ae4885a859708dc162889b0e92314a162c74918b50b060498073024a007c26a82170416052404c824304fa317c459889b18525194633427d824a0ce4453889528ca318a121c125176e2ecc44788a5177651945d140bb81760bca105c4df0e2a1c443a641498292082cb3c830d24e9082e8938305225907369549281060644e205dc07301760b2c16282cd09ba007c26a80290142026413e83e5142e029205dc0730126049416582c5059a02ea093c0df253611ac91f40df88ce11a491c40bb803e1354ae480a10132029452d91691fde3fe4233820a812701cc26f802b01760efc049847f2a16120c22282e904364764179409385e252b401480730176037c20684dd083e05e417782f1077e007c26a8489024e4a8c93a91f104a2073410b92ad012644b410d940d0131024e024830d01262c4c0ac8a68839b0efc223829b0582459a093c02900e602ec06f840d09ba107c0bc82ef05e2049409390b723ca073423c824305360b0618e809b2cad090e244927b0436449c0248217241a4a1210bc4df09aa1e5c3b886fb0e9907361df801f09aa48bc2429167030211245308099039a449a093c12700e602ec06f840d077e116c09284df09ba122c00f84d5042e12148b3838d08961124425809920521d343bb87970485085e26f82c10f2e1d343888216858311e4177845b09be47ec10d82f504861ddc3a687110579090e121966f2279090ea6483050665049e03980bb05de0bc41df812509aa20241cb839b100e3fbc24287a320261e1c7ed8fe3063e086cb378fba81bf02ec1df807301be049a094d28b10b5037e00f84d5088e112404c91d9071a0e5c42d8447088a137c01582e905e502ee05d874902522c2c06f812509be00ac00f84d515fe2274579834f088e1124222935315ae02641748755029104a606f80bb0896049e210847e81bf02ec039812507160e0c1c283c310b62c0c24180df15fe22bc1aa40df8f2e40fc585889906a902ee0398061024a12342448b0701761e5c06f8b03111e22945858af30896221c445946510622114301861915422b7c577834101f6049c1c383a107820edc3648a2715b62bec2bb83f9188a27c4281812908ee2b5c16d831e824f112c825847f0412090c1f7828914c9037e039812501761e5c58380610e6e1bf438483c315f62bdc33b87db0d12271c50580df08fe542c507812715ae2c2c3ab92ac81bf0f0c1f7841f081a299456f883510ae17842f28af32c7a2baa05dcb0715fe228c44888a916062c2c57983c3068501ce092807301be02ec185845b07860efc16882c1160d0c2e092829906162bfc57188ab160d02ee06f807301760184955900b201e049426f848d002e009426a8029181e216c96a846705a21e1c989876f10725024899832315c62d145cd83c512ba28da191c01700520efc1e08adb15d6257451342d195fe0efc5d740df8e92037c03983a1071202ec03092ab0e6e0494244874705a20f1c1dc83c5055a0c8c62f8bb7187a2d9c52c87d908ce19dc34489cd135e23544f985a9188a3df45fc8577054a157c60a432380e6037c3a382d1078e04941918339176622945d14339914e22b46124323824a037c039874705a20f1c1e2834907720184955833906450d2652a88a7146d0ce6246848b08ce21445d98b45261a223c20183f9177629d45b785f30ff64fd2191c12501be02ec039874705a20f1c15683b90eee0184955873725aa0bc4177926b250659bc89d8323174e19dc5a28bb307420e2424487df0d1227344d788d513e616a46228f7d173615dc152855f173d0c8e03092ab024a007c26a846b114e22549278c6329360c063b5879c85a301cc1d080bb00c24aac39b812515f60abc5718b0715ee0dfc1e48467115a19dc3ed8adb144e2bcc3449641139a2bac46a85a881bf01cc09283c3077e2c0c3a48b07111e00345854073817601cc3a4812500c24aac805900f10b64b5423380df05772ebc115c79525f9037e03092d52556049426f84dd00561354014950b08fe1dc4224844526260ba40bd87872bf62e1a039c0bb00c24aac09284df00e60aec3a6828d05320d3c1c982d1024d01ce05d80610eee08ac3ce80730646037c180829b05ae026c1a4430188b6122497892ab043644ec02482ef250659ec8fc93630671086e00f84d504660262039c22b0f3a0184955812504361dac039924f06b6119c96a830116720bc417782d52cf6026c89d430184561e7410d876b00c24aac039924f06b612249788777024a22b414a830122760124b3d808e8603007c26a84890136526c1808e6517890d6e0308489176e2c5c14a967b2276026c1808e65172d0a56030812509be00ac01482e905de2fec4fa92d5285221449864073a5fa403424492f1024a11ac32e8bb700e62c5c5d1829506022e5c73284ab0922) (ReplayFast.packedGroup 6 0x5d45638a5100fe0564031903680af0314039812508ce0ca405d845b05520184244879701921c4c37e8709012618e44568b3917b2312c61e95f300ae1ed45b391ed077a037c73982ef05e210947fd887d27dd024e05d80c500e61e5c0648713024a119c194845b01ee2ce461494f5046a199c8f6809281ef031403980bb0f2e032438486fd024a118423383290756018439b848b091203dc5928c1d183657cc40082910fb619dc41888450d122df44e28341289a140c1bc89eb0d664f84079853f05b630047fd8bb90b462af407a8a4481ef02ec06280730f2e032438486fd0e265724403812508c2119c19483ab08b61234245946501261fb48f695db150e4fd42cd86670b4e20c4a7a8b1314562c745968b2916420d0407b87dd0a0a20043d84093855201f415484dd002e007c0148241048e05d403f809305de10b4228886c8193049423584670652116c246848901924d54af994f5055a20c44228603052204a40a68339114e09f430c8b8b1596304412080fb05122a520a6cc5f171e30a41208235048e2a645678a0514b104a645688b318bd03160928073065202ec22d814d018a03241808298818b0534092846b00c2493c23392d500e60ca405d837f029e04a445680c4829f137c246874d05e20b7a062c37f029e03141808b0e829f52cc1e48b2510521ed4af940c586fe01cc1548061002e007c06296432c8201fc5e28a4500c64152062c061002e00a407691b1018a2f940618a44818b03141808b1c818b030c0628241143d0536030812508ce4b54039832f0176005c014823b058a0c8c1bf8129115a22545b58c2d2c8252cc0768bfd0f322972094cb670e8e0bc49fc8c3c817702ecae481288177049412980bb26ed037e00b801f283102ee09284df091a009426a84671fde303c1a24093a536411c159926080fb00ac00b869d051501ce09284d500e602ec0a7820b00fa20143f38093059605342d385950b56572442d8a8701be20e412487a1042e089c579421789aa1c5438287a3047a4b6494d92d30f0e21d462d414d8596201410b814d15d61c5438c870517e22efc5f688b509222f942cd8be085971f9c402834710b62a1c41c847316161d2444f8afe829b201410b87e709aa053438a87190e0a105c1688253150e20e43d182cb25b24a6c3c38c5b17a2310c45084911842166c60642cb88ce4a9495687852b5d094e7f684671fed085e2448fff10b6085a11ec3ef07e2085c5b98b8309222de20a6c805002e00a456d822715e6519c51380ed018605342339192844f22d44508aff277e2c2a0a6d19f1f8e216a049c14f00fa1f9c402820b09be123400b848b004a1354014890323da234c1c183c7144e216c6078adb01be14bc56f8aeb01da0fc4061919e80fb082c0a780bb00e6018439b8125091a122c244822701264efc9aa84550e3a1c6c9ce84170242180c03e83af116622c461093610c322b1c60680fb0ad22fc43f885f12b5901f6301848b1872314c6238b8b16c622d433b83a307e21f8c612868926c218644e289cd159630449e788d510e202e4129807d14822fd203ec0b9018659ac52a8a9500fa08f40a642538aca16944ee8bf48127082c0a7809305960492113c20b029e024c092874504a6053c039848b100e20e4ae490288417024c571814f00e6049426a84890e922ebc105823717761c641e38705113a2e5c48187a317562e8c3a8859b25e612445cf420b8126053c5718121168a1d2c5d387e30e922ebc05d80610e6e04942468489100e4d5422a8839175640fc9ce86770e9e1a244e289af289a27cc358837506fa082c5d987e72b922a1a105c603091622bc6228ba30aca18645cf856917361fc44c3414f8176024c03980610e6e04942468489029e082c14c87970e1a1c5c43382a5055a089c5d982c1174e2edc12194f50fb619dc4528ab10c061a245d189c50c324f3c5cf849101f615cc9d94227824a024c039814f0416089c18582c50647318c44a8c5e861702ec0a78073024a024c10582990f2e11548fd82ef26ee119c16ed2a5055f13b4860421789124a8c23392ca829f02ec049807300c21cdc092848d09122b8c58382af05ba22ac456935515fe2bcc57d87970e2657cc384946529ea2b9c3da8af71542180c30c85b50fb619dc5778a270d12124407d8575138a4f3c9d940bb812601cc092801f09aa02ec5718ad7042e053c58382dd115622b457f8af30f2e519417a414f824a01cc04980bb15c6085c185880515ae1f9c3a48aff113e0cb45858fed029d0c2e56b8ae3003e13541578b031166226c4588af316162bfc9b0879705eb02640a44217824a137c015955705d20bbc10b874901be2bfc4588b02842f049458382dd11562fec57f879707bd037e40284df091a009426a883f181e55ca05dc07309be1234015802509aa02ecaab82e905de037c40287150e22082c8c3883f2ae5037e05d82ef09be00ac17482ed012601cc0308125091a122c06f8bb305822fec4fa93f507be180c3cb8217175e30ac3f888af168a2e6c5d183a926c218645589443173d0b065d98237177658d45d740df80e6024c05d82c1024a037c11b82c518c6314c44a874918bd0b16453889b058a319a06fc2ef09be00ac17482ed00c20494246848b09aa2fec4fa93f507be180c3cb8771042e1c1c61587f101be2d7c6298bd117e2)))) (q (q (ReplayFast.packedGroup 6 0x5c01580572b92201405d8a87104255a43f6805d0f2e137c26e8029019211fca858449088a086c174817b02922ca4587820b1625032602b95c9100a02ec54387ed0fd6208403187130f2e137400b84d50052107c206847902f2557c077888704be08cc12586330c762a145228be5178a160412d40bb80ae018c26f84dd029e1034006884a80af572426f80c90e9a1a6c07b8063078620ac387880500e60aa409284dd091a1354543814f07de106420f840d07ba212c82580df029a0a0c9128293048a015c03984dd002e00a40738dc101760a8454240bb81a6346c05d901e829f0f0c26f84dd141e571c23f414d8786137c26e840d029d03de26f80c90e9a1a6c03182dd024a122c0a695c901ee40a41cb822705de11fa07bc21701ed089e26f84d5072e0e6c7f1943520260c7c18282bc842f137c2068125051a13740a7c3431095053626f8063024a005c26a802907160e0c1e083b7150e03dc20f847b07ba039c0bf829681ef0494187828c8193018c03982a9024a137c246802b09aa12243a584210906040406495050786283c23f950b088a086c3b982e90d92052438f8b31167a16c444e8b248193018c210810100e60aa43a5912300c21cdc09284df091a00ac00b802509aa122438e80c90d924d4c223950b128a0e0c1d083c12cca303c0a780f7188230d444b8c3881ef122c13187e30d1a49a44e689af11aa27cc1ac80b901ee1de40a6414f96be2d8c44b8b6a829b2fd45f8889717f903de0618517103a2952064c07305521d2c891806308420b7426f848d002e009426a80290912112c41c9355128a11fc03e83830782303c89980ed01ee0cac61a8b5f14a203245f840f7802e00a40768b29161e28ac58e80c984c60f4a031c2dd00ae01cc154812500c6053c06482c1100e03dc5d7829906561e1c42d874b162e545c80840f780e6015c0648bb307661ff409282c1029e018c17780610e6e1d243a38797176e2e9c12188a50fa62ac45d180f7029a57cca7a8bab108a1864148867716de2e7c3448341047503de00f84d505ea2c5a064c14f00c60bc41f7805700e6018439b81250912201406495c90e921d1c38986fd176e2e9c5cb8bab052219dc07b87db0d122d144e28411084a2184a26850316de29d4359965909222ac4b098b9e81ef12241d287df04c6499493384af27150326402806305a2015c5d7814f00c60bc416e80730552049426f8017003e12245db874d11521a6c064870f174603dc2da926500fe0acc826414f80c60bc402b807300c20494807900b24d6216c10b8b4504c62e9c3a3814f0531085e02b80612016018c807885b176e439409284dd00520dfc208842517662dbc53a8179114a48445d1815903022ac411a924e80c7089c031823105e6536411b8057024a2edc5d988a517461f4c03983b30ffa085c5d382c10532018439b82e7029a11543b58b6f1756222c1218341052219dc30c8ab10d122e7c11dc43b138e03ec493423780ae04940318bb7044e08c4a6c8bb3114a2e8c160829905e6137c015801f05d22fec4fa83df0c3e1e5ca928295014508c602b8063176e089c03980610e6e049400f84d504c20a145d3868d139a24dc11b8b1704622ecc45296231746017c052949b014108c626f8063044e0a143a6837f0dfa08c211bc06104c21cdc02b8227050a2e9c34689c5289a137c031874d00e605345d586350e9e1e74118c057044e0a145d3807300c2098439b868d138a51345d586350e9e1acc4d789f3139a24dc0318bb70fb6137c3a682a9091208c411b8bb30e420ecc40e94030aca017c26642378e2647b45cb84af0922500c5cf83b120fd08c603082610e6e015c1138285174e1a344e5899d05da018c5db8125259a214497c82310fda47b4a6e83570aca02e428d8b9a8463018c02b812509ba00a41608243248605ec0948b6e829b123424487671fd5018e11382dd00ae01cc0308737024a1234244874b0e922e9c5d7832b0f0e1e540a68b1704c21a344e289cb289a262c31a8bab05464d5436282c1177647b4381889d0aca2e5c5d184c128ce018c51b422780ae01cc15484df091a00ac00b802509aa2d14113874b0e922e9c14582631fb23f6c857918709de49a2113c057168a0b7403982a900c204940158017044e0a2c03e87470575089e02b807305e6085c5d382632959085e02b8bb700e60aa4092848d002e007c2448747175e0a6445487e917461a842da80c90e1e28dc07b807f00c64132105c26323c1053609284df091a009426a834729b20a6411b874b053e201c8c34129a59a568c90440f7976e0494245848905322ebc37c88a911222eac5d18bbb09220b1c5cf40c9972e0324387829881931c2c38482a480af015c16e40c589da4a9205dc23117b1015e092805708d6024eaca924680af0314039832f0176018439b812500ae08ec16283230e261bf438480930192319c4508c28819322b444a8c2c812708d4230846b07560aa400b801f0912024c6338bd918962b3c12387ff0522296403f806301ea3eac827904d070212ac84d409388c20eac1548017003e22545ee8c4f18822b4c123880105221f6c33b8a5d00fe1a2403180f5135e3eac4634057818a01cc19780bb08b60aa409284df09ba123400b848b003e00a402b874d0532315c34d870f115a4fd45e88c21170e090411a82471522) (q (ReplayFast.packedGroup 6 0x57921d3c649186e4f3484782a903ab4ca4a7d949083a342dca6483051276251c11090ea8097567487490c12b2a012c87490df21ca0ecc3c48501131e26449c488dd29920a0c0e885290a4e42dc80f84c903a90dce17790d283ab41d417790eb21a6049c24183a683a3438c80f84c921d621d42358f4529f23c52025d0c121be43943c485152b3a5654ad590e31f6a192428089951322265c4d688dd124a0a0c80f804d0992012ca2a869b21d621d4a16846b109a22ec2ff817d25c608940e781d10116423c05c80c316aa0dc41b9404b8a2a1e24aca90e30c9214044c888dd0506407c2648997124a26344b08995135a253c7d78fb3075a0b6cace82ef075e43ac8698127090641d443a942d0442524445d8f1703aa012c3ed8307056248c21d6c78921c642dc32483ac876719743249106875f1e24aca83b305de0ebc86a90fb0c924ca484a86710d450ebe01d8c37279a0aa4a4892d325b60ebc846817d2a810ece85d82950c924224a6990bc876342bc1d8906321ce0d1486084ab21d21e249bd898f2712532485b43b1a1be0e9683195ab010213ec87380c98cc6171456a82df074a03221d7c529099204fc11195c12afa158ca6c85be86eb0dd48c943ada992250c28043ab88ca4a1a1bec6490305015e1be8057255d0ea62e284fb05bd0e9e1b883511d7901a6034878911c50e9642f9234819303248e7404f809e0e7a1d1d39326de072c17e817b004e2be21b4c3b706d10e8627f82de8703004c9ad437d88ca3dda1bbc4f9286a4e3c16f43758f2a46d21b9c4831d79077e432874c802f005c0ef404f802e013a0fec01703f90dbe00b873486b7005c9204359802e2bb21abc0172225043e00b810e86ab005c9c8434f802e12721a4c017241d0d1600b95928687005cadd4341802e1a5213cc01704f10cfe00b89ee8673005c8ce4333802e1482192c017155d0c8e00b883a863f005c9cd4317802e4d42185c017235d0c0600b90b285eb005c88a42e7802e2802172c0170a710b7e00b84e685a3005c9a1402d802e00b2165c017010a1c9402684fd27220c5ca92816f15f21a043ba8457058f189414442ad8092530a12ec0170f2e1c949c882ad2cce1edc35a868304ba0bca162c30302c50b062558641264246ca0b1c3cf03b2476c478890d27120b940b142bf90920faa15ed6030f4501560fc80548577119c19d42ad802e1c9427e80812cea461a152c7b90bad0a8e18282b311dd0a8639582e8853f109ca83429d8ff2460a14dc29b1ba237841958e0c85370a6c6e5832d1bb10a6e194832f1bcd0a6604185d516e90a5e3fa8ba8819f4a9c95485172325032e067800301950a569c1886525b9082e50990990baa082a149c0a329a20292146c70509450a2600b8beb2bf22222141c4af26fd09f625d8b6880a30144153426388220ba212fc0ef0b5a039a12dc7892181094e27690de84930a6c3b84243871211f211ec07b05ad08ee1c5839708fd08de1e78b4684631fcc3e742279016540a10dc8392ae5085e8f983cf24ed084e41f8445081e0f9a105c44507cd07de0fb8309060a44a20fbd12f061a49da0d4c38907320b5a0c2c3a928ea522a064c5c7019105fe270939881770e4405d414f88aa58320a6c0ad03ed03fe1fe81a880fb227c03e40fd89ea1af207dc0ff264503de286862281a713d4ada40c98f8a152205dc3890ab102a61668fdc80fb1ddc7d34073888a0edc205847e80c70bc4241406180c258bc8698189211d01868cf915d031a41d200bc017289d017623392aa80af11a494d402b888a11fa014c24b0bf900962239566803f03d43d5401780c250dc02b87970056005c00f82ef0641007e00b80d3005602ec02e80570f2e018c0398061024a0bbc0a48b0f16722cd419f83a50fb2223c4528b3d164a112c44394f90c3251944228b21154a2c4c07d843b003e01f4242401f8ffa1234244838707821b245158b2d0aee0a4491840178056018c206802b0176017402b879700c600941778017088e30bc8b340178052137401580630176015cae4879700ba034c01282ef024a01cc05480c9083e05e41548061002e007c26a80990892519412f80a501ce017c0bf821315322a54534842b1539032626f84dd0916007c26a80c9090a0e2c1c39029063e212ca328098815303f40544025824a009412580a9815203dc616888f185103de44c88a518cd02a662f8c6311263092012c21b09ba009405440d380561064031407d8642052459c8b35114a092c592402b8176017402b879700c6049426f802b090601f41db847f2a16112c222821b05d2052415f407d80ae1d1c03e40c989be1374245839708961114425902880fb01cc154807d00ae1e5c246848900c6040436484830176017416e81250e4212a406480d30436037e223831e81a71224190814916522c3c59c8b3504c62294932926724da449402493688193015c2448063020201cc15480bb09be01f424195c909ba00ac00b848b003e135401480c904360ba4222847f07120e2c1e080a116762ee41bd8075061e08cc07385fd0c5a05d431d83111509032602b879700c60404039848305ba111c19294ad0566026cac840bb8e92015a02ec0570e92018c40295c9024a137400b802901762a1c41087eb0fda017424194cd081a05e4aaf80ef0ce60a740c28a8480bb018c1e180730552) (ReplayFast.packedGroup 6 0x418c0eb959d0c06042c2ec80010412010487390e9156a437c860841309561e242808995129e518410242378a5a0c520ebc10b074a5672085d59b0002082408581b98112028a085c10b0002082405180412b3a56ac8728fb52331042e020959d03ae000410481b90216438c860908f05da42dc1be820585e2434a085c0830b9606d458280af06aa4a84102810b002e041a0ebc4170002567425681b921c6418c1aa85cb20ea0ec484741b9841217141aa80a280d3090477f4001a18213ac873806909560004ace83d9046e096c8754069ab5601a4000808927b901a6000959d00d256540208fb521be407c1da81b921ca1e4c0eb936d131a1404875864721c60d0c33c8bc3022a027a0ebc1d700810006275959d00d2439c1d7804321820f74000906301020d0c87182c10f2650da000d0e72b3a01a41ee906300020f7e040834321c50f7639295ab00821a5c34e87970e9a216442f967720c500061d7959d21ce01a4aca90df20c619a41aa85c721ca017c24784cf0c0612bc3c982b921d6191c0468f4f1cae26440d488dd0ac6000408988ce875f0ebc80f43b5828a00f434e82cd0f2e132439182f10702050441288212a260db21d7c40f2b2909f633495352b8614a442f835f105216f212dc98d075d08de034959500824db44c1939322b612540e5853b05da27b485d41d7a2b6096a034d59b21d2565403481d72b3a09f4257804120c60bb411b427d80821a748318049203e00f416682ed046e12a425590c1216e437c3c49385028a23d41d681410702279487195130eb64484a6e953e846f012486090b702921e249c2936911e618e4a57896510e6125429d860521c6448431890d303ce08dc84741d780d2075a12dc2ed216d075e87290c1095a075c83141b9895a4392034d0e92b3a56540dc84af076a09f486f83dd04b601a428043dd895e26344c183dd21c509f625783df04b609f21efc98d130651dc86f43b5ab3a06e404095ab0192438c02084af218243ac3c4864728fa0eb44ca4013802651c21d6c9e5218243ac1769671216d08863948220855b1c9ca4c427d8a02190486f41b9ab2a026c80f404189da0104857408d8f1e0ed2020c4eb09da439c274808d00be010436582d5037212b415b84ed091e09f426790e121c62b941a1427d811a01048fe88dd132213b486083df04f906e6020808d272a561a046c4e909da407ca2584ed075a023487084ed0082105c02484ed00820b0420890c103720ad4156441189da0104860954521d10236046804107ab1e4c157408d875a512c2088041009213b425690c1056a0ab41ea9595011a06e487043d589da43048708041056a0ab427683d50373438c0dc90b687ab13b486f81450cd2010415a804909da12b487586470a0226544c6894f26da46f41ea441180820eb427684ad21d2075c86043ada89613b402083ad0822105e3c990c0882313b402084ad0822565483190c1056a020439290e1063e438c3248501132a253c91990ea882b230c85b43ad89da01041d687810f26433a1d6d44b09da0104208959521d2418c86086ad269e0eb4209d0e1216e0d1487143ad80820ad427684ad0c0619242808995129e52441b983ac882313b4207c09b20c5102e29486a306e1100e026952487db02ac0c480cc87ab4e4c8bc81cb2a42423a141c131281506e6042834280830abc2768040809730dc0dc809b06e101061ea848f009642bc020959c80d3195c8754041a1d213ac8738041203e026c874878920c64e1c18488f111ea4e244a794c9216e43acb188372808312bc02180690506010429d9063154e0fa687183df8c8e43aa1eed4d7154d0a0e141913128450f5627690e507aa56748318fb10272566a1eac4ed21ca13b41ea83c7091e012c86f90c109d6439c1ec90e3068644841a4808521a6423c11b90b687b30124160879521d50f5627683c707a6123c0258fb121823ed40a284eb21ce1c943cb90eb0f2a0f5c869846707aa191c87183430cf2409c58f8bac87ab19a467983d51e590f5e3348865037a46043a643d58cd23ed47d88233047e10748c08da920ea1d3405e87a71da10f4e04480a08543093c15043c789da56721e2c6b50e650ef63c292ac811b0234324861c876b191c28043b18c9229dca2c8500875f1e5479043a7aafa54ba1b8d605083a28e48c7415582aa1a1a12ed5151ead074627c81d08443173c16f40c989f603220efc0571af107462e7872f05bd012eace804b09d656ac05190e521ce04e627e87250f2e0d54a1a825d28aa077a025c4eb21ce43a40259595215e430418493870f1223c447a9389129e53245da8373216d012eace9595215e0ec402590e721d24304255878926f6265c492898d12c2260c4ca894f0cb2438c1d6853d2792124c84785cb05de434c1d58bb520ea1d5c0da86130271012eaca959d076242bc87390632b3a43a4aca90c1009612bc86f90e50442438c80f8649009a07441d385290a4e43ac23582ef20ea434c2418371032a0d446a485f31d850e9e0e890e30f120e9c87190eb10ea11ac177907521a6120c1a88f251d7e556444243a7874e0dca110c4af21c6407c02690eb03a20bbc23588750c9212bc80f8fb30f12434c1d39075032a0d441838947123e25cc50a8220860f25844b1860d09221d62110c40508120884a4888bb25c608943ee83070562))) (q (ReplayFast.packedGroup 6 0x438c324808123de171c10491ff2b5613f486f84b7043e4dec83a8995131a253c4b0949124f2434c29d8865037e19c466a835b0a5a180220cc3710136428a207c37109da06ccace440b89da418a203c03b04d10f8e232921e87a30124974437186e2028a0efc4830ce2077a1b5d2cd226e04a493e92a526064be4904830306d50dc61b883b5153e0f44933913725fa4c0c9528791056a59bc1eec2ef24f90f461da83d1033a0dc454f92cd24ce437497e920926064a9401b818d0f22119c15a8bdf010d0f460ad837189da418c1da83c72b562a7c1b883dd09da0f421eec1bd09ea19a426280fd2cda21721e8d12121be438c85790e52182190425b82b50f2614044ca894f297e0bbc85b4371876a0f1c0ce8a9f07a24d141b884ed21ca43ac8718061215e434c84790c108460ad44a382ba87a30ed427a83c7153e13b485790e521a6437c86082b507a2438c19982f287a312dc3208b69132a253c15d90ea879f07ac02d43c58d561bd2005c351033e002a1dac04925d20ec60249450874f191c98d43a589d213b4881439d879e0dae0c884072a7625ca054c1b101510c7e191940884cf226c6e141b38b960d52005c00b0199057601e8137178206bc82e81e5036502a62e590d0811f021c01b926680970644849404980024374000848f04ce103c1d2815d08320124025808f0b9645440d881e10ac202a42e58001091e132c97b92fb25fa4c0c29e84b10f2220447a48f4b0e92291c2ff40a98b960984392879705da1a5c34e874d01520bc442f88592aca50c2047c3a5063e023c024427dac5e06348af408f80020bb417883d080970c7c0009137091e099c207815d0832012401e8145076a023c33483a50002012c1b192cd05da0e748d5408f8376544c1d3827c8097012420c83a50002023c176804a811f44ac90481872355012e94691e722164622024c31f000244dc133840f074a057418f841900960f14024808f000249ac99f928e8093099c20783a502ba0c7c20c804b078a000424780490b9606c40f0856106d600ec09b8b8120ba4bdc2658a47046a15b21b5c00105de4b341b583dd076214f497d43dd91ca251c1ee803528d50f768bf91bf23820ad415d43b18002260c20d849486d749bc99291b9264e00dc15a819f06d5012600092f72412106c97d804907610f16000848f25f6499c97b91370a7a01241ee95c925ee4bec804840b235600ec09b81bb2afa4c0c321841f2412172c8eb921907c61f3c81483c4883f44dc97d943d22f223dc307440ba5ee4bec20592090b9606c40f082ef0ac24b34981819f08ce190c6bb824b1b35102ea1e8cd887af135cb23877280970c7c0ae83a5081e0004025913725fa023c1779267056a00dc33492cd081646ac0cf8087074723b44a782bb2605012e133815d028a103c3348419063e0e9400087250f2e1324a84804b22fa107c97d9267226e57248d583d726064b34233819f06a2021c47688e512ea4db4211840524120f342e583a2883f0c7c1d2800124ce0f7489b4419863e05741d2840f00021c9427c912106020ccc1e8c3d12599096e88c912904b64fea1e8d137241249f40c6912a863f057404d826684b745148a388112291057605183a5081e0004392808106aa0c7c2e5815d05da0bc49668183a48e4bec904927d2606192c0c1415d8002491c000848f04ce103c12d83d108324bdc0ae841b89624bf20aec3550b96000429e864502ba482220cc72501020c7c00092fa87a3572409c425b86aa172c3928081063e5724923926725f6482409c80370302073c0438cd911ca46ac9b5924d014e489c12d4267874a02940008267209d0dae04393970575099e1b5826109de0f4400087250566099c20c82d5091e134497e8e6525ee2e6457288d9063e260ca3b92fa88330dac13084ef07a2572420bc1390141099e1b584ef07a200042478267082e133c20942678cd20acc13087250f2e572480483d702724b34205930308ce46ac1a8819f2bce23b4497897504ce1024342916c86d700041b5904e882719a4ae1813b0a524d921b5c0a506d613bc1e880010e4a4bdc20992fd173223644c1947725f64f5418f4413a4ce4024ae4919901410dae27783d10002123c1b58413082f13bc1e8800125fa46ac5cc88db11ce02841aa85cb2c5e579a209c7250f2e5724933900923560f5c8cc92cd05da44dc1cec19f225649f21b5c6690a52570c0dd813b044e0d1c1b58ce3073a0dfc26785c2873b465493340a990120e741cb88051fbe02a4b134411ab32499a207c4ef07a10dde0e8837687bb4cfc93e43d98c7e43da1e8c00125f10ec6a139178875f424c0ec90f2875b490c9a943a580024a92047c00124ce49f401b808e8433086493e437d816202bc2eb4269810602bc016408f856a01248fc830311e223cc494896504d2023c3718496862b1dc45d2831c854b0c8c152886a85771e4415d43079a5e34ac3708d30859700b4160c511016d0816102904e84b70b2c1794205ab664af415b925e83fb56cc80e41d789fa02043b5828908ae0a4a0abc35503fa055a001c00302c1063e81b818f204106863ca9340800313b4000410ba036068497040419b8e35e2000c04101120f44000404189d6075c87390e30082042c87490c10f12000432490eb075a21d44ca8501060e0bb41788947216e518486941d789d6) (q (ReplayFast.packedGroup 6 0x10ec969416780920714041816723dd097e1c182d72b7903464e7800f0851012627a8725286a00ccaf08049068e0d9c12f815325de114c21980b101a21f3c4408773088e028c126827b00422dfc1bb866a886700cc024834709ea1c94a1a845304be054c1b395e1086609ec5bf94db08aa11761e3804a88ab0c1c3c6445384be1c9427a843f82a60d6e97780a084bf00cc024835f06ce0d1c27a8725286a578412f827b16fe0d6c05680b1073e1f3ca58897710fe28921adc049068e00cc01f84f50e4a50d41af825f04f60d6c09b81d305da2dfc04d836701d24e9c8db94b105063ea418e81eb11124d4a025c04b259910e650e8a930aee29fa1adc0a3006601241a3825f06be13d4392943506b6009c056839f252e045435f805086b70204019804906be0d1c27a8725286a074c00b425f814a00cc024835f068e0284124c4f50e4a50d40198249015a0e7c94b86bf0ee10926040803f12be296c20f412d8352092416b4049806600fcaf0804906b60e3412f843f06b61c9427a812c84bf00fc27a95a104bd0d6e01984f50e4a50d409e80a506b6082402492cd007e578439b95bf085e55b40088f6901d60bb4025801b016210a49e08b1f025e1fc419187ce86b713d43929435006600fc22f828b085e53fa09ec03f027a0b0c164956f02220e7c3d9834d027e039a088c053007e044209ec03f08be0a2c013825501ce04f491b425f801e0a2c013955104be10a437892fc809313d43928033007e5784ad5804902a60d6c21c843f826e3da401380b1051601ec21f4451aa16112c9a9443f826e03ac029872520be10fc212874c889b01f4220d2db032204ba21fc05320be1c9427a8153070a50d429585910f9e5054440950b0ee510e61c2839305ae003c18d80a086b71c9427a8049025b054c1c28393072a00cc09680530636028a193c7f10e99054e22b84530ee504b601f82d7001e0a2c013955101ce097c0a9859720bd0126096803305da56ac27a8725286a00fc217956d1ed203ac9e0801b004e02b4058828b022a10a458f8049049a028473f8327275a417c3b68ff50b220d6c212843900fa10f60c892da887310b46af8d4b2b123632024c4f508520122193c5a509a509269af82488093082439b95ab09ea1c94a1a80332bc202841198235012a07bc9a98439064e587421d81910c8e218c02487952115064621e8191220510f60d2818d245110ee94d92db0f2a191c43144398fe240c2193c73b25b604be0d58d591a92356c1938d46825b00ccad584f50e4a50d401f812f014a014c08a8111815a2f2c0968107022104bead584f50e4a50d4019803f0516009c12a803f087610e4097443b820e0e7c21cc13d014910de21b90f1034641e221bc1a5033e46ea025d21b009643c2102c083040910d6a8e90f6885f3f5c21743d9a1e20f648794433a29e05d2214d5cf23a610a2218d41f151d0f161e29046885f034c095442d9b1235cc4588d8a8853134c2504427847e0904ae98f4e884b1fc48db4423aba64ef47c4889b1e5906460c8909c860f0c1c21186ef1379108e6df86e51b69108696992db0c8e010220fc03f12be04be1cf81d31796128408893a9025e134a20dd54d210a068c88144198976415a03ecf3d2bde3e8403e88a31e7d105e8a7840f81063a021efd4831f8a2c6a1eec5bd09a50f4689a81d320bd097e12f84d2878b12ec96a41b388ce1e540d943b190920f9a1adc4a913b24142169d24329e60f9a15bc0592b8a166425341a183e2220c31841398762394202ac1fb23fe13d435f876700a9049e02c942b2b89015e02b812724a103f696a930d034646c2047d2c52536068c8cd404987aa068496240338066499c019804925d200cc86e808f01fa547405086b909ea020402c8139157e0d0c3e64205a29e47ba047c03321ba03f4050803306b60674904900520120adc43280fd01020d541a185c7011e58bc0c091ab248e54d4269949328f231345b283650a5a51a2047c03306b60adc07e904f25fa0b54102808f11da253c49782d30d0a3e541ee42d380b200cc952900510ca13d416993030eee3dcc19a833b248e0bf40de949b1a6622b469443b9a292108c99843a3a41244dc97d818d2912573215bc033259a00dc1ad819d01fa413c97e9209056e4a941d195cc876339ac44a8e6c86e301648c880a486b7056c019c03313750b4e39282d283fb119c0d9c647011b2b7419d4033806603f4ac7403387620f1cad580fd082e13b41b8808d06b60f1c276819d0066439415b9063221a423a046c0fd09da0d6c0fe90e505aa43043c990eb011a191c4ca898d129e232c4b08f73066a428c17e81b286e312ec872435b86b603f4050435b89da0f7c1e342d38e9a21948ff808109ea1c948c3929d05e5087e31484a6837f0164987854d220906ce02c87250c0613f40408ff32936072c0f682330c220a24728877511360f1207ec35b043e06fc1b881b305a62a7c07e9209254a499c97e8181006e0ad404388ed129e3dcc981435b81fa4372169c37101fa026c923421f81fa056a0dfc3d101fb26ec2768371010203f41a1959c81fb0ec454f90e508320dc420783b109d2438404091ef21c6192484785c9218247fc54f95ab009a1e4c15a81bf098a03f482f80d3281e14ec93c8911136e41d44a78b7f027e524416983b928d2434a0dfc2b50f26) (ReplayFast.packedGroup 6 0x51cc52393a70e92009c01183eb01ce3a041bd82410a12175c4418107062e04f41b5814d8ca6195ca6a90f8827b10d427691030c9a43f2083d2cd25b64b7c15340db806600fc0208055026e55b439282ed042a006cae4813d2782041c164811508fe3f14056813700a613d403d8229048252a482f9143029a1d948e98425274e036c31d82a725b5041e09e81372b9200fc5bf828b28e6291c1bd8229048209541e5821b029a0e7a02ac1f500665684007801b008200fc02a828b020e55c218dc5cf283907d60fa804100aa006c27a80a100b245a4a9c876b0ece09049db8749024e07ec1538271843e54741ec421f8c8e194c87f41fb878e10d20fac04100aa00cc01f82ed0e4a085400d95c90516003c12a812b28e6041e27a80a122d21d9c22a40e189ea1d9410f405580aa0d6c02a8725006600fc17682150082006cae480e1051606a49db80a12b9213d402c83551cfe1d9c18c84a7025603ac30a824c81c300fc0138255178d0156020805503da028202ac033020e1c9401f82ed042a010400d95c900aa4f04070828b0e924edc0fa950d10ee04ec29580ea83eb00ccae4810700aa13d439b82090882028411a808103de0a240c2c2a7030a012c323961c830b04bc20740e1804e525202ac03f010602bc4af954a8083029402980550082071405181f50635010602a80332b92029417681852bc20e7427a805305060dfc1b3803f08ae113c07083b904e21aa41bf8053014601dc04081fb005a19bc02080d92ae90ee627a80530506113c07086a908ae2dfc02081fb0145010633984830c76103c02081df182e359202ac0332b92029427a8053050606141b395e10e4a015420b81c4854f3ccc9758f8f112a3cba02ac4f5014a014c141801b030a00cc1af95c900aa13d4051829301024a5c056841e8507202c8d3405580660d7cae480a300aa0b0c03d83d080ab02541af80532b920a0c01380ad29420e7c02a82a6850702040298016830b0a0c0c2839da5de028a10ed1ef0ff6453a0c2c725030a0a0c052801b07720e74354844f08ae120c39b80a300f601dc0fd947901d619bc8e98749081e06ac09783171a920874637440f88424b321dcc053006600fc27a8b7f0516009c01191ef01ce03dc5ac439d83ea028a141c725006600fc1768215014a014c00d84832b9204f40e28083015e101c4af83df060219bc168821b85da2dfc9d3863b0e920f9c18b810c842b13d48ff8214830b0714ad8840e81c302bc8a7817881a3034407083f91e46334c2b58f2681c332bc75f856b1d81034676e8cbd0ad63b7a024cbad07e22d72018c3d5254a1e4421a401b8066006c27a872501a2014c0a9831b174a012401f80a3026e090401880e304f62dfc03f94db093627a4a7140318036014c070807b20be00c401991d30092035ca1b80e505a100c600d805301c201ec82f80490e4a13d406881530636028c12081af070a114409b8033071a0bb401f80b92bc2098407680210436289444189f70ee60afc17e896b06ee1f4414183b900620dac25b92a7260a49fc90592cf073a4c2a018c18500610ee61ea95d3086906167a78f431d963d8444c857b03090a0e051824105060c9c966932526663c7495e4327864e4aac96a93150f2a119c796428381460a0c1b58327864e195c3299336864f4cf432693408507090477284272bd9086e39285c30dae1d320d0c3b924390386024801b00a61c9427a80d102a60c6c0518241070a114409b803305da2e9401f8b7f00fe51cc24d93a703420b4c08680db8c76038418b40d18036014c019804909ea1c94a1a803f2bc203441a3836706be035407180db04f60bb43a68b7f00fe2604a6d821b013608a414186bf1b461e32141c05309ea50d418a849b0505086e01f81c5180e028caad954881a30c9c01984f50e4a50d400d80d1026e012411f821b268a053421d81150f66549a21dc03f08be0a2ca3982552ac60e7a10dc0d1006600fc27a8725286a006c04d813705da014c10d82c3059201ec18e905f26a610ec51280ed274e222221dc551073e56ac80b90ad2b4e474c072421b8092034411f8327006600fc27a8725286a006c04d82ed026e014c22f807f0516009c12a831d062a4d4c24d82830796086c3a6432788a603420b3cb850dc22e22068c033007e0bb400d8053009213d43929435038a020c05784072b52257c1ef816701a10c5e18b95611e050c5e18b83ff07f23b8218bceb107ea3b0a12fce8b1d3a0fe474240d1838a020cad480af00a613d439294352bc20c5c5bf93a705a6034200dc4f50e4a10fc00d412d87c20b4a068c3272a91006e019825f009213d4392943500360d7c06a81d3006602840408016803700cc12f84f50e4a50d401f80a5085e04b400d89cf01a251ca00dc725006613d401f825f00920294a1a842f0876006c06b8460825b0e1c12a812d0515118601984f50e4a50d4050823f010201648b4802d04de01641e592972286134c855445580b25714253859309a5006e019803f0092029412f84f50e4a50d4217843b01da51cc00d872509ea04b41df82090066578413080a104820f7422a876f1f9a0f1c96692a5086a574c2338cd11c1a3cb47628f1f1e3203d42c387aa88ab52dc1aa43dd87ba128212fc38f04bd114e114804885af0b5c966443b809208a405244339d6e3b5c1f88f1085af))))) (q (q (q (ReplayFast.packedGroup 6 0x10dc2808995129e068419b828f03be3e4c7c78f0319ee38947bf860b1409077e1fd8851042a4cd20d0c4e9258101d600d800d01f201d20b7cd831b02223c6bf407580360034a6e938d024e014c019803d09ea01fc26280c302de01d412680c105261dac0e6407580ea0a9c0e6863b03ce03020b7c725060219aa061c4f525b64c5420d90f50eca126c06190392af618ea061c6730cd608d42e88636801b049c02980330036030c0b7831103be092c006807b230a417c28781fb05a2234454b400d8186077c119824b003605bc1888033024e00f4176938d00a61c9403f8353001a1314740902f057e07c46b881f5034240e496a41f1a5b64c54a1d90f503cb18ec24d863083bf006c0b78311024e030c01982ed271a572427a80530506077c164807b058652a482f87670eca143c0f2824d03e2045422c83eb0f6a0a3412f8a3d05a1097e96d82d103e72a5c53583ff14e507c602d85510cd5079611a83e507a201040f892db26b250920efc311006600f4176828b004647bc15f804126ed05be09380c300664e34ae484f500a60a0c00d816f059201ec16194a90ece1d940ef80b3163e092c22293e903f609c40f2405580aa3bb475583fb1d990796086943b078e10da0efc1e507a102ce04195c909ea014c14182d123de05c40598459022905be0418033007a572427a80530506006caf0807f098a47bc1a485310c76453c33587fb205e09340b7831726ed030e093938d0036028c061801b0182120c01982ed06aa0afc0ebc0410219030e05195c909ea014c141803301860b2403d82c303e65824a5440c38182120c0298033007a01fc26283490ce614c40eb863b284a077c6a88c791b26030c8bd422d8a624c546d1849b03c327a49854179916a22a46698e0f1e46007c7634177862e4b3494d87951eda3b44710801f19e505d627a895f02f6490c169877307c20c72096c4f500a60a0c01e872503c205d4009811502a604b40bb417589ea05d40bc895f045a0eb2106c4f502a64bba0f5c1eb065a0cac69141eb9a3a0cbc69c41aba48653cc9e04127814a02849c695c9006647fc02c801b2bc213d409381eb0356071c8b487672b8a129c2698551252e0d848a7835483d70edc119950b1cfd06ae00d80a501424e340d5803300b209340f181e9030907360fa9424830b020400b814f85820d52093c0a501424e34ae4803323fe016400d95e109ea049c0e391690ece5714253845509a6167c2a587fb05321f3a093c0a501424e340d595c900660bb48ff801b2bc213d40e68233276e040473f814f0ece542c093845507860d543fd914f062243d498a81852c350736040824d03de07b40f1831107ca010496d9359051250920d5c05909ea526c3b395c5056e134a09ec863027a3e3c4588f30830b087c97e413d915622a44518f2e827722d444e8f4082574b3494d93590f2a3e2a071c60919a103569818419262901b666783751af901566c68d5f07f2352a020c1ab1a8e356c1fa8d48803713d4ae48041003604dc09d84d301a659b409581370057028411792ee8037006c3a4801b00aa0dfc019835f06ce0104ae4803f2bc200ac06a80e30452090408380532aea13d41418367007e09d400b962d29c604f431d926300da18ca09ecbe31846160c52141078452572427a80a100b247fc8b48767252e57148a184d281cf3a7474d8e9e81b72f5cb088e6880eb014c27a8765030a1314a54402b827a00cc00d95c901b613d4029828305da01541af8367008257843928275080e00ac03a81070c66039c8bb410787ca07c40f5831b073e1f3c2a994b080eb01d4070824c8057036c0298033007e015413d807f16fe09d4203801b027a13d4176804100be0dfc1af82610e4a18ec083824d128a112c223802b072a1dd424d81cd03a25874b0b843d041a08541fd8f8f0dd23e1210acf051c02182c77a420d9c8e0fec5eb41d19a5236b46d58daf207210ac69f41cd86fe4b349698ab9002e02c406c94632bed041e31d84f507ca08cc0838185054e06446d68d6507ea35e20c2c4f50eca410c253410783964b6c083854708ae0a2209ec01b01b6010402a8235027905361ad92d4827b13d4029828300660d9cae4803f2bc209ec5bf866b01ce14bc3e780e900420742073c4f50aa6173425387650c6d036e05080330082006c06d805523fe0164040837f00660d7c1b395c92bc213d4392801706aa02b405880d9252e1f3c1ee95d710862a6c3ba40dba3fe016427a823529364bbc3b3831908aa0972046c63b062d015604680e701b60e54019803f0082015409b956d05da026c029801b09ea01ec1bd8229048252a482f87670eca11641e682bf278a0fac31987c50f6a1574146957502d20b4483792af25b62c341d2820d22910236019803f0082015409b956d05da1c94008801b1d020afc3a480eb01ce0aa406d809b00a61ddc05c84f504c21cdc03d94a920be1d9c3b291d3027a116c224824b030a08540259617087a0534046825f06d612dc0e681a521bd0dae7768ec8811b4a6c046835b896e4b3a10ac215043707d4b0d4215874a0daa0c2c05f0aca4d1422e818503ea34446a88c791b4a1f8c88f41f5ac4237246e241a19cba35420c2d2af0676251c1d281a0827b0824220845903e2186c0c240e781b600cc01f804100aa04dcab6872505da026c00d8b7f0516) (ReplayFast.packedGroup 6 0x8e4040805922d208341aa8157005a0c641be80ad01ae1ef442183cb2c02159402a8317016607ec23381791eea3cec70680e31e7102ce952821f255d015696d935902ed00c639284f500660bb4af0800d0d3e50d439b95c9040a06ac3a58287050a09dc05280a10412020402c820d06aa055c01685110bae210c01880b7071220a423f844c8063028439284f5001a0d54019827701020a1c02c802d0a22578434f94352b9208140ab85d710861dcc04a876f12ee083405282ed03561d2c142827f049210bc12e84290796092c04e80b300aa126c0fd873b00965874b0b821f042a00c41fd8f8a8167035439d804b2c2e12ec0c7901e813b4b3494d92db26b21e540958f89011f223c7c6407580a613d43b294a9094e1314172406d886e4b32034c2ed2485017620d92da80b7289482f402b9dc63b141fc8f388037034c1e8400d80ba1d24006801b00ba00ac029807920be023c02d84f529521d943b380d3006601dc176828300be57249a6826100d209141178145028604c4298845900da0c4415f81d113ee18ea036c1050e4a01d41b687b9031501a6006801b00ba00ac029807920be023c02d84f529521d943b380d3006601dc1768283269a0304051829300d20f94036408f8b4640ea036c48301e2073495792db24564a64a2f925880d35724a95809d07760f2465c80748057572405280a1005608bc8ff8e7f0ece0c64ae2813309a5017600d800d269a13d40198725271a017401e805300ee01e40f282ed20be0c440d58c3f00b60c1c0348245028a050cb318327259a4ccc99593250c9e5212034c00d00ba01dc00d8033271a4d3401e845f03ca0c44029807920be30fc183805b020a1c9427a82ed0356034ca1a8483014602041068135073e0eec7408327296e4b3499995d301f901769c684f50e4a50d400d800d269a00ccaf080a5014200acae4822f05da260473f8319277204cc059903b024d016e123859c801b00343a4801b00b6071c0e48241045208fc006803300ba014c04d806d00a600cc01e801b038e020c27a807f098a0c7c00d853100660bb40e38083039213d4392801312be05d41a49601062a05b431d822d093627a4b2e943700d20f543c892b680d301a479683f11da10176392801b00b607241208229038e003401980a100b20bb4106898100ba01b6041872501f20b4202ec4f501060c7c01995c909ea1c94a1a95e1002655240bd83490fe21f9c7bc83dd093642aa02dc00d0e92016c00684f500660174164807b00da028c047845108fd023e019803d00360b24b3182ed09ea1c940478311010642b4096883d05a6043420d843702120f5408584671dc60fdc762410ba55206948604109821642040d19100811f00cc00d82c92cc6014c01982ed20be1b5c00d808f278a143c168833d01ca57b4537408f8dae05ac019872501060b447408171021a03f41e392fd0dda1b8c6da406d80a601ec82f84f5295200cc164872501020cfc106935f02120b4202ec00d00b6006c01980a5014206a402c814f00660bb4ad08981276e06a436b84f50e4a50d4154801b06e245d40f182fd063220f42e8824d15a244cc31c866b00ba12a4036815b083610dc04783d50a0226544a782bb09da41c40d190c882b750dc01880fd9afa35ac1f88d5680bb01740ad81a1086e03f425d901f033e40aa0adc06d083610dc04783d51d960ff478c408f8216023c0d981be80db4b3494d92db030a1e5417f405d82d6068406a805d02b601b425d84672089017606a92fd00ba01b20d0c3c5259905ae2168d891b0e362c3709314829f02040a782d080b700343a4800d006605ac01e805300fe1314a7e801b006600340b5803d03ca0c44029807f098a14c417684f50e4a0c1c984805b2cc650241c3838510721dcc3b7831d0936026c33989e880b7006c019816b00a600f403f84c5001a58cc0f28311060e4c2498a853105da13d439280130516008c12a81a11d020a9402d809b062a126c4f4824b25aa119c0ef405b89ea50d424180a3079608340fc805b073d079627a8083063e020c17684f50e4a004ca18895f06460b4c0b98153058e1dcc04a831c830b4b34a3e929a82d7028404080a5001a13d4191957309ea1c9400d80332bc250d4176820d130202cc093c311060e50da059c1e322ea05cc2e9883d069a08c4009400d803613d40198127271a00340e481c706f608a4120816b00f652a43b38765016505ae00d81c700a600cc01e82ed00fe13140b594dd12d6209c1c287b507ce4ddc1a4808c82d7006c29881c709ea0a0c019807501061c9400b80f982d63a0203ac0832b92578410e400da71a049c0298033007a017c00d84f504c21c9400694dd00ea0c4407c807f030a1314241824b04660edc23f950b08961dd40f281d0830b014c019803d05da01fc262801b0a620c443929377030a06842338c731aea35ec6c08d7f1a4621442c186e9266d068629880cf034e36546cb86e91a4d061618892af262a43d43b3849b261606840ef8439030a0afc74041df98e62e446bf418587ea06120d0cf9d1b6d061669083291a6d030e019827501460a4c0408357030901d600d800d29ba4e343bb812700a600cc02f84f504c21c9403a845b0906092c119829d076e460c039847f2a161ee49f4839508961dd4a318a9b04f612842de84a9018618ec0e880db2cba)) (q (ReplayFast.packedGroup 6 0x1c940e1874d09c6014c0ce84f500b601d43b284a70182090498a9213031a298a060c5f90336539a03ac00d033a1c94957805b004600cc00d803d0516538c58a805300ea0904123807f018210e40c6921280b7021404090bd20d24274883805b02c503062718085010213d424d959f0eea0e5446b407589c617f42fc819b04521fe49e58ab9262101a600b8033001a067400d80f90102028c39280490e9a0154a718b150eee13d40298a3d00d21d94a5484a7095200cc58a82ab147a4ec429d86391666082427180850102017c13082410bfe567c28a93cb01e602e403a80c1130a264c280825b01860c0c20840c3810a07fc10b8a6e818316342c7881515c22044b118905023d01d696a8185102226444b3858c80ab138c029803d09ea131433480f12952034c82f85fd0bf20b2413d87650ece0154114963f147a116495792db079a2c3498184ed00b7021404090bd060641a2024c0330d3e005c04280f9003600340ce84f50e4a016c41382850e8e06ac51492af25b62cfcaf68b950f26012202dc03d04fe03c200bc0f909ea006c0298283006600340ce95e10e4a303c74085c90b8e3134a4f82ed057e005c03a86710182014c06182d100f6016a061d377018614b4a39903b0ff5030e0e08061008101d6392803309ea5784006819d003603e40298283181e3a042e485c7293e005c17682bf189a1314a07905f00ea09ec3fd859b26ee0c5c06180d109da0ecc85440c3818603460c192a48187197432384ed214d01d6392800d0e9a13d400d84c529521d9c0198053007a067486c923b01861fea00bc033003613d402982830136003439295e1181e3a042e485c7293e1d3403a8c4d01f2067400b82d100f6417c51295350a1d005e10485c900a60a0c2e3949f05da0afc01e873701e203449bb810b06ce1fe400b80fb0a1e0494086863901fa27a497b410d854e17ac16e846700c205ba085c7fb0bde179c296812f062e03fe07f80d5031a04160c4908481ff03f413e90ef0c8643ca07ec657020903462e480530506171ca4f82ed057e00f41bf896b148e40ec1458389070e0e141ef855d01fa4abc96d810701a24c0c07f81098c8221ea083d14b2526488c162933a81fb171c4b583890aba40ec523837f01fa4ddc23380d125ee041418b85eb0082333c7e9907a820b191c27690fa81fb171c4b583890aba40ec523837f25364a9c06880fd01ff0c5c2f5804101fe0fcc2008eba81fb190c32b92ba8037003400d93d50685006e00d80a481830d9c3fc8db28037006c060838d072a03f43dc810e81fb00cc07e810681830034019810900360e141c68395033a1c9407e95e10cd2042c3dc885f0e9a54d491280b70181006eae4800d021a006c0d481050b8e043e2ae84d328f2028200dc10d00660424006872501fa13d4083885f0e9a134c08781d300360284b0493ac821f1ee41c483610aba003c25041078066041c006410d801a19a40848033033a1c9407e95e109ea042c42f85270e9a54d4912810d03a602848b480c10ece143c107410d90460d843fd410b806603f4083d5e1020d042600680332bc21a7c07e95c9020d03f61cb80fc820f3134082c355014103f627a8725073647fc66b82ed063903e61788032801b00cc178800c81e3014c262941681c7389c712888f1c4501560298283098a0152070c53101ba1cec06780e11f123e2c67985830bca02fc8e140e18f2208aa047cf89011e3e2a06ecf6f1ee1035e0a988830c6d006627a85530b9a18bc740862d0032038206ad09d2c5e45aa060c239020d02ce059863f0ca64aea059d2c30c8e4ae202ac1d326920e7a012d049252900360068747004900c60a692cc804b03040198031007a003434f84f50e4a009406e80550786283c4168773098a076c85680d480ab0154019800d0062030439284f5004a0374059809b01c60c44125823f01ae040423f8b1f070603c439284f5004a1a7caf082ed063a0ddc1eb91ee81e314c42188a9314f62a0c2bd930881af014c26285c320be141c86540b381820154019800d0062090c05980a2818301540188053006600f4006869f2bc2035ca6e836d05021fdc1c4807f098a14c406081c7062203c4a718a9314f6160c50e40f184f20b048f740e3807a1a7caf080c081af00343a38055006600c401e800d0d3e578406b80c1038d035e02a8031006600f4006869f2bc213d439282ed0e96030418881ab03ad02ce01e869f2bc209dc06080b281ab13d40298283007a01fc82f8273021e045202ac033001a0a14006874700aa13d40188053050600cc01e800d0d3e5784392802501ba035c11f80d481af00f408881971ed22dfc1a6811480ab015401982850019035606081c480ab035427a803100a60a0c019803d001a1c94176827f04ee1d2c3a38b7f04d206ac0e28229048240d4046831b00aa1eeca9340558d3e578427a872506ee138c02a949e811b023416b40d5801a00c427a8053050600cc01e869f04fe09dc5bf8197026e01e405194a928f2020419f8157069d030627a80530506020c8568204806300343a380308167020402c82cb06a902b680c84ed1f7101562a9862e806300c427a8725286a00cc006869f2bc2572410281c5047e00c401995e1001a1a7c27a8725286a572410281c504120bb40d581c70e960a1c142827704fe098405082290482) (q (ReplayFast.packedGroup 6 0x3a9a012c011001a009427f802b0e9a1c9c39488050142030405d940f234900ae40286990d3e09fc3a09035189a027c16f4025801a03e4050401185e2017401582ed049608cc11f824500220034a7c809d011a086c02580fb00da000406980548023028401e800d05da53e481783c306fe592423f87b90d3e1fac0468395088a158c2dd807b00f20a2c008824f0efa50ec01280b3043e035c99740418efe1e4495f40338f2a0f543c292c880570174006802b111657f444283850f6a210c414800d09fe023451482de8057017404780a1007a0034176832100ba13fc178880506fe023403a804101820514015826f05b20b2416184a300f61ee43f5807900660004024859b048203ac21b80d10292080a024c5bb062e158c1ca804e806701e400c92f100d20122015c0a1005601e4028800125fa00cc23392a480a3028400c806125e101061bf880505da003413b87410d321a7c13f94a7206a01e4028882901aa027c1c282df0762453c18b964104820974020408f80fa023203cc0792595023697a8001260501e600092cc80bb0bc403c80a1015a1364080800d05da0c8404694f900ba03cc076405d8496027411f803d00be0984078863b03a2023c02e815d0321023e11f824b0466012c07380db011e03ec1958531019e0372056c2f100f20404050803d001a0234a7c869f04fe0a148b280f10c7619ac04e823f048a065c070841b1b724c52025c21b00965874b0b86470f1e023a046d02f06fe59243db869f09b203e408093b70d86003c07f407980f2201440380ac80f30bc40508079011a0b0c26c800d00f603b6a54867f0e99023601e80f10c76003407c866b027a4abc02982ed064203b403f822d02ba4c2c0468275020a289406c89e8820b13943a6408d8cd60234a3993a707d501e600680a101f200f417682f104ee1d0434c869f04fe0a14078863b0cd604f495782d7011a014c190807909b600b451280ed00fe0f2c0b28051009e0e54227824d02d20782027c04f278103b609b823900ba07ac6d4407981e2014c0828079020e0e4c2279165049a129c51291b7005a03b404181c6820f0ec49e0808305bd04160788053295201fc250813704720d3c02e81f281f303e426c81052756128c26287b71fce52a2082c37f007a014c14580f10d4a209c4b584a70f720e242ae40f9807a09fc078903480eb03e403a80b281ff129c2cf93ac815b01f405640fb835e082a045c583011503e6454813a81e70efc11e40e589ee0ada071c6990559035e3c3869281ab05149d140d3a5d2194c323931c81a336246b9889f1b1d030e12c828a801b00341da404186220102060c37f09964eac81d814081770dfc123866909964eac0a04075a6b2119c00d8f3913ea224c79d40698f221e5498c40618f220dfc02489f5062d004602d80130021015610d80e300aa082c0308bf320ca076484840639e7235f41fd8ee280c30694976405b80263da202ad2cb00da13b487681a320ed0126233880d00660aa415d894d135622f442892ec80670dfc01e828b0d0200ac09c8f2b0da63ca2015c37f0cd652cc2d881408037119c0154019a1864ac200bc4ed04f900460b98310801b00cc00680112b9213d435c87a310721e5c3928ba5286a1a74af0801715d202ec62c871d23da1f9c00796550f9d005e3cb84f50e4a1ae415e4011801a1e5c39294f100650036ae4800d00220d0c04080a30e4a13d4008801b00a60a0c006801710b2217c01995e10f9e154c2e283430042495c2f8801901ae14942fb94b1268a2c54432819d0262538c0308438802f5724006801106860204051800d006600441a180230042006c27a8333033a578439291210cf24f0418d85c50cca17e44ed8679268a13d40298283007a08e411483cf13da0454060829705150046019801b007a00340ce8011069a0e441c6838f2b563fc419f90ad202a3f447de834b1432081c18e8aa2802313d400d8053050600cc00695e10e4a004400b885f10b221946078c4d0f9e120c0118053007a08fc122824b0bf655f428387a7094201ec8c640178022005c0318032802f00340088017005308fc0144017801a00cc2e484f50036014c14182ed002206741788bbd2c8e5784626809b06f6092c1198601244a1fe4523852d26ee005c957810726060424a1d80d509da041200bc21b01fe038c00b827d075e419a00bc0fd00c2586a008c0170102028c008874909ea006c0298283001a004442f80332bc221643e780f9002e02140ce93c509c6008c0108081007a1c940248b1500aa1d2c02d85f50be2091c074851300d209ec03d80e5034e4c5419e846716860fdc5b6406980a600f427a828b00fe598c24d83870629016e0e1808501022e849578107262a03940b3807b172a368c3c9849b183e31442b78c0a80ab0084966929b25b62e843ca85f50be2091c5f78c51149e2a3c07480bf0b064682024c66927ae503caba4011802e020407c80330036003439280a300921d3402a806904f601d496d92af0102028c04280210036014c019800d033a01ec03b805b020e417c06182410022097c0c680d481874b6c27180850bfa17e40dd93cb0f6a0fac59f831702122e5203ac033162a006c27a8a3d0eca01eca5440698066003400d80f9002e0204051872500921d3402a806925b64abc0118033003600f41458b15001a) (ReplayFast.packedGroup 6 0x9400fc04f0092007c007800d254a11ac9808787004619c443a90dd014a014490485cb186e46ac0c98055111a57f4a7c94f528ca3a4c0bd8305004e0ba493e40559e76370c0db848280a3192caa181cf17ce247a027c049003e003c337800d0047192c95293010f0e11ac43a80228093003c00f9246805757f4442884305bd007e00782af0f2a0034aca80a30002561c43a801f0ce213b401540319216183200fc647003d00ae43a864721b6010407285010d5612a43ac947913c214ecac6401f9f1a008c445888d29f222144cc846908c60e1422b8eff0f6a20c409e882b1c4215940e782110f8e0004679896f0b4616bc4d18f7b0a8a3db200dc38102f5003e00792fb004a003e006801f10ea00c4024878700a24b34233802b009e42e4176801b003e21d401880490f0e003c0288055009f003400f887500921e1c018804b001e014496684670056482493e818d05da006c93392cd1b863cec0dd804f2355014617782f100a1003e025801f00921e1c0188875001e00340d89511138654c405a92c71b86016c966846700563cec039844508fe3b641e0805d1a0202f483c405d888a4b3400692c7033e462458f82ed013639f48bf82b32059016e4328363180619a429a87eb081a01f202ac04b003e21d401880490f0e4b34233800d005642e41768f3b00aa370c849818920f2092c1198f8d083a190c8774055a59a06ec8589079009f0d441b48ed88037222c44694f9110a26641c2801a80570c1401594f51e7604040274051a4ce49f41828010809f0b6c18280df1d51006e3da93f10035012601892a480831e143238875293900c6007800d0062222ca7a81ed1cfe00ce00094508063012c157801f001e026cac787850c8e21d47c686690412092c11a824704823cec7188d011b86119c07a803110ca4dc2018c8750f0a017c3238fa500fa47b476c806b097251f47b1949d0999007e014800d2b0d003e00f800f25f500ae75494f91d25004600894c8801f00ac018878710ea007cae49137001e0c24933801324fa1d7417789e7259a2544b184031803e4a92015c01f00530034980401f803e009627690e2803f012c0069587003e0abc276802120c5008e7c694f91e59008618486470f0a13b443a8c6513be27844f39389136a2544a64942f0c2258c485b908f03960f6c869401fab56003c4dd4013861a421c008d4ab0eb9003e1768125014200f400680111332012c432800f037604dcabe802300420b3403d806f05ea00cc20993c5003e092c58f8049072a00c4090855d00260804014401f8022012c050800f026e0084166807b001a008c4cc827b003d0086025800f004606ec050803d026e55f405c801110be219442c85d9001a2664010824b0466040411d82f9239e527c3e7805b293209644a2839500562c9c391965b069e01c40209529009e0364a31802525ee00041d3402b84b20be409b80b9007a00cc36380f100a60d3ca9480d928c60094014c0fd25ed00967b68f831c423e346798f7b0fc203d4a4040218096003c01181bb014200f409b957d0022217c4328859001a266402a86690be217a411a905d01d200841c080250d3a448cb2d91cf0741009600689990066132c012874b0e860b7c24c80e31b463edc3e740238376028401e81372afa004442f8859100a473ca4f87cf29320a34011837f164e47b2007c01100962194050800d1332014400782cd059201ec03b806f2cc6007c109824b047e08cc58f924505f20e5416891cb016e142c2fd401f801a00cc43282610412015401486690be217d411a803118fe00ac95384671c1a3b1400f8f1e80571604670400f809601440088865014200f40068999001e1a74391871d098e13fc3a180790082013c233802b02021e9c06186c8805701545d68358801f012c028801110ca028401e800d001e04043d381030e960172009cda91dfe0fdc768400f80960144006801113320154123800d00222664025805100aa17d42f88033004a08d443283210142017c007801300560b7414d84671e6e394c6688f351e3e1ba407a80bf011501766d1943680ab574c2118055116622847d140558846574c79d88991e6d004e3a58010801f012c0088865014200f4006814b0cd203c427f874b001e598c1c583870d8e0152007c00f00261d0ca9482df230e17b411340518022219405094dd00460b3436b4023900a028401e8011001a017434e828b0e86008c12c8051230d0176402885f007a0034a108827070e052c078810309fe01560718743181d014627f80f111a6596a024cf611ec6092c44c8f4e80533c647b0889b1ec500966df82671af90046014808d00221a7426c8025014100a600680110d3a012c3a695fd09c20bb426c82f101420b3401280790082013c014846700fa1d3479c8f3b11263cb43348241048e47b4024805b002602a4423404f8f2a1e1c980404baa3a0f1c86e4041a54a00660008018804b131c02981ad007a0b3403f872321b2050c60c8b64802300441788025047600a427085c90b8e527c3a64025824a0044178800d004a01f45148807110a1f143da87c3067213fc006807d2bfa1d3413b827f050e222c1c29347110a1f1444684572a6e0e54a7a8a290142014c078802d016e06ec0158049006700cc02092fc809310cc031402ba59a4a6c973965d25aa204479b8e7b0652)))) (q (q (ReplayFast.packedGroup 6 0xe3404084fb0b8a02745ce40b7a95a0a8c01440b5857202d400295b6816b0c143c182b9066a56dc4a580091311016e3c3805a81670cc413282fd054102b6278807080ab1e2c02a40a980ea14f4ac140838106172c16f40a38b96020c17382df046e0a52050c86526ed027e01b8086813b08dc16f4089811206e2046c2ed005102261048089011902460c6815e801700d4005408f85da3d1a046d3dd0026594c045c00f2b210216007965280fb0bbc9bb407b82a2586203cc3990d863daa000c001025101de000917280eb000497d4073800244da036c00123550186000930080a3000490440498002478a023c001242901060009288807b00048584033800249c2018c00125f100a6000927c80274374000c4ed008213b402580132182003c3c480330052132403a944b2b56003483190a30102032400090e321b6192427b81ad2b8a14ec35590eb10ea00c2014d59d00ee011c014801300da00cca2590e321821e2400090db098e13dc0d695c50a761aac02890b7060a1d6c03089e113ce00f402489b512a232e493c80791806423a028c0330026430400090db035a438c014800f28960bbc17390d30b8e172c07b84650aba423c0ee81cf00e5011e03b944b002601b40198345218242dc3c483050002436c26395c50d5601843ad89e712a20bc403c403389da00cc020c047289500ce27683c700664304020806d214600043c4944b0026439486d9345098a438ca3c95c50c9214ec2a886ab00f642dc182875b00c227844f389b512a249e403c908f10ca172c028407b8c92000486d84f7289601ec17382ef215e172c86982b503aa423a036c07520c500ce2768033055e01dc009800f0f1243940368995129e01e4178944a80f70bb4a2540798f12512c86982ed28c242da019c2af00ee004c0078789289642bc872806d056a00cc4ca90b7129e52441b940778026003c85140758026003c0dc40738ce2382a014c2090cb200a2036cab52ca2437a030d44b001a42bc85b90c521d1014e1a883ec8083003c0094033856a0102009c4eb002600ca020c2512b6d004e009958e80534c1c3249248802702840148e59001a561c02080530026018403684bb286d01b6157830509da439415c82ff00d90106006958700a60abc0098061060a01049f584c30d5651e429d84ed21c643ac323875e80db13b41f485008083010425c8252808313b486f90e30c82140402090ea80a7003402982ae80270294009804a80c313b485b40299cb213b401482ef00da438c15790e5057212ec006806121a607f4875402987a600a41778e5880db01b40254029805201c600692fe8053396403883c72b560abc014840b09521cac04282af2b5647fc27b95c505ce0bb435b9455181e461c38086fd005613b486990e3215e43a487582b30c8e119c43a80db061e3952014c40b0e5602148ff84f705da0b9ca2a9555230e1ddc27690d321c642bc01490ea80e30f1c0368e5880b7119ca6240538f12561a028c1b72b3d0116233806e80530acc0fe401380262c42010c4a70dfe1282009c4fb0102088400695f12bad00460f39536801f003c86080c5001f026c008804b00e20114000802928a2003c54f801300410116008944f05e2003c038804b226e01149808011004a4c0c1848777259a00842338cdf25d10116006944880530044012c2ed289d008601e8049048e08e417b874913b6180403985fc80270bc43cd40118096003c0288025002642bc04d8faf1f66437485b848f0eee0824831830300a6439454f84c721d253249a7801101224a7c20a893d12761aac1488443008a0aa4158892b128e52a41bc892700520cdc279897913aa41d487186b3004209ac9dd405384a2437415a84eb2b6e4bfc023c00d21d1004e04d84ed004a01440078777041249f49339003200e014c89b8a9f2cde0c0c98082a90562421c009809122e200a49c4805b088646ac4ef8045008e4c0c0c38c652be901ce26b8cb9035900960128051013613b489b821925d1014e89b92fd24fa59cc933405181360142012c02521b90146025805d00a200cc02990af20c643a4a27806d21c6008487540718032003a029c4ed00a3513c177804b001e499c86e913700ba4c04a27877700324c0c038806d061200dc80495c9259a0e8c233805100de014c8d54071a26e4c0418492e905de532a029c4c700a600ec09b81bb13fe00a48e68701144a1292028c66903624e045298c332302149c42c805080bb0034a274029807604dcb2d40198f3e00343ce400f80520064a27800d024a003c04d934509e6012c3328333254a0ef419084ed219e418486390b50cae4f4a014c019289e0034092800f01364d1427980290f2a012c33283330642052474c865704a500a600c8053289e049400784f30506026c00680290f0e012c89086650b8a0ccc966832103ee119c5978e9304420b7c393817f0aa60bcc01e90ad047e0c2a014c029289d006602e801900ba4a92037c035033e533a02ec033013644dc092944f001e012c89092cd013600340148787061258c402e894680db13cc199406ba9de2394ae6405da6da4c0402e92e880d3100419b40638bb2012a030c7890f264c4a02ed2a5270e44da02dc1f71365015698b84eb26050146aaa87ce809f19149944049859a596a012c00121b5008e1d5803528a6248200fc01f25f6) (q (ReplayFast.packedGroup 6 0x313429680108033454c2ae948f0a1a00e2007c00b003d000e02582dd0006021400c800f2b220ae4a1b4019800a560a007c0190aca003a00cc019010a01ec2699437289e0154ac8802d000a002400687c10146029400581bb003a00fc01e804905aa00cc05a8d25004e496a00cc261010a0b5403d84d3014a50dc0058261003200aa002c0050001003e0328010800b012ca2392ff001601d40079591001a01840098125000a12cc032c52929c500ae0aa92fe801300240394007800e01ca00ec01d00e5008e011802a80b3008c6074057ac6e01ca02ad5c500e5013e0118340809b51e40394047aa2201ca020d3eb00e500ee73f80728073008c16f403783d201ca01ac4fb00e500b627b8072804b01640394023810201ca00ac7c90f6e14d2005c0730026002c02e84fb0102005402c8c3b008d0056062809b2b2254747a38aa70a76017400592c72a625724890809d26ee005caf388ed11ca25044c18061068a010404094230192420a005cb11009500268ff9000800f02041d4400384120006009805d000e0044049800b00da52b400084f100750006a56808f26ee066416e80610052012c294800129c64f6c49f8941121e248c4768009010e000c028400b81260b7400394ad1e8e1cdc00d82f126ee1194011806e800f004c003802d04c2024c01482dd001601b400981930029002e01482dd000e098400880930026002c0288181002b02b4044400ba516572403994a300ea13bc01891d70a522c141e694e303960b8c322893f136a13c497f860f014613dc0544007800e0b72000c3cd23ae0002003c00700da0044049804b26ee004c0cc8037010e23ac49188e526d623b44a7846500e614a4292852d29c60024028804f00ea002c00a8225023a56448a682fd176a016c1a284030ef64bfa00ac65b0249002e0099377009e01d42e2807309f64a2cae481cb01220dbc014400980e62c1457881cb2a7a01d2003d3770126119413080110a2a4a2cae48073007206541a880072b22013400481130232538c009808711da23a4497897511f2101400583ed019a0f3415482b500a2029ca1b84c900fe005403180310b96148c293817b012e02540418bb116e202240144009a6ee0d440ca8039019623ec47580870025001e1a8819500720acc08b80070196099447d800911be0192003c117125a24bc47d88e1018e001c1364023824a1e2c3c3807100c100460098005800a0294012802300ea0014ac8802f00e602b401a951d16224b1c02a801100b64dda02ac02300ea54748908f4680470b7401180570e6e015202bc0230eee180c97f801f803e0492011c03505ba0014ac8802326ee13c403892ff00c20bc405b403b85e24bfa011c025006a00a416e80052b2200bc03983ef00b601a4278807100c2008c277803b012600c40f180572a6206c46838a351a3101a603482e107ea0feca674069928224ec476894700d2021a02dc3ef00520144000806a804b00d401482dd060a009201dc03500520b74002959109de00c4182802f00e6008c049812518ca277c4739389010e4f6c1e681592a62014201ad44f00760144011809305de4ddc0029591005e015c01a808680af01cc0d2819f0062270c03640198032049201dc0052b2200bc17793772b9a00d6476894f05ba4ddc0068061000a5644176812500b652b2013c18d00f9009602e80608047082400280a4803701c403092ff060a0232002c05d0096004c00d802502fa0b74042803b26ee015c01a808711da253c232800500c250dc3c1833b056a02f200dcf47004a05f416e808500764ddc02b800500e60d1400d94e3004619147a8401b800a0bb426494ad004a05f416e808500764ddc02b8035010e23ac49188ed12ea24bc4a78465001e02e40e085cb000a0d442028027079a3f54059863905520f8c11281cb0226006a02bc00f0126009402b806d036a014202bc02505ba015ca27800502fa004c03a82ed295a027c47589232a86049202bc00500e60d14a274005800a00a201dc0050076004a012c0250025009e9bb800f109a015c20440198032007a012c0050052009c01294ac804f009c04c937700da0d44025809926ee0b74007809308ca009c03b806d006a021c4768975080a0f34204884d11d6248c30086390756266ca7181cb0cc6491409280752a86014204cc005007700a4016c2ef1e8d009e0028073001e0134040803b04460c94050802d004e02c4049928b002600a40288181015e02fc075836516ee026205fc01305ba003c049800500520baca56809f11d6248c089813f29c6523409240af814201440028029005a029c0258013015e02f604794ac815f01cc007809300260604130809f11ca4dac9268075068a0bea04cc35d0626098a016c03b01d2012c07781132b4a01cc0268081005a02841928223000a003c049928b002600a4028831304ae0604a56809f11d60a7c49195970c020b3c04c40a180e60134040803b064a088c0028407015e569402585cb25424a2c91e8028800b0b74030801302460c14009804b0f0e0214235833709e225244a392ff11ce4e244b1937d18ca001403a80870b8a05f40cc80a10bfd02160428012811352b48b88060808f011c4434073811201ca05dc4e10e4e1ca439e9546808f173c42082de80830104a8d8046813b06ec27d81ef0b8a2c444ed8ad9207e) (ReplayFast.packedGroup 3 0x171433180090175000e000800529c6006400580032b06019c03a40038032003c006800329c6046c0058013005a015c0118a25002204940308075008e32e443a86432c5e33e41208c848007002c00c8013001a50dc0018025002200740269153002a007a00ec06100320074ac1400f801e0002012c05f09a5008605b80188037006c16e401f805a01e200bc003002d0076a9682dc8033022c0004009806a2b52002c06d00070014ac1800100ba012ca2781bb005a000c00280090032010433495c32a6a14a435b8147068e016200cc1bb0006002c012802d000a002400795c90042006401b85570076013c9ef955505ce))) (q (ReplayFast.packedGroup 2 0x14a004c00f05e20b74006877700c20bbc01040078032000c00795c901760b74009802f007200b4003800d0eee002c2fe817d2bce00040028075024a0184ac18c33037a21d4021805126ee02ac02282fd0011002e3a4800e80130b7447688e513ca4dac45f92e502c2093c84f8028800f000c00795c9000e) (q (ReplayFast.packedGroup 1 0x2002d28b000e172c0098737003200bc0049377000a0bb400d805a800b004c00c80070b9600249bb80172bce23a447c802f000a004402894ad0a2a) (ReplayFast.packedGroup 0 0x630062513c00180050cd2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38700 : (runProg 6 (evenMask 217) (s38700,get4 s38700 0) p38700).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h70 h72 h86 h88 h98 h104 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38700 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 (R u27 Z3014 27) 57),(R (R Z6536 u34 34) u98 98),(R u1 Z3 1)⟩,⟨Z773,Z3868,Z7347,Z773⟩,⟨Z1516,Z4624,Z1516,Z1516⟩,⟨(R Z2381 u102 102),Z5251,(R Z2381 u102 102),(R Z2381 u102 102)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3252,(R Z6913 u70 70),(R u101 (R u65 Z233 65) 101)⟩,⟨Z924,Z4160,(R (R Z7591 u34 34) u98 98),Z924⟩,⟨(R Z1655 u128 128),Z4918,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2529 121),Z5417,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u91 Z544 91),Z3433,(R Z7023 u70 70),(R u91 Z544 91)⟩,⟨Z1150,Z4302,(R (R (R Z7746 u34 34) u98 98) u104 104),Z1150⟩,⟨(R (R Z2036 u8 8) u39 39),Z5053,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨Z2680,Z5690,Z2680,Z2680⟩⟩,⟨⟨Z673,Z3620,Z7209,Z673⟩,⟨(R u27 Z1377 27),Z4494,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2238,Z5146,Z2238,Z2238⟩,⟨Z2865,Z5829,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3092,(R Z6725 u70 70),(R u65 Z28 65)⟩,⟨(R Z801 u8 8),Z4054,Z7379,(R Z801 u8 8)⟩,⟨(R u86 Z1541 86),Z4660,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2420,Z5294,Z2420,Z2420⟩⟩,⟨⟨(R (R (R u72 (R Z402 u70 70) 72) u88 88) u104 104),Z3274,(R Z6935 u70 70),(R (R (R u72 (R Z402 u70 70) 72) u88 88) u104 104)⟩,⟨(R u91 Z977 91),Z4192,(R (R Z7642 u88 88) u128 128),(R u91 Z977 91)⟩,⟨Z1813,Z4940,Z1813,Z1813⟩,⟨(R Z2588 u98 98),Z5572,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨Z587,Z3470,(R (R Z7072 u34 34) u98 98),Z587⟩,⟨(R Z1197 u88 88),Z4392,(R Z7797 u104 104),(R Z1197 u88 88)⟩,⟨(R Z2143 u34 34),Z5076,(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨Z2697,Z5722,Z2697,Z2697⟩⟩,⟨⟨Z689,Z3718,Z7241,Z689⟩,⟨Z1394,Z4526,Z1394,Z1394⟩,⟨Z2258,Z5170,Z2258,Z2258⟩,⟨(R u57 Z2915 57),Z5869,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u121 Z3142 121),Z6802,(R u1 Z89 1)⟩,⟨(R u72 Z818 72),Z4090,Z7438,(R u72 Z818 72)⟩,⟨(R u27 Z1571 27),Z4692,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2440,Z5349,Z2440,Z2440⟩⟩,⟨⟨Z473,Z3319,(R (R (R (R Z6972 u34 34) u70 70) u88 88) u98 98),Z473⟩,⟨Z1014,Z4234,(R Z7667 u88 88),Z1014⟩,⟨(R Z1844 u34 34),Z4993,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2641,Z5600,Z2641,Z2641⟩⟩,⟨⟨Z607,Z3524,Z7139,Z607⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4424,(R Z7839 u128 128),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2188,Z5110,Z2188,Z2188⟩,⟨(R u86 Z2786 86),Z5752,(R u86 Z2786 86),(R u86 Z2786 86)⟩⟩,⟨⟨(R Z718 u70 70),Z3762,(R (R Z7271 u104 104) u128 128),(R Z718 u70 70)⟩,⟨(R u91 Z1426 91),Z4558,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2274,Z5188,Z2274,Z2274⟩,⟨(R u121 Z2938 121),Z6171,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨Z149,Z3202,(R (R Z6889 u70 70) u88 88),Z149⟩,⟨Z883,Z4124,(R (R Z7512 u34 34) u98 98),Z883⟩,⟨Z1615,Z4726,Z1615,Z1615⟩,⟨Z2458,Z5381,Z2458,Z2458⟩⟩,⟨⟨Z501,Z3357,(R (R (R Z6995 u34 34) u70 70) u98 98),Z501⟩,⟨(R (R (R Z1066 u5 5) u22 22) u53 53),Z4270,Z7719,(R (R (R Z1066 u5 5) u22 22) u53 53)⟩,⟨(R u101 Z1901 101),Z5025,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2658,Z5656,Z2658,Z2658⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z3574,Z7181,(R (R Z643 u5 5) u45 45)⟩,⟨Z1348,Z4458,Z1348,Z1348⟩,⟨Z2221,Z5129,Z2221,Z2221⟩,⟨Z2834,Z5783,Z2834,Z2834⟩⟩,⟨⟨Z751,Z3822,(R (R Z7310 u34 34) u98 98),Z751⟩,⟨Z1489,Z4592,Z1489,Z1489⟩,⟨Z2345,Z5224,Z2345,Z2345⟩,⟨(R u57 Z2954 57),(R (R Z6410 u34 34) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u121 (R u91 Z3040 91) 121),(R (R (R Z6540 u34 34) u98 98) u104 104),(R u1 Z10 1)⟩,⟨Z777,Z3876,(R (R (R Z7354 u34 34) u98 98) u104 104),Z777⟩,⟨(R Z1526 u22 22),Z4632,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2392,Z5256,Z2392,Z2392⟩⟩,⟨⟨Z300,(R Z3260 u128 128),(R Z6919 u70 70),Z300⟩,⟨Z929,Z4168,(R Z7597 u104 104),Z929⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4923,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2562 u34 34),Z5523,(R Z2562 u34 34),(R Z2562 u34 34)⟩⟩,⟨⟨(R u91 Z554 91),Z3439,Z7037,(R u91 Z554 91)⟩,⟨Z1158,Z4310,(R (R Z7750 u34 34) u98 98),Z1158⟩,⟨(R u121 Z2096 121),Z5060,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2684,Z5695,Z2684,Z2684⟩⟩,⟨⟨Z677,Z3656,(R Z7219 u104 104),Z677⟩,⟨(R u91 Z1381 91),Z4502,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2242,Z5153,Z2242,Z2242⟩,⟨Z2869,Z5847,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3100 u128 128),Z6750,(R u65 Z32 65)⟩,⟨(R u72 Z805 72),Z4066,(R Z7387 u128 128),(R u72 Z805 72)⟩,⟨Z1545,Z4668,Z1545,Z1545⟩,⟨Z2427,Z5298,Z2427,Z2427⟩⟩,⟨⟨(R u1 Z408 1),Z3278,(R (R Z6945 u70 70) u128 128),(R u1 Z408 1)⟩,⟨Z989,Z4204,(R (R (R Z7646 u34 34) u88 88) u98 98),Z989⟩,⟨Z1818,Z4967,Z1818,Z1818⟩,⟨(R Z2593 u98 98),Z5583,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨Z591,Z3489,(R Z7099 u104 104),Z591⟩,⟨Z1206,Z4400,(R Z7803 u104 104),Z1206⟩,⟨Z2156,Z5081,Z2156,Z2156⟩,⟨(R u101 Z2734 101),Z5732,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z694,Z3724,(R (R Z7248 u34 34) u98 98),Z694⟩,⟨(R u27 Z1398 27),Z4534,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2262,Z5174,Z2262,Z2262⟩,⟨(R u57 Z2923 57),Z5963,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u121 Z3150 121),Z6833,(R u1 Z101 1)⟩,⟨Z822,Z4100,(R (R Z7446 u34 34) u98 98),Z822⟩,⟨(R u91 Z1585 91),Z4702,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2444,Z5357,Z2444,Z2444⟩⟩,⟨⟨Z481,Z3325,(R (R Z6976 u70 70) u88 88),Z481⟩,⟨Z1029,Z4242,(R Z7683 u88 88),Z1029⟩,⟨Z1864,Z4997,Z1864,Z1864⟩,⟨Z2646,Z5610,Z2646,Z2646⟩⟩,⟨⟨Z611,Z3546,(R (R Z7151 u104 104) u128 128),Z611⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4432,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2197,Z5116,Z2197,Z2197⟩,⟨(R u86 Z2794 86),Z5764,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R Z723 u70 70),Z3780,Z7281,(R Z723 u70 70)⟩,⟨(R u91 Z1430 91),Z4568,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2310 101),Z5192,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2942 121),Z6211,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z3206 u128 128),(R (R Z6900 u70 70) u128 128),(R Z164 u8 8)⟩,⟨(R Z906 u22 22),Z4136,(R (R Z7525 u34 34) u98 98),(R Z906 u22 22)⟩,⟨Z1622,Z4904,Z1622,Z1622⟩,⟨Z2474,Z5400,Z2474,Z2474⟩⟩,⟨⟨Z507,Z3375,(R (R (R Z6999 u34 34) u70 70) u98 98),Z507⟩,⟨Z1094,Z4278,(R (R (R Z7733 u34 34) u98 98) u104 104),Z1094⟩,⟨(R u38 (R u37 Z1907 37) 38),Z5030,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2662,Z5667,Z2662,Z2662⟩⟩,⟨⟨Z650,Z3579,Z7186,Z650⟩,⟨Z1354,Z4466,Z1354,Z1354⟩,⟨Z2226,Z5133,Z2226,Z2226⟩,⟨Z2840,Z5789,Z2840,Z2840⟩⟩,⟨⟨Z755,Z3830,Z7325,Z755⟩,⟨Z1496,Z4600,Z1496,Z1496⟩,⟨Z2358,Z5232,Z2358,Z2358⟩,⟨(R u121 Z2974 121),(R Z6445 u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3069,(R (R Z6562 u34 34) u98 98),(R u65 Z20 65)⟩,⟨Z783,Z3881,(R (R Z7358 u34 34) u98 98),Z783⟩,⟨(R u86 Z1531 86),Z4640,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R (R Z2406 u39 39) u45 45),Z5270,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3266,(R Z6923 u70 70),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u27 Z945 27),Z4176,(R (R Z7611 u104 104) u128 128),(R u27 Z945 27)⟩,⟨Z1773,Z4928,Z1773,Z1773⟩,⟨(R Z2566 u34 34),Z5529,(R Z2566 u34 34),(R Z2566 u34 34)⟩⟩,⟨⟨Z560,Z3449,Z7049,Z560⟩,⟨Z1170,Z4374,(R (R (R Z7762 u34 34) u98 98) u128 128),Z1170⟩,⟨(R u121 Z2109 121),Z5066,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2688,Z5703,Z2688,Z2688⟩⟩,⟨⟨Z681,Z3691,(R Z7227 u88 88),Z681⟩,⟨(R u91 Z1385 91),Z4510,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2250,Z5157,Z2250,Z2250⟩,⟨Z2877,Z5851,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3105,Z6759,(R u1 Z37 1)⟩,⟨Z809,Z4074,Z7418,Z809⟩,⟨(R u27 Z1554 27),Z4676,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2431,Z5309,Z2431,Z2431⟩⟩,⟨⟨(R u65 Z441 65),Z3282,(R (R Z6951 u70 70) u104 104),(R u65 Z441 65)⟩,⟨Z1000,Z4212,(R (R Z7652 u88 88) u104 104),Z1000⟩,⟨Z1826,Z4983,Z1826,Z1826⟩,⟨Z2616,Z5591,Z2616,Z2616⟩⟩,⟨⟨Z596,Z3508,(R Z7112 u88 88),Z596⟩,⟨(R (R Z1222 u8 8) u22 22),Z4408,(R (R Z7811 u104 104) u128 128),(R (R Z1222 u8 8) u22 22)⟩,⟨(R Z2165 u98 98),Z5085,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R u101 Z2742 101),Z5736,(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z701,Z3752,(R (R Z7253 u34 34) u98 98),Z701⟩,⟨(R u27 Z1402 27),Z4542,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2266,Z5178,Z2266,Z2266⟩,⟨(R u57 Z2929 57),(R (R (R Z6062 u34 34) u70 70) u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3174,(R (R Z6841 u34 34) u98 98),(R u65 Z117 65)⟩,⟨(R u1 Z836 1),Z4108,(R (R (R Z7452 u34 34) u98 98) u128 128),(R u1 Z836 1)⟩,⟨(R u91 Z1592 91),Z4710,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2448,Z5366,Z2448,Z2448⟩⟩,⟨⟨Z488,Z3335,(R (R (R Z6981 u70 70) u88 88) u128 128),Z488⟩,⟨(R Z1036 u88 88),Z4250,(R (R Z7691 u34 34) u98 98),(R Z1036 u88 88)⟩,⟨(R Z1869 u104 104),Z5008,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2650,Z5634,Z2650,Z2650⟩⟩,⟨⟨Z615,Z3551,(R Z7169 u128 128),Z615⟩,⟨Z1324,Z4442,Z1324,Z1324⟩,⟨Z2205,Z5120,Z2205,Z2205⟩,⟨Z2811,Z5771,Z2811,Z2811⟩⟩,⟨⟨Z731,Z3786,(R Z7295 u88 88),Z731⟩,⟨Z1461,Z4576,Z1461,Z1461⟩,⟨(R u101 Z2317 101),Z5197,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2946,(R Z6262 u104 104),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z3210 u128 128),(R (R Z6905 u70 70) u88 88),(R u72 Z174 72)⟩,⟨Z911,Z4144,(R Z7544 u104 104),Z911⟩,⟨Z1629,Z4909,Z1629,Z1629⟩,⟨(R (R Z2486 u104 104) u128 128),Z5404,(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩⟩,⟨⟨Z511,Z3384,(R (R Z7010 u70 70) u104 104),Z511⟩,⟨(R u86 Z1139 86),Z4286,(R (R Z7737 u34 34) u98 98),(R u86 Z1139 86)⟩,⟨(R u38 (R u37 Z1915 37) 38),Z5037,(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨Z2666,Z5674,Z2666,Z2666⟩⟩,⟨⟨Z663,Z3595,(R (R Z7192 u34 34) u98 98),Z663⟩,⟨Z1358,Z4474,Z1358,Z1358⟩,⟨Z2230,Z5137,Z2230,Z2230⟩,⟨Z2855,Z5800,Z2855,Z2855⟩⟩,⟨⟨Z760,Z3858,(R (R (R Z7333 u34 34) u88 88) u98 98),Z760⟩,⟨Z1501,Z4608,Z1501,Z1501⟩,⟨Z2367,Z5239,Z2367,Z2367⟩,⟨(R u121 Z2978 121),(R (R Z6462 u88 88) u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3074,(R (R Z6628 u104 104) u128 128),(R u65 Z24 65)⟩,⟨Z790,Z3891,Z7366,Z790⟩,⟨(R u86 Z1537 86),Z4650,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2414,Z5289,Z2414,Z2414⟩⟩,⟨⟨Z352,Z3270,(R Z6927 u70 70),Z352⟩,⟨(R u91 Z964 91),Z4184,(R Z7629 u128 128),(R u91 Z964 91)⟩,⟨Z1797,Z4932,Z1797,Z1797⟩,⟨Z2574,Z5568,Z2574,Z2574⟩⟩,⟨⟨Z578,Z3462,(R Z7060 u104 104),Z578⟩,⟨Z1193,Z4382,(R Z7772 u104 104),Z1193⟩,⟨(R Z2138 u34 34),Z5071,(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨Z2693,Z5713,Z2693,Z2693⟩⟩,⟨⟨Z685,Z3707,(R Z7233 u88 88),Z685⟩,⟨(R u91 Z1390 91),Z4518,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2254,Z5163,Z2254,Z2254⟩,⟨(R (R Z2906 u104 104) u128 128),Z5857,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z3132 121),Z6773,(R u1 Z43 1)⟩,⟨(R u72 Z814 72),Z4082,(R (R (R Z7424 u34 34) u88 88) u98 98),(R u72 Z814 72)⟩,⟨(R u27 Z1564 27),Z4684,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2435,Z5333,Z2435,Z2435⟩⟩,⟨⟨Z459,Z3288,(R (R Z6963 u70 70) u104 104),Z459⟩,⟨Z1008,Z4222,(R (R Z7661 u88 88) u104 104),Z1008⟩,⟨Z1836,Z4987,Z1836,Z1836⟩,⟨Z2626,Z5595,Z2626,Z2626⟩⟩,⟨⟨Z603,Z3517,(R (R Z7131 u34 34) u98 98),Z603⟩,⟨(R Z1226 u8 8),Z4416,(R Z7822 u128 128),(R Z1226 u8 8)⟩,⟨(R Z2169 u98 98),Z5104,(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R (R Z2775 u22 22) u53 53),Z5748,(R (R Z2775 u22 22) u53 53),(R (R Z2775 u22 22) u53 53)⟩⟩,⟨⟨Z709,Z3756,(R Z7265 u104 104),Z709⟩,⟨(R u91 Z1422 91),Z4550,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2270,Z5183,Z2270,Z2270⟩,⟨(R u121 Z2933 121),(R (R Z6100 u70 70) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3192,Z6852,(R u65 Z127 65)⟩,⟨(R u65 Z866 65),Z4116,(R Z7485 u128 128),(R u65 Z866 65)⟩,⟨Z1603,Z4718,Z1603,Z1603⟩,⟨Z2453,Z5376,Z2453,Z2453⟩⟩,⟨⟨Z495,Z3351,(R (R Z6991 u70 70) u128 128),Z495⟩,⟨(R Z1041 u88 88),Z4262,(R (R Z7695 u34 34) u98 98),(R Z1041 u88 88)⟩,⟨(R u101 Z1896 101),Z5018,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2654,Z5649,Z2654,Z2654⟩⟩,⟨⟨Z621,Z3568,(R Z7176 u88 88),Z621⟩,⟨Z1331,Z4450,Z1331,Z1331⟩,⟨Z2214,Z5124,Z2214,Z2214⟩,⟨(R (R Z2827 u39 39) u53 53),Z5776,(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z739,Z3799,Z7302,Z739⟩,⟨Z1470,Z4584,Z1470,Z1470⟩,⟨Z2329,Z5204,Z2329,Z2329⟩,⟨(R u57 Z2950 57),(R (R Z6362 u34 34) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3233,(R (R Z6909 u70 70) u104 104),(R u72 Z185 72)⟩,⟨Z918,Z4152,(R (R Z7577 u88 88) u128 128),Z918⟩,⟨Z1635,Z4914,Z1635,Z1635⟩,⟨(R u57 Z2503 57),Z5409,(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨(R u27 Z529 27),Z3415,(R Z7016 u70 70),(R u27 Z529 27)⟩,⟨(R u86 (R Z1146 u70 70) 86),Z4294,(R (R (R Z7742 u34 34) u98 98) u104 104),(R u86 (R Z1146 u70 70) 86)⟩,⟨(R u101 Z1998 101),Z5041,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2675,Z5684,Z2675,Z2675⟩⟩,⟨⟨Z669,Z3614,Z7200,Z669⟩,⟨(R u27 Z1369 27),Z4484,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2234,Z5141,Z2234,Z2234⟩,⟨Z2861,Z5816,Z2861,Z2861⟩⟩,⟨⟨Z768,Z3862,(R Z7338 u88 88),Z768⟩,⟨Z1507,Z4616,Z1507,Z1507⟩,⟨(R Z2376 u102 102),Z5244,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z2982 121),(R (R Z6496 u34 34) u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 (R u27 Z3015 27) 57),(R (R (R Z6537 u34 34) u98 98) u104 104),(R u1 Z5 1)⟩,⟨Z774,Z3873,Z7349,Z774⟩,⟨Z1519,Z4626,Z1519,Z1519⟩,⟨Z2382,Z5252,Z2382,Z2382⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3257,(R Z6915 u70 70),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u86 Z926 86),Z4162,(R (R Z7593 u34 34) u98 98),(R u86 Z926 86)⟩,⟨(R (R Z1656 u88 88) u128 128),Z4919,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨Z2537,Z5509,Z2537,Z2537⟩⟩,⟨⟨(R u91 Z546 91),Z3434,(R (R Z7026 u70 70) u128 128),(R u91 Z546 91)⟩,⟨Z1151,Z4304,(R (R (R (R Z7747 u34 34) u98 98) u104 104) u128 128),Z1151⟩,⟨Z2064,Z5054,Z2064,Z2064⟩,⟨Z2681,Z5691,Z2681,Z2681⟩⟩,⟨⟨Z674,Z3642,Z7210,Z674⟩,⟨(R u91 Z1378 91),Z4496,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2239,Z5147,Z2239,Z2239⟩,⟨Z2866,Z5839,Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3094,(R Z6727 u70 70),(R u65 Z29 65)⟩,⟨(R Z802 u8 8),Z4056,(R Z7382 u128 128),(R Z802 u8 8)⟩,⟨Z1542,Z4662,Z1542,Z1542⟩,⟨Z2421,Z5295,Z2421,Z2421⟩⟩,⟨⟨(R (R (R u72 (R Z403 u70 70) 72) u88 88) u104 104),Z3275,(R (R (R Z6936 u34 34) u70 70) u98 98),(R (R (R u72 (R Z403 u70 70) 72) u88 88) u104 104)⟩,⟨(R u91 Z980 91),Z4198,(R (R (R Z7643 u34 34) u88 88) u98 98),(R u91 Z980 91)⟩,⟨Z1814,Z4945,Z1814,Z1814⟩,⟨Z2589,Z5578,Z2589,Z2589⟩⟩,⟨⟨Z588,Z3472,(R Z7081 u128 128),Z588⟩,⟨(R Z1198 u88 88),Z4394,(R Z7798 u104 104),(R Z1198 u88 88)⟩,⟨Z2144,Z5077,Z2144,Z2144⟩,⟨Z2699,Z5723,Z2699,Z2699⟩⟩,⟨⟨Z690,Z3719,Z7242,Z690⟩,⟨(R u27 Z1395 27),Z4528,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2259,Z5171,Z2259,Z2259⟩,⟨(R u57 Z2916 57),Z5870,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u121 Z3143 121),Z6814,(R u1 Z92 1)⟩,⟨Z819,Z4094,Z7439,Z819⟩,⟨(R u27 Z1572 27),Z4696,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2441,Z5353,Z2441,Z2441⟩⟩,⟨⟨Z475,Z3320,(R (R Z6973 u70 70) u88 88),Z475⟩,⟨Z1018,Z4236,(R Z7673 u88 88),Z1018⟩,⟨Z1852,Z4994,Z1852,Z1852⟩,⟨Z2642,Z5601,Z2642,Z2642⟩⟩,⟨⟨Z608,Z3525,Z7141,Z608⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4426,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2193,Z5112,Z2193,Z2193⟩,⟨(R u86 Z2788 86),Z5757,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R Z719 u70 70),Z3763,Z7272,(R Z719 u70 70)⟩,⟨(R u91 Z1427 91),Z4562,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2275,Z5189,Z2275,Z2275⟩,⟨(R u121 Z2939 121),(R Z6187 u88 88),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨Z161,Z3203,(R (R (R Z6891 u34 34) u70 70) u98 98),Z161⟩,⟨Z898,Z4126,Z7516,Z898⟩,⟨Z1616,Z4728,Z1616,Z1616⟩,⟨Z2462,Z5383,Z2462,Z2462⟩⟩,⟨⟨Z504,Z3359,(R (R (R Z6996 u34 34) u70 70) u98 98),Z504⟩,⟨(R (R (R Z1067 u5 5) u22 22) u53 53),Z4272,(R Z7722 u128 128),(R (R (R Z1067 u5 5) u22 22) u53 53)⟩,⟨(R u101 Z1902 101),Z5026,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2659,Z5659,Z2659,Z2659⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z3575,Z7182,(R (R Z644 u5 5) u45 45)⟩,⟨Z1350,Z4460,Z1350,Z1350⟩,⟨Z2222,Z5130,Z2222,Z2222⟩,⟨Z2836,Z5785,Z2836,Z2836⟩⟩,⟨⟨Z752,Z3823,(R Z7312 u104 104),Z752⟩,⟨Z1493,Z4594,Z1493,Z1493⟩,⟨(R u38 Z2346 38),Z5227,(R u38 Z2346 38),(R u38 Z2346 38)⟩,⟨(R u57 Z2955 57),(R (R Z6412 u34 34) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 (R u91 Z3041 91) 121),(R (R Z6554 u34 34) u98 98),(R u1 Z15 1)⟩,⟨Z778,Z3877,(R (R Z7355 u34 34) u98 98),Z778⟩,⟨Z1527,Z4634,Z1527,Z1527⟩,⟨Z2401,Z5261,Z2401,Z2401⟩⟩,⟨⟨Z317,(R Z3262 u128 128),(R (R Z6920 u70 70) u88 88),Z317⟩,⟨Z933,Z4170,Z7599,Z933⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4924,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2563,Z5525,Z2563,Z2563⟩⟩,⟨⟨(R u91 Z555 91),Z3441,Z7038,(R u91 Z555 91)⟩,⟨Z1160,Z4312,(R (R (R Z7753 u34 34) u98 98) u128 128),Z1160⟩,⟨(R u121 Z2100 121),Z5061,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2685,Z5696,Z2685,Z2685⟩⟩,⟨⟨Z678,Z3658,Z7221,Z678⟩,⟨(R u91 Z1382 91),Z4504,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2243,Z5154,Z2243,Z2243⟩,⟨Z2874,Z5848,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3101 u128 128),(R (R Z6754 u34 34) u98 98),(R u65 Z33 65)⟩,⟨Z806,Z4068,(R Z7394 u128 128),Z806⟩,⟨(R u86 Z1546 86),Z4670,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2428,Z5300,Z2428,Z2428⟩⟩,⟨⟨(R u1 Z411 1),Z3279,(R (R Z6947 u70 70) u88 88),(R u1 Z411 1)⟩,⟨Z993,Z4206,(R (R (R Z7648 u34 34) u88 88) u98 98),Z993⟩,⟨Z1823,Z4977,Z1823,Z1823⟩,⟨Z2594,Z5588,Z2594,Z2594⟩⟩,⟨⟨Z592,Z3491,(R Z7107 u88 88),Z592⟩,⟨Z1208,Z4402,(R Z7804 u104 104),Z1208⟩,⟨Z2159,Z5082,Z2159,Z2159⟩,⟨(R u101 Z2736 101),Z5733,(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨Z695,Z3727,(R (R (R Z7249 u34 34) u98 98) u104 104),Z695⟩,⟨(R u27 Z1399 27),Z4536,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2263,Z5175,Z2263,Z2263⟩,⟨(R u57 Z2924 57),(R (R Z5989 u34 34) u98 98),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3155,Z6835,(R u1 Z103 1)⟩,⟨(R u72 Z823 72),Z4102,(R (R Z7447 u34 34) u98 98),(R u72 Z823 72)⟩,⟨(R u91 Z1586 91),Z4704,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2445,Z5358,Z2445,Z2445⟩⟩,⟨⟨Z482,Z3326,(R (R Z6977 u70 70) u88 88),Z482⟩,⟨Z1030,Z4244,(R (R Z7688 u34 34) u98 98),Z1030⟩,⟨(R (R Z1865 u98 98) u104 104),Z4999,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2647,Z5613,Z2647,Z2647⟩⟩,⟨⟨Z612,Z3547,(R Z7157 u128 128),Z612⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4434,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2198,Z5117,Z2198,Z2198⟩,⟨(R u86 Z2797 86),Z5765,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z724,Z3782,(R Z7282 u128 128),Z724⟩,⟨Z1446,Z4570,Z1446,Z1446⟩,⟨(R u101 Z2311 101),Z5194,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2943 121),Z6219,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z3207 u128 128),(R Z6901 u70 70),(R Z166 u8 8)⟩,⟨(R Z908 u22 22),Z4138,(R (R Z7527 u34 34) u98 98),(R Z908 u22 22)⟩,⟨Z1626,Z4905,Z1626,Z1626⟩,⟨(R (R Z2482 u104 104) u128 128),Z5401,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨Z508,Z3376,(R (R (R (R Z7000 u34 34) u70 70) u98 98) u128 128),Z508⟩,⟨(R u86 Z1126 86),Z4280,(R (R Z7734 u34 34) u98 98),(R u86 Z1126 86)⟩,⟨(R u38 (R u37 Z1908 37) 38),Z5033,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2663,Z5669,Z2663,Z2663⟩⟩,⟨⟨Z651,Z3589,(R Z7187 u128 128),Z651⟩,⟨Z1355,Z4468,Z1355,Z1355⟩,⟨Z2227,Z5134,Z2227,Z2227⟩,⟨Z2841,Z5793,Z2841,Z2841⟩⟩,⟨⟨Z757,Z3833,Z7326,Z757⟩,⟨Z1498,Z4602,Z1498,Z1498⟩,⟨Z2359,Z5235,Z2359,Z2359⟩,⟨(R u121 Z2975 121),(R Z6452 u88 88),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3070,(R (R Z6564 u34 34) u98 98),(R u65 Z21 65)⟩,⟨Z784,Z3882,(R (R (R Z7361 u34 34) u98 98) u128 128),Z784⟩,⟨Z1533,Z4642,Z1533,Z1533⟩,⟨(R Z2407 u39 39),Z5276,(R Z2407 u39 39),(R Z2407 u39 39)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3267,(R (R Z6924 u70 70) u104 104),(R (R Z326 u5 5) u39 39)⟩,⟨(R u27 Z951 27),Z4178,(R Z7617 u128 128),(R u27 Z951 27)⟩,⟨(R (R Z1786 u33 33) u39 39),Z4929,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R Z2567 u34 34),Z5538,(R Z2567 u34 34),(R Z2567 u34 34)⟩⟩,⟨⟨Z565,Z3454,Z7051,Z565⟩,⟨Z1186,Z4376,(R (R Z7764 u34 34) u98 98),Z1186⟩,⟨Z2112,Z5067,Z2112,Z2112⟩,⟨Z2690,Z5705,Z2690,Z2690⟩⟩,⟨⟨Z682,Z3692,(R (R (R Z7228 u34 34) u88 88) u98 98),Z682⟩,⟨(R u91 Z1387 91),Z4512,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2251,Z5158,Z2251,Z2251⟩,⟨Z2878,Z5852,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z3106 57),Z6760,(R u1 Z38 1)⟩,⟨(R u72 Z811 72),Z4076,Z7421,(R u72 Z811 72)⟩,⟨(R u27 Z1558 27),Z4678,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2432,Z5310,Z2432,Z2432⟩⟩,⟨⟨(R u65 Z443 65),Z3283,(R Z6953 u70 70),(R u65 Z443 65)⟩,⟨Z1001,Z4214,(R Z7654 u88 88),Z1001⟩,⟨Z1827,Z4984,Z1827,Z1827⟩,⟨Z2618,Z5592,Z2618,Z2618⟩⟩,⟨⟨Z598,Z3510,(R (R Z7117 u88 88) u128 128),Z598⟩,⟨(R Z1223 u22 22),Z4410,(R (R Z7814 u104 104) u128 128),(R Z1223 u22 22)⟩,⟨Z2166,Z5086,Z2166,Z2166⟩,⟨(R u101 Z2745 101),Z5737,(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z703,Z3753,(R (R Z7255 u34 34) u98 98),Z703⟩,⟨(R u27 Z1403 27),Z4544,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2267,Z5179,Z2267,Z2267⟩,⟨(R u121 Z2930 121),(R (R (R Z6063 u34 34) u70 70) u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3180,(R (R Z6842 u34 34) u98 98),(R u65 Z118 65)⟩,⟨Z852,Z4110,Z7457,Z852⟩,⟨(R u91 Z1596 91),Z4712,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2449,Z5369,Z2449,Z2449⟩⟩,⟨⟨Z489,Z3337,(R (R (R Z6982 u34 34) u70 70) u98 98),Z489⟩,⟨(R Z1037 u88 88),Z4252,(R (R Z7692 u34 34) u98 98),(R Z1037 u88 88)⟩,⟨(R (R Z1870 u98 98) u104 104),Z5010,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2651,Z5636,Z2651,Z2651⟩⟩,⟨⟨Z616,Z3563,Z7173,Z616⟩,⟨Z1328,Z4444,Z1328,Z1328⟩,⟨Z2207,Z5121,Z2207,Z2207⟩,⟨Z2813,Z5773,Z2813,Z2813⟩⟩,⟨⟨Z733,Z3787,Z7296,Z733⟩,⟨Z1467,Z4578,Z1467,Z1467⟩,⟨(R u101 Z2320 101),Z5201,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2947 57),Z6276,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3211,(R Z6906 u70 70),(R u72 Z179 72)⟩,⟨Z913,Z4146,Z7553,Z913⟩,⟨Z1630,Z4910,Z1630,Z1630⟩,⟨(R (R Z2487 u104 104) u128 128),Z5405,(R (R Z2487 u104 104) u128 128),(R (R Z2487 u104 104) u128 128)⟩⟩,⟨⟨Z512,Z3385,(R (R Z7011 u70 70) u104 104),Z512⟩,⟨(R (R u86 (R Z1142 u70 70) 86) u88 88),Z4288,(R (R Z7739 u34 34) u98 98),(R (R u86 (R Z1142 u70 70) 86) u88 88)⟩,⟨(R u101 Z1995 101),Z5038,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2667,Z5675,Z2667,Z2667⟩⟩,⟨⟨Z665,Z3598,(R Z7194 u104 104),Z665⟩,⟨(R u27 Z1363 27),Z4476,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2231,Z5138,Z2231,Z2231⟩,⟨Z2856,Z5811,Z2856,Z2856⟩⟩,⟨⟨Z761,Z3859,(R (R Z7335 u88 88) u104 104),Z761⟩,⟨Z1503,Z4610,Z1503,Z1503⟩,⟨Z2368,Z5240,Z2368,Z2368⟩,⟨(R u121 Z2979 121),(R (R Z6489 u88 88) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3075,(R Z6715 u70 70),(R u65 Z25 65)⟩,⟨Z793,Z3892,(R Z7371 u104 104),Z793⟩,⟨Z1538,Z4652,Z1538,Z1538⟩,⟨Z2415,Z5290,Z2415,Z2415⟩⟩,⟨⟨(R u72 Z384 72),Z3271,(R Z6928 u70 70),(R u72 Z384 72)⟩,⟨(R u91 Z967 91),Z4186,(R (R (R Z7633 u34 34) u88 88) u98 98),(R u91 Z967 91)⟩,⟨Z1799,Z4934,Z1799,Z1799⟩,⟨Z2578,Z5569,Z2578,Z2578⟩⟩,⟨⟨Z580,Z3463,Z7061,Z580⟩,⟨Z1194,Z4386,Z7777,Z1194⟩,⟨(R Z2139 u34 34),Z5072,(R Z2139 u34 34),(R Z2139 u34 34)⟩,⟨Z2694,Z5716,Z2694,Z2694⟩⟩,⟨⟨Z686,Z3708,(R Z7234 u88 88),Z686⟩,⟨(R u91 Z1391 91),Z4520,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2255,Z5165,Z2255,Z2255⟩,⟨(R (R (R Z2909 u88 88) u104 104) u128 128),Z5860,(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z3136 121),Z6775,(R u65 Z63 65)⟩,⟨Z815,Z4084,(R Z7428 u88 88),Z815⟩,⟨(R u27 Z1565 27),Z4686,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2436,Z5337,Z2436,Z2436⟩⟩,⟨⟨Z462,Z3289,(R Z6966 u70 70),Z462⟩,⟨Z1010,Z4226,(R (R Z7662 u88 88) u104 104),Z1010⟩,⟨Z1837,Z4989,Z1837,Z1837⟩,⟨Z2627,Z5596,Z2627,Z2627⟩⟩,⟨⟨Z604,Z3519,(R (R Z7133 u34 34) u98 98),Z604⟩,⟨(R (R Z1227 u8 8) u22 22),Z4418,(R Z7826 u128 128),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2170,Z5106,Z2170,Z2170⟩,⟨Z2780,Z5749,Z2780,Z2780⟩⟩,⟨⟨Z710,Z3757,(R Z7266 u104 104),Z710⟩,⟨(R u91 Z1423 91),Z4552,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2271,Z5184,Z2271,Z2271⟩,⟨(R u121 Z2934 121),(R (R Z6132 u34 34) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3193,Z6865,(R u65 Z129 65)⟩,⟨(R u65 Z868 65),Z4118,(R (R Z7491 u34 34) u98 98),(R u65 Z868 65)⟩,⟨Z1606,Z4720,Z1606,Z1606⟩,⟨Z2454,Z5377,Z2454,Z2454⟩⟩,⟨⟨Z497,Z3352,(R (R (R Z6992 u34 34) u70 70) u98 98),Z497⟩,⟨Z1042,Z4264,(R (R (R Z7696 u34 34) u98 98) u128 128),Z1042⟩,⟨(R u101 Z1897 101),Z5020,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2655,Z5650,Z2655,Z2655⟩⟩,⟨⟨Z630,Z3569,Z7177,Z630⟩,⟨Z1332,Z4452,Z1332,Z1332⟩,⟨Z2217,Z5125,Z2217,Z2217⟩,⟨(R (R Z2829 u39 39) u53 53),Z5778,(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z745,Z3811,Z7303,Z745⟩,⟨Z1481,Z4586,Z1481,Z1481⟩,⟨Z2341,Z5205,Z2341,Z2341⟩,⟨(R u57 Z2951 57),(R (R Z6364 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3234,(R Z6910 u70 70),(R u72 Z186 72)⟩,⟨(R u86 Z920 86),Z4154,(R (R Z7588 u34 34) u98 98),(R u86 Z920 86)⟩,⟨Z1644,Z4915,Z1644,Z1644⟩,⟨(R u121 Z2516 121),Z5412,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u27 Z531 27),Z3417,(R Z7017 u70 70),(R u27 Z531 27)⟩,⟨(R (R u86 (R Z1147 u70 70) 86) u88 88),Z4296,(R (R (R Z7743 u34 34) u98 98) u104 104),(R (R u86 (R Z1147 u70 70) 86) u88 88)⟩,⟨(R u101 Z1999 101),Z5042,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2677,Z5687,Z2677,Z2677⟩⟩,⟨⟨Z670,Z3615,(R Z7201 u128 128),Z670⟩,⟨(R u27 Z1372 27),Z4486,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2235,Z5142,Z2235,Z2235⟩,⟨Z2862,Z5819,Z2862,Z2862⟩⟩,⟨⟨Z770,Z3863,(R Z7340 u88 88),Z770⟩,⟨Z1510,Z4618,Z1510,Z1510⟩,⟨(R Z2377 u102 102),Z5245,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z2998,Z6516,Z2998,Z2998⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 (R u91 Z3029 91) 121),(R (R (R Z6538 u34 34) u98 98) u104 104),(R u1 Z6 1)⟩,⟨Z775,Z3874,Z7351,Z775⟩,⟨(R Z1521 u22 22),Z4628,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2388,Z5253,Z2388,Z2388⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),(R Z3258 u128 128),(R (R Z6916 u70 70) u128 128),(R u101 (R u65 Z239 65) 101)⟩,⟨(R u86 Z927 86),Z4164,(R (R Z7595 u34 34) u98 98),(R u86 Z927 86)⟩,⟨(R (R Z1657 u88 88) u128 128),Z4920,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨Z2541,Z5514,Z2541,Z2541⟩⟩,⟨⟨(R u91 Z548 91),Z3436,(R Z7027 u70 70),(R u91 Z548 91)⟩,⟨Z1152,Z4306,(R (R Z7748 u34 34) u98 98),Z1152⟩,⟨(R u57 Z2067 57),Z5057,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2682,Z5692,Z2682,Z2682⟩⟩,⟨⟨Z675,Z3645,Z7211,Z675⟩,⟨(R u91 Z1379 91),Z4498,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2240,Z5150,Z2240,Z2240⟩,⟨Z2867,Z5841,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3098,Z6731,(R u65 Z30 65)⟩,⟨(R Z803 u8 8),Z4058,Z7383,(R Z803 u8 8)⟩,⟨(R u86 Z1543 86),Z4664,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨Z2424,Z5296,Z2424,Z2424⟩⟩,⟨⟨(R (R (R u72 (R Z405 u70 70) 72) u88 88) u104 104),Z3276,(R Z6940 u70 70),(R (R (R u72 (R Z405 u70 70) 72) u88 88) u104 104)⟩,⟨(R u91 Z982 91),Z4200,(R (R (R (R Z7644 u34 34) u88 88) u98 98) u104 104),(R u91 Z982 91)⟩,⟨Z1815,Z4947,Z1815,Z1815⟩,⟨(R Z2590 u98 98),Z5579,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨Z589,Z3475,(R (R Z7085 u34 34) u98 98),Z589⟩,⟨(R Z1199 u88 88),Z4396,(R Z7799 u104 104),(R Z1199 u88 88)⟩,⟨Z2150,Z5078,Z2150,Z2150⟩,⟨(R u101 Z2729 101),Z5724,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z691,Z3721,Z7244,Z691⟩,⟨(R u27 Z1396 27),Z4530,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2260,Z5172,Z2260,Z2260⟩,⟨(R u57 Z2917 57),Z5871,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u121 Z3144 121),(R (R (R Z6819 u34 34) u88 88) u98 98),(R u1 Z99 1)⟩,⟨(R u72 Z820 72),Z4096,(R Z7443 u128 128),(R u72 Z820 72)⟩,⟨(R u91 Z1580 91),Z4698,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2442,Z5355,Z2442,Z2442⟩⟩,⟨⟨Z478,Z3321,(R (R (R Z6974 u70 70) u88 88) u104 104),Z478⟩,⟨Z1019,Z4238,(R Z7674 u88 88),Z1019⟩,⟨Z1853,Z4995,Z1853,Z1853⟩,⟨Z2644,Z5604,Z2644,Z2644⟩⟩,⟨⟨Z609,Z3536,(R Z7145 u104 104),Z609⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4428,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2194,Z5113,Z2194,Z2194⟩,⟨Z2790,Z5760,Z2790,Z2790⟩⟩,⟨⟨(R Z721 u70 70),Z3775,Z7278,(R Z721 u70 70)⟩,⟨(R u91 Z1428 91),Z4564,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2304 101),Z5190,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2940 121),Z6191,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3204,(R Z6892 u70 70),(R Z162 u8 8)⟩,⟨(R Z904 u22 22),Z4128,(R (R Z7522 u34 34) u98 98),(R Z904 u22 22)⟩,⟨Z1620,Z4730,Z1620,Z1620⟩,⟨Z2465,Z5388,Z2465,Z2465⟩⟩,⟨⟨Z505,Z3372,(R (R (R Z6997 u34 34) u70 70) u98 98),Z505⟩,⟨(R (R Z1068 u5 5) u53 53),Z4274,(R Z7726 u128 128),(R (R Z1068 u5 5) u53 53)⟩,⟨(R u101 Z1903 101),Z5027,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2660,Z5665,Z2660,Z2660⟩⟩,⟨⟨Z647,Z3577,Z7183,Z647⟩,⟨Z1352,Z4462,Z1352,Z1352⟩,⟨Z2223,Z5131,Z2223,Z2223⟩,⟨Z2837,Z5787,Z2837,Z2837⟩⟩,⟨⟨Z753,Z3824,(R (R Z7322 u34 34) u98 98),Z753⟩,⟨Z1494,Z4596,Z1494,Z1494⟩,⟨Z2348,Z5228,Z2348,Z2348⟩,⟨(R u57 Z2956 57),(R Z6418 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3052,(R (R Z6555 u34 34) u98 98),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z780,Z3879,(R (R Z7356 u34 34) u98 98),Z780⟩,⟨(R u86 Z1528 86),Z4636,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R (R Z2403 u39 39) u45 45),Z5264,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3263,(R Z6921 u70 70),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z936,Z4172,(R Z7607 u104 104),Z936⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4925,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2564 u34 34),Z5526,(R Z2564 u34 34),(R Z2564 u34 34)⟩⟩,⟨⟨(R u91 Z557 91),Z3443,(R (R Z7043 u34 34) u98 98),(R u91 Z557 91)⟩,⟨Z1164,Z4370,(R (R Z7755 u34 34) u98 98),Z1164⟩,⟨(R u121 Z2102 121),Z5064,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2686,Z5699,Z2686,Z2686⟩⟩,⟨⟨Z679,Z3689,Z7223,Z679⟩,⟨(R u91 Z1383 91),Z4506,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2244,Z5155,Z2244,Z2244⟩,⟨Z2875,Z5849,Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3102,(R Z6756 u104 104),(R u65 Z34 65)⟩,⟨Z807,Z4070,Z7405,Z807⟩,⟨Z1549,Z4672,Z1549,Z1549⟩,⟨Z2429,Z5304,Z2429,Z2429⟩⟩,⟨⟨(R u65 Z434 65),Z3280,(R Z6948 u70 70),(R u65 Z434 65)⟩,⟨Z995,Z4208,(R (R (R Z7650 u34 34) u88 88) u98 98),Z995⟩,⟨Z1824,Z4979,Z1824,Z1824⟩,⟨Z2600,Z5589,Z2600,Z2600⟩⟩,⟨⟨Z593,Z3493,(R (R (R Z7108 u34 34) u88 88) u98 98),Z593⟩,⟨Z1210,Z4404,(R (R Z7807 u104 104) u128 128),Z1210⟩,⟨Z2162,Z5083,Z2162,Z2162⟩,⟨(R u101 Z2738 101),Z5734,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z697,Z3729,(R (R Z7251 u34 34) u98 98),Z697⟩,⟨(R u27 Z1400 27),Z4538,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2264,Z5176,Z2264,Z2264⟩,⟨(R u57 Z2925 57),(R (R Z6056 u70 70) u88 88),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3158,(R (R Z6839 u34 34) u98 98),(R u65 Z115 65)⟩,⟨Z826,Z4104,(R (R Z7448 u34 34) u98 98),Z826⟩,⟨(R u91 Z1590 91),Z4706,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2446,Z5360,Z2446,Z2446⟩⟩,⟨⟨Z484,Z3331,(R (R Z6978 u70 70) u88 88),Z484⟩,⟨Z1031,Z4246,(R (R (R Z7689 u34 34) u98 98) u104 104),Z1031⟩,⟨(R (R Z1866 u98 98) u104 104),Z5000,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2648,Z5615,Z2648,Z2648⟩⟩,⟨⟨Z613,Z3548,(R Z7162 u128 128),Z613⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4436,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2201,Z5118,Z2201,Z2201⟩,⟨(R Z2800 u102 102),Z5767,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z726,Z3783,Z7283,Z726⟩,⟨Z1447,Z4572,Z1447,Z1447⟩,⟨(R u101 Z2313 101),Z5195,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2944 121),(R Z6246 u88 88),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z3208 u128 128),(R Z6902 u70 70),(R Z167 u8 8)⟩,⟨(R Z909 u22 22),Z4140,(R (R Z7529 u34 34) u98 98),(R Z909 u22 22)⟩,⟨Z1627,Z4907,Z1627,Z1627⟩,⟨(R Z2484 u128 128),Z5402,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z509,Z3378,(R Z7003 u70 70),Z509⟩,⟨(R u86 Z1128 86),Z4282,(R (R Z7735 u34 34) u98 98),(R u86 Z1128 86)⟩,⟨(R u38 (R u37 Z1909 37) 38),Z5034,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨Z2664,Z5670,Z2664,Z2664⟩⟩,⟨⟨Z654,Z3591,(R Z7190 u88 88),Z654⟩,⟨Z1356,Z4470,Z1356,Z1356⟩,⟨Z2228,Z5135,Z2228,Z2228⟩,⟨Z2850,Z5798,Z2850,Z2850⟩⟩,⟨⟨Z758,Z3835,(R Z7331 u128 128),Z758⟩,⟨Z1499,Z4604,Z1499,Z1499⟩,⟨Z2361,Z5237,Z2361,Z2361⟩,⟨(R u121 Z2976 121),(R (R (R Z6454 u34 34) u88 88) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3071,(R Z6610 u104 104),(R u65 Z22 65)⟩,⟨Z787,Z3887,(R Z7362 u104 104),Z787⟩,⟨(R u86 Z1534 86),Z4644,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2409,Z5278,Z2409,Z2409⟩⟩,⟨⟨(R u72 Z334 72),Z3268,(R Z6925 u70 70),(R u72 Z334 72)⟩,⟨(R u27 Z954 27),Z4180,Z7618,(R u27 Z954 27)⟩,⟨(R (R Z1787 u33 33) u39 39),Z4930,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2568,Z5550,Z2568,Z2568⟩⟩,⟨⟨Z566,Z3456,(R Z7052 u128 128),Z566⟩,⟨Z1188,Z4378,(R (R (R Z7765 u34 34) u98 98) u128 128),Z1188⟩,⟨Z2117,Z5068,Z2117,Z2117⟩,⟨Z2691,Z5708,Z2691,Z2691⟩⟩,⟨⟨Z683,Z3694,(R (R Z7230 u88 88) u104 104),Z683⟩,⟨(R u91 Z1388 91),Z4514,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2252,Z5159,Z2252,Z2252⟩,⟨Z2879,Z5853,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u57 Z3112 57),Z6764,(R u1 Z40 1)⟩,⟨(R u72 Z812 72),Z4078,(R Z7422 u128 128),(R u72 Z812 72)⟩,⟨(R u27 Z1559 27),Z4680,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2433,Z5327,Z2433,Z2433⟩⟩,⟨⟨(R u65 Z450 65),Z3284,(R (R Z6959 u70 70) u88 88),(R u65 Z450 65)⟩,⟨Z1002,Z4218,(R Z7656 u88 88),Z1002⟩,⟨Z1828,Z4985,Z1828,Z1828⟩,⟨Z2621,Z5593,Z2621,Z2621⟩⟩,⟨⟨Z600,Z3512,(R Z7127 u128 128),Z600⟩,⟨(R (R Z1224 u8 8) u22 22),Z4412,Z7818,(R (R Z1224 u8 8) u22 22)⟩,⟨(R Z2167 u98 98),Z5102,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u101 Z2746 101),Z5739,(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z704,Z3754,(R (R (R Z7256 u34 34) u98 98) u128 128),Z704⟩,⟨(R u27 Z1404 27),Z4546,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2268,Z5180,Z2268,Z2268⟩,⟨(R u121 Z2931 121),(R (R (R Z6064 u34 34) u70 70) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3181,(R (R Z6844 u34 34) u98 98),(R u65 Z125 65)⟩,⟨(R u65 Z859 65),Z4112,(R Z7473 u128 128),(R u65 Z859 65)⟩,⟨(R u91 Z1597 91),Z4714,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2451,Z5372,Z2451,Z2451⟩⟩,⟨⟨Z491,Z3339,(R Z6985 u70 70),Z491⟩,⟨(R Z1038 u88 88),Z4258,(R (R Z7693 u34 34) u98 98),(R Z1038 u88 88)⟩,⟨(R u101 Z1894 101),Z5013,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2652,Z5644,Z2652,Z2652⟩⟩,⟨⟨Z617,Z3564,Z7174,Z617⟩,⟨Z1329,Z4446,Z1329,Z1329⟩,⟨Z2209,Z5122,Z2209,Z2209⟩,⟨Z2815,Z5774,Z2815,Z2815⟩⟩,⟨⟨Z734,Z3789,(R (R Z7297 u34 34) u98 98),Z734⟩,⟨Z1468,Z4580,Z1468,Z1468⟩,⟨(R u101 Z2322 101),Z5202,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2948 57),Z6280,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3219,(R (R (R Z6907 u34 34) u70 70) u98 98),(R u72 Z180 72)⟩,⟨(R u86 Z914 86),Z4148,(R (R (R Z7568 u34 34) u88 88) u98 98),(R u86 Z914 86)⟩,⟨Z1631,Z4912,Z1631,Z1631⟩,⟨Z2488,Z5406,Z2488,Z2488⟩⟩,⟨⟨(R u27 Z518 27),Z3388,(R (R Z7012 u70 70) u104 104),(R u27 Z518 27)⟩,⟨(R (R u86 (R Z1144 u70 70) 86) u88 88),Z4290,(R (R (R Z7740 u34 34) u98 98) u128 128),(R (R u86 (R Z1144 u70 70) 86) u88 88)⟩,⟨(R u101 Z1996 101),Z5039,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2672,Z5680,Z2672,Z2672⟩⟩,⟨⟨Z666,Z3603,Z7196,Z666⟩,⟨(R u27 Z1364 27),Z4478,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2232,Z5139,Z2232,Z2232⟩,⟨Z2858,Z5812,Z2858,Z2858⟩⟩,⟨⟨Z764,Z3860,(R Z7336 u88 88),Z764⟩,⟨Z1504,Z4612,Z1504,Z1504⟩,⟨Z2371,Z5241,Z2371,Z2371⟩,⟨(R u121 Z2980 121),(R (R Z6491 u88 88) u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3076,(R (R Z6719 u70 70) u88 88),(R u65 Z26 65)⟩,⟨Z796,Z4050,(R (R Z7376 u104 104) u128 128),Z796⟩,⟨Z1539,Z4656,Z1539,Z1539⟩,⟨Z2416,Z5292,Z2416,Z2416⟩⟩,⟨⟨(R (R u72 (R Z400 u70 70) 72) u88 88),Z3272,(R (R Z6931 u70 70) u128 128),(R (R u72 (R Z400 u70 70) 72) u88 88)⟩,⟨(R u91 Z970 91),Z4188,(R Z7637 u88 88),(R u91 Z970 91)⟩,⟨Z1811,Z4935,Z1811,Z1811⟩,⟨Z2580,Z5570,Z2580,Z2580⟩⟩,⟨⟨Z583,Z3465,Z7062,Z583⟩,⟨(R Z1195 u88 88),Z4388,Z7782,(R Z1195 u88 88)⟩,⟨Z2140,Z5074,Z2140,Z2140⟩,⟨Z2695,Z5718,Z2695,Z2695⟩⟩,⟨⟨Z687,Z3713,(R (R Z7237 u88 88) u128 128),Z687⟩,⟨(R u91 Z1392 91),Z4522,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2256,Z5167,Z2256,Z2256⟩,⟨(R (R (R Z2910 u88 88) u104 104) u128 128),Z5863,(R (R (R Z2910 u88 88) u104 104) u128 128),(R (R (R Z2910 u88 88) u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z3137 121),Z6787,(R u65 Z64 65)⟩,⟨Z816,Z4086,(R (R Z7433 u88 88) u128 128),Z816⟩,⟨(R u27 Z1566 27),Z4688,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2437,Z5340,Z2437,Z2437⟩⟩,⟨⟨Z471,Z3290,(R (R Z6970 u70 70) u128 128),Z471⟩,⟨Z1011,Z4228,(R (R Z7663 u88 88) u104 104),Z1011⟩,⟨Z1838,Z4991,Z1838,Z1838⟩,⟨Z2632,Z5598,Z2632,Z2632⟩⟩,⟨⟨Z605,Z3521,(R (R Z7135 u34 34) u98 98),Z605⟩,⟨Z1254,Z4420,(R Z7829 u128 128),Z1254⟩,⟨Z2175,Z5107,Z2175,Z2175⟩,⟨Z2781,Z5750,Z2781,Z2781⟩⟩,⟨⟨Z713,Z3758,(R Z7267 u104 104),Z713⟩,⟨(R u91 Z1424 91),Z4554,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2272,Z5185,Z2272,Z2272⟩,⟨(R u121 Z2935 121),(R Z6138 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3194,Z6870,(R u65 Z130 65)⟩,⟨(R u65 Z875 65),Z4120,(R (R (R Z7502 u34 34) u88 88) u98 98),(R u65 Z875 65)⟩,⟨Z1608,Z4722,Z1608,Z1608⟩,⟨Z2455,Z5378,Z2455,Z2455⟩⟩,⟨⟨Z498,Z3353,(R (R (R (R Z6993 u34 34) u70 70) u98 98) u104 104),Z498⟩,⟨(R (R Z1063 u5 5) u22 22),Z4266,(R Z7704 u128 128),(R (R Z1063 u5 5) u22 22)⟩,⟨(R u101 Z1898 101),Z5021,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2656,Z5654,Z2656,Z2656⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z3570,(R (R Z7178 u34 34) u98 98),(R (R Z640 u5 5) u45 45)⟩,⟨Z1345,Z4454,Z1345,Z1345⟩,⟨Z2219,Z5127,Z2219,Z2219⟩,⟨(R (R Z2830 u39 39) u53 53),Z5780,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z747,Z3818,(R Z7306 u128 128),Z747⟩,⟨Z1483,Z4588,Z1483,Z1483⟩,⟨Z2342,Z5206,Z2342,Z2342⟩,⟨(R u57 Z2952 57),(R Z6370 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨Z187,Z3236,(R Z6911 u70 70),Z187⟩,⟨(R u86 Z921 86),Z4156,(R (R (R Z7589 u34 34) u98 98) u104 104),(R u86 Z921 86)⟩,⟨(R Z1653 u88 88),Z4916,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u121 Z2519 121),Z5414,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z534,Z3425,(R (R Z7021 u70 70) u128 128),Z534⟩,⟨Z1148,Z4298,(R (R (R Z7744 u34 34) u98 98) u104 104),Z1148⟩,⟨(R u101 Z2000 101),Z5048,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2678,Z5688,Z2678,Z2678⟩⟩,⟨⟨Z671,Z3616,(R (R Z7205 u34 34) u98 98),Z671⟩,⟨(R u27 Z1374 27),Z4488,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2236,Z5144,Z2236,Z2236⟩,⟨Z2863,Z5820,Z2863,Z2863⟩⟩,⟨⟨Z771,Z3864,(R Z7341 u88 88),Z771⟩,⟨Z1512,Z4620,Z1512,Z1512⟩,⟨(R Z2379 u102 102),Z5248,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6520,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u121 (R u91 Z3038 91) 121),(R (R (R Z6539 u34 34) u98 98) u104 104),(R u1 Z9 1)⟩,⟨Z776,Z3875,(R Z7352 u128 128),Z776⟩,⟨(R Z1524 u22 22),Z4630,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2389,Z5255,Z2389,Z2389⟩⟩,⟨⟨(R (R (R Z268 u5 5) u8 8) u22 22),(R Z3259 u128 128),(R Z6917 u70 70),(R (R (R Z268 u5 5) u8 8) u22 22)⟩,⟨(R u86 Z928 86),Z4166,(R (R (R Z7596 u34 34) u98 98) u128 128),(R u86 Z928 86)⟩,⟨(R (R Z1658 u88 88) u128 128),Z4921,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨Z2554,Z5516,Z2554,Z2554⟩⟩,⟨⟨(R u91 Z550 91),Z3437,(R (R Z7030 u70 70) u128 128),(R u91 Z550 91)⟩,⟨Z1155,Z4308,(R (R Z7749 u34 34) u98 98),Z1155⟩,⟨(R u121 Z2093 121),Z5059,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2683,Z5693,Z2683,Z2683⟩⟩,⟨⟨Z676,Z3647,Z7216,Z676⟩,⟨(R u91 Z1380 91),Z4500,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2241,Z5151,Z2241,Z2241⟩,⟨Z2868,Z5844,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3099 u128 128),Z6748,(R u65 Z31 65)⟩,⟨Z804,Z4060,Z7384,Z804⟩,⟨(R u86 Z1544 86),Z4666,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2425,Z5297,Z2425,Z2425⟩⟩,⟨⟨Z406,Z3277,(R Z6941 u70 70),Z406⟩,⟨Z985,Z4202,(R (R (R Z7645 u34 34) u88 88) u98 98),Z985⟩,⟨Z1817,Z4949,Z1817,Z1817⟩,⟨(R Z2591 u98 98),Z5581,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨Z590,Z3483,(R (R Z7097 u34 34) u98 98),Z590⟩,⟨Z1200,Z4398,(R (R Z7802 u104 104) u128 128),Z1200⟩,⟨Z2155,Z5079,Z2155,Z2155⟩,⟨(R u101 Z2732 101),Z5730,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z692,Z3722,(R Z7247 u128 128),Z692⟩,⟨(R u27 Z1397 27),Z4532,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2261,Z5173,Z2261,Z2261⟩,⟨(R u57 Z2918 57),Z5872,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u121 Z3149 121),(R (R Z6829 u34 34) u98 98),(R u1 Z100 1)⟩,⟨(R u72 Z821 72),Z4098,(R (R (R Z7445 u34 34) u98 98) u104 104),(R u72 Z821 72)⟩,⟨(R u91 Z1584 91),Z4700,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2443,Z5356,Z2443,Z2443⟩⟩,⟨⟨Z480,Z3323,(R (R Z6975 u70 70) u88 88),Z480⟩,⟨Z1025,Z4240,(R (R Z7677 u88 88) u128 128),Z1025⟩,⟨Z1854,Z4996,Z1854,Z1854⟩,⟨Z2645,Z5606,Z2645,Z2645⟩⟩,⟨⟨Z610,Z3545,(R Z7148 u104 104),Z610⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4430,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2195,Z5115,Z2195,Z2195⟩,⟨(R u86 Z2792 86),Z5761,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R Z722 u70 70),Z3776,Z7279,(R Z722 u70 70)⟩,⟨(R u91 Z1429 91),Z4566,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2307 101),Z5191,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2941 121),(R (R Z6194 u34 34) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z3205 u128 128),(R (R Z6893 u70 70) u104 104),(R Z163 u8 8)⟩,⟨(R Z905 u22 22),Z4134,(R (R (R Z7523 u34 34) u98 98) u104 104),(R Z905 u22 22)⟩,⟨Z1621,Z4732,Z1621,Z1621⟩,⟨Z2468,Z5398,Z2468,Z2468⟩⟩,⟨⟨Z506,Z3373,(R (R (R Z6998 u34 34) u70 70) u98 98),Z506⟩,⟨(R u86 Z1070 86),Z4276,Z7728,(R u86 Z1070 86)⟩,⟨(R (R u101 Z1904 101) u102 102),Z5029,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2661,Z5666,Z2661,Z2661⟩⟩,⟨⟨Z648,Z3578,Z7184,Z648⟩,⟨Z1353,Z4464,Z1353,Z1353⟩,⟨Z2224,Z5132,Z2224,Z2224⟩,⟨Z2839,Z5788,Z2839,Z2839⟩⟩,⟨⟨Z754,Z3825,(R Z7324 u104 104),Z754⟩,⟨Z1495,Z4598,Z1495,Z1495⟩,⟨Z2356,Z5231,Z2356,Z2356⟩,⟨(R u121 Z2973 121),Z6432,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3063,(R (R Z6556 u34 34) u98 98),(R u65 Z19 65)⟩,⟨Z781,Z3880,(R (R Z7357 u34 34) u98 98),Z781⟩,⟨Z1530,Z4638,Z1530,Z1530⟩,⟨(R (R Z2404 u39 39) u45 45),Z5266,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3265,(R (R (R Z6922 u34 34) u70 70) u98 98),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u27 Z941 27),Z4174,(R Z7608 u104 104),(R u27 Z941 27)⟩,⟨Z1765,Z4927,Z1765,Z1765⟩,⟨(R Z2565 u34 34),Z5527,(R Z2565 u34 34),(R Z2565 u34 34)⟩⟩,⟨⟨(R u91 Z558 91),Z3446,Z7047,(R u91 Z558 91)⟩,⟨Z1167,Z4372,(R (R Z7759 u34 34) u98 98),Z1167⟩,⟨(R u121 Z2106 121),Z5065,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2687,Z5700,Z2687,Z2687⟩⟩,⟨⟨Z680,Z3690,(R Z7226 u128 128),Z680⟩,⟨(R u91 Z1384 91),Z4508,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2245,Z5156,Z2245,Z2245⟩,⟨Z2876,Z5850,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3103 u128 128),Z6758,(R u1 Z36 1)⟩,⟨(R u72 Z808 72),Z4072,(R (R Z7413 u34 34) u98 98),(R u72 Z808 72)⟩,⟨Z1553,Z4674,Z1553,Z1553⟩,⟨Z2430,Z5305,Z2430,Z2430⟩⟩,⟨⟨(R u65 Z437 65),Z3281,(R (R (R Z6949 u34 34) u70 70) u98 98),(R u65 Z437 65)⟩,⟨Z999,Z4210,(R (R (R (R Z7651 u34 34) u88 88) u98 98) u128 128),Z999⟩,⟨Z1825,Z4980,Z1825,Z1825⟩,⟨Z2615,Z5590,Z2615,Z2615⟩⟩,⟨⟨Z595,Z3495,(R (R Z7110 u88 88) u104 104),Z595⟩,⟨Z1219,Z4406,(R Z7810 u104 104),Z1219⟩,⟨(R Z2164 u98 98),Z5084,(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨(R u101 Z2740 101),Z5735,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z698,Z3750,(R (R Z7252 u34 34) u98 98),Z698⟩,⟨(R u27 Z1401 27),Z4540,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2265,Z5177,Z2265,Z2265⟩,⟨(R u57 Z2926 57),(R (R (R Z6061 u34 34) u70 70) u98 98),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3172,(R (R (R Z6840 u34 34) u98 98) u104 104),(R u65 Z116 65)⟩,⟨Z830,Z4106,(R (R Z7449 u34 34) u98 98),Z830⟩,⟨(R u91 Z1591 91),Z4708,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2447,Z5361,Z2447,Z2447⟩⟩,⟨⟨Z485,Z3333,(R (R Z6980 u70 70) u88 88),Z485⟩,⟨Z1035,Z4248,(R (R Z7690 u34 34) u98 98),Z1035⟩,⟨(R (R Z1867 u98 98) u104 104),Z5003,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2649,Z5616,Z2649,Z2649⟩⟩,⟨⟨Z614,Z3550,(R Z7166 u128 128),Z614⟩,⟨Z1307,Z4438,Z1307,Z1307⟩,⟨Z2203,Z5119,Z2203,Z2203⟩,⟨Z2806,Z5770,Z2806,Z2806⟩⟩,⟨⟨Z728,Z3784,Z7285,Z728⟩,⟨Z1455,Z4574,Z1455,Z1455⟩,⟨(R u101 Z2316 101),Z5196,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2945 121),Z6251,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3209,(R Z6903 u70 70),(R u72 Z173 72)⟩,⟨(R u86 Z910 86),Z4142,(R Z7539 u104 104),(R u86 Z910 86)⟩,⟨Z1628,Z4908,Z1628,Z1628⟩,⟨(R (R Z2485 u104 104) u128 128),Z5403,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨Z510,Z3382,(R (R Z7009 u70 70) u104 104),Z510⟩,⟨(R u86 Z1130 86),Z4284,(R (R Z7736 u34 34) u98 98),(R u86 Z1130 86)⟩,⟨(R u38 (R u37 Z1914 37) 38),Z5036,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨Z2665,Z5671,Z2665,Z2665⟩⟩,⟨⟨Z660,Z3593,Z7191,Z660⟩,⟨Z1357,Z4472,Z1357,Z1357⟩,⟨Z2229,Z5136,Z2229,Z2229⟩,⟨Z2853,Z5799,Z2853,Z2853⟩⟩,⟨⟨Z759,Z3854,(R Z7332 u88 88),Z759⟩,⟨Z1500,Z4606,Z1500,Z1500⟩,⟨Z2362,Z5238,Z2362,Z2362⟩,⟨(R u121 Z2977 121),(R (R (R Z6456 u34 34) u88 88) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3073,(R Z6614 u104 104),(R u65 Z23 65)⟩,⟨Z789,Z3890,Z7363,Z789⟩,⟨(R u86 Z1535 86),Z4646,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2411,Z5285,Z2411,Z2411⟩⟩,⟨⟨(R u72 Z335 72),Z3269,(R Z6926 u70 70),(R u72 Z335 72)⟩,⟨(R u27 Z956 27),Z4182,(R Z7622 u128 128),(R u27 Z956 27)⟩,⟨(R (R Z1788 u33 33) u39 39),Z4931,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2571,Z5567,Z2571,Z2571⟩⟩,⟨⟨Z576,Z3460,Z7057,Z576⟩,⟨Z1190,Z4380,(R (R (R Z7767 u34 34) u98 98) u128 128),Z1190⟩,⟨Z2130,Z5070,Z2130,Z2130⟩,⟨Z2692,Z5711,Z2692,Z2692⟩⟩,⟨⟨Z684,Z3696,(R Z7232 u88 88),Z684⟩,⟨(R u91 Z1389 91),Z4516,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2253,Z5162,Z2253,Z2253⟩,⟨Z2886,Z5854,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u57 Z3118 57),(R (R Z6769 u34 34) u98 98),(R u1 Z41 1)⟩,⟨Z813,Z4080,(R Z7423 u88 88),Z813⟩,⟨(R u27 Z1560 27),Z4682,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2434,Z5328,Z2434,Z2434⟩⟩,⟨⟨Z455,Z3286,(R (R (R Z6961 u34 34) u70 70) u98 98),Z455⟩,⟨Z1005,Z4220,(R (R Z7660 u88 88) u104 104),Z1005⟩,⟨Z1835,Z4986,Z1835,Z1835⟩,⟨Z2623,Z5594,Z2623,Z2623⟩⟩,⟨⟨Z602,Z3515,(R (R (R Z7129 u34 34) u98 98) u104 104),Z602⟩,⟨(R (R Z1225 u8 8) u22 22),Z4414,Z7819,(R (R Z1225 u8 8) u22 22)⟩,⟨(R Z2168 u98 98),Z5103,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2753,Z5747,Z2753,Z2753⟩⟩,⟨⟨Z707,Z3755,Z7263,Z707⟩,⟨(R u91 Z1421 91),Z4548,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2269,Z5181,Z2269,Z2269⟩,⟨(R u121 Z2932 121),(R Z6088 u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3183,(R (R (R Z6847 u34 34) u98 98) u128 128),(R u65 Z126 65)⟩,⟨(R u65 Z862 65),Z4114,Z7475,(R u65 Z862 65)⟩,⟨(R u91 Z1598 91),Z4716,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2452,Z5375,Z2452,Z2452⟩⟩,⟨⟨Z492,Z3341,(R Z6986 u70 70),Z492⟩,⟨(R Z1040 u88 88),Z4260,(R (R Z7694 u34 34) u98 98),(R Z1040 u88 88)⟩,⟨(R u101 Z1895 101),Z5014,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2653,Z5648,Z2653,Z2653⟩⟩,⟨⟨Z618,Z3566,Z7175,Z618⟩,⟨Z1330,Z4448,Z1330,Z1330⟩,⟨Z2211,Z5123,Z2211,Z2211⟩,⟨Z2824,Z5775,Z2824,Z2824⟩⟩,⟨⟨Z735,Z3792,Z7301,Z735⟩,⟨Z1469,Z4582,Z1469,Z1469⟩,⟨Z2325,Z5203,Z2325,Z2325⟩,⟨(R u57 Z2949 57),(R Z6301 u88 88),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3221,(R Z6908 u70 70),(R u72 Z184 72)⟩,⟨(R u86 Z916 86),Z4150,(R (R Z7570 u88 88) u104 104),(R u86 Z916 86)⟩,⟨Z1632,Z4913,Z1632,Z1632⟩,⟨(R u57 Z2490 57),Z5408,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u27 Z522 27),Z3390,(R (R (R Z7015 u70 70) u104 104) u128 128),(R u27 Z522 27)⟩,⟨(R (R u86 (R Z1145 u70 70) 86) u88 88),Z4292,(R (R (R Z7741 u34 34) u98 98) u104 104),(R (R u86 (R Z1145 u70 70) 86) u88 88)⟩,⟨(R u101 Z1997 101),Z5040,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2674,Z5682,Z2674,Z2674⟩⟩,⟨⟨Z668,Z3613,Z7197,Z668⟩,⟨(R u27 Z1365 27),Z4482,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2233,Z5140,Z2233,Z2233⟩,⟨Z2859,Z5813,Z2859,Z2859⟩⟩,⟨⟨Z765,Z3861,(R Z7337 u88 88),Z765⟩,⟨Z1506,Z4614,Z1506,Z1506⟩,⟨Z2374,Z5242,Z2374,Z2374⟩,⟨(R u121 Z2981 121),(R (R Z6494 u34 34) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3077,(R (R (R Z6721 u34 34) u70 70) u98 98),(R u65 Z27 65)⟩,⟨(R Z799 u8 8),Z4052,Z7378,(R Z799 u8 8)⟩,⟨(R u86 Z1540 86),Z4658,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2418,Z5293,Z2418,Z2418⟩⟩,⟨⟨(R (R u72 (R Z401 u70 70) 72) u104 104),Z3273,(R (R Z6934 u70 70) u88 88),(R (R u72 (R Z401 u70 70) 72) u104 104)⟩,⟨(R u91 Z971 91),Z4190,(R Z7638 u88 88),(R u91 Z971 91)⟩,⟨Z1812,Z4939,Z1812,Z1812⟩,⟨Z2585,Z5571,Z2585,Z2585⟩⟩,⟨⟨Z586,Z3469,(R Z7067 u128 128),Z586⟩,⟨(R Z1196 u88 88),Z4390,Z7787,(R Z1196 u88 88)⟩,⟨(R Z2141 u34 34),Z5075,(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨Z2696,Z5721,Z2696,Z2696⟩⟩,⟨⟨Z688,Z3716,(R (R Z7238 u34 34) u98 98),Z688⟩,⟨(R u91 Z1393 91),Z4524,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2257,Z5169,Z2257,Z2257⟩,⟨(R (R (R Z2911 u88 88) u104 104) u128 128),Z5866,(R (R (R Z2911 u88 88) u104 104) u128 128),(R (R (R Z2911 u88 88) u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u121 Z3138 121),(R (R Z6796 u34 34) u98 98),(R u65 Z69 65)⟩,⟨(R u72 Z817 72),Z4088,(R (R Z7434 u34 34) u98 98),(R u72 Z817 72)⟩,⟨(R u27 Z1570 27),Z4690,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2438,Z5347,Z2438,Z2438⟩⟩,⟨⟨Z472,Z3317,(R (R Z6971 u70 70) u88 88),Z472⟩,⟨Z1013,Z4230,(R (R Z7665 u88 88) u104 104),Z1013⟩,⟨(R Z1842 u34 34),Z4992,(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨Z2639,Z5599,Z2639,Z2639⟩⟩,⟨⟨Z606,Z3522,(R (R (R Z7136 u34 34) u98 98) u128 128),Z606⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4422,(R Z7836 u128 128),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2185,Z5108,Z2185,Z2185⟩,⟨(R u86 Z2783 86),Z5751,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z716,Z3760,(R Z7268 u104 104),Z716⟩,⟨(R u91 Z1425 91),Z4556,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2273,Z5187,Z2273,Z2273⟩,⟨(R u121 Z2937 121),(R Z6167 u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨Z141,Z3201,(R Z6884 u70 70),Z141⟩,⟨Z878,Z4122,(R (R Z7504 u88 88) u104 104),Z878⟩,⟨Z1614,Z4724,Z1614,Z1614⟩,⟨Z2457,Z5379,Z2457,Z2457⟩⟩,⟨⟨Z500,Z3355,(R (R (R Z6994 u34 34) u70 70) u98 98),Z500⟩,⟨(R (R (R Z1065 u5 5) u22 22) u53 53),Z4268,Z7712,(R (R (R Z1065 u5 5) u22 22) u53 53)⟩,⟨(R u101 Z1899 101),Z5022,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2657,Z5655,Z2657,Z2657⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z3572,(R Z7180 u104 104),(R (R Z642 u5 5) u45 45)⟩,⟨Z1347,Z4456,Z1347,Z1347⟩,⟨Z2220,Z5128,Z2220,Z2220⟩,⟨(R Z2831 u39 39),Z5782,(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z749,Z3820,Z7309,Z749⟩,⟨Z1487,Z4590,Z1487,Z1487⟩,⟨(R u38 Z2343 38),Z5222,(R u38 Z2343 38),(R u38 Z2343 38)⟩,⟨(R u57 Z2953 57),(R Z6372 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨Z191,Z3251,(R Z6912 u70 70),Z191⟩,⟨(R u86 Z922 86),Z4158,(R (R Z7590 u34 34) u98 98),(R u86 Z922 86)⟩,⟨(R (R Z1654 u88 88) u128 128),Z4917,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u121 Z2525 121),Z5415,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u91 Z541 91),Z3432,(R Z7022 u70 70),(R u91 Z541 91)⟩,⟨Z1149,Z4300,(R (R (R Z7745 u34 34) u98 98) u104 104),Z1149⟩,⟨(R Z2009 u104 104),Z5049,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2679,Z5689,Z2679,Z2679⟩⟩,⟨⟨Z672,Z3619,(R Z7207 u104 104),Z672⟩,⟨(R u27 Z1376 27),Z4490,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2237,Z5145,Z2237,Z2237⟩,⟨Z2864,Z5821,Z2864,Z2864⟩⟩,⟨⟨Z772,Z3866,(R (R Z7342 u88 88) u128 128),Z772⟩,⟨Z1513,Z4622,Z1513,Z1513⟩,⟨(R Z2380 u102 102),Z5249,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6534 u34 34) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38700 ok38700)

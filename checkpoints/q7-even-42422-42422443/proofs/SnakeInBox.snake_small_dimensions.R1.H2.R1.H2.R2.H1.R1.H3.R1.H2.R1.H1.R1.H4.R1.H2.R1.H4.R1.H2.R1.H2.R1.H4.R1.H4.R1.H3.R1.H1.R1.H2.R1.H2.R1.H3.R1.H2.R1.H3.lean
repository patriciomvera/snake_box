import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s18324 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1062939681140015112) (lf 57349) (lf 57349)) (node (lf 104465417232554) (lf 720657311621971988) (lf 104465417232554) (lf 104465417232554)) (lf 62129856897071) (lf 6420241649148895789096)) (node (node (lf 46732801122323) (lf 9396142094) (lf 46732801122323) (lf 46732801122323)) (node (lf 16711688377) (lf 129752707416090) (lf 16711688377) (lf 16711688377)) (lf 139104127525053) (lf 95665028399150)) (node (node (lf 121508719730837) (lf 103363488825404) (lf 121508719730837) (lf 121508719730837)) (node (lf 96718788228421268288241712) (lf 129753110396960) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 3178789) (lf 806241099449761800)) (node (node (lf 8412526037914533249156) (lf 87968312459278) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16913244372) (lf 8560262124484747264048) (lf 16913244372) (lf 16913244372)) (lf 711652311524687896) (lf 129751768432648))) (node (node (node (lf 2483200005) (lf 792708307516522504) (lf 2483200005) (lf 2483200005)) (node (lf 11216124835161333661736) (lf 7969786154746709934100) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 2007219) (lf 8412580081105698816040)) (node (node (lf 5838675991) (lf 765696608443908122) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026797) (lf 738678304516898848) (lf 35738222026797) (lf 35738222026797)) (lf 70927023743041) (lf 1144013269854912564)) (node (node (lf 104464276209814) (lf 118756651810904) (lf 104464276209814) (lf 104464276209814)) (node (lf 57730333745223) (lf 90166262284324) (lf 57730333745223) (lf 57730333745223)) (lf 3359031) (lf 135805256433768)) (node (node (lf 57727649128457) (lf 120957687906318) (lf 57727649128457) (lf 57727649128457)) (node (lf 15504007331) (lf 1153051258791133232) (lf 15504007331) (lf 15504007331)) (lf 1143997876692123672) (lf 74774172778504))) (node (node (node (lf 9740205152082650513412) (lf 129751499456520) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101716973625493) (lf 972858890755178516) (lf 101716973625493) (lf 101716973625493)) (lf 16980549813) (lf 1144006672785473576)) (node (node (lf 119307817394325) (lf 129753110642720) (lf 119307817394325) (lf 119307817394325)) (node (lf 95509714830349899919622172) (lf 990888685782564896) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 3162371) (lf 1026926275673751616)) (node (node (lf 10625756967207516225560) (lf 1153049057351958632) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 134705007239381) (lf 129753378701348) (lf 134705007239381) (lf 134705007239381)) (lf 3359063) (lf 806241101328810020)) (node (node (lf 102816082665643) (lf 972880879511109646) (lf 102816082665643) (lf 102816082665643)) (node (lf 1892455) (lf 129754989314108) (lf 1892455) (lf 1892455)) (lf 783712101901647900) (lf 5903651732698609958920))) (node (node (node (lf 1450125) (lf 129751499784200) (lf 1450125) (lf 1450125)) (node (lf 1564823) (lf 990879889286758426) (lf 1564823) (lf 1564823)) (lf 9445854497302006923448) (lf 9371810775139363586092)) (node (node (lf 102265185853586) (lf 972870987396349994) (lf 102265185853586) (lf 102265185853586)) (node (lf 12953575599) (lf 1044923081460072480) (lf 12953575599) (lf 12953575599)) (lf 3178773) (lf 1117019159478976584)) (node (node (lf 29140078370853) (lf 765696601867108366) (lf 29140078370853) (lf 29140078370853)) (node (lf 53332287348761) (lf 1062977066817617962) (lf 53332287348761) (lf 53332287348761)) (lf 3187075) (lf 12013256774)) (node (node (lf 130304812884139) (lf 14764851214) (lf 130304812884139) (lf 130304812884139)) (node (lf 66528037642281) (lf 129756868362328) (lf 66528037642281) (lf 66528037642281)) (lf 783713203023888414) (lf 6936696422425988169736)))) (node (node (node (node (lf 286727) (lf 6936741458422261956616) (lf 286727) (lf 286727)) (node (lf 35737416622125) (lf 990882087907393556) (lf 35737416622125) (lf 35737416622125)) (lf 1648379043718676526) (lf 8486276985408123666472)) (node (node (lf 83418980732527781374738436) (lf 765693309909024788) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1531963) (lf 1062968269650722842) (lf 1531963) (lf 1531963)) (lf 70927023726687) (lf 1144009971320356910)) (node (node (lf 8117414155484147122316) (lf 1044938477039059004) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602264933595480224) (lf 792723699068698660) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 3309861) (lf 16577036302)) (node (node (lf 15503532199) (lf 846766893925957646) (lf 15503532199) (lf 15503532199)) (node (lf 138553297895580) (lf 120958090985520) (lf 138553297895580) (lf 138553297895580)) (lf 8486258962213521129496) (lf 693629111150690312))) (node (node (node (lf 11074084997) (lf 9445525674049088651272) (lf 11074084997) (lf 11074084997)) (node (lf 12953460909) (lf 1062946279015186452) (lf 12953460909) (lf 12953460909)) (lf 2056371) (lf 963862685005971496)) (node (node (lf 14429642899) (lf 1044919785341386778) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504349) (lf 8560027928508030550048) (lf 33539064504349) (lf 33539064504349)) (lf 70926621089889) (lf 9298023806540972556346)) (node (node (lf 53328528793629) (lf 1153040261258936408) (lf 53328528793629) (lf 53328528793629)) (node (lf 5973286921) (lf 1153011673150832676) (lf 5973286921) (lf 5973286921)) (lf 3350935) (lf 140754065391744)) (node (node (lf 128104447385737) (lf 93465870680078) (lf 128104447385737) (lf 128104447385737)) (node (lf 130307766132963) (lf 103361475559484) (lf 130307766132963) (lf 130307766132963)) (lf 6420178592157042720796) (lf 6051198663690790535176))) (node (node (node (lf 11342520453) (lf 8560262102494514708488) (lf 11342520453) (lf 11342520453)) (node (lf 9002857885867424759956) (lf 120956212068372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 974935) (lf 6862999537914772619308)) (node (node (lf 7969714099905612644488) (lf 846766899294863396) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103916399665309) (lf 792721502729797664) (lf 103916399665309) (lf 103916399665309)) (lf 3178761) (lf 9372062987713613070400)) (node (node (lf 12953329821) (lf 720657306387382286) (lf 12953329821) (lf 12953329821)) (node (lf 1098999269854716052) (lf 990888686453653546) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 3244383) (lf 846775148047990832)) (node (node (lf 102266125508770) (lf 129754989035534) (lf 102266125508770) (lf 102266125508770)) (node (lf 1108013067185963174) (lf 129756868313158) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 864776896805077020) (lf 6936669400828223897608))) (node (node (node (lf 96767761809544) (lf 84671790792718) (lf 96767761809544) (lf 96767761809544)) (node (lf 2023575) (lf 6493992588950267789338) (lf 2023575) (lf 2023575)) (lf 139654890217658) (lf 94565516967980)) (node (node (lf 33537051025429) (lf 129753781731370) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819325087) (lf 972865486751203360) (lf 12819325087) (lf 12819325087)) (lf 3293461) (lf 1144052852273938504)) (node (node (lf 88255274378863047984037892) (lf 129752707055630) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 53332287332377) (lf 7969840213335401267248) (lf 53332287332377) (lf 53332287332377)) (lf 3309953) (lf 666609719791747080)) (node (node (lf 103915460010125) (lf 129757942185998) (lf 103915460010125) (lf 103915460010125)) (node (lf 136904835899561) (lf 1153040260453482584) (lf 136904835899561) (lf 136904835899561)) (lf 9371756724247253647390) (lf 720650713478463496)))) (node (node (node (node (lf 1335429) (lf 8560054936911655288840) (lf 1335429) (lf 1335429)) (node (lf 35737416605737) (lf 738671710131486740) (lf 35737416605737) (lf 35737416605737)) (lf 62129856913457) (lf 810740296735686696)) (node (node (lf 83418980840616371656237060) (lf 120956212314132) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105015911211163) (lf 120956614721562) (lf 105015911211163) (lf 105015911211163)) (lf 140754603131070) (lf 864790089333997620)) (node (node (lf 52229017165839) (lf 118756651761734) (lf 52229017165839) (lf 52229017165839)) (node (lf 1459221260487163908) (lf 8560081973902582349860) (lf 1459221260487163908) (lf 1459221260487163908)) (lf 3309867) (lf 135801095684138)) (node (node (lf 15503515783) (lf 90166262005774) (lf 15503515783) (lf 15503515783)) (node (lf 1576312652513853470) (lf 1153042462698111024) (lf 1576312652513853470) (lf 1576312652513853470)) (lf 774702703623634968) (lf 792708304429236232))) (node (node (node (lf 1006706695) (lf 846751503045066760) (lf 1006706695) (lf 1006706695)) (node (lf 1482931) (lf 846758100114833428) (lf 1482931) (lf 1482931)) (lf 9224480056518695862450) (lf 1116985074618269736)) (node (node (lf 1253401) (lf 765699906978791456) (lf 1253401) (lf 1253401)) (node (lf 35738221977645) (lf 6936741471616401489952) (lf 35738221977645) (lf 35738221977645)) (lf 116061638510497148122693696) (lf 1035933474257174592)) (node (node (lf 35736342732825) (lf 14765097070) (lf 35736342732825) (lf 35736342732825)) (node (lf 14295916691) (lf 1062968270321811492) (lf 14295916691) (lf 14295916691)) (lf 3195205) (lf 135802302988302)) (node (node (lf 8560118009301034107016) (lf 972874282441244686) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 130307766132901) (lf 8560262131081817030716) (lf 130307766132901) (lf 130307766132901)) (lf 6420223628153316507676) (lf 666607516339306504))) (node (node (node (lf 11611119757) (lf 1044956068956667912) (lf 11611119757) (lf 11611119757)) (node (lf 1564857) (lf 129752305090580) (lf 1564857) (lf 1564857)) (lf 2023639) (lf 810742498443296812)) (node (node (lf 10404224882845128286226) (lf 90169349488676) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115557073053) (lf 846764697184600096) (lf 106115557073053) (lf 106115557073053)) (lf 3293449) (lf 117654187327560)) (node (node (lf 2885984291) (lf 846758097832804366) (lf 2885984291) (lf 2885984291)) (node (lf 119311441748119) (lf 129753781157930) (lf 119311441748119) (lf 119311441748119)) (lf 3309929) (lf 135804451422256)) (node (node (lf 33538393350187) (lf 14764523534) (lf 33538393350187) (lf 33538393350187)) (node (lf 66528037642343) (lf 14764851270) (lf 66528037642343) (lf 66528037642343)) (lf 6420223629252828135454) (lf 693629115714191368))) (node (node (node (lf 10134659219) (lf 96766418878478) (lf 10134659219) (lf 10134659219)) (node (lf 3825639449) (lf 6494019610548032061466) (lf 3825639449) (lf 3825639449)) (lf 139105067180253) (lf 810743597954924590)) (node (node (lf 121506572230805) (lf 96766419058736) (lf 121506572230805) (lf 121506572230805)) (node (lf 17114325151) (lf 1044956070567280672) (lf 17114325151) (lf 17114325151)) (lf 3162395) (lf 1144050653250650208)) (node (node (lf 125905692565667) (lf 792721498568917006) (lf 125905692565667) (lf 125905692565667)) (node (lf 136903762043033) (lf 972874282441424944) (lf 136903762043033) (lf 136903762043033)) (lf 7084252369413516525592) (lf 765688911594078216)) (node (node (lf 6936768500368374268044) (lf 140753327095822) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 136355080077480) (lf 127558113673320) (lf 136355080077480) (lf 136355080077480)) (lf 9371810767442782191646) (lf 9445453616455050592264)))) (node (node (node (node (lf 1089541) (lf 6936768480020026228744) (lf 1089541) (lf 1089541)) (node (lf 11215908654132681343016) (lf 990885386442326036) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 2023669) (lf 9371756729744811786280)) (node (node (lf 7822230218758660702340) (lf 81373256597524) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9224227824150620029082) (lf 9445777885523826507802) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 70927023808625) (lf 963869282075738164)) (node (node (lf 855771900802187414) (lf 15838838854) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1468229559387742214) (lf 846766896207855652) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 3244337) (lf 118756651761715)) (node (node (lf 31339370061861) (lf 1153011673150554126) (lf 31339370061861) (lf 31339370061861)) (node (lf 53332690018337) (lf 1153018270220795952) (lf 53332690018337) (lf 53332690018337)) (lf 783709905562746904) (lf 120955405975560))) (node (node (node (lf 91269532549255) (lf 9445579717244617195528) (lf 91269532549255) (lf 91269532549255)) (node (lf 33538661720085) (lf 129752304762900) (lf 33538661720085) (lf 33538661720085)) (lf 16712114405) (lf 9150611973642008690728)) (node (node (lf 48930482233353) (lf 972865489838211104) (lf 48930482233353) (lf 48930482233353)) (node (lf 68723839311917) (lf 765699904965525536) (lf 68723839311917) (lf 68723839311917)) (lf 141304291885304) (lf 105560633245760)) (node (node (lf 10625612834976808796184) (lf 9396142174) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 5973385237) (lf 129757137371172) (lf 5973385237) (lf 5973385237)) (lf 3227975) (lf 806241100657721370)) (node (node (lf 1342104577880981547) (lf 129754183630862) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1062977070778040484) (lf 120958896291900) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 6862963500321660567580) (lf 8559955857719852957704))) (node (node (node (lf 148437157003279) (lf 129751499653128) (lf 148437157003279) (lf 148437157003279)) (node (lf 1564851) (lf 6493974574551758274586) (lf 1564851) (lf 1564851)) (lf 9445854497302812360920) (lf 9297996777246626889772)) (node (node (lf 1270046982769172498) (lf 1153011673956614180) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 139100905906333) (lf 9445579730438756728864) (lf 139100905906333) (lf 139100905906333)) (lf 3244303) (lf 7516979272)) (node (node (lf 15235113123) (lf 129752304353294) (lf 15235113123) (lf 15235113123)) (node (lf 135254427492502) (lf 972870985383084074) (lf 135254427492502) (lf 135254427492502)) (lf 3309935) (lf 129754386006064)) (node (node (lf 103915460059301) (lf 129756868313102) (lf 103915460059301) (lf 103915460059301)) (node (lf 66527500754985) (lf 1044956074325377112) (lf 66527500754985) (lf 66527500754985)) (lf 7084324430306089467934) (lf 9445426594857286320136))) (node (node (node (lf 14161207443) (lf 14765096974) (lf 14161207443) (lf 14161207443)) (node (lf 12416622745) (lf 792718203121172506) (lf 12416622745) (lf 12416622745)) (lf 141304224653501) (lf 8412580084404233699374)) (node (node (lf 121506840682645) (lf 1044931879969292336) (lf 121506840682645) (lf 121506840682645)) (node (lf 70922862567473) (lf 129753110265888) (lf 70922862567473) (lf 70922862567473)) (lf 3326235) (lf 98415687041032)) (node (node (lf 125906229436549) (lf 120957016735758) (lf 125906229436549) (lf 125906229436549)) (node (lf 1117012018962530456) (lf 129754183811120) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 9150287705672744402968) (lf 972854494453497864)) (node (node (lf 61026184060943) (lf 720657308937617428) (lf 61026184060943) (lf 61026184060943)) (node (lf 16913375404) (lf 1153049056546455646) (lf 16913375404) (lf 16913375404)) (lf 86868935573534) (lf 7969732104954111623176))))) (node (node (node (node (node (lf 155653) (lf 738665113061720072) (lf 155653) (lf 155653)) (node (lf 104465417232550) (lf 6493992585651732906004) (lf 104465417232550) (lf 104465417232550)) (lf 69826572574767) (lf 6641602578033813061672)) (node (node (lf 29139004497941) (lf 140746884644878) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416524441) (lf 990910675612794906) (lf 12416524441) (lf 12416524441)) (lf 9445872513900345131196) (lf 1144009971320029230)) (node (node (lf 121508719730829) (lf 972880883000999996) (lf 121508719730829) (lf 121508719730829)) (node (lf 96718788228421268288241696) (lf 1153009474127904800) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 3195173) (lf 1112492471180820488)) (node (node (lf 8412526040113556504708) (lf 1153009474127265806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14832795804) (lf 1062968271127117872) (lf 14832795804) (lf 14832795804)) (lf 6420223625954293252120) (lf 76974941650952))) (node (node (node (lf 172037) (lf 8560081958509419560968) (lf 172037) (lf 172037)) (node (lf 106114751783081) (lf 990888684977258516) (lf 106114751783081) (lf 106114751783081)) (lf 2056439) (lf 8486367057400671240232)) (node (node (lf 5838725143) (lf 792718206208180250) (lf 5838725143) (lf 5838725143)) (node (lf 35738222026781) (lf 7969732118148251156512) (lf 35738222026781) (lf 35738222026781)) (lf 70927023611969) (lf 1144013269855109172)) (node (node (lf 1318945) (lf 1044953870201847896) (lf 1318945) (lf 1318945)) (node (lf 48933166964745) (lf 1044925280483328036) (lf 48933166964745) (lf 48933166964745)) (lf 3424567) (lf 15839158412)) (node (node (lf 128104447402149) (lf 93464796938254) (lf 128104447402149) (lf 128104447402149)) (node (lf 126459139874978) (lf 120958896095292) (lf 126459139874978) (lf 126459139874978)) (lf 1143997876692451352) (lf 1152996279987585032))) (node (node (node (lf 79791760605869319544422404) (lf 74774173237256) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 103915996881045) (lf 120956211937300) (lf 103915996881045) (lf 103915996881045)) (lf 16443547861) (lf 6641611587432091074604)) (node (node (lf 119307280490633) (lf 87970326364192) (lf 119307280490633) (lf 119307280490633)) (node (lf 95509714830349899516968988) (lf 792721501656055840) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 3195139) (lf 1035933474928508992)) (node (node (lf 10805829789) (lf 15838838894) (lf 10805829789) (lf 10805829789)) (node (lf 121510599237781) (lf 90167336222756) (lf 121510599237781) (lf 121510599237781)) (lf 3424599) (lf 806241101731463210)) (node (node (lf 102815948431523) (lf 120958896013326) (lf 102815948431523) (lf 102815948431523)) (node (lf 61029942616135) (lf 1153024867290562620) (lf 61029942616135) (lf 61029942616135)) (lf 6862999529118679597084) (lf 6051225685288554807304))) (node (node (node (lf 1319049) (lf 1153051256106778632) (lf 1319049) (lf 1319049)) (node (lf 2023615) (lf 8560009910810986151962) (lf 2023615) (lf 2023615)) (lf 17114833147) (lf 1035922479140896812)) (node (node (lf 1286173) (lf 120957688709162) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 129753110069280) (lf 12953575583) (lf 12953575583)) (lf 3195157) (lf 1144040757645852744)) (node (node (lf 55528894308389) (lf 792718200033984526) (lf 55528894308389) (lf 55528894308389)) (node (lf 48934106505241) (lf 1044928579421143082) (lf 48934106505241) (lf 48934106505241)) (lf 3219847) (lf 12013387846)) (node (node (lf 130303739125901) (lf 140752253353998) (lf 130303739125901) (lf 130303739125901)) (node (lf 62129453998121) (lf 118754638544984) (lf 62129453998121) (lf 62129453998121)) (lf 8486285987109820284958) (lf 720650711867850760)))) (node (node (node (node (lf 286739) (lf 7969759126551875895304) (lf 286739) (lf 286739)) (node (lf 35737416622121) (lf 738671709057744916) (lf 35737416622121) (lf 35737416622121)) (lf 1648386740367253550) (lf 774711502401011752)) (node (node (lf 83418980840616371656237074) (lf 792714907673296916) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 34638710399003) (lf 972862189290061850) (lf 34638710399003) (lf 34638710399003)) (lf 140754603163894) (lf 7084387492795500675124)) (node (node (lf 1302559) (lf 129754989690940) (lf 1302559) (lf 1302559)) (node (lf 9445602264933327044768) (lf 7969786163542802956324) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 3162411) (lf 98417297686564)) (node (node (lf 15503515811) (lf 90164651393038) (lf 15503515811) (lf 15503515811)) (node (lf 69825498701911) (lf 1044956071641022512) (lf 69825498701911) (lf 69825498701911)) (lf 756688307798474776) (lf 720650709317566472))) (node (node (node (lf 10000375941) (lf 846751501434454024) (lf 10000375941) (lf 10000375941)) (node (lf 12953460905) (lf 792714905660030996) (lf 12953460905) (lf 12953460905)) (lf 1859795) (lf 92365419773992)) (node (node (lf 10671546503) (lf 84671791480858) (lf 10671546503) (lf 10671546503)) (node (lf 68723570860085) (lf 1062939682750627872) (lf 68723570860085) (lf 68723570860085)) (lf 70926621089857) (lf 1144016568389795898)) (node (node (lf 35736342749209) (lf 14765097054) (lf 35736342749209) (lf 35736342749209)) (node (lf 7047028745) (lf 990910676283883556) (lf 7047028745) (lf 7047028745)) (lf 3408193) (lf 135800423710734)) (node (node (lf 6789194545579406164104) (lf 1153014971685486606) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128108474425509) (lf 1153024867290366012) (lf 128108474425509) (lf 128108474425509)) (lf 7084261378811794538524) (lf 6272559592575707807752))) (node (node (node (lf 11342651529) (lf 1062968268442763272) (lf 11342651529) (lf 11342651529)) (node (lf 9002857884217955877012) (lf 1153042460819062804) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 2040055) (lf 7084360466799689891884)) (node (node (lf 7969822190145161576584) (lf 90169349292068) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 139100906021037) (lf 9445525687243228184608) (lf 139100906021037) (lf 139100906021037)) (lf 3211529) (lf 1035944469373550664)) (node (node (lf 12953329817) (lf 738671705165299726) (lf 12953329817) (lf 12953329817)) (node (lf 1761367) (lf 792726999214194730) (lf 1761367) (lf 1761367)) (lf 3277151) (lf 98418102419504)) (node (node (lf 102266259726498) (lf 103361475477518) (lf 102266259726498) (lf 102266259726498)) (node (lf 135255501365414) (lf 14764720198) (lf 135255501365414) (lf 135255501365414)) (lf 85769423749148) (lf 693629114103578632))) (node (node (node (lf 1204243) (lf 87970325725198) (lf 1204243) (lf 1204243)) (node (lf 9076653869361316282518) (lf 738675005982015514) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 2072701) (lf 1035922479812231212)) (node (node (lf 33537319477269) (lf 93467884503082) (lf 33537319477269) (lf 33537319477269)) (node (lf 17114325179) (lf 8560262115688654241824) (lf 17114325179) (lf 17114325179)) (lf 3375385) (lf 1035945569556414550)) (node (node (lf 88255274414894044026257412) (lf 84669777526798) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933972287513) (lf 990895283926171696) (lf 48933972287513) (lf 48933972287513)) (lf 5829873772398985314328) (lf 693631317556019208)) (node (node (lf 130304812884133) (lf 127550731649038) (lf 130304812884133) (lf 130304812884133)) (node (lf 136355080093924) (lf 127558113624158) (lf 136355080093924) (lf 136355080093924)) (lf 864777996316704798) (lf 8560009900915381501960)))) (node (node (node (node (lf 1204359) (lf 1062942979674947592) (lf 1204359) (lf 1204359)) (node (lf 62125695672361) (lf 9445471637450629873684) (lf 62125695672361) (lf 62125695672361)) (lf 70926084202545) (lf 8412526037910170271784)) (node (node (lf 6641530511650192507012) (lf 81373256466452) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 138001260044443) (lf 84669778083866) (lf 138001260044443) (lf 138001260044443)) (lf 140204511772862) (lf 864790090944610356)) (node (node (lf 52228882915343) (lf 14765097030) (lf 52228882915343) (lf 52228882915343)) (node (lf 1468229559387750471) (lf 1062946280088928292) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 3326251) (lf 98418102992944)) (node (node (lf 1384489) (lf 1044925280483049486) (lf 1384489) (lf 1384489)) (node (lf 1576329145255452702) (lf 1044931877553291312) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 7084333434206809341976) (lf 846751500762988552))) (node (node (node (lf 4764803079) (lf 8560136001704948105224) (lf 4764803079) (lf 4764803079)) (node (lf 1532083) (lf 1062952876085051412) (lf 1532083) (lf 1532083)) (lf 8389566549) (lf 1144006672785145896)) (node (node (lf 18143619751945) (lf 792721504743063584) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738221977629) (lf 765699902281170976) (lf 35738221977629) (lf 35738221977629)) (lf 141304359002361) (lf 105560633049152)) (node (node (lf 53328528777241) (lf 140752253452416) (lf 53328528777241) (lf 53328528777241)) (node (lf 14430134419) (lf 972867686848200740) (lf 14430134419) (lf 14430134419)) (lf 3260741) (lf 12013387790)) (node (node (lf 1400875) (lf 120958090608654) (lf 1400875) (lf 1400875)) (node (lf 134705812644005) (lf 1062968271932424252) (lf 134705812644005) (lf 134705812644005)) (lf 756690504137375772) (lf 7969660047360073564168))) (node (node (node (lf 94568470126724) (lf 129757137141768) (lf 94568470126724) (lf 94568470126724)) (node (lf 1515687) (lf 1153002877058138132) (lf 1515687) (lf 1515687)) (lf 70926621024345) (lf 9297969755648862617644)) (node (node (lf 1270031589472165906) (lf 1044925282899525668) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 139101174472877) (lf 8560136014899087638560) (lf 139101174472877) (lf 139101174472877)) (lf 3326217) (lf 1144031961552699464)) (node (node (lf 11476967587) (lf 81368558239758) (lf 11476967587) (lf 11476967587)) (node (lf 135254427492562) (lf 990910676686536746) (lf 135254427492562) (lf 135254427492562)) (lf 3211631) (lf 98418102616112)) (node (node (lf 33538124898341) (lf 15838265358) (lf 33538124898341) (lf 33538124898341)) (node (lf 62129454243913) (lf 7382745158) (lf 62129454243913) (lf 62129454243913)) (lf 7084306415907579953182) (lf 8559982879317617229832))) (node (node (node (lf 10403094675) (lf 103363488743438) (lf 10403094675) (lf 10403094675)) (node (lf 4362543129) (lf 765696605356900378) (lf 4362543129) (lf 4362543129)) (lf 139105067049149) (lf 864786790799114286)) (node (node (lf 103914386186381) (lf 972874285931233328) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581121) (lf 129757137338400) (lf 1581121) (lf 1581121)) (lf 3195163) (lf 1117019159479058534)) (node (node (lf 125905692598437) (lf 846764694902669326) (lf 125905692598437) (lf 125905692598437)) (node (lf 136903762026649) (lf 120958090788912) (lf 136903762026649) (lf 136903762026649)) (lf 7822122132363240767512) (lf 792710509358350344)) (node (node (lf 1433647) (lf 6051225691885624573972) (lf 1433647) (lf 1433647)) (node (lf 139104127590573) (lf 1153049062720667752) (lf 139104127590573) (lf 139104127590573)) (lf 86867861635102) (lf 6493992579054663139336)))) (node (node (node (node (lf 1409359877) (lf 792708305905909768) (lf 1409359877) (lf 1409359877)) (node (lf 11216124826914795126824) (lf 1062942980480253972) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 2056437) (lf 8412553059507934543912)) (node (node (lf 7822230220957683957892) (lf 1153002877863591956) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9224227823600260169882) (lf 129752707743770) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 70927023808609) (lf 98962489540660)) (node (node (lf 87971601793174) (lf 9396142150) (lf 87971601793174) (lf 87971601793174)) (node (lf 5973286983) (lf 8560136017098110894116) (lf 5973286983) (lf 5973286983)) (lf 3309873) (lf 118756652015704)) (node (node (lf 26940786647049) (lf 792726996127137806) (lf 26940786647049) (lf 26940786647049)) (node (lf 70925010329633) (lf 1062977067220271152) (lf 70925010329633) (lf 70925010329633)) (lf 864774697781821464) (lf 74773099036680))) (node (node (node (lf 1122313) (lf 972852292208869384) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593337380) (lf 990910675210141716) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 16712114389) (lf 1035920280788975656)) (node (node (lf 84628054252200188107210772) (lf 120957017620512) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 33538661785629) (lf 6936768493214165762080) (lf 33538661785629) (lf 33538661785629)) (lf 141304291885248) (lf 1116998268757999680)) (node (node (lf 10625756950164884652056) (lf 140746884644958) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 7852433429) (lf 120957285810212) (lf 7852433429) (lf 7852433429)) (lf 3260743) (lf 1112485875318915098)) (node (node (lf 1342104577746755618) (lf 96764405612558) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 1099005867797004452) (lf 1044956072446328892) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 7084324429206577840156) (lf 1062930885046861832))) (node (node (node (lf 1215997190170861574) (lf 74774173433864) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1466535) (lf 6936696432321592819738) (lf 1466535) (lf 1466535)) (lf 9445854497302812360888) (lf 8486367059599694495788)) (node (node (lf 86871888846994) (lf 792727002301202474) (lf 86871888846994) (lf 86871888846994)) (node (lf 9298010295745849426076) (lf 972865486348402720) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 3260687) (lf 139646433230920)) (node (node (lf 1351717) (lf 81371242594318) (lf 1351717) (lf 1351717)) (node (lf 135254360342678) (lf 1044956071238369322) (lf 135254360342678) (lf 135254360342678)) (lf 3342703) (lf 98418102747184)) (node (node (lf 95119232770189) (lf 14764720142) (lf 95119232770189) (lf 95119232770189)) (node (lf 57731273269289) (lf 129757137797208) (lf 57731273269289) (lf 57731273269289)) (lf 774706004842872862) (lf 6051252706886319079432))) (node (node (node (lf 14161240211) (lf 9396011022) (lf 14161240211) (lf 14161240211)) (node (lf 16711622837) (lf 8560081968405024210970) (lf 16711622837) (lf 16711622837)) (lf 141304224522429) (lf 864786793483468846)) (node (node (lf 121508719763613) (lf 129754184384560) (lf 121508719763613) (lf 121508719763613)) (node (lf 70922862567457) (lf 87968312967200) (lf 70922862567457) (lf 70922862567457)) (lf 3178785) (lf 135799082385416)) (node (node (lf 6641602578041397330052) (lf 87967238717454) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 136354006220952) (lf 1153018270220599344) (lf 136354006220952) (lf 136354006220952)) (lf 6198817661073102192664) (lf 120955675410440)) (node (node (lf 61026049810447) (lf 990879888884105236) (lf 61026049810447) (lf 61026049810447)) (node (lf 138554371768492) (lf 15838593118) (lf 138554371768492) (lf 138554371768492)) (lf 1116979577060327454) (lf 990882087102087176))))) (node (node (node (node (node (lf 286725) (lf 9445471630853560107016) (lf 286725) (lf 286725)) (node (lf 104465350082726) (lf 738671707447132180) (lf 104465350082726) (lf 104465350082726)) (lf 69826438291503) (lf 774711499716657192)) (node (node (lf 46732801155093) (lf 720657313635237908) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622825) (lf 972862188216320026) (lf 16711622825) (lf 16711622825)) (lf 9445872513900345000124) (lf 95665028595758)) (node (node (lf 6936696433977169445004) (lf 120958896668732) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7121298999747529801888) (lf 7969759141945038684196) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 3227941) (lf 135805524836360)) (node (node (lf 8412526040113757855876) (lf 765702099425329166) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 16913244316) (lf 972874283917967408) (lf 16913244316) (lf 16913244316)) (lf 756688305114120216) (lf 1152998479548645384))) (node (node (node (lf 303109) (lf 1062946278209880072) (lf 303109) (lf 303109)) (node (lf 12953460911) (lf 792714904586289172) (lf 12953460911) (lf 12953460911)) (lf 2023603) (lf 864783494948585512)) (node (node (lf 10671562903) (lf 972862191303327770) (lf 10671562903) (lf 10671562903)) (node (lf 68723839311931) (lf 990882088712699936) (lf 68723839311931) (lf 68723839311931)) (lf 70926889525345) (lf 1035926877858742324)) (node (node (lf 18144022470681) (lf 129756868739160) (lf 18144022470681) (lf 18144022470681)) (node (lf 57729259986953) (lf 129753378504740) (lf 57729259986953) (lf 57729259986953)) (lf 3178813) (lf 12013633646)) (node (node (lf 128104447402121) (lf 1044928579017981966) (lf 128104447402121) (lf 128104447402121)) (node (lf 1876069) (lf 103360401817660) (lf 1876069) (lf 1876069)) (lf 6198817663272125448220) (lf 5682263782215928414216))) (node (node (node (lf 9740205152083657170950) (lf 990910674404835336) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 6936804533563976614036) (lf 1044956069761974292) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 16443547829) (lf 7084333445201925619756)) (node (node (lf 119309428072601) (lf 1153009474933358624) (lf 119309428072601) (lf 119309428072601)) (node (lf 106115557187757) (lf 8560081971703559094304) (lf 106115557187757) (lf 106115557187757)) (lf 3318163) (lf 1116998268758130752)) (node (node (lf 10805813401) (lf 140753327194240) (lf 10805813401) (lf 10805813401)) (node (lf 990910679573217428) (lf 1062977066414964772) (lf 990910679573217428) (lf 990910679573217428)) (lf 3277145) (lf 98417699766314)) (node (node (lf 95669055742114) (lf 103360401735694) (lf 95669055742114) (lf 95669055742114)) (node (lf 135255501365474) (lf 1153024867290693692) (lf 135255501365474) (lf 135255501365474)) (lf 7084360458003596869660) (lf 6272586614173472079880))) (node (node (node (lf 1450121) (lf 1152996279988371464) (lf 1450121) (lf 1450121)) (node (lf 1368215) (lf 1062937483324686362) (lf 1368215) (lf 1368215)) (lf 16980598971) (lf 94565516771372)) (node (node (lf 18143888236565) (lf 93467884372010) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114341567) (lf 87968312770592) (lf 17114341567) (lf 17114341567)) (lf 3227925) (lf 136347495825480)) (node (node (lf 88253503491431971867082756) (lf 972862187813158926) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 66526426882073) (lf 129753781485610) (lf 66526426882073) (lf 66526426882073)) (lf 3416479) (lf 135805257089128)) (node (node (lf 130304007577765) (lf 15838461966) (lf 130304007577765) (lf 130304007577765)) (node (lf 66527500509225) (lf 1062977069904625752) (lf 66527500509225) (lf 66527500509225)) (lf 783713204097630238) (lf 7969714090555602108424)))) (node (node (node (node (lf 1161947396767268868) (lf 990885385637019656) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 62125695688745) (lf 8560027921910960783380) (lf 62125695688745) (lf 62125695688745)) (lf 13503584177088541540398) (lf 783718698971414568)) (node (node (lf 83418980840614172431630340) (lf 81373256269844) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33539064422427) (lf 1044956070164627482) (lf 33539064422427) (lf 33539064422427)) (lf 1153061709118619838) (lf 837768494254080052)) (node (node (lf 18144022454287) (lf 103363489153084) (lf 18144022454287) (lf 18144022454287)) (node (lf 9445602263833815416992) (lf 990888686051000356) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 3195179) (lf 135800693030948)) (node (node (lf 11745419399) (lf 972867685371379726) (lf 11745419399) (lf 11745419399)) (node (lf 53332690001951) (lf 129757137469488) (lf 53332690001951) (lf 53332690001951)) (lf 9371702677753190219800) (lf 738665108095483912))) (node (node (node (lf 11074117765) (lf 7969840191345168711688) (lf 11074117765) (lf 11074117765)) (node (lf 864788446912544936) (lf 9445525680646158417940) (lf 864788446912544936) (lf 864788446912544936)) (lf 1859763) (lf 1035920280117641256)) (node (node (lf 14429708439) (lf 1153006176398475290) (lf 14429708439) (lf 14429708439)) (node (lf 33539064438813) (lf 738678307201253408) (lf 33539064438813) (lf 33539064438813)) (lf 70926620958785) (lf 1135009369001164858)) (node (node (lf 53328528793625) (lf 127558113919080) (lf 53328528793625) (lf 53328528793625)) (node (lf 57730333745161) (lf 972867685774458916) (lf 57730333745161) (lf 57730333745161)) (lf 3440961) (lf 98417699536910)) (node (node (lf 8560081976655523119240) (lf 846773490995822606) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130307497681061) (lf 990910677894496316) (lf 130307497681061) (lf 130307497681061)) (lf 7895918118056491204636) (lf 6493920521460625080328))) (node (node (node (lf 756688309476966532) (lf 972852293685411848) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 93696104730989123072213014) (lf 81371243200532) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 2089207) (lf 810742495758942252)) (node (node (lf 7969822190145161560200) (lf 972867688861466660) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 139100906021021) (lf 846764695573987360) (lf 139100906021021) (lf 139100906021021)) (lf 3227913) (lf 116555749425224)) (node (node (lf 864779649745649816) (lf 765693303332175886) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 52232775721031) (lf 8560081977201117233194) (lf 52232775721031) (lf 52232775721031)) (lf 3318163) (lf 972875937614594096)) (node (node (lf 1417261) (lf 1153024867290284046) (lf 1417261) (lf 1417261)) (node (lf 135255434215590) (lf 127558113624134) (lf 135255434215590) (lf 135255434215590)) (lf 1144000075715379228) (lf 7969687068957837836296))) (node (node (node (lf 1812111379) (lf 90169349013518) (lf 1812111379) (lf 1812111379)) (node (lf 4362543157) (lf 7969732114849716273178) (lf 4362543157) (lf 4362543157)) (lf 141304224768237) (lf 1144008871808729132)) (node (node (lf 121506840682651) (lf 1153014972491497514) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819226783) (lf 1062968270053376032) (lf 12819226783) (lf 12819226783)) (lf 3408153) (lf 136347495825504)) (node (node (lf 88255274414894044227608580) (lf 738678302235164686) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 103971162662587912732344344) (lf 846773493277622320) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 6420169582758764707864) (lf 720652915320291336)) (node (node (lf 130303739076749) (lf 1153049056546455566) (lf 130303739076749) (lf 130303739076749)) (node (lf 128108541542568) (lf 14764851294) (lf 128108541542568) (lf 128108541542568)) (lf 8412580075608140677150) (lf 1062937482116726792)))) (node (node (node (node (lf 1335443) (lf 765686710825992200) (lf 1335443) (lf 1335443)) (node (lf 62126769446957) (lf 6494019607249497178132) (lf 62126769446957) (lf 62126769446957)) (lf 70926084153393) (lf 8486313014205142695976)) (node (node (lf 7822122132367603810436) (lf 1044916486806503444) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7010609527555859234970) (lf 1153006175592890394) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 2105473) (lf 9298023803242437673012)) (node (node (lf 88521357615255) (lf 9396011078) (lf 88521357615255) (lf 88521357615255)) (node (lf 1468220762355195910) (lf 7969840206738331500580) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 3178801) (lf 135801498337328)) (node (node (lf 26940786663461) (lf 129753378226190) (lf 26940786663461) (lf 26940786663461)) (node (lf 12913288357932668993566) (lf 129754184007728) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 7822203197156533583896) (lf 74771488423944))) (node (node (node (lf 4764852231) (lf 1062952875279745032) (lf 4764852231) (lf 4764852231)) (node (lf 1466531) (lf 9445579723841686962196) (lf 1466531) (lf 1466531)) (lf 7852433461) (lf 963862685677174824)) (node (node (lf 48930482233365) (lf 846764700271607840) (lf 48930482233365) (lf 48930482233365)) (node (lf 68723839311925) (lf 990885387247632416) (lf 68723839311925) (lf 68723839311925)) (lf 141304359002305) (lf 1144019866924679232)) (node (node (lf 53330676293661) (lf 127552744915038) (lf 53330676293661) (lf 53330676293661)) (node (lf 117661972979858) (lf 120957285679140) (lf 117661972979858) (lf 117661972979858)) (lf 3162439) (lf 806241100255068180)) (node (node (lf 10994520702001000833058) (lf 96763331870734) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 134706081079461) (lf 972880880987734076) (lf 134706081079461) (lf 134706081079461)) (lf 8412471988117571960860) (lf 990873291008933896))) (node (node (node (lf 148436083138566) (lf 120955406761992) (lf 148436083138566) (lf 148436083138566)) (node (lf 1515671) (lf 6051252716781923729434) (lf 1515671) (lf 1515671)) (lf 141303956185305) (lf 9371756731943835041836)) (node (node (lf 1270046982769180699) (lf 129753379078180) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 139101174472861) (lf 1062952876890357792) (lf 139101174472861) (lf 139101174472861)) (lf 3162383) (lf 125351037239368)) (node (node (lf 15235063971) (lf 120956211331086) (lf 15235063971) (lf 15235063971)) (node (lf 1108004270019068054) (lf 8560262121186212380714) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3244399) (lf 135801497960496)) (node (node (lf 33538393350181) (lf 118753564753934) (lf 33538393350181) (lf 33538393350181)) (node (lf 62129454243881) (lf 15838593094) (lf 62129454243881) (lf 62129454243881)) (lf 756691606333358110) (lf 1062934183581794312))) (node (node (node (lf 14161191059) (lf 9395814414) (lf 14161191059) (lf 14161191059)) (node (lf 12953526453) (lf 7969786158045244817434) (lf 12953526453) (lf 12953526453)) (lf 141304224719069) (lf 7822284274044454305838)) (node (node (lf 121506572230797) (lf 120958091362352) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222010417) (lf 120957017374752) (lf 35738222010417) (lf 35738222010417)) (lf 3244315) (lf 1144040757645934694)) (node (node (lf 125905424130181) (lf 87965628104718) (lf 125905424130181) (lf 125905424130181)) (node (lf 136354006221012) (lf 96763332050992) (lf 136354006221012) (lf 136354006221012)) (lf 7895909108658213191704) (lf 846753704886894600)) (node (node (lf 26941189349391) (lf 6493947549655459119124) (lf 26941189349391) (lf 26941189349391)) (node (lf 16913375460) (lf 15839494254) (lf 16913375460) (lf 16913375460)) (lf 86868935376926) (lf 6936714436824497684488)))) (node (node (node (node (lf 2483101701) (lf 7969786148149640167432) (lf 2483101701) (lf 2483101701)) (node (lf 11216124835161333678124) (lf 765693307895758868) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 2007267) (lf 864783492264230952)) (node (node (lf 7822230220957885309060) (lf 720660612170121242) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1548349) (lf 1153006175593021466) (lf 1548349) (lf 1548349)) (lf 70927023808577) (lf 1035926877187407924)) (node (node (lf 104464343359642) (lf 140746884644934) (lf 104464343359642) (lf 104464343359642)) (node (lf 7047028807) (lf 972867685371658276) (lf 7047028807) (lf 7047028807)) (lf 3391797) (lf 16577036382)) (node (node (lf 57727649128485) (lf 846770192460890126) (lf 57727649128485) (lf 57727649128485)) (node (lf 70925010280481) (lf 1044931877956026416) (lf 70925010280481) (lf 70925010280481)) (lf 1026904284635660312) (lf 1044909887320080392))) (node (node (node (lf 9740061028098481635332) (lf 120955406434312) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 93091568025198314593337364) (lf 8560262109091584475156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 16712114357) (lf 9150620980841263448104)) (node (node (lf 84628054252196339615170568) (lf 87970326233120) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 68723570810925) (lf 792721500045443104) (lf 68723570810925) (lf 68723570810925)) (lf 141304291852480) (lf 1135012667535917120)) (node (node (lf 87046201075363972919820312) (lf 129757942481000) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 121510599237843) (lf 1153042461892804644) (lf 121510599237843) (lf 121510599237843)) (lf 3293511) (lf 1112485875721568288)) (node (node (lf 1342104577880973346) (lf 1153018270220419086) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 1099008066820260004) (lf 129757137567804) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 6641611578635998052380) (lf 666607519023661064))) (node (node (node (lf 1155209) (lf 1152996279988240392) (lf 1155209) (lf 1155209)) (node (lf 1466519) (lf 720660607472500762) (lf 1466519) (lf 1466519)) (lf 9445854497302812229816) (lf 864785693971841068)) (node (node (lf 102265185861787) (lf 846770197829746730) (lf 102265185861787) (lf 102265185861787)) (node (lf 4362592287) (lf 120957017047072) (lf 4362592287) (lf 4362592287)) (lf 3293455) (lf 1144039658134208584)) (node (node (lf 29139809902627) (lf 720660604922314766) (lf 29139809902627) (lf 29139809902627)) (node (lf 1777753) (lf 129757137420330) (lf 1777753) (lf 1777753)) (lf 3252619) (lf 103366106267708)) (node (node (lf 130303739125925) (lf 127558113624078) (lf 130303739125925) (lf 130303739125925)) (node (lf 62129454227497) (lf 120960775471192) (lf 62129454227497) (lf 62129454227497)) (lf 7084333437505344225310) (lf 6272613635771236352008))) (node (node (node (lf 7748434236364146507923) (lf 127552744914958) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526441) (lf 1062946279417839642) (lf 12953526441) (lf 12953526441)) (lf 139104664527069) (lf 95663954657326)) (node (node (lf 103914386137229) (lf 96766419386416) (lf 103914386137229) (lf 103914386137229)) (node (lf 70922862469153) (lf 1062977066146529312) (lf 70922862469153) (lf 70922862469153)) (lf 3211553) (lf 806232303356608520)) (node (node (lf 8412526040113757855906) (lf 1044923081459761166) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 136354006204568) (lf 990910677089189936) (lf 136354006204568) (lf 136354006204568)) (lf 7084261376612771282968) (lf 76974941519880)) (node (node (lf 97318524510375) (lf 720657310548230164) (lf 97318524510375) (lf 97318524510375)) (node (lf 138554371768492) (lf 140746079191134) (lf 138554371768492) (lf 138554371768492)) (lf 1134993975838244894) (lf 738665111987978248))))) (node (node (node (node (node (lf 155655) (lf 6494019600652427411464) (lf 155655) (lf 155655)) (node (lf 1450033) (lf 7969732111551181389844) (lf 1450033) (lf 1450033)) (lf 1648386740367253606) (lf 8412490009113151242280)) (node (node (lf 83417800140907063963435012) (lf 738671712144752660) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16711622809) (lf 8560262112390119358490) (lf 16711622809) (lf 16711622809)) (lf 2089087) (lf 1035923579323858990)) (node (node (lf 8117414157133615939732) (lf 103363489022012) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9445602264933595545760) (lf 9445498667844487168036) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 3260709) (lf 12013633550)) (node (node (lf 11745435815) (lf 792723697592205326) (lf 11745435815) (lf 11745435815)) (node (lf 138553297895580) (lf 9445705840024416354352) (lf 138553297895580) (lf 138553297895580)) (lf 8412471985918548705304) (lf 666607512983814152))) (node (node (node (lf 10000343173) (lf 792708308590264328) (lf 10000343173) (lf 10000343173)) (node (lf 106114751766697) (lf 8560081965106489327636) (lf 106114751766697) (lf 106114751766697)) (lf 2056419) (lf 954855485617012776)) (node (node (lf 10671546515) (lf 84671791349786) (lf 10671546515) (lf 10671546515)) (node (lf 33539064504365) (lf 738678306127511584) (lf 33539064504365) (lf 33539064504365)) (lf 70926889394241) (lf 1135006070466281524)) (node (node (lf 35736342749213) (lf 118756651941976) (lf 35736342749213) (lf 35736342749213)) (node (lf 7047159881) (lf 90167336026148) (lf 7047159881) (lf 7047159881)) (lf 3195197) (lf 16577036398)) (node (node (lf 128105521160357) (lf 129753780928526) (lf 128105521160357) (lf 128105521160357)) (node (lf 7047258149) (lf 129754989117500) (lf 7047258149) (lf 7047258149)) (lf 6346391615862070296604) (lf 5903624711100845686792))) (node (node (node (lf 9740205152083657170948) (lf 972852292611670024) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 9002857885867424759972) (lf 129757137240084) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 16443416757) (lf 783720900679024684)) (node (node (lf 6789122479188201341064) (lf 792723703766319140) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916399665325) (lf 1062946279820492832) (lf 103916399665325) (lf 103916399665325)) (lf 3326211) (lf 1144019866925006912)) (node (node (lf 106113677893785) (lf 140746884644974) (lf 106113677893785) (lf 106113677893785)) (node (lf 1098999269653364884) (lf 7969786166841337839658) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3211615) (lf 98417700093994)) (node (node (lf 102266259734699) (lf 1044938474622779406) (lf 102266259734699) (lf 102266259734699)) (node (lf 1108013067185963174) (lf 1044953867785797702) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 7084387479601361141788) (lf 6493947543058389352456))) (node (node (node (lf 1450145) (lf 81373255860238) (lf 1450145) (lf 1450145)) (node (lf 2023591) (lf 720660610156855322) (lf 2023591) (lf 2023591)) (lf 17114816699) (lf 1144008871808401452)) (node (node (lf 33537319477275) (lf 1044928581434409002) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819325103) (lf 990910676015448096) (lf 12819325103) (lf 12819325103)) (lf 3277077) (lf 139646433361992)) (node (node (lf 88255274414894044227608610) (lf 120956614033422) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 53332287332425) (lf 846773491667009584) (lf 53332287332425) (lf 53332287332425)) (lf 3383707) (lf 76974940864520)) (node (node (lf 130304812916909) (lf 7382745102) (lf 130304812916909) (lf 130304812916909)) (node (lf 108807456308923179341512744) (lf 129756868493400) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 9371729702649489375262) (lf 990879888078798856)))) (node (node (node (node (lf 1204357) (lf 765686709752250376) (lf 1204357) (lf 1204357)) (node (lf 62126769446959) (lf 1062939681945321492) (lf 62126769446959) (lf 62126769446959)) (lf 70926084202601) (lf 783718701655769128)) (node (node (lf 83418980840616371454885892) (lf 972858892768444436) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103916399583387) (lf 129757137289242) (lf 103916399583387) (lf 103916399583387)) (lf 1153061709118619838) (lf 9297996781644673400884)) (node (node (lf 52229017165851) (lf 1153024868096147516) (lf 52229017165851) (lf 52229017165851)) (node (lf 6778691657) (lf 792723700679311396) (lf 6778691657) (lf 6778691657)) (lf 3244331) (lf 98417700339754)) (node (node (lf 15503581351) (lf 120957285203982) (lf 15503581351) (lf 15503581351)) (node (lf 69825498701855) (lf 120958091116592) (lf 69825498701855) (lf 69825498701855)) (lf 6420241640352802766872) (lf 765686706262360072))) (node (node (node (lf 11074183301) (lf 990895281241817096) (lf 11074183301) (lf 11074183301)) (node (lf 434227) (lf 7969840197942238478356) (lf 434227) (lf 434227)) (lf 1728691) (lf 92366493515816)) (node (node (lf 14429642887) (lf 738678309214519328) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860077) (lf 6494019613846566944800) (lf 68723570860077) (lf 68723570860077)) (lf 70926084087873) (lf 105559559307328)) (node (node (lf 53330676293663) (lf 15839494284) (lf 53330676293663) (lf 53330676293663)) (node (lf 14430150867) (lf 8560262117887677497380) (lf 14430150867) (lf 14430150867)) (lf 3178821) (lf 98418102239246)) (node (node (lf 8560118009301034123400) (lf 96761721257998) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 134706081112293) (lf 972880879913992252) (lf 134706081112293) (lf 134706081112293)) (lf 711654509474201628) (lf 6936642379230459625480))) (node (node (node (lf 10537246853) (lf 120955406630920) (lf 10537246853) (lf 10537246853)) (node (lf 1515699) (lf 1062977065341222932) (lf 1515699) (lf 1515699)) (lf 2023655) (lf 810742497369554988)) (node (node (lf 1269787) (lf 120957286055972) (lf 1269787) (lf 1269787)) (node (lf 139101174472885) (lf 990895282852429856) (lf 139101174472885) (lf 139101174472885)) (lf 3260681) (lf 1144030862041055304)) (node (node (lf 1335331) (lf 792714901499052046) (lf 1335331) (lf 1335331)) (node (lf 103367511432038939215151126) (lf 1062946280491581482) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3342687) (lf 120958292983856)) (node (node (lf 26941055131685) (lf 118753161953294) (lf 26941055131685) (lf 26941055131685)) (node (lf 1908841) (lf 15839494214) (lf 1908841) (lf 1908841)) (lf 6346436652957855711262) (lf 990876589543866376))) (node (node (node (lf 1812127763) (lf 93467883945998) (lf 1812127763) (lf 1812127763)) (node (lf 3825639465) (lf 8560027925209495666714) (lf 3825639465) (lf 3825639465)) (lf 141304224768221) (lf 810743595270570030)) (node (node (lf 86322065875085) (lf 846773496364630064) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114325167) (lf 972865487824945184) (lf 17114325167) (lf 17114325167)) (lf 3424537) (lf 139646433362016)) (node (node (lf 99517413499043) (lf 765699900402040846) (lf 99517413499043) (lf 99517413499043)) (node (lf 136903762043093) (lf 9445579739234849751088) (lf 136903762043093) (lf 136903762043093)) (lf 6641530511643681980440) (lf 738667313829806088)) (node (node (lf 130304812884109) (lf 15838593038) (lf 130304812884109) (lf 130304812884109)) (node (lf 136355080093864) (lf 129757943136360) (lf 136355080093864) (lf 136355080093864)) (lf 864777997390446622) (lf 720650714552205320)))) (node (node (node (node (lf 89070240841860) (lf 9445498652451324379144) (lf 89070240841860) (lf 89070240841860)) (node (lf 62126769446953) (lf 7969759133148945661972) (lf 62126769446953) (lf 62126769446953)) (lf 958547) (lf 810740299420041256)) (node (node (lf 7822230220957885309074) (lf 129752305336340) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9224227824150620029098) (lf 1062977065743876122) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 70927023841401) (lf 9371810779537410097204)) (node (node (lf 105014166282395) (lf 127552744915014) (lf 105014166282395) (lf 105014166282395)) (node (lf 1468229558448218118) (lf 990895283120865316) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 3211569) (lf 16577036358)) (node (node (lf 57727112241161) (lf 90167335747598) (lf 57727112241161) (lf 57727112241161)) (node (lf 70925010329689) (lf 96764405989424) (lf 70925010329689) (lf 70925010329689)) (lf 783709904489005080) (lf 972852292208410632))) (node (node (node (lf 10134560903) (lf 846751504118808584) (lf 10134560903) (lf 10134560903)) (node (lf 1466515) (lf 81370169262100) (lf 1466515) (lf 1466515)) (lf 16980582645) (lf 1026913081534218280)) (node (node (lf 48929945329673) (lf 87970326036512) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738221912093) (lf 8560054950105794822176) (lf 35738221912093) (lf 35738221912093)) (lf 141304224751809) (lf 954868681635692608)) (node (node (lf 53330676293657) (lf 15838838878) (lf 53330676293657) (lf 53330676293657)) (node (lf 1744981) (lf 1044956070835716132) (lf 1744981) (lf 1744981)) (lf 3211591) (lf 1112485874916261908)) (node (node (lf 1342097980676988962) (lf 1044931877552914446) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 1099008067021611234) (lf 9445705846621486121020) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 6641602571436743295004) (lf 666607517949919240))) (node (node (node (lf 148437156880390) (lf 1153042460013756424) (lf 148437156880390) (lf 148437156880390)) (node (lf 2023609) (lf 6272613645666841002010) (lf 2023609) (lf 2023609)) (lf 136904835801273) (lf 7084387488397454164012)) (node (node (lf 1270046982634954770) (lf 90169349619748) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 139100905971885) (lf 846764698258341920) (lf 139100905971885) (lf 139100905971885)) (lf 3211535) (lf 126450683084872)) (node (node (lf 11476983971) (lf 1044916484389896206) (lf 11476983971) (lf 11476983971)) (node (lf 1108004270019068054) (lf 1062968270724464682) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3285391) (lf 1044933531652653104)) (node (node (lf 130304007577771) (lf 1044953867785797646) (lf 130304007577771) (lf 130304007577771)) (node (lf 66527500755017) (lf 140746079191110) (lf 66527500755017) (lf 66527500755017)) (lf 6420241643651337650206) (lf 693629116787933192))) (node (node (node (lf 10403111059) (lf 118756651761678) (lf 10403111059) (lf 10403111059)) (node (lf 12416622761) (lf 990888685379911706) (lf 12416622761) (lf 12416622761)) (lf 141304224653533) (lf 864786792409727022)) (node (node (lf 121508719730843) (lf 96766419255344) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738221944865) (lf 1044923081460269088) (lf 35738221944865) (lf 35738221944865)) (lf 3293467) (lf 1144050653250650224)) (node (node (lf 125905692565637) (lf 972865486348091406) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311374647448) (lf 1044931877553094704) (lf 119311374647448) (lf 119311374647448)) (lf 702645111196188696) (lf 76974941323272)) (node (node (lf 61026184060971) (lf 6493974571253223391252) (lf 61026184060971) (lf 61026184060971)) (node (lf 15906668716) (lf 129757942186078) (lf 15906668716) (lf 15906668716)) (lf 1144001175227007006) (lf 738665110377365512)))) (node (node (node (node (lf 73733) (lf 990888684171952136) (lf 73733) (lf 73733)) (node (lf 11216124835161333678120) (lf 6936768486617095995412) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 2007251) (lf 864783493874843688)) (node (node (lf 2080579607) (lf 738675010679635994) (lf 2080579607) (lf 2080579607)) (node (lf 35738222026805) (lf 6493992592248802672672) (lf 35738222026805) (lf 35738222026805)) (lf 70927023743073) (lf 98963563282484)) (node (node (lf 104464343359638) (lf 120960775716952) (lf 104464343359638) (lf 104464343359638)) (node (lf 4899528713) (lf 120957285482532) (lf 4899528713) (lf 4899528713)) (lf 3424565) (lf 127555362455656)) (node (node (lf 57727112224777) (lf 93463186325518) (lf 57727112224777) (lf 57727112224777)) (node (lf 15504023779) (lf 129754184138800) (lf 15504023779) (lf 15504023779)) (lf 1035911484024619032) (lf 129751498997768))) (node (node (node (lf 9740205143286557491204) (lf 1044909887320539144) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 93091568007182266614972436) (lf 1062968269248069652) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 16980549861) (lf 1116985074618597416)) (node (node (lf 84628054252200188107210760) (lf 1044923083876270112) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 95507501207548606221221916) (lf 7969786161343779700768) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 141304157634752) (lf 1144019866924875840)) (node (node (lf 10625756967207516225564) (lf 127552744964200) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 121510330785941) (lf 1044925280483524644) (lf 121510330785941) (lf 121510330785941)) (lf 3342663) (lf 98417028677664)) (node (node (lf 96218878664867) (lf 103358791122958) (lf 96218878664867) (lf 96218878664867)) (node (lf 1099008067021611172) (lf 1153042463503417404) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 7084333436405832597532) (lf 9445399573259522048008))) (node (node (node (lf 1319053) (lf 1062977064535916552) (lf 1319053) (lf 1319053)) (node (lf 1564839) (lf 7969714100451206758426) (lf 1564839) (lf 1564839)) (lf 9187586568371679461560) (lf 9298023798844391161900)) (node (node (lf 102265051635858) (lf 93467884175402) (lf 102265051635858) (lf 102265051635858)) (node (lf 8523358271) (lf 87967239028768) (lf 8523358271) (lf 8523358271)) (lf 3326223) (lf 126451354222664)) (node (node (lf 55528894275619) (lf 738675003700232206) (lf 55528894275619) (lf 55528894275619)) (node (lf 66526963769431) (lf 93465871106090) (lf 66526963769431) (lf 66526963769431)) (lf 3449251) (lf 135802303266876)) (node (node (lf 103915460059277) (lf 15839494158) (lf 103915460059277) (lf 103915460059277)) (node (lf 66528037642313) (lf 1153042465382465624) (lf 66528037642313) (lf 66528037642313)) (lf 783713201413275678) (lf 6493974564656153624584))) (node (node (node (lf 1220629) (lf 15838838798) (lf 1220629) (lf 1220629)) (node (lf 12953526425) (lf 846761398649716762) (lf 12953526425) (lf 12953526425)) (lf 139104664395965) (lf 1035923578652524590)) (node (node (lf 121506572181645) (lf 1153018271026380848) (lf 121506572181645) (lf 121506572181645)) (node (lf 96716463925156082222497824) (lf 9445777888822361391136) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 3277089) (lf 1112477078017802248)) (node (node (lf 8412490009117514285188) (lf 129753109757966) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139103053717661) (lf 972874282844225584) (lf 139103053717661) (lf 139103053717661)) (lf 711652310450946072) (lf 1044912088491556872)) (node (node (lf 96768768688294) (lf 8560009907512451268628) (lf 96768768688294) (lf 96768768688294)) (node (lf 69826572574823) (lf 129757942235240) (lf 69826572574823) (lf 69826572574823)) (lf 1144001175227203614) (lf 8560027915313891016712))))))
set_option maxRecDepth 524288 in
private def p18324 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3bc2414c7b98f613222a0c54102f900360a8800c9a1711dc1c04d0982a205a2683c21b00b2341660485149a07044402c4d0180260132038c07104d533fe004804099fb043c2d44cfb88ca0a620d3c323034d33e607f8c5a99ef099408f4cf589be32ea66bc0b919ad33ce0fc805899e307ec6054cef89ae13cc0694ced80da008c65c84e1180e034a675c06d199933a617480de982b30542af4ce78216057a672c1fb1835338e019801b064a157463e8cac99c3042c02c4cdf8ab2137266ec01b006232b42648c09197d336e086815e99b3330c02c4cd78062331a66ac2790491334e0a78c0e99a3054c0ee817e999f03c4618c07301bd069e0d38033069a30c2666c10f01a5332e601805899930ca46324cc782220e6465d8cc58276330e27f84da998313246048cba99730ce465c4cbf821a015265ec06d011132ee0888054997302d40444cb780e6009c1a180c3012932d60fd8058996705641d14cb1817232be018803e995b02cc01f4cab838a07240c382e7040532a60fa8056994f07b40168052994b11dc606445d887a09ec22e4313869a0c4a0fec1fd0389328e089805898ef024c223809486270f0c189445388a631da650c4450495327e0ac83ba993b05ec0bf83b50491326e23b83f899330d3418a455f82a2157a64bc563192b135401e4c7398e6092204ecc2b1815025e04e800f012d32461da83ad1921324e2388430875f0ebc1d48c91870a0e0c2388550991f044c02a44e98a2213a2646c009062d322e23b83f4991309dc2238248990f12fc25e846788c6124a175c2eb08ce124a612c3af184932160fa8c0a99070ec41fb4c8182a6072263fc2e7053131f629a84c8813700ac04d40a7814e02ac00b4c7b9812015260dcc1b00b5310e0a881b69863132429a83148ad30ecc12445638062305a2b0c455097d157e0fd81b681af01b406b455d87860c5a2abc3170a9b10242ac853c889b30c402d415f80620152046c08d02be11322a2c1f5037114e60898c37000e01521a7c449069d08ee117823a847f08bc11f45298466310a126c55f0499130629484c08a2714a428944f98a5213e226fc52909bd00362b1800c8a07158c28145238a9a15a2263c5570a89130e2ae8538889b1584226424d8a460932006c4c300191306263800c889b130400642c786660b1a100c44d04010f2622783c89847112c6114189889e062214dc2330535124e2268492852f08cc14b445b8896116a22cc44b08b11246226849080fb08dc03e445d88961172124c2310491063e227818e879b113c1e643c5889e0f121e3c44f078d0d4e228835286b711441ad435988a20d6263cc1dd083d0e861f483a08a97155c2a541c3802a070c06f4c7789121bda2acc54d0ab131d6244840a98e700bc0bf4c69803602dc01f44d38a52134a0d3c03318d106160d3826a82fb0614008817c89ef144427b4c7188aa0df2279c56309e531be13e830498db0fc41f7839f079931ae0d0800098d302e4191803e98c70b8c631811e98cf09fc62acc55018d319605c803e853308cc14c4c6384aa0c121abc45106ad318627f813889e313c4044856109c1317e17b821c98bb0cbc2184c5b86860e0a62cc02b01de01cc04d4c5781720002271c089099b132c023c56309c501162ae84cd0003011c000804498ab09841824c5384423146266855d0a3113962ae84e48a87157c2a14c4f827213c42b084fa989b0bdc09f4c4b80da021a624c0f90705311e0588094988b00b40ed80529887119414b4c4182a605ea293c5630a4d142e13f830485830b0428585610a49146e016815303b605ea27fc55709fd123e28585610a29120e03980da86ab054c0bf42cb8a9a146a163c0a906a90a56226848e848f0b2c232848282df08cc1638249048e0a54017816f187f01cc00b4c3d80aa00fc26ac4d50ac21322090c25504a2048261dc041187315742664c0d88963032277c25504a20462180c4ef06010a16225828508b530de08980d2986b09841854c3382920c22618c4d70a63158c2984c2f84ca0462616c035062e0154615c5390aba1362614c055000e034a28fc55f0a3d309e042823c984b0ea4218446188960a142304567889611822b2c2830096031a2a8c33d086108f6117823c89171134231848a8a8308c4167827508820922295c43f0909092e118824a823b0d0c1c0411b8236098408e448d94c60c7452e40bf891a02fa290c44b087a09ec22d451d89ce13b21e4c39f079113be29584e78aca1472262c24d0a4213aa246c4ef0abe14b2230c43708b5117e11882468873159c2a0420188c612320ffc1ff04be080220fc15303890efe29983b98aae139a122c23104890e86225843908bd0c36227818b07420f1a066c3b9083a0efa064c0cd04aa0322184c30d04a20c221e5c6bf0dde12ac3784349898a15421a2c44b050a11820d8c345083e0d220c4c189079506b60d682530361117e142845e984710e422c4c11864a3042610c5610a15307e01a8054983b00740cf80408a23131428845098a9a142260dcc03036d14362b1850c983300d460bc1f900ad305602b8c0398061432609c02503360c7c608c0330081303e0fb81b6981b10dc22e45358ac214d2290c5670a41302e01a80569813158426a4c078ac213c2602c4f31807158c26b45058aba1412600c44f031209aa0c7c18f0799) (ReplayFast.packedGroup 6 0x36bc13a4dd189b2130c68f4dcf87e20fbc1cf83bc9b9b0e042a8c3410aa1372e07b83849b9311541f84dc781e20e1a6cec3991b3937161448cce9b8704041c44dc181da037213ac3430711053606080f90712053413a80969b6703041a18db29b7f06846084dbd87360bf40a04dbb846202626dcc0c306860df26dbc0fb0711115e22b837a9b6b0a3468d42418482025a6d9c0f90129080625a82009b63112c1bd4daf9ae6025a625c0e7016608e46254ccd81fa07a2623c10f01ce311c6664da1981e123c6d04c47827201ac6234c4f821e313c675408981d6022265ec339197936b61d3863689230b942484dab83be2d3a6d4ca7d169e039c1468c7e9aa700ac0ef8d5299ff33fc0b24da782aa0e8a6d2c2f71b4131660fb8c589b470734687447588ea0e02258c2fd091212c21aac02d03b60d526d0c1f703a20872618c0ef1861367e03b80169b070f0c6c14d9d869a0e420ecc15303b1362e1e186de84870f1436f41d983b2090a62cc1d11b15313600a817a85af039c626427998b203bc68782d704f1366e005808e9b330d0c6b082789b2f361423784750aa235026cac2fd073604fa6c9c239058506160d181849b2303d41c344f1816633ac072806d09e1363e0e880e7051a346c27b8c7e8723043c1c84d8d83be0a3c0798d5100a5362e17b828d043a35b428a4d8985fa19ea363c4890d8d361e07a80dc9b0b03d41c24d8383ee10226c0c2e3060935fe17d813e9afb075c1fb41e783ce09fa69dc033196d31fe08780d485b708c411982da81bf08dc11980de88bf072463f81c4888b111422f4d0d8392320464f4ced8786332e20784890de933260108d3a817f04ac05f42ad83f6332a151c2ad054532e60118cb89983007c664443981ca33b21efc01b08710f461ef83d0921f079464142cf83ba243a13ac2cf04e90b1e22882c698e731cc0be4cb7863a15725e2c0f1196d2f0e23b8384977f03b41c24bb785c2080a5b7c48116dd2eae0f98c78876f11141db4243805e090a241c0f109052dbe07b8386921f00a40d48153076205fa174c2e9121d20e605a813a85d30ba402e883895b3078c0294a358a0a143a174c90f05d2017c56c42e985d2243a4e6c03119750ba600f82e9146a2efc07f806116de27340188bc50ac6136461c8cc918b62eda294c03119823322174c9cd00622eac5e1831f1976135465642799a1e03fc01580731a1a316406f8095070e1104174852904f2076c22f4ceb81ca33aa65ec0e5197905a600481689af7066c018801d1aea01026bcc31f062935de01580529aeb13246048ca886a70cbc1a94ce582a2339205fc09f04e602fc181427584ea35ce220845e981b12dc1408c0c9ae325bc4b9828d12b935be17784909adb30840dc4ccb9996157a20bc4711a9d0d3e20b834e950b04445424d6b835201a2183c2e3060d35a613d8248898b09ec21e845e817b131405e42d785ae0e1a62ac15102c92ba623c83f893ab2ba44bb810f13a92ba6089810d15d109fe24083f8828f09fc0a38c549acf0d0c1bb4d65983200d4615855c980b044c61b8c050da9358e02c8d050439317e0ea8c5e9ac3040c0f44d5f81ea014a6aec151181d11fe23f843080df01bc04f80d29ab7158c0fc8d5a9ab303a408682f7016635626adcd050435102e244840a83d300b40f44d598272355e661815e83d307a40294513878607dc2894d5584ca06aa6a9c0fd00a5102e20580569aa3003c06f455b851a06ea2a6c0350ab9102e26e85590815101e29e8559080d144e2a68d48899b144c2ad43c5873e0f12021c043099a021a608c033064a304463e855c99b3043466c813e822b01dc08a80da848b09dc1224243848605ea6a7c3b5075a10c26a6c1110c91352e14781c6990307746404cf59a3e00d467a853e9a9300cc18b4d4787620ff26a2c07b0669350e23c83fc898309c426046c588aa0dea24dc49b0d8a127c364449b893612a43634d4181ea0e0a69fc23903aa16da63dc05f12152656061837c8cbf00cc18f803e8adf08e42b74659801e036a065c26104a2032a32bc03319310a5e06f80db05d20a5a318c015030118b60368c368b77044c0af45b985e2124215dc995074e27a215bc10300a50ab615b82bb055a1a2a1f0c5b9054616dc14f85ba854716e415182a90c950f461f0863107a218b2324c03118f601022dcc5b90c920acc32b46538e6a08e43a042ab8556197c329829f0cb10aae69f86570556192a69fc2a5056a192204dc231046e026a69ec3b703ba0eea29ccc07181214e269dc19d047205b269cc031006a1dda370c0a9002d1b5601a805a8c7b1b5431583dd0db10f861f083d50dc10f7e1e983df07c618f269bc0350062206a69ac031008134ce01780929a6301b46954d2f80da03a46954d2d843a34146054d2b994634a66028c3680e300bc04b8095046201c2693c035062d349606f8d1501b5348e24483929a4303b406d4d1f869a0c5601a83149a3b037c00a81c889d700cc18a4439816603940368089047b13846048cda81770a3c06f40a1814209c405d84eb09da10e4273834f082e08f268dc1f7037110ce2198273056a309a181c2dd0605130604280ba87cf130429f434987ce0d2429e4d1988ca072268bc2f1092533a667484829a2b0ba42944d1381da0e0a688c06b01b5343e01580ff00a532b600d8cac9a1b)) (q (ReplayFast.packedGroup 6 0x3062396c72d0eb61ccc3974a5f87f20332185cdcf0199089617082250615138660484e08de7055c0e4463f91e60c6c478433188ce0c2a03ec0a900fa0cc41ba463b8ee623e40cf88c687cb20d457980e7151d0f661d883f087a318fc1ec83d107ae0f9431d463f87b20f4437983db0c7d28ce070810485070a0c2b2804b1aa928b622a83ee8a73043429c8c98935b005407048ef81621b1240ccb6b11de017c02e8abb103226b418f8b66943f0c6c67a49d5865630724d6c01f011a2d9c4d681a716d2273408884d9187a130c05880b309d6287c4dec34b1acd116622c8c23086e0fd24b2c11119e523fe1cf83ba9053061c101469988ee0e222f3ca9f158e329c45945e393aa297c54289648a2f007428b85190a0630e467f416d803a00f20b3c16d000a059a20dc41b1716066c428441b833a067c40f42ef88360bba289c111021e2582262c1fb0bce178c1ff85e485df109c1de40fd81fa0bba233c25f04a206aa0c1c1f51952073c0c140978822144a01fcb9916f623fc02e89bd1052119c51688ff00be2b2c01a811102be136461c84c30cae2e1c18f801f1af22e445d0803f0696343c1a181ed01620de40f78051098a025a233c46710521a6418f8b7a8d3323fc23388290d3202cc02f8aca8d331a642338829137a008c61e469991fe26f402f8acb02222e62345c31b1a3d119e02e88fe85df07bc6bb42bd85de119a157c2bd055e1a2a044c0b30111072e14981ca8d1f0c8c1a6869887cf00cc1f3865685430a8415c82b10d1d28c60598cae84e7066c0d08278847f09cc11f414d86860532278c01b09e128360e78d5c939301cc6744085886a0212021c01b0085101e69d83c3080d242e00f8dbe920f1a146b786ee906b242c4e48ba7120e017441a4907811a00d4483801f063e017c56a8111197630f426c80b10166130c51983150696359c5de46578646195a4e2c3211ac9241e5d98907065220d402e890a920f242c02e89071069264e0868c3c920f272400f8c7b15aa2ecc65884c9174e14d468f808c8873043421c48d383f6301241cc0b30d7520c600e819b00811ffe0f683f6891f1044247475f85fa0ba2046cbb9011a1ffc568408d8ebe241c687805d00c220c45b6808d03362c640f68bc0811b241c4e2805d1062023453f810d003e192418f8ba48ebf27145188907011a29fc5d2875f00ba20c23afc31f19b91d7663084da87470cac635408d938a0234418805d120d02365d2803507462ebc18d87ff15a2007c05c8c65187a132c264810b008e14c42418a310672241c18880f51782036c653806b011a2c621d1c3a31a82241a1d1c33706820cf41a18a31138a241c0118ba50ffe2b443af875d01ea0e1402e8831063e02cc6578c3d0996132408585310a6a036c6c383111a92005423283a507820e8c21847ff80be241a378c1f50e8e32a2364c399107109e6469827900be2aa213ccb370d9209e450646c991a62cfc4c98b23006a32ec02e87ff09b230e418f8cac84f3234c0158b3f01fe018402e8b110ffe264c088815f0062135c26c84db09e630e427f8cc1165e0d0c13c8a6f0d922c6c1f08b448d930bdc62346bb822230f22e3c3230066195c2e1cc7d18d114961a184a981e20e0a250c1f9043906f660181bc87c307bc15b4303859608720f4c0f303d10afe1468d6d0a4a0afa11fc12b060502161388085047d0a8e1f082a30942170c15085c489430ac415385c68933126425486bb09421bc2254c49f095e1b2224cc4ab0952126435f45f5863a359211ac6d90bea0e3c37340a9866602a403e41839806310a027c25b049e37b402783b1035d013e11a823103da329c02781828b6718740a485b29b6f12046db4def833e06743804ded846a08c401681ed02f51cce0fd874281bf03b406f448f981e07dc247821a8e5b1ccc0fb81f90e59341624984b88e8f341410c47338e6607d43a34deb806232a26f4c1e10259379e02885a8825b08d411981c8824b379c09681250b91379e2cd81290ae11a3611a82331bcd0a9615a82a50d19379e0f181c89bcb05440b5c02102d5378e11a823303ae07226efc0f501bd026e07f809a9b9707bc02942db820612040f782da993313ec09d418983120f14186817e890b11942424c8d878634ec20784078912101a388c07b1bbd1a8e22a83ea8ab711dc1fe4393821e0e4c675455583a6156a1a4c31f074e0f0c0cf83491a75154e00e819f18211026220824a836f10242a985550a1a130c64681b68a9f12241cb8395869a0e522a4c2390d4513e627c854e86270c841894547804203ac11c808682d708e40b544f787320e461a6810f0722039c2a3854909e6130c64c80d281a313dc068470f8e1e245c19389108e1f0c7418d892284d71c44387826a872713cc2a383928dcb0d0c68546df8902372a23fc47b1b9511ce239847e812b0cfc03a809487b30f4437286df07b218ba6f0c0311959377e19e83349bbb063c1f74ddb82b20f3264cc007193133860fd8ce09bb30d4419a4d199a32117a2adc1510ab5375e1e083ee9bab12041fd4dc78226348a6ddc2371b75113e227844b07dd02ee07b80ba9a2b302c2008d26999f120c6678d151b8d374e05280c69b5f0ffc3414bc7978e36bc193831d107536be5e38849063620fa5e3c32b06520c7c5e34c3d806230f266fccdf18e909d606080f90686) (ReplayFast.packedGroup 6 0x16e1d8892c8033016c01683b1125a016c0508179005e00a40ba802d00320ec40ad83f3087e0e941e283d1017e22443bd832b0dae058419d8311028614bc1a3832f181214d41088bcb13a2065c0af42119a7613ac4f08bed071a057a0cbc38d071e1b4a0b0c1970d3e199431786e70d6609bc10884a302c1065e0cb83d50cc61a7437186b1042609bc10a41978c0a184430e81970c6609b410ac4af02c30ac416f83010475050e365862707aa1b3205fc4b704b9016e0ba83b100b602fc1e283d0817f016c23883ad0762050c0178029005a006438f87210efe225449a89170b8e02fc491834b0aa20dd20a1c029076200b4051405b88e211dc0508179005e00a40ba802d00320eb41d883f3087e0e94225856708b2093c1298287192215441bb834b078e016c051877f122e02fe01984eb0a7e134c26f887d112a28c445f893f00ce305c47c40a3922e021618f877e80b711dc2b3825304ba120402d808501460ba404681b3063a2ea2051c0bf07c60f6c35282b1014502fe05f83d30c4a0ac430b40bf8c460ac430a4085810a182c1e98608810b0f8c1ed866a80b711dc22c84770ace094c05f828706ee0d2c12e805b03e631e411680690286085411a8161010a127c2018946810b1ad404285f6842b24e447281f711ed016e02d82150366103c6c58914842b220c48e8785013a35e202dc8990f0624e448d888100620c5429f84d309be28c402d88c30226344c45541098e3a1c5c1e18ccb0e5102862318179005e05d4016800f075a0ec41f9821508f211dc25a84b3190e345c17580a101c20f4408482a3121108561f98230832f18bc30282150c3905861e7858507ba0f542ce83c90b3d02fe1e7863d07921b5a051c6c107921b0a050c25f078d027e0a5850a806f00dc6cf40858a421a84138822f013e0d7416e812b010a1b3c21d836f050a1b6c369863308920e3405086e9056a129c11f80bf17f214b40cb824c814309c405180a1011a020c2e682d90cce058410882ff0a5a147c2a1834f0475028e14e82b3053e1734355837f0909021629086a104e210d404284c109da139c613843305620a7c37486670d5610dc23082470c660fcc0b186dc813f027c05185a106e21b4a113c27d044e0c12389c43b04b913be2778d808daf1b6431583d50dad1c0617c81d11b411be623b86f583ca0fe2370c0251a111a3e0fd8b4e891b0094246467f88a236c2329c19d0c1519060f583fc88e70e141c1833d08e518e60f0827e8b87170c69d462984aa094408f462181ea046a30dcdbb012a324c1c341df83be0ada2ddc05d10d514762338c6e8957066c00e82cc835f097c12881ae894b0e6c6e3448d874e3422171c2e3023d119617c81d5043910f60308902885f34641fc442d81de0812212cd290b750f5e0c383d7035d0eee2dd811300da33ba169c2db1a690a0627980d484d709ac52c828105a6295453281d514b6073421642d3850207342128a5705a6298c44e8a650467320463c8ca707620b9c11983fa85a72274169801f065609ac52c81a107762572216c27f14c110a6640815308be11941fc43bb87762972212c26b14b20a0444e81d114b607340e78a55005a0adc5304421882206846ad440d8d0235bc37343e783f2122420642d380ba1f02140c28114c609ac52c8a5d091a0b4c3e081a1003e25741ddcd3509aa0eea1ebc251040506de0fb81b6877b07b46874281913a25741408a55005a297416987c1063e007c019826b14b20eec26b84d90a1a30e4020819314ca0ec40f6835502fe299c6698a56877709ac52c8c1914cd0b6e26a805685030a043e082d380ba2272140c28114b90b360188d3509aa305a140c31f006609ac52c819b003a01044ae84c91812158c533426b80c2227212ec28108b50216042851d0981096e04c802f0775096621e8d68815f02bc3704233859a33ea118c48b07f108a60e88d1a840b00ac56c41b3879e1254207848909161b9c37a83d707b61bdc142864083570c7c6a44149809e019c0a4804f0356018439141ab84b2096c6f182050356018438341ab88520964249825b085a0f3412e811f049e06ac18f822903660184135422980c21c920d9c1fb0d061a041ff867e835710a412c849304b610b41e687610e7e1d143b18111098905260a4804f00c21be20aec229097d0526032804e8137355c09d408189120e4a027c04f0e020174389404f81021d0401d8759009e1c4a040c71300ba05243ab825b02b6093c0d5870105b6020404d842904b2124c3ad8753085a096c212874b079a31b418f83ed08aa0fcc01f84890dd21b9c25286da813705243ab815b04b6093c0d5842d08420f341de83ec81031d2c12e842f06ae1d343808323003a096c0ad824f035608c43a986570d1e0d3429b86290a6205740b183e706221d3c04083370e6a026c389414982b610b421083cf07760e9c6f7825b02b6093c0d58259046608c430d86130eb206cc3a18de90e920a7c15486210b6a052418241b38eb237bc12d815b049e06ac1e782db0366194c0f883f50c6e1084127847905a6116c01f8621095618e2329c2310c2608cc30d82db02b607bc3a4828d0ca60aa439c80ef0b690b6e3ac812d0e861cb40e9871310320b6c3a7472d8e2604b402e87010eb61d0c397872d0062305253fc05d009d29be244839b0bfd1cce506851109ba))) (q (q (ReplayFast.packedGroup 6 0x39c1cc83db05ad0aae1be82ab06f50b9625f82e509710aae19782aa894f1eec42580b50fd912761298202846f09cc11b449b816604f224cc6690bb60e3c336449789aa31a21b6c0b907320db2249c0eb0add09d61a588ee84ab09540628274890b135c02385030121088e00a822285a30b4425f447382220f1a234c111139a330c1e3446381ea09aa10ec4a3043911664708a0d1199113e37784910d7111361758d6f038d0a8624c82a1089a12b425186f6889b126c150444983ba0fe2221c3c30d0d10ee10a8828866710446c1427b83ba10a2117c27b045d088e007833282fb308c0be41878446061a21bc3ad1b4d10d61a18dc28867104c38043e780be18821e5c41307cd0d1612c818085ff0bfc699433386660aae057835a82fb14841a2817c854f17fc2fe84970bf50a960078c4c853f0a94353829f0d590a8624c83cb0dda127435c417985420aac0bc8695054e1aa2150c2f305420aaa217c1cf0dc10b4e01882d2836b07440da4417903208e44a743dd805603bc02943db89fa13ec2798c0918510c1e3148306860b094c1824237846e1dfa1eac1f308990f4e19b83cd874a0c421e3c39b1afd0e1e125844708fa0e1a1ddc1ef04fd0e4e0f18ad90022093a05fc111017d0dd601a837486b302bc1ac4391874a02421bacdd1191d0bbe1778ca882df145c0b74237846e06743b7437187aa349a0b7c41502dd0dbe09481270c3d0d3e3c681d50f250d1e22a8db8832306441e6433f8ed2195c449433b89021902198c1dd07ed0c565d588ea860703dc1fd82e708fa080c414825318e50c060f981fb18f2238a17fc00f0c610bc60f08d4a82430d0c2548120823f03ec23940a7814e047a161c2f905850bbe26e81f5060509d61ad86c4849f09fc217400d804200320a6c035049d0356086828d01ce0352090c14d024209d2120c1d5106901c6120807085bf07ac6a142dd9146120c44542d99156120c44c40f783c2375201bc0f7006d0afe19b809085730c2415886ae856b07dc15f42b3941a1eaa158c277007e0bec40c42af934a26dc50689ea854708e4348429783ee28342668c74812300840ea8090830700d40c1409181d60242143c00f1a010a1600e81a684fb078c1fb427785ee1d7a138c2f701d6364a137c1d707f109b601a81fb0aad06de0e881b684c308041148dc504d5097663c88b084b7074c2af424f9a52323a0dac1f501b30a340898ca309ae13cc28680d9001606d20ddc2ed185e080a068c0d103750936100826a848f03a41dd420f83a637920e1c5c7158505be17c822082d7028c29740a586fa02941bd412f84c20d6a095cb7d00c2247a092c1250ba6177410685ee824b04942e8820f0ba9049610582170bc902ae092812f0256049c2bb40a588863172049c0ff00e6343a048c2390117366c0b5407380e600ac61880db1392047c31480a5014e02ac63b8093038605ba001c0910006022a11fc0f100e634941c241918316064400b422b8456147211dc6db09221aba11bc2730c7508d60e2841f193d08ce18284be81e703cc6e5422f84a609dc0b9422d85de124a10ac1ff05ce32020c3c187176d084e0c384670405022600d80888423007c32f420183a236d20cbc1db0465025e192809682f30ae41574143816a050a0bbc43d16d105d6172820082e7113c6364171803a312a0a1c023197904f60728c4e8203377c6cb40d783aa332205fc11304d502b61e185568147302429a8d14810b09f419840759872330202dc1a10599013612a8c34806f0a3c0f08d1c8027004c1d881eb04fe24b2009c3b1125a004c1d887210e3e00dc076807500b6013443e893509b2130c64889170d16248a03ac4710709016e03d8296809b03b41d88721190231e414981f300f6036c085887d0daa245a01bc3b10026242402d8895074a22a40748037009a11c403a88950146008c188891700c60212051c337070101361d889091152016c44a80e900da01344738935122e21f4469893e80eb14bc60380d6809b0eb41da83b102a634f422f403785120a3464088e680270ec443e801307e6242402d8895117e03ac390871f125a11dc23889411a9e0bec49a8231127e04441cd8489006e0e4c45485ff0d7e1c4405682e280270ec4009892c806f0ec402d8895124602d4088813d09fa011c65c8007198d004e02d83b10e420eb438f8385020a0e0419b8909112a22fc0758023074a24d403a85510dea245c47c82f707f2028c0e6817302e205dc473887d0222321426b84db0a1a14c427f831102720c7c058877f0a8a01341448037002628cc23482f1023d01d619b83b100b6225449180b507321c3c1d8892300b6225401183a5062214cc263836d069a245a02dc3b10e421c7c03a892300b6245c38780bf1152050c1c2810101f2242445f84f71269050e1d8871f0e42016c05f88a900ea1c3c48b892308ee120423889411212353c19f8c49117e0e741c88934817f12a4078833f082e0e1203ac3b100ea2504372892c80eb0ec403a80bf117e050c43e892d18b624d40788111023617ca051c3ad076a0ec469e83f880eb0ec403a80a282c30c7c48b4143876202fc45f839b126902fe1d883b5075a1c84017892d01820d0c07c861a80eb0ec4496811d07621c7c39080c3076a0eb41a186e508e2353c03a825b0a42265203dc23700f6353a050c035196d) (ReplayFast.packedGroup 6 0xcfc2e1893685ff232c17f85c311a114b629689170a5a23c4208870f122a0e6436c452d863614b447c85c3126914b667a89c511ed125e0e98ce487b733d446842618062158c05c801d0336325203ac07509b1050e086814309c20162022c04509b109762a68c2b19e1093612e81c304c20f6c4bc8ae700c22b04296802d00ba1f9c2b18329003e135c24b82cd0a1a27ec0c98ccd159e2bcc65383b119a203bc1268ab48a5b01845608ae7154a134c02e87e689a70ca425543db80be09860e1891f117621e4489806711ea018c3bd83230b8624aa0e1c25d04c20f6c2a181c312ea25c44bb805d0f1600cc191897b0b8e195c4a485370a7e343c049850d09a620c44b68d6103b614b20e1c05d03861f9455f8adb0ac6136461c8c1315462bb4275c3b10ffd070e02e81c301fe024c275826b023617540fc85dd0fc62b7c25580bf1542177c62281fe8bbb170c2ee41c389d6070a2eec7e909562a9c6538af88bab2af41ba8ac2838717540e184970fc6170c3f441c3957a070c3ef45d593ee27e42e189fc8a8701841ed44eb86360ca43f143db87b622e418d88b687b721ac45e88b9116e00d4345853f09be13ac45980650eda307c2e383db0216120c44244eb8b8622f2130c05f04c2018c22ec45d0ef20c7c488445d86520c6c3bb439783f207ec46d43658ede0c8c465433f8636246217fc31b11950b7618d891484c3017c12e833f01f2098443b887b10fe2f0c441839700ce21c420986d884c3097419f80f900fe018c2ea80670bba0b740fc826105fe24545e1891d082612241cb890684c3158c26e855901f224841308bc3005e0ec400f8929059a104c178819319a2238217fc56309b2130c2758c3901f2170c2a18bc30762007c108893b059a02c41b083650826064c17f845d0dd90b7616e88f68bbb019c03f893705ba24642e1892485bb23cc478865706ea14fc16e84df19cd17563bc80670ba90cfe031833f10ee219c3b3887b0b8e21d219fc0670bba0cfc48880670bba0cfc479856309b2130c447801b059a064c1308d27078224941d883ec867f179c2b1849709b22234261833e8bcf23c444585c711ed17763bc85d58ee61df43bb85c39ba230622b7cc2b0ac5150e47b84ab11a1098647984ab1199097612e826115e222ec573832715e225e402e87e700c21754560445380c22b02130c25d04c2018c02f892d123e0cb43bd426184ba018c02f8879125a1dec03385d511e909762e1825d04c201742298aeb06521faa229c32b064e1f92130c5f304ba114c570897d15d61fac2a189ff1a1e018456285630956135c13c850d03b615bc1308ab68a87171c57b44538be609742298d0f01fe01842a1897512e2242c3c545438a8608140f685e70bba2af22f3cd650fbe154c2f34543839a150c3f184211579150e6b28ac688a717cc12e845300c2150a229c97512ee2524229878a8a8717dc3f189f90a862af22fbcd65157e1f7c22989f68be7017412e45dd9542155c559425d917e22e4193886b117e17743b688b70a9a154c29f88af09be302c12e88c08bbb21ac45f80651166359445b45c380be170a2edc85f095627a22e1c0670b8621f447c80630efe158c26c84c30efe248c48b86571269170e2e18063064e0cac3bc45c380ce018c2e185db0ece242c43a45db9aca1ddc2eac1a1003e0b322e1c87111e21dcc2a685530a7e231c26f8c0b19e207cc46d8c7911f5125e01884970ac5114e01985c282fb05f420784528ba7018c3c040ad863a02b2189c54d062621ea280c40f04d9101e472840711d90b7e1d882de85930b2421d817a84bb07cc0fd825c85a311e4168442f8a0210ba2e8cde70bad17361298bb68b3f167c45844b9874e167a116c4b905ca08b22dfca25012629e223ac90101d622321a0c34108e916860868d068b3f096c51a820e8aaf06742ab43c980a20fe2186c30d03fa0f222cec79303f220da16cc939191e0b62271c01b09c600022b7cad3199a27fa2afc1db1abd13ee27d877c81ef054c0ee80f707f611f4639455782a2073c24745438342150a2aac1f903ea2d9225ac4b503f207d45b14545835a182a05bc545017202dc5004545948202cc57740a99a1e357c054449d893a32722a1c01b059914ce48281d5119d14b64b9826b040225ba294c1e30f1d08fe216823e837b07ec65a8151037913ee3b487750ed613ec698451f83c60fea28bc46718010a0614680d1821a0a0426b8cbf0012001c06844fd88ee09ba27dc76b01d21da227cc1e310490f1e07583c689eb2d741468a8e89cb03fc622436b973a07ec5a6408f821a0ab2043c06d004208e40748c3709ea1394047836b010d0036688800c89d305c4274855489ef04346628cda89db007400d8a1089cf02fc0af44d581fa2062254cac701722e0a22bc4a907e202dc4fb42c7858e036a178c1fb18e90a3e0ac81c4818b031422b41c983c22ba2070c1e105e20a3c0e4801502ae080c17680e0899b191402885be846711546e4817307e6094c12f8232898324e44688a0d11c9116622c892681a703a4089806d1b8e13e406944b5934a07dc4f540ad83f200d405644b383ea07e447542f591ae07e4436419985ea066410c44af85ca3412256c01f0a5112a605c83f1957e20740598a20814f029c24143db817e0152053c02f01e2272405343ab88aa06a41d583f086f7)) (q (ReplayFast.packedGroup 6 0x2074510817d14e904ee0308d61024604ec07a8c45194e07fc0498123019204fc0fc8075094e20d413087ba827f206414087ad027e2852140c0b501d61a3c2b6426181d615b209dc0610276329c07f826100ea271414087ca855f07442c7428188721ec2130c327042e1f1c2568a78842f048c08684390f5a007c22b8c3c827701846b0813b1a1e076c193819f082201d4409883518b21f520cfca7d0246043441284a9003e30f209dc06102460c9c09d80cb0f5a27d400f8457132504ee03a813a819b007c4c940cb887229f205dc75d19e501161cc85388003048c030804500ba06b405d8279136e1e744eb819b01720ca400085db0996143415781e31a1e03242c240bb80ba02ec3cb898d0aa6273a05dc05d035a02ec0658411033a0c9c0cf8d0f039a155c10b80b900021344165822105ee033407e81e31339033606682bb0c6d085e294879e833f048c064858b02d702e405a8786819702ec091805d035a1e4405c819f065a0e9c06580c9129e161c14080cd103212040f78a5e81970cb40cf8d0f039a000426589b90a06078c246899a817701743c68987003e36fc4c5404580c201740228279017621245c08031033600742b18be509ae13642868c39141a00f45aa80b303c6343c51e40bb842e098405d81f902d620445e380ca82d7060c41f40cb8246078c68780c90f7202d40a187d31b1a20cc0ea85908177134c42f4045808a032c0b580bb051720ec5e38d6482d720742a98b7081971fe45858273003e0cac16640bb865612aa022c123035a032c145816b03f210444e2819d008a155c15c83e1020603f400780c9059e02ec1c942cf83fe1eac05a85828573067415c8d0f01fe08fc10281cd0b421f1215cc327074e20ac14087b082d7048c01283a7064e05ac018819f095a330432484cb021a14c418883390b7d05ae012816b07c2040c07e800f0f5a0ce421c83110f8e14bc6c680db18123384403416b90320a043d68d0f01fe08fc10281cd0f8e05ac403428b850a271402287f6850b1fcc2568b0e819706b40668285019610440ce8dac81970a1406681ad074e032c1458825033e029c30381fb1b550a2e1d38123039a343c06488250952067c2c340cb864e0e9c01281ad024620641408825145212a40cf80ff187a161c2da80cb0a160dba142cb131002011605c82730ac60cb40224281804a02d4075823906720c441df8002844b07e40cd856305ee07543a3421790462ddc1428b92832b04444b28cc30d9105f61958cdc827f07ec053413b8faa10e43dd40a780620b6c6604075806201d2037c06f10f2247c12680a711ea24ac4b284d909861a2c48940bd8d02089435940a780de247c43c824d125612b4048c0650ef501be126812300de029c03480bd121e02f40f2809110ee21f443d86f9110608c40be4091814e048c03480bd121e02f40f280a70df208c4048892912462484207839b09121bba048c091027e007c0ca40bd90fe2494053813b006202f460489cd126d04ee053878080eb01d42b140bd899233043c040a780ca029c43880bd10fe029e091806502760a041d881a907b20cec145854303f20b3c0ff8029042e24444708921120600d408881d11b1e306c452814f014e0d1210bc1f9042e048c16e8111024a18a465283f4842f1a0430682170ce50a2e18484b707e90a06492833f00ca23ea13fc123057104ee0328029027621c443f887d10ee0c9c2088875078621ec189834d0a7a1564199886f02a607741ac81890dd504ee032813b11e6248c488870f1ac9066608881988277019429640f182a631041db817e80df0934091806f00d204ec07888770ece21d4191887b069a195c29d84c70a960db46ce833710d22dbc19c8867199e120c27e810b0a9e220a078c13b01e21de44668921139a044426b850d05022384156825b039a09fc21e4281939a136c2a5811109fa24a41cd8d2281e303c409d4199821a229a0b5c0e7050103c60b580f1003a11740cac0b902461aec6588c3d122a1324085810d181214d405188a7181633c46a4848311ca101406484fd03ae08c42d1416b8eee1df422e8cf4827f1ddc69c80910efe157429d853f0a96137c3be81110a9e1b543c281fb09fa1dc209dc87f124a03c422e87810172007435d893681e30d941ed88ca812302443bb832d122d024619183210efd01be126806500de21c404880bd90ee21ec1cc887506360d3405e888305fa104c24486b309221b9a05ec4770da20d4c1c0409190fe01be29b854303f200ec09d871b0e32233448889211816044426b84dd09b6011c27985030a1a0b2c27f84590c72240c17b81d518be066410c8413032a24a423b8c8b074a0e041c2833701c6024409c888f01e2229463f806f051602f209dc2ff072a104c09d891d12760c6c2e1413b88ee322c1c08385074a0cdc1a980e302d604444b2839909b613fc09f813b05e6085c25f83a10c6a0d8c315416b922a0b740b5854c872b0bfc0fc8395090e245448e83990912241a243c1f91816135c26e84d90a1a0b2c2618c5f0d16130431c808c872b048c23b8c9b19160e040e683a5066e0e5448a8111073217e46b1868503760bdc36f8900872b302c69684d709b60bcc298854b0976121c2a6811107320e522a6c2dd004a0c422a1c8f711e623c431f8cf48a6f249419f88fa844b1734112433f9232) (ReplayFast.packedGroup 6 0x20d4049813b0fa909ee066807500ba214a065c075043e032c112c05d104906ee21c87c68197087c47d40a7877a021a03ac22501960ca400f821f06ba02e403a84ad014e30f40f981fb021a01bc5c48087005a07b463c8d5f14e1032e112821f06ba01d405381fb00de2e34043802d0376032c2af8b4e8377007c19480b9187a043403a821f037508fe1d88330847b2fbc69d8bce844b0d74126421f86ba0184037421788260bc20ecc02f190231e40a982e70876080c0ec818d187e09ea0fec35d024609320dfc1f303f207ec63c8b4a81df07746408c7902a632ac173849c80e703bc039419f8736067a0abc15703f906f607e823e8153003c05440a58cfe02920cfc413096105de5a4825d16e505c60f982d2827f35f40eb830c825330941fb40f3897a0af425f40cd86ba01ba057c41308c9023e0eb824e801b09340378123010e0174047809300c203340578d8d001a03cc2b182cf09ae02cc09440f380c203340578d8d001a202c0c1883a801b03d4510881d168e00c40fd800c815f03d412580f303f202bc0cd8563059e137405982cb145e049e17b81d5043102be0798123105a02bc3d940f3824603241f88a21092605da066c12301261fe40308b0b0ac6136461c8a071bc20c7c58e408f80ba03340158d0f039a03cc09380fd03be2a240478b56824f049c0fc8d0f039a018407f8123027e066c2b182cf09ba0b2c10c85e3023604c409b85ae827f07e468781cd01fe20b43e682f70276212c10281fe824f343c0e6806101fe29d408682ad168e08145c140f381fe29b43fc8cdb09ae13cc0798b1501fa2cc2079c0d5160a081459840cd819a03cc0818061024e1ecc5108563147e135c1c981298a1a283450b4127824e04a40fc87cd00da03946958846824f207453a806d01ca10945bf40f380c203cc3d98a2f044a2882079c0f3024e04a605982ce824f03cc0fc882d0f9a34bc42340f3903a29d40bb823d02e103365368a070ff201b40728425165902be075823905ee171405785bc810f0934037812300ba021c0498061019e048c06480cd01e602e416781bb027e363405381fb0dbe2d3a006c1bd00ae042c00684d681e7018409180c9019a03d4094819f1b1a07fc09387ab037a1eec085865901e5049e0fc80f5016a15b40df810b024e361c06d8593001e0b1402941bf9b1a06f436f8812833f048c064824b033e1ebc17b81d5037e04443db41bf83f206f46b187bb0f56104c15c419f81ea067c19c81bf022202320dfc835004a33cc0de84d7101220ac298827d06360f32094c0f50f5a02d409f8d8d100e07ec0ff856d025206f607a82ad037a07341448d511abd04fe07a824b033e2062066c285043e03d43f987a903f204fc06641298252165a09fc6df100103363f981230fea0bdc07585710ada02be5db82e10609021e02e8087019a02bc00e80b9059e04fc030807f0377048c25685be827f04341948c3c815f0174043802b019a343c0e68217015e03f40ef813f021a1f5209fc2ad102502be68781cd01fe02bc15d82ad0faa08143e240af83f2343c0e6802b01fe01840868cf3055a136c27f81bb027e02bc0588094837720d41028808815f04340e6812305ee039c16b813b06c207fc0dd81bf0b5a02bc1ab42179a1e073403087c7021a0ab427c8806819b018410b8075017229a419480cc842f018410b80fd1001085e3f987c3021a33cc26d84ff0fea0b5c1cc87fc810f01840438281042e02e4167828b095a0ce41ef8a78842f040c09180c9042e0b6c3d2810d19e61eec26b850d07260aca16dc1f9020602d415787d503de0e4c0ff87c5039e163a157c123021a03942b581bb0ad9085e3e382170636206a140c2850fe61ea43e181f90285021e03082af010e02e4167828110310b3e00e80310336325a140c281051727d41948216850303ac66b8a790172337414583de810f021c40c87af0f9216740a14087850202d40758087027e0bdc05d82bb82221f42043c7c7042e021c41042818f5a1e940fc81d505ee04340738281055a33643d5839d0573078c64d87be855f087c157828580ea0a12157c7f50fe604fc3e1424b849611042238d9085170d9c27b4281827e02e405a87ba843f02e405a87a8833f02d4249416b8222043453c413b853a048c08680e70ba213bc2664001800204ec030816b1362275c02e87970342007c60889ce82d7018409d8d61024605ac4db89c700ba1e7405c89e9194e07b407a80ff04f603240ff89a5096a0aba0b5c13b00c23584091805d064e067c208821f194e038c07a80ff019205ac13d81ff050207dc2cc4281929a1e3c1408960843f067c2088d61051620d44d3879f05ee07dc0d080b90746314410f428b864e311407180f501fe05ac4ac879f12d20a0603683390342138a0cfc7911372329c07f894f19c626ba09dc05d00c204ec0cf88491702158c26b84f305022a1c07a8ca717c90a066b08bb11ab2035451e84e516a9067e0cf80f5188a329c140807510bd0a06411836b014d067e6b0819f03f201d441987d3021a050c67987b909ae343c27981db01aa20420cfc82314f60ca400f80b9132504fe17b810d01ce02ea09dc06100ba00b409d813f01ea357c65381cd05022e0a09fc061027e343c0e681ed033e0a06210884a833f2074195819e827f04fc1458261803e05f6195805a827f)))) (q (q (q (ReplayFast.packedGroup 6 0x115403186c518e20d2c19783190376375a10ac78511b212ac18f891c8097108469d890103aa232a024c4551b9201a41f5804b034a01246ed82aa839712fc2578c630395063663c8c8103ba112410a83f708f211b414c801900f6063215dc3b107e90ae61a88d44813b027469d42b7994e078c69f840919420fea147c28f086106e616081b8856708640c9823284bb0c9412e42af83ea302c26c84c3006a074417b86f11a5a0f8c1b8422f976e12fa013c3431a16009a0efc22f1ae611141fa418d98f2054c10a8017031a080a0beca4f02fa28a207dc0fb03bd0a2e6b2882484f7120421a4255972a158c5fd4237966a259458640818736020201bc037198632ea10fcd6b1b91072e14989ad0395083611c831f0d4107f619e835a83bf12041c24169881e102a002c1a102d20014247416983ee10440d0821b091e14640048c3a8187066c00e8c390a0a05a4418409b939a136c27f8111073600dc04d80b31445026618f831d10bd009e0618027068636e46b38521044602620eccb1f063e1fea0ddc35b04aa35520dac2370c7506c61928648832f24b44ea88ce8287273426b84f3003e050c1958d4d034236a20a1cb9b152e06d45b0414187360bf42f54135925632ec45d40e1863e244a06dc0b3022227346618dbc8197007c55e8b77014f0cac41c407580c622ca01bc1111b29003e05380db0062003c03a8329003e00dc065807f00be24c446b88fd033634d42648c0919ce0b62065c0db001e017c03a88991236171c49c40a781b6029c007807500be019c19488fd01c222640ec88eb1236321426c84c301950386194800f014e017c018807518d213246048deb062a015a06dc00f00be01d40318782819701d448d8d1f1271029e05380ca819b2a345ad8bbb01b22faa064c8170fb206d442e40a780be003a01bc067001f01d40078af500ea003c01b8afb014e024c02e826b0fde0ca41ba8ae4814f003c03a8afb1402029c3f785c715c902e64fc82471599029e02e8036808b01743f6403780ea230c007c045006e003c10f806100ba029c07f8140814f01d407e8205014e02e4194801f0361011601b80db008a01d40648a4900ea0ce41ef8854819301d454840a7904e20dc40a81d1019902160e88142808b02140228103006e036c03a80a706ba032408d806101c2216c5498a4d011a35645cb40db80ba011205ac1bb1131021601b807506ba011402e80c9016a021409a8a48810b021452440b580ea003c022803700ba029c1ae80c91786046c0fe856b01b60e742bf4085816a0212022c0370089065621f88fe826f02ac2b581370b5500de10f8073032e00dc0ef80750329077e03a8854806f01d40cb821f001e029c03081df065201d407a8ca709da00c435d8c65036229345cb8b43099600dc13e8339008e140c1c8808c83bf01d442d8a1f108506c601880750d7631945cb8d7516bd065e02e821e832b12b45f6414180ea2fb450f8bd0801f003c0ca40cd840e07fc17b87d7102a07d409d400f819a003c0cb81b10196003c066820700ea0d7404980a70192077c17b820d01d629340a087bc841b03d41ae857118c60b1c6c285770aea30341af857883bf003c41a41b180ba032a0a0c0b9073204444e68cc30281065e03a88351536065c5fd404580ea011444c400f801e065603a8bf4826b0394548408586ba06c419c8572801f032c0078093019a00ac0ef810300ba358403a811b03fa081c0ff807504f616a42f0839902662d0c42d819516bd003e007835d0196040c02e80c900ea029c6b080cd040e046c0fe856b026a15f414580850af616041068a51055e2a6a145c07508f60e240708337149a2a4c1ef885a826b04d42bf40db94a6039454e400f88fe032c08180cd040e0a2c02682e31b0e036c162800f056d0a2e0668075019601740538d8d08fe0d74064820703fe01d413d859305fa2ff4256886484f701d40fa8815095a2d7a10fc0751272287c48d4137816204dc098404580ea06ec05a88ab008a24e20fec10d02222a4a0ddc0e51155065e086837a832b00c40cd8d7502d904c62bf85eb026216ba0a1c0510b1d033603a80cd173d03861cc81110afd033603080cb80ea250a05bc01d0036221a053c35d016e02d43de407586ba01d41264087990231e40a982c901dd01d610f81fd06ba032c05381bb03f203340ca81ff00ea000404383b1194e07b46b083fd0ab601741bf82770612032433b867506d2164a03ac0e1019a06ec0fc80a700ea050a0cac0e1019a06ec0fc80a700ea06540a1c05d0f6a050c3e7419581c20334065835d0002065c04340e1819a06ec0fc80a700ea087c0fe835d04f606c407081ff032a02d419c859500ba03220cac05d0f690386066827b019606ec0538075043e038402e884f0f6a20bc07581948377029c03a821f06ba01bc145805d03761eb2145c35d00de01d410f828504f70d7403780cb010e03d465340a7819601d410f80cd01fa09ec14580a7050a0acc0868cf309ae143402e880d040220ba159c05d0f9d029e1ae80a6851709ec06580cd01fa01d410f81e3040a343c071828503f201743e7882f05ee33641cc884e850b017440f427b819a07f4039c07307b9032e066805d03fa087c03a80cb03f2033413d835d010e358441a82f705021eec075819510b10a066b080ff188a07fc02e8d0f039a) (ReplayFast.packedGroup 6 0x13642988c39195e010405883128027003c0098925125e006447d891900ce01944608781126e007c18f89cd05fe1aec26c88970162130c1638d668033004c48c8013001e24944978075128a081c4a18019127a306426c8c39098600a43c0821104ea35e2014c455005206a41a383ab145a05cc0c8826504be0a1c03e8c8708fe027a03ac0130071013626e8559082607e463a40399286104c24a81f9123224dc2448907081a0e6c18f85d3118100662fa89428027003c009801780de249a009c01712620c0400c88f5007224b4009823f1256238c026877b0062007c2b184dd09b2156461c82171266372448981930589013600c801712620c0447a8039125a08fc0ff801300c6320c10f81eb12660c241648904807324c4130877b00c622ec4958d0309b2130c05089128033005c498830100320244498809d122500660f28017190624b200bc039002e0064031804d00ea01ec478839703fe23dc68184d909860284009833b19160c24158803f073619da026c04d007207e400c8063002e01ec0ff8c1909ae1374279850d05961564047868501aa02f407b801307ee0fd40e6848b0942128c34440f787860f2c16040d588ee322c15d8013078a110a05ecc1909b2130c26e82cb118a23b40508da500260cec174408f8052104c208801307ee0cec64581cd05d22314476894101aa303c0d488ad029e0f640c08bc504b1013601c804d0826104448e80131915013601c81f90032018c00b807b122a22dc0ff88df0222340c2f284dd02360b2c36f8da51201006600b80190ee600e403d87770ee2023c645801308220132047c019002e01ec3b881ff0eee00e43b981f90f0a104c026877f05761df424582d6809b0f0c18e826c802f00e400c81e500ca320c64d86fb0eee005c3bf878507860c742808770807300643c1806500321e0c03188c30e4e23f401c8477031a322c48d83f911d6004c15781eb121900e600c878300c6230c4a3808f057624e401c839b0222013424882e3054e1c4c1c0408f928e00643c1806309020c2401cc8c311fa0bf449c839b022205041768c79096619da00cc039003223f405e83b10576322c245823f1236251c0ff84b3063e1a0433e849f0d0500660f28c9b0072251c393872503ce24340f283f71922038c49c846900ce230a00bc1e502a60fdc1378157011e11c400c8016817b00e449f832b003e068405e81dd02e2107a05ec93f034212cc16940398072004c05e80f70576322c009833b07fa079408440f78072004c05e803108ee120407b839703fe0424641848b039a015c26e84d90596130c096891d063e06ac6d78680825b04b42098689043a1a12096c8f711e2122418f8682821300c447c88e71282242420982f903a20bba07bc039002607941fb40bd83ba107c64081531afa0c0a01cc03b017a00e403dc1dd025a107c64082e70406099c21d825301ee32440a9824f0892149400c808680733204175815303ba0f3c6be84fd04de055c186824f08e200640848017875a0774096815300f615446a78017057200e205ec3cf007602f414c88db0df2237c476840f080d02f605e826101b3097447840bd83f6079412e8c9b006224540b4891c816f003c05e88d5119a234446780b7115e0364032876f1196273426c8c3909860bfc1088d79062a221a06cc0b7115e044400788cd11ae233c46382f512ca135c26e84d909b613cc16584c309fe03644438ceb113e1b7c46482f7078e236423b88cb01420fe413c81cd0565036600788cd11ae02dc45788c712ca136c2a588cf06861494685889f094a236205bc8cf001e233403388c7016e09ec09040b7801e2334031876f016e221c46b88cf0e1a1c2c2b184d90986036407d88cb11920c7c0d58247059a0f0444f819307da03b41d740d991ae098413c40bd80c202f406c805f1555036603080bd01b2017440040d980c202f45a0800f16622ce406c8cf9141d036617f8b24817b036459a8b3b161a07e4182805f00ba2a943fd823704c2007c26c827909862c7c0ec82ff0356353450483c1032603f41f78b1708aa0bdc59e84130179036606c8b4300be01745568803164e273426c84c318720c1417f82111af2284418ac0b11379036606c831500be2a7a18ac0d900ba0c140fc805f0fb6007c130856304f2135c26c85311872130c5508211035635e418f80b107820d2c169831386ee064c19b83cd07d9036602e830501b21ff4587856309b230e42618b21063e08446bc8de101620d2c6b38a0a81b3048c182831301b2361429286df08ee122c5018a1304ee0c24244839b0d7d036618a80d919f227ca18accf9140503660fc896509ae136c298854b094a03643d48a13003e28146458d0b063e0f4a06cc02b01fe03f41a18d0f15b21a640e68b0701b20ba2189c3130fee273426b84f319d62c2453580db1b0a11dc594431382220bfc60f87f309ae1374279852319d61f0c6c2846b08ee067c4024305801e2cac0068b3281a70e6c06942ff80460c7c41c42f181fa0232176c2ed19ee080a170cd5310690b760cd8126810b02cc04242db83ea0bdc0e886f10c8a064c2a042d988aa37241fb846703de089c64342d789121a220bfc15303b600b4101882904a6146c2b4817e8593104c17c867a858f0d2c6bc42c5863e0102160c5f511ed0af618e8c2c85331dc413088e68377)) (q (ReplayFast.packedGroup 6 0x1ac0ef806d0612247401a807900e60fd41f6807509160f040b18319006e0e2c3494073874a0fcc03940798bb20bb432240758bda0bb433c4073823a0e0415f889a80db08cc64d406b804e0bdc00981d503f204446b1896509ae140c02384110826250464586e51a160e9415f8894804f24c447e88c300b2243417b801303aa056c48d80351272044465d84d709b2136c2818c3909fe304c3c1805b00d607cc036893f004e0e9c06b889880db24e4498890d118601b44a384770dca2f0c22a81cb020901b6088893108e60f1c0718c5b113101ae47e890d03aa230c17b89390222246c01a8cbb09b613fc26e82cb0432064c0ce893f00d608cc184894702820e6c176867680d724c4393872507ee326c1d7894701c611ca02dc1ff03e212cc2eb8c630c89016602c8931118609ec36f8899115602d4036891b029a24e202cc059116622dc45d86df04d609ec442806d03f2120445e8c0501c60e1202cc05911ea09ec36f888b114623c447b806d01ca0204602803f03920e5a02cc1f9002601644898c1909ae143450688e3039224cc2098cdf125501660fc801304f61b7c0cc805909ae13cc2868a0d0c7223944508ceb111100de34b83070bd100a665084090a3d004e05b801300c200b4014805f03da329c53f805d00b601ac6b08d0f1abe03bc2758c9b061201f401b807900ea01cc6e6407981121c0a039c06b006e07b40308c9b005a343c6b080ef03fe13ac6af805d00be01cc03c87ad10421f7c413803f01a61f1a03cc06b03da018464d805f00ba3584275802d1a1e03bc0ff803700e6329c02f8d6100c20c2401681ed1a1e03bc0ff8d5f00ba0f9c11880c905421484230817b024a053c05f885b0866203a039cc9b06122064419859d05d21f8420a82b10cf500de0f6806114fe01ac02f8d61193600b468780ef03fe13ac6af8ca701c600c4039807905d206241f3808d046200dc05f8ad7098a2ac203cc06b03da01f4030802d03da017403584eb00be329c6b08d0f1abe03bc53f8c9b0612022403a85510702018453f806b005a07b402e84eb00be329c6b08d0f1abe03bc64d8309011201d42a8847d00f2096466a837c80f3018453f806b005a07b402e84eb00be329c6b08d0f1abe03bc64d8309011201d42a8847d086201e404782510ace031c1be407980f23762047c1ed00c229fc0358c9b052a00b402f8ca71ac2343c6af84eb00e60c2407781ff0232023c230817b029e049405f8091021a2bdc1308afa81232a4c54a843314e5023e035805f03da329c02e8d611a1e00b46af806101de29fc64d8309011213ac03a847d0862154403981ff011e02a40c8837d0aca0a841e8812515fe043454c408f866a0de42b282a481131144134825704c61064211844b0492031c14d837906fe05e2039c0ef03fe206403987370e76091c3aa407380ea01cc03ec47107f101d60c4843680e7326c01f80e30aa20fdc1da8381031201d40398a2714f6091c5c94075959211a45cb40738366103c5ba81bf088501ae030806b00e60a143a884eb17160cac03a818d02ed01d60308073050a017c5608ca701c600fc5c4846909aa026a039c05d00e601d4275885080eb0174039806b0bea20f2039c06b04c2017c03984eb15e101ce018806b03f2329c07181ed00c213ac3b28beb006e2fcc0c68bcd16b60bfc52280fd07ba2eec0e880cc80d701ac2758bf080d7017442a801f00be2bd40308b8f03420cac6a68bec80b7003c02d8bdd00ba003c422806116fa01ac1308bd880d70174007884500c22df402f8ae7194e038c0f683b100d62eb407e81e91a8628ec5418bdf0166043417e80ba80d7003c11f8b5300c207fc0f68d47076201744228b7d0ac6135c286803100be2b9c16d820100e62a0a02dc05d03da017c01680611ac2343c6af805b1906000202dc00f15de21345da8a41151635645c2400180020932014c00f00522f24014801300c22de402d8013005a018403a883500d6076c0a9807d1a1e357c044808f06aa146c1d9824904a205fc0e2408f82a632aa044c153011203c41eb81c48113109c22f407d80522f3a03ac029002635845e7406b80522f3c03a80291502004c014805f15c60a7402d80f51b3236146a08d25066e01ac4208a3917aa0224270856280eb033c14e801300ea2d7427a805f03a22bcc1f280d080eb155402d80290026018402f80cf03fe2b8c17b80751b4604ea03ac0cf05ee04ec0e888131ab2286a02dc05d002500a6009805d0026018401483cf00b62fd44298b8d0ade08f202dc029079e004c030805f00b6026403a405b864a016c5cf8ac7078630b4671810d022216fa02dc325003e068402d81b1160204445fd407585162182014c01300c200a4429886110be209402f8d6103f21fb441a82f705021eec4308c1909b613fc26b84f310a6358441a80eb05ee1c14007884b006a00b442c81110c5a00dc09c87d510c602c4080845502aa0aaa014c01300c2003c0148be117ee006412a40298052004c0308bef00be358457e883517fe007c17f817d012603fc62281428053004c030800f00522fd45ed8b8d0032158a014c01300c2017c01480131ac220d402f8061001e2e0c5768be705fe28fc04980ff151231146c78b56805300a400cc4d9098600d418f83171af20f041a58018805327346058ac703f22c0200cc01f09ae) (ReplayFast.packedGroup 6 0x12402f8017007201744304039802e011400b805d009a00e400b8cf90f75013660c84d70a4e13cc00b801300ba013401b8ceb10c61f5423f8d85106a09042358270809b005c02e88588093011c00b805d1081011e00b80270026011c5bc8bd5033607e4167856309ae137428682cb141a2d440258ae30166049c1708a38808f004c00e8039002e009c023831f00922e52025c05f002d012667c8a291072017c5634047802600d4009819b003a005c5fd831f1a9a017c58040398026056c0078bdb001a2f9a013c061002f003c00b8925004e00e40338065118224643c08d39009624da01cc0171232005c4a188fb03f2003c4928027125e004c0ad80470f02018c4608c0b09ae137428682cb141a23a402684130072251441a804908aa0d0409381930615013600b894311f6004c0fc80470f02018c4608c0b09ba0b2c62f88350073005c4a188fb002607e40078925008e1e040318c0b09ae143450688e9125e009c0ad8039128a012422a847b0459011e00b8943002600d618f84aa804f005c4a1893d004e23ec20880ad1231009e00b8919002e24f44a1801300ca154c3c04017804e019c01a8017004e004c0ad80650ef600c409a84d91872065c00c8912806b005c0138065006a1494023891b1132019c3c188c305fe24e2023c02700ce005c01a86df0a4a009c0328047009e013448e88b7122a1ddc480847508d101360138017008e00d402786df0a4a0194009815b009a023445e877d11260c7c00c82391bc233c426488e5014635f4650869e809f11dc64d845502b9013600b8047079e009c0328d39009a23143c280591975013600b802700ca00d429280470dbe34e4009815b091201ac2458409009a013a035c26f07f20fd40e683a500d6044402582ad0ee101ae45a859f1109016e1348257018e19fa027c76d0eea1da41cd8548809b012c45a820d1109012e00c8cba808f005c01a8525004e01940098047116e24543bb8917111a00740534047802e00d436f8525004e019400980470eea1dfc3b4877d09721dc409f81d709fa11346768784808f154c45f893505fe225201ac027002e019400980670236079c01a8343020a01341c28bc30916013c025805b008e154c23a404b917a22141358247116900d6013801703ce019c032811b00260e0c1c08d0b01c6122c01a804b009e016c45e88bf116e0064273405b8332057c02c8a6f126a006448a40599282006448e404f82361db43be8785033229ba025c0470eda1ddc0cc83c30579011e2a988b7122a2404234891c806b1e0c49c88c3121a11a44a34017801e005a013c00f002e009c02380fb006a009c031801312621dec07084aa808f00d401380630026056c02389310a661dec210803103360b3c2b1892d1ab602c426c84130986244c0dd8932808f00d401380630026056c0908047009601340fc84fb0956013c0ea831f1201013e0318d39182e13741658013033607e46ad821908260bcc02784770ac1013e009815b0429012e023801302b6009c0908063009601364868783113222ac1238938809700d4009815b03f201342b184d90986013c0258908809f00d40fc804d004e004c0ad80470242075421088951152091c49a404d804e018c009815b008e048427d40478026056c0138121006a018c5df84770812011c0da81ad009a013c3ba877f0ed207541d382390c060fcc309404f8026056c255856309b2130c0258160809b24343c18899128e24fc0ea8239065605ba023c02701da0454689833d0026056c0908bbf081211dc23880df006a018c1ad80c5008e1c9c48687831132246c2a88c250252066c11c831f03e2184428b8cb2808f009c0318d39006a004c0fc8c1709ba0b2c0238775015e1e12023c02700c634e401a8c1709ba0b2c0fc801302b6066c16780b10cfe04a40e6821b0826085201ac02700c6004c0ad88f50ee600c447b803501f623c4090881903be006418f888b00aa323c11c810b11461a6c6908dc11a260e3c1c6807703fa0bac369403591ee004c01380630ee6007401888fd11ea013c38a88f9006a047c6db86df0856107421380d9066e228c1d3832b11b6044c18881e107aa0a3a01ac02700c6004c0ad81ad036a23dc3b988f511fa048440c888b0472091c4518bbf08ee122c204803f09121862013c02700b2004c0ad8035117622cc45a8047118a11dc6458d0b116e0d0c39983f9110a32844588bc3047204140268411117e115425f81cb030e08ca026c01303aa07e433881c1053e34b2023c01303aa07e417c84131a5a22da01ac02700b200d447b8111008e0c24158803f073612242f585b90d7d011e00988f5004a044402c881908ee322c68588f1074a0cdc1a183f9111607340758239183e135c0238503011500d60138059002600d4482808d12ca135c26c850d1872283446e803705d211dc68583f912020d0c2fa8c1312121dd45e1823308aa04140d2822f039500de0268964806b009c0fc801303aa0bdc01a80371276104c6968914806f00d449580270026322c6858915074a0cdc1a18c19090a224a01ac2f70026075401381f900b2056c088896500b6358c26e841308220b2c0938193006a24cc4968dc9046628b422a83a902e6063c0c581c4806b009c0fc801312ca137416581270326136426184d70a06011c17b81d50222358c209815b00b2))) (q (q (ReplayFast.packedGroup 6 0x1e2a08cc00d1305044e006897082230034440410d801a21f2085c00d0ecd04260068882820b00344384101801a1c2207bc00d12d103ce00689dc81e300344f140ef801a21ba076c00d12ad0386006895a81bf003443f40db801a21ea06cc00d13cd035e00689ba81ab00344d440d3801a2602068c00d13c1033e00689c0819b00344df40cb801a271a064c00d12e503160068978817f00344cd40bd801a269205dc00d12dd02e6006899e816f00344a640b5801a26d2058c00d12f502be00689a2815b00343cd40ab801a276a054c00d13c9029e00689ae814700344ba40a1801a27ba04fc00d0f0d027600689aa813700343c74099801a1e72048c00d13d9023e006897c811700344364089801a265a03ec00d12d901e6006899880ef00344c54075801a263a039c00d13b101b600689f080d700344f4405b801a1e8a02cc00d1321015e006872a80ab0034383404b82b60e1c69f4049889a198201cc413052d00de300822b099900d611080c30a3100c6032803900620034032804908ee0e14645803b006a0174031887500de00dc1e783c3063a090a018c00d007600d4018804b00ba220c026c2fd09120e6c227404b801a018c2dd4039801a017443d4035801a00c400e805d006a0e1443f800d082611dc4414035803a00c401a80390093003402e887e8073003402e80630822104c4418037801a11dc1fc887d08aa12fc17282d1044e01b201ac05d00dd00c6006805d10e1009e0068878803b003400e805d10f100760068798803303d412585b6802f0a340dc40138d7e122c35e400f861200c2006c01302b6005c01c801d004e048c030805d0776012c23b801905620c240068cf90812003c0fc803512ca00dc26e82e90596075416e80310f7d00d6007801302b6007401c80170776012c0068cf90812009c091806108ee0c24158801900ba02340ea80310f6e00d451b403181d608e42e280510c95003e009815b003a00e400b83bb0096003467c8409004e048c030847706120ac402e800f17a6023442d8a4d063e0a8a007c017003a003467c8039009611dc02e8027001e294c43282ff17ad003e01381110026056c00e8039002e0eec025800d19f2102402e812300b6018423b830905620064245847108fa0a841cd80570d260f9c08d862905da0e0c2e48ddf1ba6116c33b833d0b3604a40fa808303c62872006c01d0072005c1dd802700c2012c23b82b100320174009815b001e00344268be3176a2fa4018819b08d2036c0ea86f101c629041028b588033005c030801d0026056c0078019001a2e1200cc01d0072005c1dd80611032017469b804b004e048c67c8049007e0ac4184848b0542016407a804d02160bb402a84db09fe00641cd83c70cee1ae435f8403145500660138123002e018400e803907760124184803f0096122c150847d0562016407a804d0c52116c02e8d3702160154410801916e9016600b8039003a012c2458027024601841dd8309056200fc08d816b00af17c42f5849f0bdd01361c18373015604dc2be81330261012e1e48384809311dc1e48bc2804f005c02f8026808f0e14022c4710aa20e0a013c027008e07ec009801d008a00e400b8049009600c4030805709ae143412d83bb1031012e03087de8093009c0238013008a283428884dd0ac6060c3f14047808e005c02f8027008a012413085f50fc5012600b805f00922b8400b805f003a004c0ad8027001a011401c8adf19f2016c39f8ab30fc60eec0f183f70172118c1d74049808e005c02f801d0026056c013800d008a00e460c84d709b2149c61c8c130fd61bf437f87dd03c60eec67c83f707f2326c3f087a7075e11ac3f8823903aa038c1614047802e018402f801d0026056c013800d008a00e40a487df0e7a2abc0f18ac31a1e27dc0238ac507ee2af41d7801901ea139a023c013002e018402f83cf0aa6032a013c01d002e009c01c801300be018455c8ac903c6343c500815b07760fe456b802908ee122c0ea82390c9e1954581849f0ca1009e02280170026017c03087ef159235ec18f8ae4803b005c02e8027003a005c02f87e6804f048c00e8039002e004c0228855004e207c0fc884f0222259401b84d709ba215c28682cb141a20340f181c904fa0fe441781d505ee049c03c81930836318c25b83a91bba175a00ec0470026003c00e8049009628ec0598027059e2df2025c049008e01344e684dd0596007401c80170026003c07e812b175a07e416e4049802e011c02680490096016403082ff16e5012e0248047009a273426d854b09ae13cc088801d006200e400b801300c203f440c84971692078c216820514ee038c63f84a5051200fc0e386f3176e03cc22a804a80b301845114049808e01344e684dd0596135c286801d0072005c00981f9059e12ac01b8a0d05ba02cc02c80fd0091016618f8ba2809b00740238039002e004c02681f9059e158c05984dd05960b741788a42809b005c0308b8880972e2c2a98b72809328640e48a4a803b004c00b8061171e066c023801d17da353418f8bd0808f005c023805f15e9011e02380170096114a023c0130956005c02f831f15b900e600b8013004e00e45c68bf503f2011442982cf0ac6135c26e850d059628345ae804700962bca023c0b305ba0b84523404580ba005a01cc027002e011c1128047002e) (ReplayFast.packedGroup 6 0x326c0cf8078802b180c6c6842d0c0a0c7c03b813704720332008c02107f208fc1fb80131b1a017c02e8213195614741f481c700220a4c1758d5f097a14aa007c0131b1a10b402f8001001a00840648169002a0fdc11f8ca1001e01f40518239063e193200ac05f00ae004c6c68001001a008402e808f0822068400a818d001e151200ac00d0822004c02f80b11b1a03240108309089a046417c86c68027004c02f8001001a008402e801d08520054062814100ea0bdc0cd817d018a02ac08d810f0b9e14742ec40158042004c02f800d1936046c184844d07f2346400a801102b2064400b82b1009219741ff865a802f02c408c84130931004e02f800d004200740148429005a326c18482b107f210a464d8019082611ac00981d5002d00b60a081d500e900a602f80c5001a008402f8d0f001e00960168087194d007602f801d0776031200ec639039203f40be816b01e20204055401985d2075403c4017809a0232007c0c903aa01f2000c0210002343c00e400180ba000402f811c80030074006802100ba0064007800101321044096813507860c740db809b00f606b409381970ca5003e006802100ba006409682f7013e03ac007802d194e021c6a38d5f013611ac0a781f703a2005a007c00d0042017400c812d05ee027c0758123024e065c11c804b01ea053c15a809b0052326c007401980ba003400e81031ac218e45e181270136016c01c80ac801b05cc006814900be044c010805d02e2343c0b18ce3014d003600681310042320a006c02100ba05c400c805f014e0c7c1fc811302b605cc687863908ee1024006830905621a4200cc1730776017c08980bf02b6008402e81711032074c0128163001a13a40758153003205ca012c0211a1e05ca010c05f00ba00840538025004205c40898173063e07bc645803f016a0e6c13f4025804201441f9838502e5008602081e303de073401280210176026c09f80bd03360bdc20883a7065600d2012c1e3004a026c027803b03c600940f7813b191602ec09f82f70612027420986b2807701040f180250136066c0f7813f017607341d2804f0186146416e803b0171013e18f80b8804b01040f78a0d0a1e1414012811d025a013c1d2820f013e02b46c7814f037a0072027c025008207bc09681510866016c645801c804b01045068c210a2a143c2828c3903ee00940e6819b1826086468483a5014601040cd81ed03de0bdc13b82d9019e0ca462b402183ee28342ab8c210132023c01080ca808301440f181ff03da07bc020812a808f0cac0024041826207dc0938077026204a403e82f7063e010409285c10ce603ac184811f0dca01d2020c01f034e016201dc1cd18260c7c264803b0a6a10040d5401380f201641cd8489002500ee019801f05ee314c02040319ac204ea017c027022200c406f804f022200bc086810b007604e437c8109191a036a01dc105022201bc017810d009e01ec09c809701dd00be0b6804f008e0664085811101b600bc0c98055020a01a401d806302ea01940848413091204e418f86e680cb11545168dc908de052c1cf80a480c70514027403b833201a4017810b032601540808063011600ea031ca2d1b92018c2b0846f073e154201dc10501b60444084841309121acc105840c805f00bc0cc810a805f013c01d802f00d2011e48780de805f00bc07d80de805f04e4027811100de00bc0c480650286007c02a810100660c7c03381870082132429a8d4901be0f0421b804680cf04440378067020a344c0318157021203a417c85b2805f03040178d67044636ca032c11100de013c08081a300ca062406080f9068600bc0388d67012a04ba032c07f00ca3224088814300ce041402780550202061c09080e902ae04540c28139022e0c7c06e82e7052203bc04181f70cdd020e04182a90422132c2868228830f013c1bf81458576037a090c1211786037a090c11100ce041408484130b96022e18f813880cb050c088806f00ce0414031810908260be41c1814518660df41f486c10d660c3c35b406398e205141c1404f82da044401380df01b604840c380630272079c032814302160c7c045804f021212241cd82fb0475022e08581390116154c086412180ce018e06f811100de04e4088819d020a022c031810b063e06940868121004d069620883488243022c08280630216066c09c8033022203ec41881430242077c26481890a6a08e46a486110d3e1004109866e833b01a40138199806204420b6c06f022100f60e98c548043145416e4003847203ac01081d5033602cc003800302ca0ee400484cf0079001e05985070a120ee42688547000e05b2006c00d082d065e006834e831f00346b8418b801a1cc20c4c00d10cd061e006886a830700343cf4181801a1e820bfc00d13bd05f6006896682f700344e94179801a26e20bbc00d12fd05ce00689b282e300343c8416f801a25620b5c00d12a905a6006894882c700344a74161801a25420afc00d13950576006896082af00344344155801a25aa0a9c00d12c5053e0068788829b00344af4149801a26da0a1c00d10e5050600689c2827f00344ce413b801a268209cc00d10e904de0068952826b00343ca4133801a2742098c00d130d04b60068792825700344c24129801a2622093c00d0f190496006898c823f00344a5411d801a)) (q (ReplayFast.packedGroup 5 0x16000805f01a601740c08003000a036406884810dbe0e240aa833709e10016000810301a1000e001800101b1000e00080d101c2343c07e806100be024c07f81ed00ba057c06b80d302360554044818105ee039c087819b0b5614742d2400180c2003c0ff80050022000c000800900ea017c08f81030dbe016403e811b029a039467e40018006017c008800f0042000400681f7017602dc09d80b3020602bc005815d0236144c072813d0412169a005c1f70dbe04ea004c001001a066c001805f0022001400781ff0042002405d80b7016604ec081800b01ca1b7c0ae400b8ada0a0c2d840098336007c50681cf0a1e141468483a50c8e0ff46a18413090203c2001c011000a003c010805d0002003402f81ff000603240948161027e066c0e780b303ee1804141858e800707fc00181f703a200240b4807d033608e430082450c85002617b86450a3a319c300858f033602cc08f4003803e02ec05b812b016603ac0cd81d50472001c001816702ca0c3c004800b0085004600780211a1e04ec00680210002003c02f83dd01fa00441fb83a5000a07dc0e88013031e01f46b6819b085d004e008800d03a207dc010800100ba003c02f802b01fa343c02980e3000a07fc17b8037033601d2008c02101fa343c0a04005801e008402e8001001a017c0028d0f01fa320c00880bb0192023c0e880468023005c00a81ff0026006400881a101e5004630080110c1d00660d78c6e802f0bdc0a040138c8a19ec008c4110196074405e4005994e008402f800f03fe003400280170032041c6418c9b0612004413b8013082219ea00cc017194e008402f800f03fe00346b0801907620b7c1fe82d5018a03c42098d8880330004006801f01e606846088132802f003c00681f700620004007805f001a07dc05d80b7000a057409f82f7093602ba002c0211906001200ac1f7027500160f4802100be003c0ff800d000a02ec064808f03ee07442088646800b0034010800100ba003c65381e901ea07fc00a8147002e0cac208813b03ee00142cc81d10166058200bc0cb01da02f425a8084802b07fc00a80cb017a12d40e882f70c890056195813b000a07440a040138122032c25a82c8802302ec064811903ee074417c8644801f0084009842d004a0004006800f002610b4008805f0042017413981ad07ee0fe421f81951a1a08d414882eb0406099412980c7002a02cc07681370aa6047a00ac58d0b120ffc2c540118002003400780131b1a10b4346801f00420fdc1d4823f07f232842358011002e066c00a81d50316023406681a70282033c07a8044802f047c02c80b300ee084426880750a46) (q (ReplayFast.packedGroup 3 0xe0a000c00900020014017805f02ed0006002816f004600340078007002200bc00080038006069c0bd4011805e0004039400d801a00140078007001600bc011800302f605e4019831f1b7e32b403584cb09a2132427985310a4614d46758d4901ee0f046a08d85066e11ac188819f074a1a8c036400f80ba00ba006c061005d002e01780010141001e0038182801305fc0008026800f00040854005800200ba001c0a90003000c000805d0302006c03f806100be035c069800502be03ac0048ca70112066c11c8007056e00f406a4009800a000c000806100be034c0af80d705ee01740c080b301b204f40aa80f501a1) (ReplayFast.packedGroup 1 0x14001800100e5000e0bf8001005e0174003801f0016000c0e14001801200041a1802f01fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18324 : (runProg 6 (evenMask 217) (s18324,get4 s18324 0) p18324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h34 h38 h72 h98 h103 h104 h112 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u46 := (R u38 (R u37 (R u34 Z1910 34) 37) 38)
  have u54 := (R u38 (R u37 (R u34 Z1911 34) 37) 38)
  have u6 := (R u38 (R u37 (R u34 Z1912 34) 37) 38)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have u100 := (R u104 (R u103 (R u72 Z2044 72) 103) 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s18324 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6803 u54 54),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1198 u71 71) u119 119),(R Z7200 u119 119),(R (R Z1198 u71 71) u119 119),(R (R Z1198 u71 71) u119 119)⟩,Z2813,Z5313⟩,⟨⟨Z469,(R (R (R Z6899 u6 6) u71 71) u119 119),Z469,Z469⟩,⟨(R u91 Z1427 91),(R (R Z7367 u54 54) u99 99),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z3204,(R (R Z5547 u100 100) u120 120)⟩,⟨⟨Z716,(R (R Z6983 u6 6) u99 99),Z716,Z716⟩,⟨Z1628,(R (R Z7486 u54 54) u119 119),Z1628,Z1628⟩,Z3488,Z5982⟩,⟨⟨Z933,(R (R Z7080 u71 71) u119 119),Z933,Z933⟩,⟨(R (R (R Z2376 u102 102) u109 109) u112 112),Z7669,(R (R (R Z2376 u102 102) u109 109) u112 112),(R (R (R Z2376 u102 102) u109 109) u112 112)⟩,(R Z4933 u120 120),(R (R Z6728 u6 6) u54 54)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6824 u111 111),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1227 u8 8),Z7231,(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u121 Z2934 121),Z5367⟩,⟨⟨(R u27 Z522 27),(R Z6919 u6 6),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1502,(R Z7402 u99 99),Z1502,Z1502⟩,Z3273,(R Z5616 u100 100)⟩,⟨⟨(R (R Z776 u71 71) u111 111),(R (R Z7017 u6 6) u111 111),(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,⟨Z1826,(R (R Z7534 u99 99) u111 111),Z1826,Z1826⟩,Z3572,(R Z6088 u6 6)⟩,⟨⟨Z1008,(R (R Z7101 u46 46) u71 71),Z1008,Z1008⟩,⟨(R u121 Z2529 121),(R Z7686 u54 54),(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R Z5020 u100 100),(R (R Z6746 u71 71) u119 119)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z6853 u54 54) u99 99),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1347,(R Z7276 u119 119),Z1347,Z1347⟩,(R u121 Z2979 121),(R Z5414 u120 120)⟩,⟨⟨Z604,(R (R Z6943 u6 6) u54 54),Z604,Z604⟩,⟨Z1524,(R Z7428 u46 46),Z1524,Z1524⟩,Z3317,(R Z5739 u120 120)⟩,⟨⟨(R Z802 u8 8),(R Z7033 u6 6),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z2155,(R (R Z7558 u54 54) u111 111),Z2155,Z2155⟩,Z3716,Z6354⟩,⟨⟨Z1070,(R Z7121 u71 71),Z1070,Z1070⟩,⟨Z2594,(R (R Z7724 u54 54) u111 111),Z2594,Z2594⟩,(R Z5105 u100 100),Z6764⟩⟩,⟨⟨⟨(R u104 (R u72 Z395 72) 104),(R (R Z6881 u54 54) u119 119),(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨(R u91 Z1388 91),(R Z7301 u46 46),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z3103,Z5463⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z6964 u6 6),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1584 91),(R Z7457 u99 99),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z3412,(R Z5780 u100 100)⟩,⟨⟨Z894,(R Z7055 u71 71),Z894,Z894⟩,⟨Z2230,(R Z7627 u54 54),Z2230,Z2230⟩,Z3866,(R (R Z6582 u99 99) u111 111)⟩,⟨⟨Z1130,(R (R (R Z7161 u46 46) u71 71) u119 119),Z1130,Z1130⟩,⟨Z2665,(R (R Z7824 u54 54) u111 111),Z2665,Z2665⟩,(R Z5228 u112 112),Z6782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z6807,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1203,(R Z7209 u46 46),Z1203,Z1203⟩,(R (R Z2829 u39 39) u53 53),Z5322⟩,⟨⟨Z481,(R Z6904 u6 6),Z481,Z481⟩,⟨Z1447,(R Z7380 u54 54),Z1447,Z1447⟩,Z3219,(R Z5583 u120 120)⟩,⟨⟨Z722,(R Z6988 u6 6),Z722,Z722⟩,⟨Z1656,(R Z7503 u99 99),Z1656,Z1656⟩,Z3495,(R (R Z6032 u6 6) u71 71)⟩,⟨⟨(R u91 Z971 91),(R Z7084 u71 71),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z2381 u102 102) u112 112),(R (R Z7673 u46 46) u111 111),(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,Z4947,(R Z6732 u71 71)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6828,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u72 Z1241 72),(R Z7235 u54 54),(R u72 Z1241 72),(R u72 Z1241 72)⟩,(R u121 Z2941 121),(R Z5374 u100 100)⟩,⟨⟨(R u91 Z554 91),(R Z6928 u6 6),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1506,Z7407,Z1506,Z1506⟩,Z3281,Z5661⟩,⟨⟨Z781,(R Z7021 u6 6),Z781,Z781⟩,⟨(R u34 Z1833 34),(R Z7538 u99 99),(R u34 Z1833 34),(R u34 Z1833 34)⟩,Z3613,(R Z6100 u6 6)⟩,⟨⟨Z1031,(R (R Z7105 u71 71) u119 119),Z1031,Z1031⟩,⟨Z2568,(R (R Z7703 u99 99) u119 119),Z2568,Z2568⟩,Z5059,Z6750⟩⟩,⟨⟨⟨(R u72 Z179 72),Z6865,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1356,(R (R Z7281 u46 46) u119 119),Z1356,Z1356⟩,(R u57 (R u27 Z3015 27) 57),Z5431⟩,⟨⟨Z613,(R Z6948 u6 6),Z613,Z613⟩,⟨Z1532,(R Z7432 u119 119),Z1532,Z1532⟩,Z3351,Z5751⟩,⟨⟨(R u72 Z817 72),(R Z7038 u71 71),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R Z2169 u98 98),(R Z7572 u46 46),(R Z2169 u98 98),(R Z2169 u98 98)⟩,Z3753,Z6450⟩,⟨⟨(R (R Z1093 u69 69) u117 117),(R (R Z7125 u54 54) u71 71),(R (R Z1093 u69 69) u117 117),(R (R Z1093 u69 69) u117 117)⟩,⟨(R Z2644 u99 99),(R (R Z7779 u54 54) u99 99),(R Z2644 u99 99),(R Z2644 u99 99)⟩,(R Z5141 u112 112),Z6768⟩⟩,⟨⟨⟨(R u72 (R Z400 u71 71) 72),(R (R Z6885 u6 6) u71 71),(R u72 (R Z400 u71 71) 72),(R u72 (R Z400 u71 71) 72)⟩,⟨(R u91 Z1392 91),Z7308,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R (R Z3155 u109 109) u117 117),(R (R Z5490 u112 112) u120 120)⟩,⟨⟨Z677,(R (R Z6968 u6 6) u54 54),Z677,Z677⟩,⟨(R u91 Z1591 91),(R Z7469 u111 111),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z3418,(R Z5788 u100 100)⟩,⟨⟨Z906,(R (R Z7065 u54 54) u71 71),Z906,Z906⟩,⟨Z2236,Z7636,Z2236,Z2236⟩,Z3891,(R Z6714 u6 6)⟩,⟨⟨Z1138,(R (R Z7167 u54 54) u71 71),Z1138,Z1138⟩,⟨Z2688,(R Z7832 u119 119),Z2688,Z2688⟩,Z5246,(R Z6788 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6814,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1212,(R Z7213 u119 119),Z1212,Z1212⟩,Z2866,(R Z5342 u100 100)⟩,⟨⟨Z485,(R (R Z6911 u6 6) u46 46),Z485,Z485⟩,⟨Z1487,(R (R Z7386 u46 46) u119 119),Z1487,Z1487⟩,(R (R Z3262 u111 111) u119 119),(R Z5598 u100 100)⟩,⟨⟨Z733,(R (R Z7002 u6 6) u99 99),Z733,Z733⟩,⟨(R u34 (R Z1736 u33 33) 34),Z7508,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,Z3524,(R Z6052 u6 6)⟩,⟨⟨(R u91 Z982 91),(R (R Z7090 u71 71) u111 111),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z7677 u46 46),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,(R Z4956 u100 100),(R Z6736 u71 71)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6834 u111 111),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7243 u111 111),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u121 Z2945 121),(R Z5379 u100 100)⟩,⟨⟨Z565,(R Z6933 u6 6),Z565,Z565⟩,⟨Z1511,Z7412,Z1511,Z1511⟩,Z3288,(R Z5712 u100 100)⟩,⟨⟨Z789,(R (R (R Z7025 u6 6) u46 46) u119 119),Z789,Z789⟩,⟨(R u121 Z2100 121),(R Z7549 u54 54),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3633,(R Z6128 u71 71)⟩,⟨⟨Z1041,(R Z7111 u71 71),Z1041,Z1041⟩,⟨Z2580,Z7714,Z2580,Z2580⟩,Z5074,(R Z6755 u99 99)⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z6870 u46 46),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1379 91),(R (R Z7290 u54 54) u119 119),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u121 (R u91 Z3041 91) 121),(R Z5439 u120 120)⟩,⟨⟨(R Z639 u5 5),(R (R Z6954 u6 6) u111 111),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1540,(R Z7439 u111 111),Z1540,Z1540⟩,Z3357,(R (R Z5761 u100 100) u112 112)⟩,⟨⟨(R u1 Z836 1),(R Z7042 u71 71),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z2200,(R (R Z7602 u54 54) u99 99),Z2200,Z2200⟩,Z3799,(R Z6472 u46 46)⟩,⟨⟨Z1097,(R (R (R Z7139 u46 46) u71 71) u99 99),Z1097,Z1097⟩,⟨Z2652,(R (R (R Z7785 u46 46) u99 99) u119 119),Z2652,Z2652⟩,Z5194,(R Z6774 u111 111)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z6889 u6 6) u71 71),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1397 27),Z7320,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z3192,(R Z5517 u120 120)⟩,⟨⟨Z704,(R (R Z6973 u6 6) u99 99),Z704,Z704⟩,⟨(R u91 Z1598 91),(R Z7475 u46 46),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z3441,(R Z5851 u112 112)⟩,⟨⟨Z916,(R Z7070 u71 71),Z916,Z916⟩,⟨Z2259,(R Z7653 u99 99),Z2259,Z2259⟩,Z4910,(R Z6718 u6 6)⟩,⟨⟨Z1142,(R (R Z7171 u54 54) u71 71),Z1142,Z1142⟩,⟨(R (R Z2699 u100 100) u120 120),(R (R Z7838 u46 46) u119 119),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,Z5267,Z6792⟩⟩⟩,⟨⟨⟨⟨Z35,Z6818,Z35,Z35⟩,⟨(R Z1222 u8 8),(R Z7221 u46 46),(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u121 Z2930 121),Z5351⟩,⟨⟨Z509,(R (R Z6915 u6 6) u119 119),Z509,Z509⟩,⟨Z1496,Z7394,Z1496,Z1496⟩,Z3269,(R Z5609 u100 100)⟩,⟨⟨(R Z771 u71 71),(R (R (R Z7006 u6 6) u54 54) u99 99),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z7517 u111 111),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,Z3547,(R Z6073 u6 6)⟩,⟨⟨Z1000,(R Z7094 u71 71),Z1000,Z1000⟩,⟨Z2442,(R Z7681 u111 111),Z2442,Z2442⟩,(R Z4975 u120 120),(R (R Z6742 u46 46) u71 71)⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z6838,(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,⟨Z1324,(R (R Z7262 u54 54) u99 99),Z1324,Z1324⟩,(R u121 Z2974 121),Z5405⟩,⟨⟨Z583,(R Z6939 u6 6),Z583,Z583⟩,⟨Z1515,(R Z7421 u119 119),Z1515,Z1515⟩,(R (R Z3311 u112 112) u120 120),(R (R Z5734 u112 112) u120 120)⟩,⟨⟨(R Z798 u8 8),(R (R (R Z7029 u6 6) u111 111) u119 119),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u34 Z2132 34),(R (R Z7554 u46 46) u54 54),(R u34 Z2132 34),(R u34 Z2132 34)⟩,Z3645,Z6246⟩,⟨⟨(R (R Z1066 u5 5) u53 53),(R (R Z7115 u54 54) u71 71),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R Z2590 u98 98),(R (R Z7718 u46 46) u111 111),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z5090,Z6760⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z6875 u54 54) u111 111),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z1383 91),Z7295,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z3099,Z5452⟩,⟨⟨(R (R Z644 u5 5) u45 45),(R Z6958 u6 6),(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨Z1546,Z7443,Z1546,Z1546⟩,Z3385,(R (R (R Z5770 u100 100) u112 112) u120 120)⟩,⟨⟨(R u65 Z875 65),(R (R Z7050 u54 54) u71 71),(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R (R Z2221 u99 99) u111 111),(R Z7616 u119 119),(R (R Z2221 u99 99) u111 111),(R (R Z2221 u99 99) u111 111)⟩,Z3824,(R Z6482 u54 54)⟩,⟨⟨Z1126,(R (R Z7155 u54 54) u71 71),Z1126,Z1126⟩,⟨Z2656,(R Z7819 u46 46),Z2656,Z2656⟩,Z5211,Z6778⟩⟩,⟨⟨⟨(R u65 Z447 65),(R (R (R Z6895 u6 6) u46 46) u71 71),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1423 91),(R Z7338 u111 111),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z3199,Z5536⟩,⟨⟨Z710,(R Z6978 u6 6),Z710,Z710⟩,⟨Z1621,(R (R Z7480 u54 54) u111 111),Z1621,Z1621⟩,Z3449,(R Z5954 u6 6)⟩,⟨⟨Z929,(R (R Z7076 u46 46) u71 71),Z929,Z929⟩,⟨(R Z2272 u112 112),(R (R Z7657 u54 54) u99 99),(R Z2272 u112 112),(R Z2272 u112 112)⟩,Z4918,(R Z6724 u6 6)⟩,⟨⟨Z1158,(R Z7193 u99 99),Z1158,Z1158⟩,⟨(R (R (R Z2803 u102 102) u117 117) u120 120),(R Z7845 u111 111),(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R (R Z2803 u102 102) u117 117) u120 120)⟩,(R (R Z5294 u112 112) u120 120),Z6799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6804 u119 119),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1199 u71 71) u119 119),Z7203,(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,Z2815,Z5314⟩,⟨⟨Z471,(R (R Z6900 u6 6) u71 71),Z471,Z471⟩,⟨(R u91 Z1428 91),(R Z7377 u46 46),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z3206,(R Z5550 u100 100)⟩,⟨⟨Z717,(R Z6985 u6 6),Z717,Z717⟩,⟨Z1629,(R Z7488 u119 119),Z1629,Z1629⟩,Z3489,Z5988⟩,⟨⟨Z934,(R Z7081 u71 71),Z934,Z934⟩,⟨(R (R (R Z2377 u102 102) u109 109) u112 112),(R Z7670 u54 54),(R (R (R Z2377 u102 102) u109 109) u112 112),(R (R (R Z2377 u102 102) u109 109) u112 112)⟩,Z4938,(R (R Z6729 u6 6) u119 119)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z6825,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1232,(R Z7232 u46 46),Z1232,Z1232⟩,(R u121 Z2935 121),Z5368⟩,⟨⟨(R u27 Z531 27),(R Z6920 u6 6),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1503,Z7404,Z1503,Z1503⟩,Z3274,(R Z5637 u112 112)⟩,⟨⟨Z777,(R Z7018 u6 6),Z777,Z777⟩,⟨Z1827,(R Z7535 u99 99),Z1827,Z1827⟩,Z3575,(R (R Z6090 u6 6) u54 54)⟩,⟨⟨Z1019,(R (R Z7102 u71 71) u111 111),Z1019,Z1019⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z7699 u46 46) u99 99),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,(R Z5053 u120 120),(R Z6747 u71 71)⟩⟩,⟨⟨⟨Z165,(R (R Z6854 u99 99) u119 119),Z165,Z165⟩,⟨Z1350,(R (R Z7278 u46 46) u111 111),Z1350,Z1350⟩,(R u121 Z2980 121),Z5418⟩,⟨⟨Z606,(R (R Z6944 u6 6) u119 119),Z606,Z606⟩,⟨Z1526,(R Z7429 u111 111),Z1526,Z1526⟩,Z3319,(R Z5743 u120 120)⟩,⟨⟨(R u72 Z805 72),(R (R (R Z7034 u6 6) u54 54) u119 119),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z2156,(R (R Z7559 u111 111) u119 119),Z2156,Z2156⟩,Z3719,Z6402⟩,⟨⟨Z1073,(R (R Z7122 u46 46) u71 71),Z1073,Z1073⟩,⟨Z2600,(R Z7726 u111 111),Z2600,Z2600⟩,Z5115,Z6765⟩⟩,⟨⟨⟨(R u104 (R u72 Z397 72) 104),(R Z6882 u54 54),(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨(R u91 Z1389 91),Z7303,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u121 Z3132 121),(R Z5468 u100 100)⟩,⟨⟨Z671,(R (R Z6965 u6 6) u46 46),Z671,Z671⟩,⟨(R u91 Z1585 91),(R (R Z7458 u54 54) u99 99),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z3413,(R Z5782 u100 100)⟩,⟨⟨Z898,(R Z7056 u71 71),Z898,Z898⟩,⟨Z2232,(R Z7628 u119 119),Z2232,Z2232⟩,Z3868,(R (R Z6594 u99 99) u119 119)⟩,⟨⟨Z1131,(R (R Z7162 u46 46) u71 71),Z1131,Z1131⟩,⟨Z2666,(R (R Z7825 u111 111) u119 119),Z2666,Z2666⟩,Z5230,(R Z6784 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6811,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1206,(R Z7210 u111 111),Z1206,Z1206⟩,(R (R Z2830 u39 39) u53 53),(R Z5323 u120 120)⟩,⟨⟨Z482,(R Z6905 u6 6),Z482,Z482⟩,⟨Z1450,(R Z7381 u119 119),Z1450,Z1450⟩,(R (R Z3258 u111 111) u119 119),Z5587⟩,⟨⟨Z724,(R (R Z6989 u6 6) u54 54),Z724,Z724⟩,⟨Z1657,Z7505,Z1657,Z1657⟩,Z3517,(R Z6046 u6 6)⟩,⟨⟨(R u91 Z977 91),(R (R Z7086 u71 71) u99 99),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2388,(R Z7674 u46 46),Z2388,Z2388⟩,(R Z4948 u120 120),(R Z6733 u71 71)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6830 u99 99),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u72 Z1244 72),(R Z7236 u119 119),(R u72 Z1244 72),(R u72 Z1244 72)⟩,(R u121 Z2942 121),(R (R Z5375 u100 100) u112 112)⟩,⟨⟨(R u91 Z555 91),(R (R Z6930 u6 6) u119 119),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1507,(R Z7408 u54 54),Z1507,Z1507⟩,Z3282,(R Z5671 u100 100)⟩,⟨⟨Z783,(R (R (R Z7022 u6 6) u46 46) u111 111),Z783,Z783⟩,⟨(R u34 Z1834 34),(R Z7546 u46 46),(R u34 Z1834 34),(R u34 Z1834 34)⟩,Z3615,(R Z6112 u71 71)⟩,⟨⟨Z1036,(R Z7106 u71 71),Z1036,Z1036⟩,⟨Z2571,(R Z7704 u99 99),Z2571,Z2571⟩,Z5062,Z6751⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z6866 u54 54),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1358,(R Z7282 u46 46),Z1358,Z1358⟩,(R u121 (R u91 Z3029 91) 121),Z5432⟩,⟨⟨Z616,(R (R Z6950 u6 6) u99 99),Z616,Z616⟩,⟨Z1535,Z7433,Z1535,Z1535⟩,Z3352,(R Z5756 u100 100)⟩,⟨⟨(R u72 Z820 72),(R Z7039 u71 71),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z2170,(R Z7573 u111 111),Z2170,Z2170⟩,Z3754,(R Z6458 u99 99)⟩,⟨⟨(R (R Z1094 u69 69) u117 117),(R (R Z7126 u71 71) u119 119),(R (R Z1094 u69 69) u117 117),(R (R Z1094 u69 69) u117 117)⟩,⟨(R (R Z2645 u99 99) u119 119),(R (R (R Z7782 u46 46) u99 99) u111 111),(R (R Z2645 u99 99) u119 119),(R (R Z2645 u99 99) u119 119)⟩,(R (R Z5153 u100 100) u120 120),(R Z6770 u99 99)⟩⟩,⟨⟨⟨Z406,(R (R Z6886 u6 6) u71 71),Z406,Z406⟩,⟨(R u91 Z1393 91),(R Z7311 u99 99),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z3158,(R Z5499 u120 120)⟩,⟨⟨Z683,(R (R Z6969 u6 6) u119 119),Z683,Z683⟩,⟨(R u91 Z1592 91),Z7470,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z3432,(R Z5828 u120 120)⟩,⟨⟨Z908,(R (R Z7066 u71 71) u119 119),Z908,Z908⟩,⟨Z2238,(R Z7637 u46 46),Z2238,Z2238⟩,Z4904,(R Z6715 u6 6)⟩,⟨⟨Z1139,(R (R Z7168 u71 71) u119 119),Z1139,Z1139⟩,⟨(R (R Z2694 u100 100) u120 120),(R (R Z7833 u46 46) u111 111),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,(R Z5261 u112 112),Z6789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6815 u54 54),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1214,Z7214,Z1214,Z1214⟩,Z2868,Z5346⟩,⟨⟨Z506,(R (R Z6912 u6 6) u111 111),Z506,Z506⟩,⟨Z1493,(R (R Z7390 u111 111) u119 119),Z1493,Z1493⟩,(R (R Z3263 u111 111) u119 119),(R Z5601 u112 112)⟩,⟨⟨Z739,(R (R (R Z7003 u6 6) u46 46) u99 99),Z739,Z739⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z7509 u54 54),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,Z3525,(R Z6054 u6 6)⟩,⟨⟨Z989,(R Z7091 u71 71),Z989,Z989⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z7678 u111 111),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,Z4968,(R Z6737 u71 71)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6835,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z7245 u54 54),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u57 Z2952 57),(R Z5381 u100 100)⟩,⟨⟨Z576,(R Z6934 u6 6),Z576,Z576⟩,⟨Z1512,(R Z7414 u99 99),Z1512,Z1512⟩,Z3291,(R (R Z5713 u100 100) u120 120)⟩,⟨⟨Z790,(R (R Z7026 u6 6) u46 46),Z790,Z790⟩,⟨(R u121 Z2106 121),(R Z7550 u119 119),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3637,(R (R Z6162 u71 71) u119 119)⟩,⟨⟨Z1042,(R (R Z7112 u46 46) u71 71),Z1042,Z1042⟩,⟨Z2582,(R Z7715 u54 54),Z2582,Z2582⟩,(R Z5078 u100 100),Z6757⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z6871 u46 46) u54 54),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u91 Z1380 91),(R Z7292 u119 119),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z3069,Z5441⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R Z6955 u6 6),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1541,Z7440,Z1541,Z1541⟩,Z3359,(R Z5767 u100 100)⟩,⟨⟨(R u65 Z862 65),(R (R Z7044 u71 71) u99 99),(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R (R Z2217 u99 99) u111 111),(R Z7612 u46 46),(R (R Z2217 u99 99) u111 111),(R (R Z2217 u99 99) u111 111)⟩,Z3820,(R Z6474 u111 111)⟩,⟨⟨Z1100,(R (R (R Z7142 u54 54) u71 71) u99 99),Z1100,Z1100⟩,⟨Z2653,(R (R (R Z7789 u99 99) u111 111) u119 119),Z2653,Z2653⟩,Z5197,Z6775⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z6890 u6 6) u71 71),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1400 27),(R Z7327 u111 111),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z3194,(R Z5532 u100 100)⟩,⟨⟨Z705,(R Z6975 u6 6),Z705,Z705⟩,⟨Z1606,(R (R Z7476 u46 46) u54 54),Z1606,Z1606⟩,Z3443,(R Z5863 u120 120)⟩,⟨⟨Z922,(R Z7071 u71 71),Z922,Z922⟩,⟨Z2265,(R (R Z7654 u46 46) u99 99),Z2265,Z2265⟩,Z4912,(R Z6719 u6 6)⟩,⟨⟨Z1148,Z7174,Z1148,Z1148⟩,⟨Z2797,(R Z7839 u46 46),Z2797,Z2797⟩,(R (R Z5270 u100 100) u112 112),Z6794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6820 u99 99),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1224 u8 8),(R Z7224 u54 54),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u121 Z2931 121),Z5357⟩,⟨⟨Z510,(R Z6916 u6 6),Z510,Z510⟩,⟨Z1499,(R (R Z7395 u54 54) u119 119),Z1499,Z1499⟩,Z3270,(R (R Z5610 u100 100) u112 112)⟩,⟨⟨(R (R Z772 u71 71) u111 111),(R (R (R Z7007 u6 6) u99 99) u119 119),(R (R Z772 u71 71) u111 111),(R (R Z772 u71 71) u111 111)⟩,⟨(R u34 Z1820 34),Z7518,(R u34 Z1820 34),(R u34 Z1820 34)⟩,Z3550,(R Z6075 u6 6)⟩,⟨⟨Z1001,(R Z7095 u71 71),Z1001,Z1001⟩,⟨Z2445,(R Z7682 u54 54),Z2445,Z2445⟩,(R Z5005 u112 112),(R (R Z6743 u71 71) u111 111)⟩⟩,⟨⟨⟨Z141,(R Z6849 u99 99),Z141,Z141⟩,⟨Z1329,(R Z7272 u46 46),Z1329,Z1329⟩,(R u121 Z2975 121),(R Z5408 u120 120)⟩,⟨⟨Z588,(R (R Z6940 u6 6) u46 46),Z588,Z588⟩,⟨Z1517,Z7423,Z1517,Z1517⟩,(R (R Z3314 u112 112) u120 120),(R Z5735 u112 112)⟩,⟨⟨(R Z799 u8 8),(R (R Z7030 u6 6) u111 111),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u34 Z2137 34),(R (R Z7555 u46 46) u119 119),(R u34 Z2137 34),(R u34 Z2137 34)⟩,Z3647,Z6248⟩,⟨⟨(R (R Z1067 u5 5) u53 53),(R (R Z7116 u71 71) u119 119),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R Z2591 u98 98),(R Z7719 u46 46),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z5091,(R Z6761 u54 54)⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),(R (R Z6876 u111 111) u119 119),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u91 Z1384 91),Z7296,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z3100,Z5459⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z6959 u6 6),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1551,(R Z7454 u99 99),Z1551,Z1551⟩,Z3386,(R (R Z5773 u100 100) u112 112)⟩,⟨⟨Z883,(R (R Z7051 u71 71) u119 119),Z883,Z883⟩,⟨(R (R Z2222 u99 99) u111 111),(R Z7619 u46 46),(R (R Z2222 u99 99) u111 111),(R (R Z2222 u99 99) u111 111)⟩,Z3825,(R Z6486 u119 119)⟩,⟨⟨Z1127,(R (R (R Z7158 u46 46) u71 71) u111 111),Z1127,Z1127⟩,⟨Z2657,(R (R Z7820 u46 46) u54 54),Z2657,Z2657⟩,(R Z5218 u120 120),Z6779⟩⟩,⟨⟨⟨(R u65 Z450 65),(R (R (R Z6896 u6 6) u71 71) u111 111),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1424 91),Z7339,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z3200,(R Z5538 u120 120)⟩,⟨⟨Z713,(R (R Z6979 u6 6) u54 54),Z713,Z713⟩,⟨Z1622,(R (R Z7481 u111 111) u119 119),Z1622,Z1622⟩,Z3469,(R Z5956 u6 6)⟩,⟨⟨Z930,(R (R Z7077 u71 71) u111 111),Z930,Z930⟩,⟨(R (R Z2274 u100 100) u112 112),(R Z7659 u99 99),(R (R Z2274 u100 100) u112 112),(R (R Z2274 u100 100) u112 112)⟩,Z4921,(R (R Z6725 u6 6) u46 46)⟩,⟨⟨Z1164,(R Z7196 u46 46),Z1164,Z1164⟩,⟨(R (R Z2804 u102 102) u117 117),(R (R (R Z7846 u54 54) u111 111) u119 119),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,(R Z5295 u112 112),(R Z6800 u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6805,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1200 u71 71) u119 119),(R Z7206 u99 99),(R (R Z1200 u71 71) u119 119),(R (R Z1200 u71 71) u119 119)⟩,Z2824,(R Z5317 u100 100)⟩,⟨⟨Z475,(R Z6902 u6 6),Z475,Z475⟩,⟨(R u91 Z1429 91),(R Z7378 u111 111),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z3207,(R (R Z5568 u112 112) u120 120)⟩,⟨⟨Z718,(R (R Z6986 u6 6) u46 46),Z718,Z718⟩,⟨Z1653,Z7494,Z1653,Z1653⟩,Z3491,(R Z6020 u54 54)⟩,⟨⟨Z935,(R Z7082 u71 71),Z935,Z935⟩,⟨(R (R (R Z2379 u102 102) u109 109) u112 112),(R Z7671 u119 119),(R (R (R Z2379 u102 102) u109 109) u112 112),(R (R (R Z2379 u102 102) u109 109) u112 112)⟩,(R Z4942 u100 100),(R Z6730 u6 6)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R Z6826 u54 54),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u72 Z1235 72),(R Z7233 u111 111),(R u72 Z1235 72),(R u72 Z1235 72)⟩,(R u121 Z2938 121),(R Z5369 u120 120)⟩,⟨⟨(R u91 Z544 91),(R Z6925 u6 6),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1504,(R Z7405 u46 46),Z1504,Z1504⟩,Z3278,(R Z5643 u120 120)⟩,⟨⟨Z778,(R (R Z7019 u6 6) u54 54),Z778,Z778⟩,⟨Z1828,(R (R Z7536 u54 54) u99 99),Z1828,Z1828⟩,Z3598,(R (R Z6094 u6 6) u119 119)⟩,⟨⟨Z1025,(R Z7103 u71 71),Z1025,Z1025⟩,⟨Z2541,(R (R Z7700 u99 99) u111 111),Z2541,Z2541⟩,Z5057,Z6748⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z6863 u46 46),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1354,(R Z7279 u46 46),Z1354,Z1354⟩,(R u121 Z2981 121),Z5420⟩,⟨⟨Z610,(R Z6945 u6 6),Z610,Z610⟩,⟨Z1528,Z7430,Z1528,Z1528⟩,Z3326,(R Z5747 u120 120)⟩,⟨⟨(R u72 Z814 72),(R (R Z7035 u6 6) u54 54),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R Z2165 u98 98),(R Z7561 u54 54),(R Z2165 u98 98),(R Z2165 u98 98)⟩,Z3729,(R Z6414 u99 99)⟩,⟨⟨(R (R Z1091 u69 69) u117 117),(R (R Z7123 u71 71) u111 111),(R (R Z1091 u69 69) u117 117),(R (R Z1091 u69 69) u117 117)⟩,⟨(R (R Z2641 u99 99) u119 119),(R Z7732 u119 119),(R (R Z2641 u99 99) u119 119),(R (R Z2641 u99 99) u119 119)⟩,Z5116,Z6766⟩⟩,⟨⟨⟨(R u104 (R u72 Z398 72) 104),(R Z6883 u119 119),(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨(R u91 Z1390 91),(R Z7304 u54 54),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u121 Z3138 121),(R (R Z5469 u100 100) u120 120)⟩,⟨⟨Z672,(R (R Z6966 u6 6) u111 111),Z672,Z672⟩,⟨(R u91 Z1586 91),(R (R Z7459 u99 99) u119 119),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z3415,(R (R Z5783 u100 100) u120 120)⟩,⟨⟨Z904,(R Z7061 u71 71),Z904,Z904⟩,⟨Z2233,(R (R Z7630 u54 54) u119 119),Z2233,Z2233⟩,Z3875,(R Z6660 u46 46)⟩,⟨⟨Z1134,(R (R (R Z7164 u54 54) u71 71) u111 111),Z1134,Z1134⟩,⟨Z2667,(R Z7827 u54 54),Z2667,Z2667⟩,(R Z5231 u120 120),Z6786⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z6812 u46 46),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1208,Z7211,Z1208,Z1208⟩,(R Z2831 u39 39),(R Z5330 u100 100)⟩,⟨⟨Z483,(R (R Z6908 u6 6) u99 99),Z483,Z483⟩,⟨Z1455,(R Z7384 u46 46),Z1455,Z1455⟩,(R Z3259 u119 119),(R Z5594 u120 120)⟩,⟨⟨Z726,(R (R Z6990 u6 6) u119 119),Z726,Z726⟩,⟨Z1658,(R Z7506 u46 46),Z1658,Z1658⟩,Z3519,(R Z6048 u6 6)⟩,⟨⟨(R u91 Z979 91),(R Z7088 u71 71),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2389,(R (R Z7675 u46 46) u54 54),Z2389,Z2389⟩,Z4951,(R Z6734 u71 71)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6832,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1249 u120 120),Z7237,(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R u121 Z2943 121),(R Z5377 u100 100)⟩,⟨⟨(R u91 Z557 91),(R Z6931 u6 6),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1508,(R Z7409 u119 119),Z1508,Z1508⟩,Z3283,(R Z5703 u120 120)⟩,⟨⟨Z784,(R (R Z7023 u6 6) u46 46),Z784,Z784⟩,⟨Z1838,(R Z7547 u111 111),Z1838,Z1838⟩,Z3616,(R Z6118 u71 71)⟩,⟨⟨Z1038,(R Z7107 u71 71),Z1038,Z1038⟩,⟨Z2574,(R Z7712 u46 46),Z2574,Z2574⟩,Z5065,Z6752⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z6867 u119 119),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u27 Z1377 27),(R (R Z7285 u111 111) u119 119),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u121 (R u91 Z3038 91) 121),(R Z5433 u100 100)⟩,⟨⟨Z617,(R Z6952 u6 6),Z617,Z617⟩,⟨Z1536,(R Z7435 u99 99),Z1536,Z1536⟩,Z3353,(R (R Z5757 u100 100) u120 120)⟩,⟨⟨(R Z826 u112 112),(R Z7040 u71 71),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z2175,Z7574,Z2175,Z2175⟩,Z3756,Z6466⟩,⟨⟨Z1095,(R Z7127 u71 71),Z1095,Z1095⟩,⟨(R (R Z2646 u99 99) u119 119),(R (R Z7783 u46 46) u99 99),(R (R Z2646 u99 99) u119 119),(R (R Z2646 u99 99) u119 119)⟩,(R Z5156 u100 100),Z6772⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R Z6887 u6 6) u71 71),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1395 27),Z7313,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z3186,(R Z5505 u120 120)⟩,⟨⟨Z701,(R Z6970 u6 6),Z701,Z701⟩,⟨(R u91 Z1596 91),(R Z7471 u54 54),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z3433,(R (R Z5847 u112 112) u120 120)⟩,⟨⟨Z909,(R Z7068 u71 71),Z909,Z909⟩,⟨Z2245,(R Z7638 u111 111),Z2245,Z2245⟩,Z4907,(R Z6716 u6 6)⟩,⟨⟨Z1140,(R Z7169 u71 71),Z1140,Z1140⟩,⟨(R (R Z2696 u100 100) u120 120),(R (R (R Z7835 u46 46) u111 111) u119 119),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,Z5262,(R Z6790 u54 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6816 u119 119),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1216,Z7215,Z1216,Z1216⟩,Z2877,Z5347⟩,⟨⟨Z507,(R Z6913 u6 6),Z507,Z507⟩,⟨Z1494,(R Z7391 u111 111),Z1494,Z1494⟩,Z3264,Z5606⟩,⟨⟨Z751,(R (R (R Z7004 u6 6) u99 99) u111 111),Z751,Z751⟩,⟨(R (R Z1787 u33 33) u39 39),Z7515,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,Z3545,(R Z6056 u6 6)⟩,⟨⟨Z990,(R (R Z7092 u54 54) u71 71),Z990,Z990⟩,⟨(R Z2407 u39 39),(R (R Z7679 u54 54) u111 111),(R Z2407 u39 39),(R Z2407 u39 39)⟩,Z4970,(R (R Z6739 u71 71) u99 99)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6836 u54 54),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7247,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u57 Z2956 57),(R Z5390 u112 112)⟩,⟨⟨Z578,(R Z6935 u6 6),Z578,Z578⟩,⟨Z1513,(R Z7417 u46 46),Z1513,Z1513⟩,Z3294,(R Z5716 u100 100)⟩,⟨⟨Z793,(R (R Z7027 u6 6) u111 111),Z793,Z793⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z7552 u46 46) u111 111),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3642,Z6186⟩,⟨⟨(R Z1063 u5 5),(R (R Z7113 u71 71) u111 111),(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z2585,(R Z7716 u119 119),Z2585,Z2585⟩,Z5082,(R Z6758 u46 46)⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z6872 u46 46) u119 119),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z1381 91),Z7293,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z3095,Z5442⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R (R Z6956 u6 6) u54 54),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1542,(R Z7441 u54 54),Z1542,Z1542⟩,Z3382,(R (R Z5768 u100 100) u112 112)⟩,⟨⟨(R u65 Z866 65),(R (R Z7047 u46 46) u71 71),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z2219 u111 111),Z7614,(R Z2219 u111 111),(R Z2219 u111 111)⟩,Z3821,(R Z6476 u111 111)⟩,⟨⟨Z1106,(R (R Z7153 u71 71) u111 111),Z1106,Z1106⟩,⟨Z2654,(R (R (R Z7794 u54 54) u99 99) u119 119),Z2654,Z2654⟩,(R Z5204 u120 120),(R Z6776 u54 54)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R (R (R Z6892 u6 6) u71 71) u99 99),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1421 91),Z7336,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z3196,Z5533⟩,⟨⟨Z706,(R (R Z6976 u6 6) u46 46),Z706,Z706⟩,⟨Z1617,(R (R Z7477 u46 46) u119 119),Z1617,Z1617⟩,Z3445,(R Z5865 u120 120)⟩,⟨⟨Z925,(R (R Z7073 u71 71) u99 99),Z925,Z925⟩,⟨(R (R Z2270 u100 100) u112 112),(R (R Z7655 u99 99) u111 111),(R (R Z2270 u100 100) u112 112),(R (R Z2270 u100 100) u112 112)⟩,Z4913,(R Z6720 u6 6)⟩,⟨⟨Z1151,Z7176,Z1151,Z1151⟩,⟨(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R (R Z7840 u46 46) u54 54) u119 119),(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R (R Z2800 u102 102) u117 117) u120 120)⟩,(R (R Z5273 u100 100) u120 120),Z6795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6822,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1225 u8 8),(R Z7225 u119 119),(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u121 Z2932 121),(R Z5363 u100 100)⟩,⟨⟨Z511,(R Z6917 u6 6),Z511,Z511⟩,⟨Z1500,(R Z7397 u119 119),Z1500,Z1500⟩,Z3271,(R Z5612 u100 100)⟩,⟨⟨(R (R Z774 u71 71) u111 111),(R (R Z7008 u6 6) u99 99),(R (R Z774 u71 71) u111 111),(R (R Z774 u71 71) u111 111)⟩,⟨(R u34 Z1821 34),(R Z7532 u99 99),(R u34 Z1821 34),(R u34 Z1821 34)⟩,Z3564,(R (R Z6084 u6 6) u111 111)⟩,⟨⟨Z1002,(R Z7096 u71 71),Z1002,Z1002⟩,⟨Z2454,(R Z7683 u119 119),Z2454,Z2454⟩,(R Z5015 u100 100),(R Z6744 u71 71)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z6850 u46 46) u99 99),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1330,Z7274,Z1330,Z1330⟩,(R u121 Z2976 121),Z5409⟩,⟨⟨Z589,(R (R Z6941 u6 6) u111 111),Z589,Z589⟩,⟨Z1518,(R Z7425 u99 99),Z1518,Z1518⟩,(R (R Z3315 u112 112) u120 120),(R Z5736 u112 112)⟩,⟨⟨Z800,(R (R Z7031 u6 6) u54 54),Z800,Z800⟩,⟨Z2144,(R Z7556 u46 46),Z2144,Z2144⟩,Z3649,Z6304⟩,⟨⟨(R (R Z1068 u5 5) u53 53),(R Z7117 u71 71),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R Z2592 u98 98),(R (R Z7720 u46 46) u54 54),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z5102,(R Z6762 u119 119)⟩⟩,⟨⟨⟨(R u104 (R u72 Z392 72) 104),(R Z6877 u111 111),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u91 Z1385 91),(R Z7298 u99 99),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z3101,(R Z5460 u120 120)⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z6960 u6 6),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u27 Z1559 27),(R (R Z7455 u46 46) u99 99),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z3388,(R Z5778 u100 100)⟩,⟨⟨Z885,(R Z7053 u71 71),Z885,Z885⟩,⟨Z2223,(R (R Z7620 u46 46) u54 54),Z2223,Z2223⟩,Z3854,(R Z6514 u111 111)⟩,⟨⟨Z1128,(R (R Z7159 u46 46) u71 71),Z1128,Z1128⟩,⟨Z2660,(R (R Z7821 u46 46) u119 119),Z2660,Z2660⟩,Z5224,Z6780⟩⟩,⟨⟨⟨Z455,(R (R Z6897 u6 6) u71 71),Z455,Z455⟩,⟨(R u91 Z1425 91),(R Z7340 u54 54),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z3201,(R (R Z5544 u100 100) u112 112)⟩,⟨⟨Z714,(R (R Z6980 u6 6) u119 119),Z714,Z714⟩,⟨Z1626,(R Z7483 u54 54),Z1626,Z1626⟩,Z3470,Z5970⟩,⟨⟨Z931,(R Z7078 u71 71),Z931,Z931⟩,⟨(R (R Z2275 u100 100) u112 112),(R Z7667 u46 46),(R (R Z2275 u100 100) u112 112),(R (R Z2275 u100 100) u112 112)⟩,Z4926,(R (R Z6726 u6 6) u111 111)⟩,⟨⟨Z1175,(R Z7197 u111 111),Z1175,Z1175⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z7848 u111 111) u119 119),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,(R Z5296 u112 112),(R Z6801 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6806,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1201,Z7208,Z1201,Z1201⟩,(R (R Z2827 u39 39) u53 53),Z5321⟩,⟨⟨Z480,(R Z6903 u6 6),Z480,Z480⟩,⟨(R u91 Z1430 91),Z7379,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z3211,(R Z5577 u120 120)⟩,⟨⟨Z720,(R (R Z6987 u6 6) u111 111),Z720,Z720⟩,⟨Z1655,Z7500,Z1655,Z1655⟩,Z3493,(R (R Z6030 u6 6) u71 71)⟩,⟨⟨(R u91 Z967 91),(R Z7083 u71 71),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z2380 u102 102) u109 109),Z7672,(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,Z4946,(R Z6731 u71 71)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6827 u119 119),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1238,Z7234,Z1238,Z1238⟩,(R u121 Z2939 121),(R Z5373 u100 100)⟩,⟨⟨(R u91 Z550 91),(R (R Z6927 u6 6) u111 111),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1505,(R Z7406 u111 111),Z1505,Z1505⟩,Z3280,(R Z5648 u120 120)⟩,⟨⟨Z780,(R (R Z7020 u6 6) u119 119),Z780,Z780⟩,⟨(R u34 Z1832 34),(R (R Z7537 u99 99) u119 119),(R u34 Z1832 34),(R u34 Z1832 34)⟩,Z3599,(R (R Z6096 u6 6) u119 119)⟩,⟨⟨Z1030,(R (R Z7104 u54 54) u71 71),Z1030,Z1030⟩,⟨(R u34 Z2557 34),(R (R Z7702 u54 54) u99 99),(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z5058,Z6749⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z6864 u111 111),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1355,(R (R Z7280 u46 46) u54 54),Z1355,Z1355⟩,(R u121 Z2982 121),(R Z5427 u120 120)⟩,⟨⟨Z612,(R Z6947 u6 6),Z612,Z612⟩,⟨Z1531,(R Z7431 u54 54),Z1531,Z1531⟩,Z3327,(R Z5749 u120 120)⟩,⟨⟨Z815,(R (R Z7036 u6 6) u119 119),Z815,Z815⟩,⟨(R Z2168 u98 98),Z7571,(R Z2168 u98 98),(R Z2168 u98 98)⟩,Z3752,(R Z6442 u119 119)⟩,⟨⟨(R (R Z1092 u69 69) u117 117),(R Z7124 u71 71),(R (R Z1092 u69 69) u117 117),(R (R Z1092 u69 69) u117 117)⟩,⟨(R Z2642 u119 119),(R Z7778 u99 99),(R Z2642 u119 119),(R Z2642 u119 119)⟩,Z5127,Z6767⟩⟩,⟨⟨⟨(R u104 (R u72 Z399 72) 104),(R (R Z6884 u6 6) u71 71),(R u104 (R u72 Z399 72) 104),(R u104 (R u72 Z399 72) 104)⟩,⟨(R u91 Z1391 91),(R Z7305 u119 119),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u121 Z3144 121),(R Z5472 u100 100)⟩,⟨⟨Z674,(R Z6967 u6 6),Z674,Z674⟩,⟨(R u91 Z1590 91),(R Z7468 u46 46),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z3417,(R (R Z5785 u100 100) u120 120)⟩,⟨⟨Z905,(R (R Z7062 u46 46) u71 71),Z905,Z905⟩,⟨Z2234,(R Z7634 u99 99),Z2234,Z2234⟩,Z3881,(R (R Z6713 u6 6) u71 71)⟩,⟨⟨Z1136,(R (R (R Z7165 u71 71) u111 111) u119 119),Z1136,Z1136⟩,⟨Z2670,(R (R Z7830 u54 54) u119 119),Z2670,Z2670⟩,Z5234,(R Z6787 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6813 u111 111),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1210,(R Z7212 u54 54),Z1210,Z1210⟩,Z2864,(R Z5336 u120 120)⟩,⟨⟨Z484,(R Z6910 u6 6),Z484,Z484⟩,⟨Z1481,(R (R Z7385 u46 46) u54 54),Z1481,Z1481⟩,(R Z3260 u111 111),Z5596⟩,⟨⟨Z728,(R Z6991 u6 6),Z728,Z728⟩,⟨(R u34 Z1726 34),(R Z7507 u111 111),(R u34 Z1726 34),(R u34 Z1726 34)⟩,Z3521,(R Z6050 u6 6)⟩,⟨⟨(R u91 Z980 91),(R (R Z7089 u46 46) u71 71),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2392,(R (R Z7676 u46 46) u119 119),Z2392,Z2392⟩,Z4952,(R Z6735 u71 71)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6833 u46 46),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7241,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u121 Z2944 121),(R (R Z5378 u100 100) u120 120)⟩,⟨⟨(R u91 Z558 91),(R Z6932 u6 6),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1509,Z7411,Z1509,Z1509⟩,Z3284,(R (R Z5710 u100 100) u112 112)⟩,⟨⟨Z787,(R (R (R Z7024 u6 6) u46 46) u54 54),Z787,Z787⟩,⟨(R u121 Z2093 121),Z7548,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3632,(R Z6122 u71 71)⟩,⟨⟨Z1040,(R (R Z7109 u71 71) u99 99),Z1040,Z1040⟩,⟨Z2578,(R Z7713 u111 111),Z2578,Z2578⟩,(R Z5066 u112 112),Z6753⟩⟩,⟨⟨⟨(R u72 Z284 72),(R (R Z6869 u46 46) u111 111),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u91 Z1378 91),(R Z7287 u54 54),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u121 (R u91 Z3040 91) 121),(R Z5436 u112 112)⟩,⟨⟨Z618,(R (R Z6953 u6 6) u46 46),Z618,Z618⟩,⟨Z1539,(R Z7438 u46 46),Z1539,Z1539⟩,Z3355,(R Z5760 u100 100)⟩,⟨⟨Z830,(R Z7041 u71 71),Z830,Z830⟩,⟨Z2193,(R Z7575 u54 54),Z2193,Z2193⟩,Z3757,(R Z6470 u46 46)⟩,⟨⟨Z1096,(R (R Z7138 u71 71) u99 99),Z1096,Z1096⟩,⟨Z2647,(R (R (R Z7784 u46 46) u54 54) u99 99),Z2647,Z2647⟩,Z5193,(R Z6773 u46 46)⟩⟩,⟨⟨⟨(R u1 Z417 1),(R (R Z6888 u6 6) u71 71),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1396 27),Z7316,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z3187,(R Z5511 u100 100)⟩,⟨⟨Z702,(R Z6971 u6 6),Z702,Z702⟩,⟨(R u91 Z1597 91),(R Z7472 u119 119),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z3434,(R (R Z5849 u112 112) u120 120)⟩,⟨⟨Z914,(R Z7069 u71 71),Z914,Z914⟩,⟨Z2252,Z7642,Z2252,Z2252⟩,Z4908,(R Z6717 u6 6)⟩,⟨⟨Z1141,(R (R (R Z7170 u54 54) u71 71) u119 119),Z1141,Z1141⟩,⟨(R (R Z2698 u100 100) u120 120),(R (R Z7837 u46 46) u54 54),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,(R Z5264 u120 120),(R Z6791 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z6817,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1219,Z7220,Z1219,Z1219⟩,(R u57 Z2917 57),(R Z5348 u120 120)⟩,⟨⟨Z508,(R (R Z6914 u6 6) u54 54),Z508,Z508⟩,⟨Z1495,(R Z7392 u54 54),Z1495,Z1495⟩,Z3265,Z5607⟩,⟨⟨Z753,(R (R Z7005 u6 6) u99 99),Z753,Z753⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z7516 u46 46),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,Z3546,(R (R Z6068 u6 6) u99 99)⟩,⟨⟨Z999,(R (R Z7093 u71 71) u119 119),Z999,Z999⟩,⟨Z2441,(R (R Z7680 u111 111) u119 119),Z2441,Z2441⟩,(R Z4972 u112 112),(R Z6741 u71 71)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6837 u119 119),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7260 u99 99) u111 111),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u121 Z2973 121),(R Z5404 u120 120)⟩,⟨⟨Z580,(R (R Z6937 u6 6) u99 99),Z580,Z580⟩,⟨Z1514,Z7419,Z1514,Z1514⟩,Z3303,(R Z5721 u120 120)⟩,⟨⟨Z796,(R (R (R Z7028 u6 6) u54 54) u111 111),Z796,Z796⟩,⟨Z2117,(R Z7553 u46 46),Z2117,Z2117⟩,Z3644,Z6188⟩,⟨⟨(R (R Z1065 u5 5) u53 53),(R Z7114 u71 71),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R Z2588 u98 98),Z7717,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z5089,(R Z6759 u111 111)⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R Z6873 u46 46),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z1382 91),Z7294,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z3098,Z5443⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R (R Z6957 u6 6) u119 119),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨Z1544,(R Z7442 u119 119),Z1544,Z1544⟩,Z3384,(R (R Z5769 u100 100) u112 112)⟩,⟨⟨(R u65 Z868 65),(R Z7049 u71 71),(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R Z2220 u99 99),(R Z7615 u54 54),(R Z2220 u99 99),(R Z2220 u99 99)⟩,Z3823,Z6478⟩,⟨⟨Z1125,(R Z7154 u71 71),Z1125,Z1125⟩,⟨Z2655,(R (R Z7796 u99 99) u119 119),Z2655,Z2655⟩,Z5208,(R Z6777 u119 119)⟩⟩,⟨⟨⟨(R u65 Z443 65),(R (R Z6894 u6 6) u71 71),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1422 91),(R Z7337 u46 46),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z3198,(R Z5535 u112 112)⟩,⟨⟨Z707,(R (R Z6977 u6 6) u111 111),Z707,Z707⟩,⟨Z1620,(R Z7479 u111 111),Z1620,Z1620⟩,Z3447,(R Z5870 u120 120)⟩,⟨⟨Z928,(R Z7075 u71 71),Z928,Z928⟩,⟨(R (R Z2271 u100 100) u112 112),(R Z7656 u99 99),(R (R Z2271 u100 100) u112 112),(R (R Z2271 u100 100) u112 112)⟩,(R Z4914 u112 112),(R (R Z6722 u6 6) u99 99)⟩,⟨⟨Z1152,Z7190,Z1152,Z1152⟩,⟨(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R Z7843 u54 54) u111 111),(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R (R Z2802 u102 102) u117 117) u120 120)⟩,(R Z5276 u100 100),(R Z6797 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z6823 u46 46),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z1226 u8 8),Z7227,(R Z1226 u8 8),(R Z1226 u8 8)⟩,(R u121 Z2933 121),(R Z5366 u112 112)⟩,⟨⟨(R u27 Z518 27),(R Z6918 u6 6),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1501,Z7399,Z1501,Z1501⟩,Z3272,(R (R Z5613 u100 100) u120 120)⟩,⟨⟨(R (R Z775 u71 71) u111 111),(R (R Z7016 u6 6) u46 46),(R (R Z775 u71 71) u111 111),(R (R Z775 u71 71) u111 111)⟩,⟨(R u34 Z1822 34),(R (R Z7533 u46 46) u99 99),(R u34 Z1822 34),(R u34 Z1822 34)⟩,Z3566,(R Z6086 u6 6)⟩,⟨⟨Z1005,(R (R Z7098 u71 71) u99 99),Z1005,Z1005⟩,⟨(R u121 Z2516 121),(R (R Z7685 u54 54) u119 119),(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R Z5016 u100 100),(R (R Z6745 u54 54) u71 71)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z6852 u99 99),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1331,(R Z7275 u54 54),Z1331,Z1331⟩,(R u121 Z2977 121),(R Z5412 u120 120)⟩,⟨⟨Z590,(R Z6942 u6 6),Z590,Z590⟩,⟨Z1521,Z7427,Z1521,Z1521⟩,(R (R Z3316 u112 112) u120 120),(R Z5737 u112 112)⟩,⟨⟨(R Z801 u8 8),(R (R Z7032 u6 6) u119 119),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z2150,(R Z7557 u111 111),Z2150,Z2150⟩,Z3651,(R Z6314 u99 99)⟩,⟨⟨Z1069,(R (R Z7119 u71 71) u99 99),Z1069,Z1069⟩,⟨(R Z2593 u98 98),(R Z7722 u46 46),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z5104,Z6763⟩⟩,⟨⟨⟨(R u104 (R u72 Z394 72) 104),(R Z6878 u54 54),(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨(R u91 Z1387 91),Z7300,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z3102,Z5462⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z6962 u6 6) u99 99),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u27 Z1560 27),(R (R Z7456 u99 99) u111 111),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z3390,(R (R Z5779 u100 100) u120 120)⟩,⟨⟨Z892,(R Z7054 u71 71),Z892,Z892⟩,⟨Z2229,(R (R Z7625 u111 111) u119 119),Z2229,Z2229⟩,Z3861,(R Z6516 u111 111)⟩,⟨⟨Z1129,(R (R (R Z7160 u46 46) u54 54) u71 71),Z1129,Z1129⟩,⟨Z2664,(R Z7822 u46 46),Z2664,Z2664⟩,(R Z5225 u100 100),Z6781⟩⟩,⟨⟨⟨Z459,(R (R (R Z6898 u6 6) u54 54) u71 71),Z459,Z459⟩,⟨(R u91 Z1426 91),(R Z7348 u111 111),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z3203,(R Z5546 u100 100)⟩,⟨⟨Z715,(R Z6981 u6 6),Z715,Z715⟩,⟨Z1627,Z7485,Z1627,Z1627⟩,Z3472,Z5972⟩,⟨⟨Z932,(R (R Z7079 u54 54) u71 71),Z932,Z932⟩,⟨Z2374,(R Z7668 u111 111),Z2374,Z2374⟩,(R Z4930 u112 112),(R Z6727 u6 6)⟩,⟨⟨(R (R Z1197 u71 71) u119 119),Z7198,(R (R Z1197 u71 71) u119 119),(R (R Z1197 u71 71) u119 119)⟩,⟨Z2811,(R (R Z7849 u54 54) u119 119),Z2811,Z2811⟩,(R Z5297 u112 112),Z6802⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18324 ok18324)

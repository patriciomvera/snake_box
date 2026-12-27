import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s12718 : Store4 := (node (node (node (node (node (lf 57349) (lf 103915996946589) (lf 3342685) (lf 107759522054158)) (node (lf 83418980840616371656237060) (lf 2039961) (lf 9298194940028278063156) (lf 8707746005082144538672)) (node (lf 1351843) (lf 136355080077480) (lf 666609712007069708) (lf 1351843)) (node (lf 130304812884109) (lf 139105000128700) (lf 76973196673036) (lf 130304812884109))) (node (node (lf 2483200005) (lf 106115691421873) (lf 3162479) (lf 8590704654)) (node (lf 10268893333) (lf 15504007331) (lf 1144040757645934694) (lf 1062946276465541168)) (node (lf 11745435815) (lf 69826438291503) (lf 666609716973174796) (lf 11745435815)) (node (lf 417827) (lf 3293453) (lf 81368558239758) (lf 417827))) (node (node (lf 1237127) (lf 15302434948) (lf 139646433361931) (lf 846758101188575252)) (node (lf 6241361947) (lf 130307497435301) (lf 98417296834574) (lf 6241361947)) (node (lf 11678351522) (lf 2007251) (lf 8560027917512914272268) (lf 11678351522)) (node (lf 9002857884217955877012) (lf 3227941) (lf 792723697592205326) (lf 9002857884217955877012))) (node (node (lf 11544002701) (lf 7315496973) (lf 1026907583170543646) (lf 8560136017098110894116)) (node (lf 103914386137229) (lf 66527500755045) (lf 90167335870500) (lf 103914386137229)) (node (lf 12685025453) (lf 2089207) (lf 882782497476739084) (lf 12685025453)) (node (lf 12819341499) (lf 3342661) (lf 1062946276330831886) (lf 12819341499)))) (node (node (node (lf 286739) (lf 4362592303) (lf 3277151) (lf 127550328717326)) (node (lf 7822230218758660702340) (lf 6376087579) (lf 9372081002112122585152) (lf 96763332050992)) (node (lf 88253503491431971867082756) (lf 68726792429613) (lf 846753699786244108) (lf 88253503491431971867082756)) (node (lf 11879702695) (lf 2089087) (lf 76973196689420) (lf 11879702695))) (node (node (lf 1220741) (lf 106115490054320) (lf 3285391) (lf 129749754937358)) (node (lf 1515673) (lf 59930430971941) (lf 135799081385996) (lf 1515673)) (node (lf 15503581351) (lf 62129856946281) (lf 666609719254876172) (lf 15503581351)) (node (lf 1466531) (lf 3260687) (lf 1062930883167813646) (lf 1466531))) (node (node (lf 11275387012) (lf 12027736542807803314182) (lf 7084360458003596869660) (lf 792718202986954778)) (node (lf 4093878293) (lf 8707908163813707907236) (lf 16576462862) (lf 4093878293)) (node (lf 1417261) (lf 2056419) (lf 792710504929165324) (lf 1417261)) (node (lf 1564851) (lf 3375401) (lf 90166127788046) (lf 1564851))) (node (node (lf 3288457229) (lf 51132995624981) (lf 1035920280117641256) (lf 8707908128071660404772)) (node (lf 103364630315148) (lf 66527500754985) (lf 96765010100272) (lf 103364630315148)) (node (lf 11611185293) (lf 17114833147) (lf 8707745985290935238668) (lf 11611185293)) (node (lf 16845856923) (lf 3162443) (lf 103358791122958) (lf 16845856923)))) (node (node (node (lf 1335429) (lf 12819325103) (lf 3342691) (lf 6308986894)) (node (lf 10268893331) (lf 12839492372788973043740) (lf 126451354222664) (lf 96763332231216)) (node (lf 99517413531813) (lf 110016824881924623630434348) (lf 76972122292236) (lf 99517413531813)) (node (lf 26941189365801) (lf 17114775742) (lf 1044912087954685964) (lf 26941189365801))) (node (node (lf 11074117765) (lf 1613893) (lf 3187075) (lf 8560027921910960783380)) (node (lf 102815008792731) (lf 130307497681093) (lf 1044933529236733964) (lf 102815008792731)) (node (lf 11879653543) (lf 62129856913457) (lf 693631314603229196) (lf 11879653543)) (node (lf 103916265447589) (lf 3277077) (lf 846761396367736846) (lf 103916265447589))) (node (node (lf 106507) (lf 876635) (lf 9298023790048298139676) (lf 1044919782925369370)) (node (lf 6241624093) (lf 61029942616135) (lf 135805256138766) (lf 6241624093)) (node (lf 33538393350157) (lf 16712114405) (lf 8707655913298387664908) (lf 33538393350157)) (node (lf 9076653869361316282518) (lf 3309885) (lf 90167335747598) (lf 9076653869361316282518))) (node (node (lf 1812111379) (lf 16443416773) (lf 9150620980841263448104) (lf 846773493143404592)) (node (lf 6375596047) (lf 66527500738633) (lf 107764152582212) (lf 6375596047)) (node (lf 15906218125) (lf 70926889492573) (lf 76972122750988) (lf 15906218125)) (node (lf 95509714816837451367415836) (lf 3293515) (lf 1062952873400696846) (lf 95509714816837451367415836)))) (node (node (node (lf 89070240841860) (lf 4362575921) (lf 3244397) (lf 8590688270)) (node (lf 14429642887) (lf 1576312102422495262) (lf 139646433361992) (lf 1044931877553291312)) (node (lf 8412526037914533249156) (lf 16913375460) (lf 76974403993612) (lf 8412526037914533249156)) (node (lf 105564995961000) (lf 3383707) (lf 738671705165299726) (lf 105564995961000))) (node (node (lf 13221798021) (lf 97926681079912863791333380) (lf 3309953) (lf 8707655917696434176020)) (node (lf 102265185853586) (lf 130307766132901) (lf 98415686828044) (lf 102265185853586)) (node (lf 15637749925) (lf 70926084153393) (lf 693631317019148300) (lf 15637749925)) (node (lf 6936804533563976614036) (lf 3277083) (lf 1044919782924828686) (lf 6936804533563976614036))) (node (node (lf 81000834017453136196747268) (lf 7315497029) (lf 7084360459103108497438) (lf 8560081973902582349860)) (node (lf 51131384569869) (lf 135255501365414) (lf 16576790542) (lf 51131384569869)) (node (lf 59927477723173) (lf 16443547861) (lf 846753702068322316) (lf 59927477723173)) (node (lf 16711622837) (lf 3195205) (lf 96761721257998) (lf 16711622837))) (node (node (lf 7748434236364146507923) (lf 52232641372183) (lf 1135001672419442732) (lf 846773495559323696)) (node (lf 532509) (lf 108807456308923179341512744) (lf 129754385449030) (lf 532509)) (node (lf 103915728511117) (lf 68726792364093) (lf 76974404452364) (lf 103915728511117)) (node (lf 139100906021045) (lf 3195229) (lf 107758314094606) (lf 139100906021045))))) (node (node (node (node (lf 155653) (lf 139100905971869) (lf 3162463) (lf 107760730013710)) (node (lf 6641530511650192507012) (lf 136353804877976) (lf 1035933474257174592) (lf 882802291370393648)) (node (lf 15235063971) (lf 7449976939) (lf 693631310173945868) (lf 15235063971)) (node (lf 1433647) (lf 139105000063164) (lf 76974404632588) (lf 1433647))) (node (node (lf 4630683653) (lf 106115557171377) (lf 3211631) (lf 1062977062656868366)) (node (lf 1253527) (lf 126459139874978) (lf 1144050653250650224) (lf 1062946277673500720)) (node (lf 15503532199) (lf 13503584177088541573222) (lf 8559955859918876213260) (lf 15503532199)) (node (lf 417811) (lf 3326221) (lf 81370034634766) (lf 417811))) (node (node (lf 1368199) (lf 125358554259588) (lf 8486213928416270598172) (lf 1044916484390486036)) (node (lf 51129237069845) (lf 134705543946405) (lf 135800692178958) (lf 51129237069845)) (node (lf 12483674284) (lf 2007219) (lf 738667312084975628) (lf 12483674284)) (node (lf 93696104730989123072213014) (lf 3260709) (lf 846766893925957646) (lf 93696104730989123072213014))) (node (node (lf 94568470126724) (lf 102157552558725185994768402) (lf 1035914783230836766) (lf 1044925280483328036)) (node (lf 86321998758028) (lf 57731273498697) (lf 1062946276330856496) (lf 86321998758028)) (node (lf 11879686285) (lf 2023655) (lf 882782498953134092) (lf 11879686285)) (node (lf 12685107355) (lf 3162439) (lf 96764405612558) (lf 12685107355)))) (node (node (node (lf 77978150488493595035746308) (lf 12953575611) (lf 3293535) (lf 129749620408334)) (node (lf 7822230220957683957892) (lf 68725718605909) (lf 1035953265466703944) (lf 1062946276331012144)) (node (lf 88255274414894044227608610) (lf 110016824881924623630630988) (lf 882782497342078988) (lf 88255274414894044227608610)) (node (lf 12819243183) (lf 70927023726687) (lf 76974404648972) (lf 12819243183))) (node (node (lf 1351813) (lf 565315) (lf 3309935) (lf 129750962896910)) (node (lf 32437673615379) (lf 57731139018789) (lf 98415686500364) (lf 32437673615379)) (node (lf 1384489) (lf 70926084202605) (lf 6493947545257412608012) (lf 1384489)) (node (lf 1466515) (lf 3293455) (lf 81371242594318) (lf 1466515))) (node (node (lf 92369178378372) (lf 57729259987013) (lf 810733699665920028) (lf 792718203121172506)) (node (lf 6241361941) (lf 9003056068993060733092) (lf 16576643086) (lf 6241361941)) (node (lf 33538393350181) (lf 1859795) (lf 792710506405560332) (lf 33538393350181)) (node (lf 1466535) (lf 3359031) (lf 90166262005774) (lf 1466535))) (node (node (lf 401423) (lf 51132995510293) (lf 1116985074618269736) (lf 1044925280886259748)) (node (lf 2080595983) (lf 57731273269289) (lf 98418102894640) (lf 2080595983)) (node (lf 15906218149) (lf 16980598971) (lf 882782500161093644) (lf 15906218149)) (node (lf 9224227824150620029082) (lf 3195211) (lf 103360267517966) (lf 9224227824150620029082)))) (node (node (node (lf 1204359) (lf 12819226783) (lf 3309929) (lf 127550328897550)) (node (lf 10671546515) (lf 12839492372788972978204) (lf 1117019159478976584) (lf 1062946276331192368)) (node (lf 6641602578041397330052) (lf 110016824868412175078228012) (lf 1044912086343335948) (lf 6641602578041397330052)) (node (lf 35737416622121) (lf 14167680482238421401664) (lf 1062926485256241164) (lf 35737416622121))) (node (node (lf 13221601413) (lf 55531042054213) (lf 3219847) (lf 6936768486617095995412)) (node (lf 86871888846994) (lf 125909316706469) (lf 1062947927746248716) (lf 86871888846994)) (node (lf 101716705222821) (lf 70926084202545) (lf 693631314737446924) (lf 101716705222821)) (node (lf 101716973625493) (lf 3227927) (lf 882790193923571726) (lf 101716973625493))) (node (node (lf 122891) (lf 745483) (lf 1035913683047874588) (lf 84670986043418)) (node (lf 33537050976269) (lf 135255501365474) (lf 129754385448974) (lf 33537050976269)) (node (lf 59927477755949) (lf 16712114357) (lf 792710507613519884) (lf 59927477755949)) (node (lf 4362543145) (lf 3326269) (lf 90168543707150) (lf 4362543145))) (node (node (lf 5570207763) (lf 14295802005) (lf 1144006672785473576) (lf 846773493277622320)) (node (lf 10671571094) (lf 66527500738601) (lf 1044942877702815812) (lf 10671571094)) (node (lf 103915728511141) (lf 70926889492541) (lf 1044912086343794700) (lf 103915728511141)) (node (lf 95509714830349899516968988) (lf 3342667) (lf 103361475477518) (lf 95509714830349899516968988)))) (node (node (node (lf 1409392645) (lf 70922862567473) (lf 3260781) (lf 127550328913934)) (node (lf 1253401) (lf 1576329145188302878) (lf 1035953266137808996) (lf 1062946276331208752)) (node (lf 8412526040113556504708) (lf 15906668716) (lf 5682263784414951669772) (lf 8412526040113556504708)) (node (lf 105564995944616) (lf 3178765) (lf 792714901499052046) (lf 105564995944616))) (node (node (lf 1105927) (lf 97926681115943859833552900) (lf 85766739034123) (lf 792714905660030996)) (node (lf 1286173) (lf 128108474179749) (lf 135799082172428) (lf 1286173)) (node (lf 12416589993) (lf 111830139851395718072385586) (lf 7231862344203410636812) (lf 12416589993)) (node (lf 9002857885867424759972) (lf 3326235) (lf 1062934181702746126) (lf 9002857885867424759972))) (node (node (lf 94568470126724) (lf 5167947789) (lf 864777997390446622) (lf 8707655926492527198244)) (node (lf 86322065875085) (lf 135255434215590) (lf 12013535246) (lf 86322065875085)) (node (lf 59926403915789) (lf 16443547829) (lf 8707709956493916209164) (lf 59926403915789)) (node (lf 12953526425) (lf 3227973) (lf 96763197653006) (lf 12953526425))) (node (node (lf 1220629) (lf 135254360342678) (lf 1135001672419770412) (lf 882802288686039088)) (node (lf 532505) (lf 128108608659625) (lf 7382548531) (lf 532505)) (node (lf 130304812916909) (lf 139105067180221) (lf 76972122931212) (lf 130304812916909)) (node (lf 103916399599773) (lf 3244381) (lf 107758448312334) (lf 103916399599773))))) (node (node (node (node (lf 286725) (lf 9298023808194401697964) (lf 3211615) (lf 6174588942)) (node (lf 7822122132367603810436) (lf 6376104027) (lf 1135012667536048192) (lf 882802292578353200)) (node (lf 1368227) (lf 1941613) (lf 738667307118739468) (lf 1368227)) (node (lf 61026049777679) (lf 1139548161054703804) (lf 1044912086343991308) (lf 61026049777679))) (node (node (lf 4630814725) (lf 106115624304824) (lf 3244399) (lf 127550731649038)) (node (lf 1253525) (lf 1876069) (lf 1144052852273938544) (lf 96765614080048)) (node (lf 15503515811) (lf 13503521126143666995246) (lf 8707529812508821061644) (lf 15503515811)) (node (lf 1482931) (lf 3162383) (lf 81370168852494) (lf 1482931))) (node (node (lf 92369178378372) (lf 125358554259588) (lf 9371657643955939688476) (lf 81371243184148)) (node (lf 51129237069837) (lf 9003074085041039229124) (lf 135802839924750) (lf 51129237069837)) (node (lf 12483657890) (lf 2023651) (lf 6936768482219049484300) (lf 12483657890)) (node (lf 1564857) (lf 3309861) (lf 882795691481792526) (lf 1564857))) (node (node (lf 9961448981879698046982) (lf 14430134419) (lf 1144001175227334686) (lf 1044925280483508260)) (node (lf 103364630364308) (lf 57731273498665) (lf 1062946277069520944) (lf 103364630364308)) (node (lf 15906250925) (lf 2023639) (lf 882782499087351820) (lf 15906250925)) (node (lf 16845873339) (lf 3211591) (lf 96765613572110) (lf 16845873339)))) (node (node (node (lf 1106053) (lf 12953575599) (lf 3318163) (lf 7382548494)) (node (lf 7822230220957885309060) (lf 12839492372788973043788) (lf 125351842578504) (lf 96764405792816)) (node (lf 88255274414894044026257412) (lf 110016824881924623630630956) (lf 76970511679500) (lf 88255274414894044026257412)) (node (lf 104465417232550) (lf 69827243663455) (lf 8707908114877520871436) (lf 104465417232550))) (node (node (lf 1613957) (lf 581699) (lf 3391859) (lf 8590835726)) (node (lf 85232590831888008332066826) (lf 59930162274341) (lf 135799081844748) (lf 85232590831888008332066826)) (node (lf 57727649128485) (lf 62129856946225) (lf 7231817308207136849932) (lf 57727649128485)) (node (lf 1482805) (lf 3326223) (lf 81372450553870) (lf 1482805))) (node (node (lf 11275534470) (lf 745549) (lf 7896017197248293535772) (lf 792718204194914330)) (node (lf 4093878285) (lf 9003074083391570215076) (lf 16576659470) (lf 4093878285)) (node (lf 26941055082509) (lf 1859763) (lf 792710506539778060) (lf 26941055082509)) (node (lf 1466519) (lf 3408183) (lf 1044925280483049486) (lf 1466519))) (node (node (lf 401421) (lf 14295916741) (lf 8486529186987256873000) (lf 7231970450385677025328)) (node (lf 6375596059) (lf 66528037642341) (lf 135801498239024) (lf 6375596059)) (node (lf 12684992653) (lf 139654890217658) (lf 882782501369053196) (lf 12684992653)) (node (lf 1548349) (lf 3244363) (lf 103360401735694) (lf 1548349)))) (node (node (node (lf 1335431) (lf 17114325151) (lf 3178861) (lf 129749620588558)) (node (lf 14429642899) (lf 105181121517887267174711324) (lf 136347495825480) (lf 96764405973040)) (node (lf 8412526040113757855906) (lf 110016824881924623227781164) (lf 1062926485121253388) (lf 8412526040113757855906)) (node (lf 106114751766697) (lf 3162371) (lf 1062926486464200716) (lf 106114751766697))) (node (node (lf 11074183301) (lf 97926681115943860034904130) (lf 3416479) (lf 792714904452071444)) (node (lf 102265185861787) (lf 134706081112293) (lf 1112518859728715788) (lf 102265185861787)) (node (lf 11879653541) (lf 70926084186217) (lf 8559982881516640485388) (lf 11879653541)) (node (lf 103915996881045) (lf 3162395) (lf 84668569567246) (lf 103915996881045))) (node (node (lf 221195) (lf 12175328519691929403402) (lf 1035913683719208988) (lf 792723699068698660)) (node (lf 51129237020685) (lf 1108013067185963174) (lf 135805524606990) (lf 51129237020685)) (node (lf 59926672416781) (lf 16980549861) (lf 792710508821479436) (lf 59926672416781)) (node (lf 12416622761) (lf 3350935) (lf 846773490995822606) (lf 12416622761))) (node (node (lf 10403094675) (lf 1761367) (lf 1026915279751938092) (lf 8707709976285125509168)) (node (lf 12751986842) (lf 57731139051561) (lf 1062957276212330564) (lf 12751986842)) (node (lf 97318390243469) (lf 70926889361469) (lf 1062926485121712140) (lf 97318390243469)) (node (lf 106115557187741) (lf 3342675) (lf 103362683437070) (lf 106115557187741)))) (node (node (node (lf 2483134469) (lf 8657575997) (lf 3309933) (lf 129749620604942)) (node (lf 1677910037) (lf 106993846205060452603936802) (lf 9150621013826612281444) (lf 96764405989424)) (node (lf 8412526040113757855876) (lf 16913375404) (lf 6936642381429482881036) (lf 8412526040113757855876)) (node (lf 434227) (lf 3244301) (lf 846758097832804366) (lf 434227))) (node (node (lf 4764852231) (lf 15302557893) (lf 7516782603) (lf 792714906867990548)) (node (lf 1946378261) (lf 134706081079493) (lf 135799082319884) (lf 1946378261)) (node (lf 15637815465) (lf 2056437) (lf 738667310877016076) (lf 15637815465)) (node (lf 9002857885867424759956) (lf 3326241) (lf 84669777526798) (lf 9002857885867424759956))) (node (node (lf 10470137988) (lf 7315628109) (lf 9298023791147809767454) (lf 792723701753053220)) (node (lf 103914386186389) (lf 1908841) (lf 16576937998) (lf 103914386186389)) (node (lf 59927477723149) (lf 16443416757) (lf 846753703142064140) (lf 59927477723149)) (node (lf 16711622825) (lf 3260741) (lf 96763331870734) (lf 16711622825))) (node (node (lf 83418980840616371656237074) (lf 1761493) (lf 8486367063997741006900) (lf 882802290162434096)) (node (lf 1297071879068287000) (lf 136904835899561) (lf 7382728755) (lf 1297071879068287000)) (node (lf 130304007577741) (lf 139104664527037) (lf 1044912086343974924) (lf 130304007577741)) (node (lf 139100906021021) (lf 3277149) (lf 1044942872669356046) (lf 139100906021021))))) (node (node (node (node (lf 155655) (lf 9298010295745849426076) (lf 3244383) (lf 6308806670)) (node (lf 7822230220957885309074) (lf 6241869851) (lf 1144019866925006912) (lf 96763197833264)) (node (lf 1859747) (lf 68727060930661) (lf 792710503452491788) (lf 1859747)) (node (lf 61027123585039) (lf 139104597409980) (lf 1062926485121908748) (lf 61027123585039))) (node (node (lf 1155205) (lf 106115624304816) (lf 3260783) (lf 127551939608590)) (node (lf 12416393365) (lf 59930430971973) (lf 98415686041612) (lf 12416393365)) (node (lf 11745419399) (lf 13503584177088541573166) (lf 666609718046916620) (lf 11745419399)) (node (lf 1532083) (lf 3211535) (lf 1044916484389896206) (lf 1532083))) (node (node (lf 10201645188) (lf 56630687899719) (lf 6641602571436743295004) (lf 6936768489915630878746)) (node (lf 1946329101) (lf 9003074085041039229092) (lf 12013060110) (lf 1946329101)) (node (lf 12483674274) (lf 2023603) (lf 7231916387398939181068) (lf 12483674274)) (node (lf 1515687) (lf 3326245) (lf 90164651393038) (lf 1515687))) (node (node (lf 122893) (lf 1744981) (lf 1026913080728682536) (lf 1044925280483524644)) (node (lf 103364630364300) (lf 66527500755017) (lf 96764405637168) (lf 103364630364300)) (node (lf 12684992677) (lf 1121531563521933496) (lf 8560172032700990390284) (lf 12684992677)) (node (lf 12819325083) (lf 3227975) (lf 882808885621522446) (lf 12819325083)))) (node (node (node (lf 1204357) (lf 12953575583) (lf 3342687) (lf 8590508046)) (node (lf 84023517438318590189256710) (lf 12839352759550854397980) (lf 1117018059967332424) (lf 96765613752368)) (node (lf 88255274414894044227608580) (lf 110016382146554406048989228) (lf 76971988074508) (lf 88255274414894044227608580)) (node (lf 1450033) (lf 17114808566) (lf 1044912086746726412) (lf 1450033))) (node (node (lf 10000375941) (lf 811075) (lf 3252619) (lf 693635712649740308)) (node (lf 85232590957989897477251082) (lf 130307766132963) (lf 135799082041356) (lf 85232590957989897477251082)) (node (lf 10920940896786848227366) (lf 70926084202601) (lf 693631313126834188) (lf 10920940896786848227366)) (node (lf 33538661720085) (lf 3227925) (lf 792718200033984526) (lf 33538661720085))) (node (node (lf 11275534468) (lf 876621) (lf 8486313007608072929308) (lf 792718205402873882)) (node (lf 6241361933) (lf 9003074085041038983332) (lf 127555362160654) (lf 6241361933)) (node (lf 59926672416805) (lf 9224480056518695862450) (lf 8560081960708442816524) (lf 59926672416805)) (node (lf 1564823) (lf 3277117) (lf 1062939679260966926) (lf 1564823))) (node (node (lf 1543675923) (lf 14295916693) (lf 9150611973642008690728) (lf 846773491667009584)) (node (lf 6375596055) (lf 62129454227529) (lf 103361475477555) (lf 6375596055)) (node (lf 15906349229) (lf 2072701) (lf 76971988533260) (lf 15906349229)) (node (lf 95509714830349899919687708) (lf 3260747) (lf 1044938474622779406) (lf 95509714830349899919687708)))) (node (node (node (lf 1335443) (lf 1581121) (lf 3195245) (lf 7382728718)) (node (lf 10671546503) (lf 12839492372788570325020) (lf 138546787516488) (lf 96765613932592)) (node (lf 8412490009117514285188) (lf 139104127590573) (lf 76973196034060) (lf 8412490009117514285188)) (node (lf 97318457409704) (lf 3318163) (lf 76974404780044) (lf 97318457409704))) (node (node (lf 13221666949) (lf 97926090784102505085681668) (lf 3211649) (lf 792714904586289172)) (node (lf 102265051635858) (lf 130307766132933) (lf 76973196337164) (lf 102265051635858)) (node (lf 12416524453) (lf 70926084186161) (lf 693631315811188748) (lf 12416524453)) (node (lf 134702859460773) (lf 3195163) (lf 84668703784974) (lf 134702859460773))) (node (node (lf 3020136461) (lf 6241755205) (lf 1134992876326748188) (lf 792723700679311396)) (node (lf 51131384569877) (lf 1108013067185963174) (lf 12013387790) (lf 51131384569877)) (node (lf 33538124849165) (lf 16980549813) (lf 846753701934104588) (lf 33538124849165)) (node (lf 12416622745) (lf 3178821) (lf 882802288551657486) (lf 12416622745))) (node (node (lf 10403111059) (lf 52232641470535) (lf 94565516771372) (lf 846773494351364144)) (node (lf 12751986838) (lf 66527500509225) (lf 107759522054195) (lf 12751986838)) (node (lf 130304007577765) (lf 68727329235005) (lf 76973196492812) (lf 130304007577765)) (node (lf 139101174472891) (lf 3178845) (lf 107756837699598) (lf 139101174472891)))) (node (node (node (lf 4630618117) (lf 8657575985) (lf 3342701) (lf 7382745102)) (node (lf 3825410069) (lf 15504023779) (lf 1117019159479058534) (lf 96765613948976)) (node (lf 3154452519) (lf 69826438324271) (lf 666609716838957068) (lf 3154452519)) (node (lf 483379) (lf 3260685) (lf 882786895388639246) (lf 483379))) (node (node (lf 4764917767) (lf 14228693124) (lf 138546787516427) (lf 846758099980615700)) (node (lf 1946378253) (lf 134706081079461) (lf 135799618306062) (lf 1946378253)) (node (lf 102266259734690) (lf 2007267) (lf 738667311011233804) (lf 102266259734690)) (node (lf 9002839869819446395028) (lf 3178789) (lf 84670985486350) (lf 9002839869819446395028))) (node (node (lf 11543879812) (lf 6241755149) (lf 9371810767442782191646) (lf 792723702961012772)) (node (lf 103914386186381) (lf 62129454243941) (lf 882803944261713956) (lf 103914386186381)) (node (lf 11879686309) (lf 2040055) (lf 846753704350023692) (lf 11879686309)) (node (lf 1531963) (lf 3293509) (lf 1044931877552914446) (lf 1531963))) (node (node (lf 83418980840616371454885892) (lf 1745049) (lf 9298023803242437673012) (lf 882802290296651824)) (node (lf 6644080675) (lf 136355080093864) (lf 129749754937395) (lf 6644080675)) (node (lf 130304812884133) (lf 139105000128748) (lf 1062926485121892364) (lf 130304812884133)) (node (lf 106115557073053) (lf 3293533) (lf 1062957271447273486) (lf 106115557073053))))))
set_option maxRecDepth 524288 in
private def p12718 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6c409b811285d30374174406181be01820dcc1d70371079e0f3813e8e57055c02c46dd814a0132006c00d0db9104601584108e530a7c1694727850e03ac0574725804e017a056c00701591c8e0ea81b88e4306d4089471f83c6050a38ec16b0dbd1c6e14380c101591c66013823e8dcb0344142825d03851b3e013816d00bd19ae080866783c60512332c3df083a0c2a2a0c54100b104ce111813303350e4610e8390848b00cc1224663802e004404445cd806a1b9408d4391843e19d2097c1db04490246006812e80f3024403c4215842a0e4218ac3150b8a173415385ce862b0c5415582ad0c450c562ff82a90bf90c3613480390489093e186824f0629198621680188cb30ab41548566812b025400c4631807a0192041c0350105137e15382a909bd150635d828e85e70bcc32c806b0b99123e023804902421bfa1cbc6b9052d0bce1cb82f30cd60c0c334817d804e05f2179c3970cca0bcc2e686670cc60a14116802700be05f40bc866904ba014c330839506f2122e1fb829288d70e2c14d446984c21b3c02c4097850e025a233c3fd05290eee1dd840085e70bcc1cbc54100ce1732179c2f301760e5a179c0bb05e60cec2a042f3818e18c2174c07503c602da0f5c20b03d50b961ab836b03d60714108838303750b86172846b08d20b8423342e585ca0bcc174848a85cb124c172848e8e2f0a1414943eb845a0faa38ac36f06391c4e1ca841506211b0601886c08e23095435c828c87d7100c18183ea8097004c02543b3864a0eca387c025055a08ea1f5c3e707d5017601780db00b91c2e12b870b046d1c3612b826b06d21c2e1fe84388e130dc414b470780ca060c0a14705804e1ad21c2c07107090da6011836882fb05f402f470385620af41a7442b8d7209521d5c42b07551c0615686ad86061ab237fc0a90146074237ec287070a0ed421046fb83ae06f21e4c6ef00b10e160768289015909ce139823e825f005408c40a7870a0f2409740a1814e02840e843f5814a0fd237cc1650635104608084108547041c15146f782820514090821103191bd615b86c48de70adc0ee46f183120502377c6cb04711bb61ad80f48dd7041c16542bf8226045c15f81bc8d9b0fa4202408d85821b8a043c08d001e021a359c0270d650da612b83688d8f0aac11c436984d608da15ac2b506d10ee61dc82548d7f0a9418d449584da09c41a74439850a0a3a219c18b03a10926155824b04720b441eb83e304910ae615c831a886308440f543f380460fca04bc071018602b2049c1d10126025c00c442f84ba0dc419b83148853004c023442187ee0a3a022c42d00890fce18786c704c50b0e14283f284ef035400d805884d30acc161834e84c709ac11d407384d209dc03982628823057c08b432588560c92206c18903a1100e168824887eb01d404242f984560be21eac0510d9908de1158236847708ac11d4235845608d211cc22b047102be02a80ae849308b412442df85c20b7a056c05501590196029806480b3014402c43d387aa0f4a1e3c3d5078d0eee1ea83ba875b0f541d643e988660fa21f8c40d08710f4620683d0811f10bc04743e7885e0f9a1cac4310729002e218800a87df10c421043ed8862100a14ec4110539098e1fa826284ab0fbc12a43eb87da09521f4c3eb04a90ece1f88254872b0fa412a408f8766023a005c395001507760168240839f07740e742d786c60b5a1c7c3630d7d0d861b0838e87230d841c84079835601e20dec1a503790d961b1849485a70d8c16942d986c60b6213dc36504f50b561a382d4870705ac1c1440988521022374c15f070510ae206842a885b010402181d0864f0c0c19343cd8d8e0c3a19dc02700b9013e09e804d809a003402741c386f20a4a08ec1c3067610b41e64115823a004408a46e78da20c4a1dbc433076d1b9600b808885b70c0417f829f05b51b8e01c824087fb0ff421483dc8dc30de418841eb834e07aa36fc10102891b7600a8116875f10bc1d743bd87aa0ef236dc16907051b260b486c8879f10a41e743a387aa0e8a1fcc43307f11b66068829285ab072c1a682d485f30be411c43b988520ee236bc1670dab040408b46d386221b4620e83fe8d9f1aa418846cd84c2006c02c86a9061d1076206841c848700b412143f387e6095220bc433082d0d9e1af81dd06cd0f6621983d88d970e8c1ea83e08ca302940234369855e0d3a0e7c35f05fa0d9a0e0c36106d20e3a07ac1a5038103ce07981cf01e90f2e162837f86920dfa1d8c35707010e6632880bf0af90e1e1af835303b20d9a16bc29f05ad0e161cc83cb038506ee0d281ba837f06940df43838202050219fc429076106e60d281b8859f0e1c19e838285930d541c282a186920b1a092c363024a0a8416a422985920cfc1674227845207141134413806601721acc35905890e5e017805c85f30f7c17c839708251b26018805e8d8f10641edc42f07b51b1601982408d8700cc02f46c182ea017a35fc12305b11af612c82a7061d1aee1cf86b988520ff235bc22b04b20ab40128238878b10341e246b582c6017a359c17100bd1ac600a8011086b04f4024442d886a10b21f1c43107c51abe00a801100911ab6196830e8d5704d402443a588620e921dac43107691aa620e840d07411a9e1ce83c1885e0f0224ac12905b50b7e16f82e30929) (ReplayFast.packedGroup 6 0xf6c35f823883db01641ce83db04720a9437c41b384b6007c097c0d909fa015e1ba8716806b096c00f814906be06cc0978035026a015c0cd821708220a9411c83df07a21c7408081df063a044c1b781ad03dd04be097835f02ae0bca0d9c35f02ae07b40228231025e06cc334442d86ea0a5a1afc42d06be04be2168149025d10c603385f0885b05241e6819d04b6007c11886f9063a0a941b7837d0472139c1ee806703c61ae430980c50b710f36022819d00ce188a1adc1e3063a0df427342c581d61c6a0fcc18b079904ce0678614822b021c0fc8145002e00440424045822a011412d801f02660a9c14c823907c20e8c02c8067019a17ca099c067022a04cc3a482c5068b04d436e42c5822a04cc022825b003e0d7c0668059073a0f6c3a982388367057c0d941158292011408a82c5026a00ac208810102260d6c37d804c858b0114099811502920c1411881b3826a00ac0d284110202044c0d9835b058a0d141a48431028201d40c5866086bf019c2f74133827a04cc1acc02b060f10d4103c04d036e010c14082da826704cc022825b003e067410386b700ce0f841d18059018e03342ce42078266067403382068267011408ac0670ea1022e140804c80f305cc12d801f0462022c08a80bb0d790116099807902e60c1411880448313031c02c413380f205cc099407980ce05841828231031208a403c831508e9081e2cc83690b9106261188305027a01341ac813d036e0134358807904b6007c0b0874308f2065c23b8189060e08e41f083a300b202ec10386fe8443088421641b786c60d7c17f41a5834a06a40894079829201e40db8231060a0b74022c1350e2601120dbc06702b601e42e882dd060a08c411482a706521232081c6dd0276194400a8743085901e60a483050462040c2608133008b04d4015841102021d0c0d88113034a06dc162834506960114216801906a201e2099c13500561ac421a819b026601340898043008208840d281d105020d8c17f44c182b60bcc0ad8149027a065c0cd804d00ce1304261822102c50d66140874682c7062437f41038206056c179802902b6052409e8435033608841118067098613042164103826a1c4a045c035036a04540b1801702060d64045476186e608740f9475f834e06a40a3429986060a9c194829883230dcc0c846cb84b609dc36582628ebb0dc40c8475b87ba0cfc0404759802a0044023473784aa0a5635c82948e230dc4181825b00a208ac14287370e2210541198756882304d4208475786060cac185475586060ca41854753855a0a9c179475182b605742e1474f82be05123a6c32b06060dcc069846883230cac0c8474b8e9616741b485ea8e97034c06c85a2822b05cc08a47498b4e0da43094747853e0d54180429f86020bfc14f82cc8e8b033c377c3710525020e0da80828d7b016415286ee87770c0c19486bc876709d414140c386060eca04bc0c30776025a3a0c6d1049d027635b82ad02b20272061c28704d6030c147439780aa0a1c1cb409d86f20272393c3030e6d1c8618183948e1f0c0c1f446c782a60e5e1bc870e80b700bc070816d00b50c961cb83dc862303b4144829a85f3087c1c5839283230c0c188411985a20a9c196830304b208e414c82f907be0644192409d87be1074127407780ee0062047c0250d8d01be0d281a906860d341628118807f01bc01f809d04f2023a389c1010e250f8e1f184028e27059c0b141b3805604dc0d946e182a61b8237ec2870df910be1ff841d085d1c3e181832d0e250f4e1e9841e8e03002403f46fd81820a3a06ec07501ba0212375c3f70dc904fe080813e88431cec14280cb04d6108209fc1e302ce04fa0d9c1b302250c4e20e83128773015414483b907091b4e37283790da519ae0b680608c5f032c317408380ea0374041462f84d610e227bc05509ed13fe06380bf019e18ba27ec6bb00b1031614380c505250da61b486cb04ed13ee067843889ef0a241ca4207834a069c1034431828a10c40a044ef86b606ea273c1450e3a1baa270c2d1065e0e2c2504115836a04521f9c25d07e509260128248896f030437e4073845a01ca1e7c0c10e4d0a7612c8700845f08bc14e42638046098a15cc16b05710f360b7874086a3059c33542e584b21c3a0fcc1f905c909de12f8276853309641e68238839f0d440e741f18496100a097c13d009a065c0cd820d025d068e106818c834304e4026419f850a0a620cec0a5009d002e005819c82c700d4390400b8e4a002c2738163033b019c25b400b82921d140b6817102d213bc27f84e1004e1d24005802509ee13f411f82670e960de412e819f033a07c41e883cf07fe106c14a82510625002e3a2817109fe05a427081490e92014c0d181a1033a1d1c08683bf001600f427d474b81760cea3a4c2a5055a077427b4747845a13ea3a2c069096d1c060a787008e1b032c386474382c207840c5813e8e8307840a146798302017a2fac15b00b1157e33c855f00ce17d2355c02b0d551cfe16882f88e7b00b421a4385817a0e1215dc2bb0dc51cee11687368e730a9411e4737850a0e5239ac30306520c3a33cc0270bea01ac35a867886af0d5c0dd46a78d4e0432399c20f044906f60ec81bc8e6307641a981ba8e5f098402c448f8426123a328c0290ca11cb6094818c83ff07fc11341b18056)) (q (ReplayFast.packedGroup 6 0x6f60f283e2835707140c641a7835a0bba0d2c053072902d61128733041602d2049c2130125051e10183b081330d4c0de40958132025207bc1c10639022e16e832f0716070424c84a105ce0bac251836708e501be0d280f7028e07b41a6834300de022c16582d5046a1c1419e81ab05ee0ca40d3849b05a2131a0d5c4b3085213e20d3c32909360b4403384aa8117051c0e58347027a022a037c14703960d1c03741a5828e072c1a381a500df04d4045806e834b07b40a381a5046a13d2045c08b05b5069607b81ed069a0d0c18282cd034a0bdc27982d50652126c16884f0834b07b41a18147027a022c14f406f83da051c0d28135005601ba07bc1cd028e072407b8341034e06ac05c84b90e4a0cec15082888683019c26b41ed828e00b41a6834303ba08fc0f6827f009a04d411a82c683db04f40dc41a9871607b20a3c1cb039206a40d3818d028d0cf6267806709610bde3a984df09e50126021804885e301ac2a642ef8046098c135875a817b13fc1778531017a147a177c0cb0182146a176c13505bd0b8e1cc82e3019e14d2170c06d05c10b8e060839885c3019c2ef42df80561b5213ac06d00d6143a0f5c2df03d6124c176849084ab0b8412a82e305ea0bc4238425584aa0b9c175846e84ab11b417b849c83d70bbc178849e83770dac0f54013802619c2088c25d0e11004e13985d5067a109412e836d0676004c336871904ce02ec2ea866f01e20a14029828f07ee0e941f6873b022218c2009c66f045a1754078828500a6095c13a83a904aa18c4009863307a60fdc1f6811185360c7c33b40138cde17540788275075218c40c1828504ae0cec05d8725004e017436e8651014a191c009801500820444133828f07ee0ed41e781df028d044604481d502221cc40dd8283068209ea13ac257067602ec39280270baa03c435c840907a610e40cf863304ce09d436e8651014a0a0c009847701110e261b8871686db019c2a2433d80ce1acc2a2430d82721b72090c2ad09a5046e0d78004821f04840c6410b84d20c341a7835d02350016087800502150a8601786b4852b0cf415040fb852a106a058c33d06920b3203dc25d016101c634f868f0d2e01ec038863d09821554352802f00be017402d864f0abe015423c80b1850a1044375407b80e218f434b8257006e1a12038c4c308421a1403d803308261a5c38c869f04ce02c432780e500e219e425b825d0d4502c621086850d2e1a7c14286c5054a1c64136827104ce104c05d86c303fe052403d84eb09da037c2af86c90cbe03d401081af09ce026c02685e5025603c408783bf07860fb435c829b0dca0a4407d83890d460dbc22c870301620db2273c021035e02041d783fb0dca11e2210c6970d3e0a1412b83d30bca1a3c1fb805301e210841d283ed053618c418f86a489a7056c05944c38aaa130603385e488ff013402480430dfd11e60b886a2841f083c07b447782221cc223ac0cf018e18fa04bc257012d02ce12d80b286030974180400184960002077c22d09ed00fe077803e886b097c27d4073850a01ca218c1010e9d098e12b8262884b1094218855a8853092c01a44258be21c140358674882308b439042738bda01ac13943d9843e157a139c67307b21c142ac4037806e09ca1ecc0670bd907ee153830304b208ac20b83d907d207ec3aa4403801e10a21f1c1670dbd0d9606c821683a3196429d412986ca04a41a681d086ff0d541bf82cc87c3003c009804887ab08440a240b3803e02cc02c4069829a01a42e743d384ae18ba1e6c071096d0eee181825d065a1b821c9c0270cf1031612f80c486d30da42be80c70c850da606580cf0a450a660b781a9034e05120b6c16d0d850436010810c851305e407241a582ee069211ac1a9034e05940a241a5826a06920c0c37508fd018e0c08062822f034411a40e786ea08741c9400185320eec00083e30829021e1c78729024a045a03ac087011201d4073424f82f21b0a059c0b3073907b60768385051207b211ec0c9035e05641b9824e845f0adc11e40ff81fe08ba1afc25d0eb90c061b88756855f058438f406182f20182127c76107a6093a145c0d7046b0de414b41898036062210bc01d0e55011e01686ff008d04360d7810c8403034c0d786a700b107ee145823483eb108c21283d907ce08e40008402834b00ac0d241ed876e101414d41e785561cfa059c3db047501e603c80e9016506e613f804c820706e4026408f818e0f5203cc0b9016607d40fd819a808b033c06685ea806b019c02280790be2040c01a82dd04b6007c11880cd00b20e741ed8239054a104418a407980ce023c0b98103006a0b74022825b003e04d403c85a9018e01641ce83db04720a9400686aa811f019c047413384020222047c0350206011412d801f0b9e023c1f083a302660162081c067008a040c2d486150e1a18720b1c18b03cd040e0338345008a135426985cf02ae040c2f8403580ce058c01a85a70c261c3430d4163806a096c00f8163027a01340f6814902f607bc152823907c20e8c02c80670e9507be140830083db065c18d82af05020d9417f4163806a019c02285a902c60da430a4163808a04f402684d509a605240cb819b041a058a01ac067079a00d412d801f033a184c0f785ef01b207b20f7c3cd006a0674309825b003e05ec0678059073a) (q (ReplayFast.packedGroup 6 0x111419782e28143019c15b80a10a5a15b4060838b0889028614282a500ce0bbc07584bd0a520ad405081e681d70e2c22280f908bd02e637c816504160dbc1aa806701720adc2b282570286058c0758533050e0304056848a8287059435881448173019c37c823502ca082c2c584af06aa04942c2832f0ae20b440af81630286051400b80150022123c05c416386d6078c1c0415f80ce03cc075846282a30a9c3aa41478692042c14a413f86a20d3a023c04703d904560a883428157077c05587068203092c0e981fb07c90256193806480ef04040af8163005601dc037813e80eb02940148115012a01d208ac0a502de0ba418e811506f6051c0fe86630289025604a835709de0c62093c0f10d3903ee0158019020203ec13b83e08217057c080843103d2042a00cc38302020b9c00c8127031904a6142846a815319fc1358690813304f402781970336028c0548281041a04a40eb40358e2200d2048c6ab026a0b7c048825502e602620d2c3030349068e09e81ef009d01fe1aa808a808f05bc03f81f906e600540234193840a09ca01cc03906ce0822082c29902de09b40c98105092a1c0c151810704d104160b7827106f601fc0d18105035606fa0c9c16f028305040c982bc82270a940d38112824700740db40d981b2048a0dbc15b0552075402c415d87761b440db41238246057217dc20105f50cce02a828706650f2e0a7842f02210f261aa83ca876310141fc8056858708ac12b82c287570fdc1ad8070834b06941d5435d84b20d7411b43ab882a0c2a146c3f705190ea611382cf08a1072e15381ca873301ac3494263819609ac13182ef07ba0a1435c81110b150e26035854a86c701ac2a8435d87fa04421acc3350395048e35d812286170dc419a830a85d701ac17542ff86c6032c2c0416782e6059a14bc6d10221039601380e5067509a61ea872c848b097435641d58d520752108c17b05fd03d637680f506ba0912104c2690dc505ae09a835882a30ff411d40ad876a02b40a8410d8412112a07dc16b0e3a0e0c08086f70422043206bc25d07760de407d400981ae0022145c235052d0466125811884a30974145421b82b209420f9c21b03e507d612581f486e70414378400980460022199c25d0d8d07ce06b81f285f30ccc17c412d866204b2092c6f902ca04921b6c6d10601092612b824886cb097c1b24151874a0ed40328151015d0a5e0b281410de210ca148c297049a0a420aec15d0e5d03ae07880eb0a650d1e0358546860f009c09e8306840f04f4103873c83eb0a9c12c81f485b70a94177852685af004c1a3807082cf059c0cd4223850a0bba110c15904d6035c128420585b6157a0f2c7430bd5054e28381530a11059e1118220827f04fc0b3840c834701fc0f28193020a068c1024125824a1bc416b410d821a0afa193c3ab064d0d4e0a4819086a3041c0a0432582ca050a109c16f06a6078c0a28017020a063410980b886270a1c060825a85cb0c9411d425186f2095c15682e506a20f7c128831286a3095c23382e48103006c040434786e60dd4349412d849604b217fc37b063909de0b786f684cb0dc41b985ea84870964332826283ef0fdc21a41c78b920aa4309410d838e0632069c35101d1012616b810d009102060698080825f097c09741ed84861c0c0ee41d981aa09dc35d81c2825f00740ab812e821f0b9c08741c384ae070a0dbc25d068d048e12e8122812b07640db400f801e02520ddc1f70375071612b81ec821700e408541938ebe0712053c193014d0256132809504f50bbe065825a857b004411f425b84ae098c1fe81c282a3060c0ef8142829b05342e181510b8105360ab814d0025090e0168366842f055c12d420181ea0d7415e8242810306bc10b820101020e7212dc2ab036b096c177407f82de0bfa004c26b035e002403f417f82fe06d42e6436784da08fa1b1c0cf018e19121adc0c1050e0a321a9c16f0e3d039633c80e4867b0cf4038821d00250d3637f8758829719ac2e1407d8042052c03e411786f200cc38c824104ce0a943738116868f0de436c40c982b201f6064807c8097003c025434381a210b21a0c17106350cf610c83d883e7052c0d7837503e50bfe0f2814485f706bc22742f780520fd2081c7230205070e135828e825b0094096412381b2070a086c12305f60b5a040c3af0e0101f60d787010219000e040800300f90756130873480c7037c03141b7838e07540db42ef803e0f22175c0670aa50b9e108871c84030084100420384ba080a16dc25d07110a7e00d829e85ab05bc1ad420182ae0802166c25d0da506de0db82da82530d8c094411784ba045a14fc15d0e990a4e12e8744851b09743774289845a1c3a123c06d00e10426035807080130024084421781a6085a0e9c03d03e103360e980cd01a2032428f41d7827a0bfa0d8c089010a1cc20cac1950099059e0808167036104de09b802b009a1abc0eb811283a711d40e9855680ef010403b4209889e091c22641d38196034428e411f82f21c92053c209023e074c053426f80da019c2eb4225805a08fa0f3c26f022904ce1c584a4825b04b40f3408582660212105c1650639080e1428371051907b6135828f07f60f6c35f8262839b0fe438a8292834b0a140d241cb84ba0dc43a083888393099c39c41c58282050c08381e50929) (ReplayFast.packedGroup 6 0xc00485810062160c0d4853107160cac0788303007a02540c1803f0afa0b4401983230ac6108c21381dd082e1024152829b0dd20934157853d0e6a05642ab403f827a013c1f0819900f2028c107403386060b440fa83228063000c03586350006019c382851e801300c43598008806300c4001839880631c14004c03100ce0022018c00300ce1604005857b0b06059404c831b063a15f4394807e8017000c03383888013000c2bf400781960c4c1358221004e09cc030865280070274035800b00060d040034003800600cc33f8257045601c4004800700a61a6c18180110c9600fc06f80db002618dc11080a904a2195c1ff803100be10741a9403f8676001a005c003006619fc11580710012001c02982a500161a6c181832b06e20044121864b00ba18da019c00300e2002400380370d8a1c6431b82a504ce032c013869b011a00fc37a8032807f000c0048071000e1b14152871904ce00dc31b80cb004e039434d40338d32195c31b803300c603d4009833d044e06bc344872905a211f2013c36d0221002e3598006800701ac00380030d9e004a001c009000e014c01f800b000604ac39286b3009a0524013868104fe1c6201fc0070d92002402986b30caa01ec32d40038016002400380530e4a1acc0a48003004f0974181807b022e19ea001c0070e4a052406880f1050a0024340868b09ca138c01b871903ba18e413382a5035e00141df83c3078e0e941f6833f0d7201cc318829b033e000c1488185030e0c7c190838d04f2027c1bb80ff0239002e06880f10012095c03883b102510026003806b00160274093869d0e4a0cec01380bb01261a0c004863b014a016c02e8403007e1934021865d02e21a841d5821b07da099c0cf81b10765002604e806b000e002c34e80930d061a343928149024e025c1e9864d07fe0fdc1fd866b078a0e941d780130c6200240c186db0cb9024e19d80bb0e4a052401b871903ba18ec13382a501261a841c9808d04020c5c009865d044e06bc038833d0301024e12e843907fe0fdc1e283b5070a193433586c90026046c32e403f8c820a84009400b813a002c095806b000e1a0c0dc8718801704ac035800b000e0274274833b009a1b7434681270d3a02ec04d863b07a6024c1fb83fb08020e9401f83bd0c62029c07e409d8e0a001a049c0cb050a1c3417a825a81231acc367842480871b24003c0a10156019c003809100860a9c2bb822b04ba15e40d285708123019c0038577015615e42b880f10159010e00380670ac1001e03380af01260d1c04980af0156028416e80670ada001c15281d1068a1aac048804305b1001e04980af00ce02ac003822d014209740d285648127001c05580a100a60402003c0670b120bac0338007015e15ac050824b0e1a149c01480a501e202ac15384bb09720b741a285970dba1d641148543066a04c409d8461013a024c07982af0ab902be055825d01420b740038067006e077411282a504ce09b413880af097212ec29380cb0b1203c421c82eb07ee0e941da85970c620e141ac81830a6e051c0a4813e815f089413381dd054a00dc055825d0142019c18180af0a42032c2c58297061502be05082d101560ca4181822504ce07741528037045a097402982850e76030c20a83f703060c3c0a4828f017a1c7c06640ab800e019c2c38067000e164c05080f100d615442ca832f071604a42058407081e0fc41f383ad01ce10940b0857500ce164c25a803d03e218c42b4818302810286055800700ce014c050856b0ad215b42b2825d07160a14078829b080a0a242b040a18142001c03382bb040e0d8c112826703ba0a9401b8067016202bc17540b18b16148429f854d01960f2a057c0f1021202b602b83ed02510286055800700ce16342c785670b0a00dc14280a0815702b4055806705e102b6055800700ce02b40d1819d054a161c1318520815b019c2c280ab84ae08ac003806700a60a1407880ab015a02bc2c6859106061b3409440af850a08c40d1819d054a05ac177837f01621494294836106560dc409940ab85d6001c033836301e20a1412b822b00a60c0c03583e9080a04a403840a184ba019c029857306d21644208828c80af0fdc20a83010392080a008c25d050e10ac1ad4007800e019c1788011000e019c07880a101560e2c094840508160fe41f8806b002603441ba80e700ae0a44197825704ce153c11785468157001c08440a1800e04240b780f1050a004400380670252101420783b7075a01ac109852b0a92030416280af007a02aa008c2eb000f001c03380110ad6162414280a1015b163c0d1819d05b5028603380070aee1624008856b0976092c3868527014a019632886dd0eb2010409d828a8023001c03384bb097200dc04685270a860bfc10381ed03ba08942bb82110e5209f42ae810301d206bc086400784160dbc0b28373046a02e40508325028a060c0c58011000e004400b828500ce03c40328129081e0eb431884ad069901960338579016e18c405d83a707f201940e64007850a019c0788007025214e406080ad07ee1c5c032c29104ae099c11f856c800f019c202840f076e0eb40328631000e0b1429740a184161be41aa836b070207f40f08163037608d40b280f3017203c407b837300ce028409280eb0b2214e4060857905a2110a075c38b08ca)))) (q (q (ReplayFast.packedGroup 6 0xcca00cc15901be0302001c6c5054a1c64133833b01761c940a48303006e002c12e81530006006408b855e803319ac08f814502de0f3405a400384ba0cec05d87250292091420c841b075e0f0435c843900c205c403e86cf04e5000609b8119004a0004001816b02220434168805701d5000e0be8003031a032c00c80ef021200cc09d80e906f208641d44033821205f4000813702320064077810d0066044412580f9009203aa019c01901de05f41b88119065a000c0c6802500560c0c15d813901f2090c15286d68007046400c80ef02fa00941a280a5021204341b8800300aa094c0ab815d010604ea000c119003203bc012800100660d14084832d087900ce000817d004a063406580330875000600c80ef02fa0094000818d019600e415d80f904d6008c1ae810c8073000408c813702fa0064077825d004a044401c81090d5600ec1f5828501d500e609b811902220b440be818d0196006407780250086040401e80f90dc600e439481bd01d2114a000c119026e08b400c80ef060605f4000815700220432001c01901de04640be81370002055c12e82870822105401b80f9014a00940a88092800300941a2803701f2029409b801901de046404180030002024e0d0811080af0064077817d06e20464195830304ba0e2c191842307de0fe420b805704061d5c11980f880eb125c1e4848c803300940218101005600c41c180fb0032043c052804a80930cac1c5828504ba0dc402b8411087e07042204025804a03e401b818d026e010c080817d044a07740168267054a032c08c80750212081c024810d02220cbc01382d101de07b410880e908a901d608c802501f200dc0c6817d01960774152822504ce024c03a80ef04ba053c356841b0d7210e40754075831e046401280f9006e06340be80cb03ba089409b809302021bcc088872905a2041409d80e905f5009608c8025026e05f403a818d025a092c08881a3054a088c075412d8e1a03aa03ac02502fa04dc049819d0ca2044401d8248804b05f403a8267034a03ac12b8093004a066c1e9812d0319066e08c80eb02120ffc1fd83f107b6066c11d412d88721bf4068819f02ad01d60968111034a03ac0d3843707f201d41e9818c834f04b408881a501d60a14084811900ea0634177819b854a066c18c41a5821204dc116809301de0964156814f02320a74181832d082a03ac27b815702fa0fcc166818d033f0ba409d419b86de0be4086412d821205f409b809304ae04b408c419980da05ba0a9c29706bd000e0018152829b000c0a6414b8006052a022c0030089065e0018314832b000c26a4191800613120c6c0030a01062e00185be8313000c30a41878006182a0c2c0030bfd060e00185e082fb000c2874177800616b20b9c0030b5105c600185a482df000c2cd4167800616720b2c003097d058e001860c82c3000c2f9415f800616c20acc0030b65055e0018502828f000c2de4145800616ba0a1c0030b71050600185b6827f000c2ef413d8006134209dc0030a1104de001850c8267000c2d0413180061812093c0030991049600185c0823b000c2e2411b8006166208cc0030a2d04460018512821b000c28c41098006141a080c003095103fe00185ba81fb000c30c40f98006142a07bc0030b3d03d600185a681e3000c2d540ef80061452075c0030a210396001861e81c7000c2f140d3800618b2066c0030c2d031e00185e88187000c2f740c18006179a05fc0030c0502f600186008173000c2eb40b78006181a05ac0030bb902c6001861a815f000c2fd40ad80061872055c0030c4102a600185d8814f000c2fb40a380061822050c0030c1d027e0018628813b000c31240978006189a04ac0030bf9024e0018504811f000c2e8407f8006173a03cc0030ba501ce00185c680d7000c2e44067800618aa031c0030c45018600185ca80bf000c26c405380061332027c00309b9010e00184a6807f000c26d403381a6038a017c003060610441ca822b0bed002e005802f0006176a017c00300de132c017861502fa143c30286110062172401f85eb008a00cc0ce80370c2617e412582168067000c30c85a3006606a42da403f800600bc30a86110c3205ec18d8099063a1ca4309837d011500ce001850f0b46031c30c85eb01d2040c10e81af02ae1124223819503b602d2018c3450d5604d40158177002a059c09b82be805f000c30c84cb00de0c0c195802f0d820d1435581350056143c2d1801508fe0a7c0f2402f800618642e4802f0a1e0a8408f83070b4617ac0e3823c805f000c0ad802f0bf2077401b82a5011e168a017c003003a056c13082ad061e106420f83db074608ec397818904ce02ec05f85a305ee16d2005c0030016185435982748017000c30c832d00120e2c0018009043e063c13a8725067607fc24382150382116c24280ed04ca19ac2da40098c22000e035800b0006019c004857a8017002400187050d210026018800b054200dc017806b0012000c34a867d00be017402d830304b205243438649002603bc20a819100e100c6035800b0012000c03380370a9616042b1819d0afa160c194838b006615ba005c00b0e0a03c40048305007e01ac018807105ae0b3c113833d0716117410a8488807f000c035869480631b3c005c031001500f601181188063000c033856f00ce) (ReplayFast.packedGroup 6 0xa84031813f06e2087c36782cf044e02c402e8143002303cc076845c801300141708007014a00140048063027a0192004c007006e001404a801f012e002c1b8809d060600cc067806d08d204fc0ad834505e500160038037000a0c14004800100220d1400d80bd0852058a00dc00b04ba001c01b801b0046048c08e401b80160974182801f085201cc06781b68023001400883050016001c01b80b900e20a9c1b8833500ea092c0544011807200260058007006e0a84001833b0e4a034c07180bd01ca02ec0a48339039500160058007000a000435982a10d9e1c9404f806703060b3c212803f072205241988375004900160058007014a00dc037825f00da00240028149003a0d14026865100220c6c18e8041003e0a940e7836f06aa006c165834b04f60a0c13382e4803b00140a4800b04be001c0528029006e02e403880e3003e0cbc06780b5003a02a412582d10e1608e4133802a803b0f7c00e83d68057001c15282ab024a05fc0438227067a120a002c00b04be001c01b8005017201c4071801f065e033c02c83a1073600761f883ed00e2010c05a80e700260c4402740058016001c0528029006e01bc1a2804d080604ac1c7801b000a004600e80ae800b007c12f800700b20e841ce839f078a0f6c35c801104ce02240d6838703d606d4002824b00e5002600380370012060a013c03704dd008e00382a10043000400dc0cf0015004611b828f04960a1405b400d82aa056c0924009830a10a40c3400780160024006806f0022006c00380bd0042000435980030309008605f80bd050a014412f801d030a0a4c01783f6803b02fc05e81910062029c08e812f018208440bd836101320c6c39484e10129001e142801d0002001c06a802304d601140e24007803a000406a8285004200ac09a86ab009a026c003814903b1008614282ef054a068c0cb401d850a1acc19d83070d8202ec0cb825a80370044004800d00de03dc078801b00021acc0018172803705dc0788165003600c408d8133025e059c108817b06c2026418d872909c203d200dc03502e50046004800d0022006c078816f00aa05ca00dc01b017a02e402a818480370a1400d8001067602ec0e1825b07fe0f4400e800303061b24048807f03e600ea00ec09f055a1b24047401b84d6035400a804900da038a00ac06d030500463598001001200340cc86b3000209bc359800101aa097c142826b051e07641fb83b500da0e1407d805680130034037800902e203940088001002a0394008800101aa02bc13580ab003602b4090802702a60184152814905d9006e05780530062018400d82a50556068c058401b815603940088001015e09ac12b80230d960c4c08a8149028209cc18d809905a90036037800d0012014c0b880e5044a07740088267054a0004065825f003202ac01380ad011a07b40308211010209ca006c00d026200340378163003600043598003030d006e09980cb044a07741528267024e058c21a83ff00da0fc4054820701460284197838b004e039c0c38047018d0036112806f04ce0034000872502d2002c19d80bb0d8a0a94359801b01e2023c04f802104ba10e41ff83fb078a0ebc064816d02c1006e005872506761acc001817300fe006c0c1816d0122040c0d7821900ce07fc167818080371acc001807f02e6002c362824f040e040c212872900c60b2403381af05a20dd4240400d84da09c4133802d048200f400682b3001608b4142843507ee0ed400e80f100be027c00d838501b201b40a3816100ee038a00ec43507ee0ed412f80510e4e06540b9838500da03fc0858182801b002c116806b003a0a1412f80cf086a0fdc200800d00da0ed41d1817303060e141b28059040e03fc2128149058e041c333406b80a201ac047807f04be1c9c0fb403d805a0904138826705620b0415b82d300160a1403c808f05e6046c00d806d024a011418e808b007901e612f82b7058209c4133801d019e10d403683f708020ed41d1836500b2052403c816f070a015a03cc31d007a01e4045805f008e058203cc13d008e030a02bc04f0299015600180388017002c066404f84260512022c25f029205ec022854080930a14181826100a208ac00f82c30e4e1cdc1d183d700b20c2411d400d80a20fdc200800d074617d2021c07101c60e2c05a403f8d6610940688188807b1acc000803f009e023401b807902ee08940ee81ed04ce0a9407e825f0102157c10882468077000c3598066807301b4000402588ae12140ff847a803303940088001002b01b405a40118d66000c056400d811e10440394007802a044c00640038d92000c36780190016001c392814906760c0c00880db02e205bc0b3832d05990046012822b0016001c39281490022097405a8273072e0502008c00b000e0a14008815d0152051402a807a80230094115800b0606057c02a80110abd009600c800b000e0cec07b80e101b6009200cc00b04ba001c19d80bb0e4a05241818039050a00ec05380b9045a0ee40ae80188077002c135822b0e4a052419d80bb00720a1412e800706060ee40a9825b031601c4156816901ae052a01cc0af04d6054c055400780160c1c01983050e4a05d40cb82a102f20cec05d814906060974187841b0d72064c37280af00c2001c0b8403386520cac04b4025814e03040ac80b9045a)) (q (ReplayFast.packedGroup 3 0x8c1fb83ed00da038c05a814501da04a2011c021003a002c001800104be1c5c06281408043000c000802100da006c0028007033a00240058003000202d400981b305720532010c01b003a002c0018001003e001c052802904be0374133829107f610041ed83a30476016415281490635007600180208037001c002819d0006009c000401180d2060a004c00300020014003819d048d000e359800900ce000c0694009800e016c0058009000e0a8411386b3059e02b4212803f07220dd41d480db002203fa004c0070542000c071833700160dc400382a1044e1acc167821f090900160058007000a025c00480010d66) (q (ReplayFast.packedGroup 2 0x40088267001e01b40094011803a001c002819d0006000401b80b304dd003e00380a500520014042801700960bf40078282801b002c0018001019e00340038005033a0062006c0210006000400d801f000e00140ce800b04be1c5c20083a3061a016400680108043001c002819d0012000c000800b0042) (ReplayFast.packedGroup 1 0x7001600140018001001206740068371002a00341b78319001a0dbc18e8149000a0a940058009001a0dd4003819d0006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12718 : (runProg 5 (evenMask 217) (s12718,get4 s12718 0) p12718).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4149 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h68 h80 h85 h102 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u108 (R u104 (R u68 Z1862 68) 104) 108)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R (R u104 (R (R (R Z2060 u72 72) u100 100) u102 102) 104) u120 120)
  have u112 := (R (R u104 (R (R (R Z2063 u72 72) u100 100) u102 102) 104) u120 120)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u108 (R u104 Z2466 104) 108) 112)
  have u110 := (R u112 (R u108 (R u104 Z2472 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2478 104) 108) 112)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have good : Claims4 f s12718 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1543,Z3749,(R (R Z7135 u71 71) u119 119)⟩,⟨Z485,(R u112 (R u108 Z2268 108) 112),Z5645,Z7649⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z2699 u100 100) u120 120),(R Z6884 u71 71),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1141,(R (R Z3207 u110 110) u128 128),(R (R Z7025 u110 110) u119 119),Z1141⟩⟩,⟨⟨(R u1 Z43 1),Z1634,Z3818,(R (R (R Z7166 u71 71) u111 111) u128 128)⟩,⟨(R u108 Z595 108),(R u121 Z2529 121),(R Z5865 u120 120),(R Z7685 u119 119)⟩,⟨(R u91 Z967 91),Z2824,(R Z6912 u111 111),(R u91 Z967 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z3378,(R (R Z7044 u71 71) u99 99),(R u57 (R u27 Z1269 27) 57)⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z1761 u97 97) u100 100) u102 102),(R Z4717 u120 120),(R Z7246 u119 119)⟩,⟨(R u16 Z675 16),Z2586,(R Z6114 u71 71),(R u16 Z675 16)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R u121 Z2933 121),Z6955,(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨Z1358,Z3491,(R Z7083 u71 71),Z1358⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R u37 Z1915 37),(R Z5271 u100 100),Z7518⟩,⟨Z714,Z2649,(R Z6393 u119 119),Z714⟩,⟨(R u85 Z1123 85),(R u121 (R u91 Z3038 91) 121),(R Z6992 u99 99),(R u85 Z1123 85)⟩,⟨(R u85 Z1475 85),Z3641,(R Z7115 u71 71),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u27 Z1558 27),Z3754,(R (R Z7141 u71 71) u99 99)⟩,⟨Z509,(R u37 Z2291 37),Z5752,(R (R Z7655 u99 99) u111 111)⟩,⟨Z904,Z2771,(R Z6890 u71 71),Z904⟩,⟨(R u85 Z1175 85),Z3211,(R (R Z7029 u111 111) u119 119),(R u85 Z1175 85)⟩⟩,⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z1658 u80 80) u128 128),Z3823,(R (R Z7170 u71 71) u119 119)⟩,⟨(R u108 (R u68 Z611 68) 108),Z2554,(R Z6032 u71 71),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u91 Z980 91),Z2860,(R Z6916 u128 128),(R u91 Z980 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z3386,(R Z7050 u71 71),(R u121 (R u91 Z1295 91) 121)⟩⟩,⟨⟨(R (R (R u68 Z190 68) u72 72) u100 100),(R Z1788 u39 39),Z5116,(R Z7337 u110 110)⟩,⟨(R u16 Z683 16),Z2590,(R (R Z6136 u71 71) u99 99),(R u16 Z683 16)⟩,⟨Z1095,(R u121 Z2939 121),(R Z6973 u99 99),Z1095⟩,⟨(R u91 Z1383 91),Z3508,(R (R Z7089 u71 71) u110 110),(R u91 Z1383 91)⟩⟩,⟨⟨(R u8 Z356 8),Z2124,(R Z5377 u100 100),Z7561⟩,⟨(R (R Z723 u80 80) u110 110),Z2656,(R Z6487 u119 119),(R (R Z723 u80 80) u110 110)⟩,⟨(R u85 Z1127 85),(R u121 Z3132 121),Z6998,(R u85 Z1127 85)⟩,⟨(R u85 Z1493 85),Z3661,(R (R Z7119 u71 71) u99 99),(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u91 Z1590 91),Z3774,(R (R (R Z7158 u71 71) u110 110) u111 111)⟩,⟨(R u91 Z541 91),(R Z2352 u48 48),(R (R Z5779 u100 100) u120 120),(R (R Z7673 u110 110) u111 111)⟩,⟨Z920,Z2777,(R (R Z6896 u71 71) u111 111),Z920⟩,⟨Z1202,(R (R (R Z3262 u111 111) u119 119) u128 128),(R Z7033 u128 128),Z1202⟩⟩,⟨⟨(R u65 Z67 65),Z1712,Z3866,Z7211⟩,⟨Z647,Z2573,Z6086,Z647⟩,⟨(R u68 Z1021 68),Z2866,(R Z6926 u110 110),(R u68 Z1021 68)⟩,⟨Z1344,Z3417,(R Z7057 u71 71),Z1344⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R u37 Z1885 37),Z5146,(R Z7384 u110 110)⟩,⟨(R u16 Z687 16),Z2600,(R Z6156 u71 71),(R u16 Z687 16)⟩,⟨Z1109,(R u121 Z2974 121),Z6979,Z1109⟩,⟨(R u91 Z1393 91),Z3603,(R (R Z7093 u71 71) u119 119),(R u91 Z1393 91)⟩⟩,⟨⟨(R u1 Z411 1),(R u108 Z2157 108),Z5409,(R Z7637 u110 110)⟩,⟨(R u16 Z733 16),Z2661,(R Z6534 u99 99),(R u16 Z733 16)⟩,⟨(R u85 Z1131 85),Z3172,(R (R Z7004 u99 99) u111 111),(R u85 Z1131 85)⟩,⟨Z1525,Z3668,(R Z7125 u71 71),Z1525⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R u16 Z1620 16),Z3813,(R (R (R Z7162 u71 71) u110 110) u128 128)⟩,⟨(R u91 Z558 91),(R (R Z2404 u39 39) u48 48),(R (R Z5785 u100 100) u120 120),(R Z7678 u111 111)⟩,⟨Z933,(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R Z6900 u71 71) u128 128),Z933⟩,⟨(R (R Z1252 u72 72) u120 120),Z3341,(R Z7039 u71 71),(R (R Z1252 u72 72) u120 120)⟩⟩,⟨⟨(R u65 Z71 65),Z1735,Z3891,Z7235⟩,⟨(R (R Z670 u69 69) u109 109),Z2580,(R Z6094 u119 119),(R (R Z670 u69 69) u109 109)⟩,⟨(R u68 Z1031 68),Z2877,(R Z6931 u128 128),(R u68 Z1031 68)⟩,⟨Z1354,Z3446,(R Z7064 u71 71),Z1354⟩⟩,⟨⟨Z272,(R u37 Z1911 37),Z5236,Z7508⟩,⟨Z691,(R (R Z2645 u99 99) u119 119),(R (R Z6164 u71 71) u119 119),Z691⟩,⟨Z1113,(R u121 Z2980 121),(R Z6987 u111 111),Z1113⟩,⟨(R u91 Z1424 91),Z3633,(R (R Z7109 u71 71) u99 99),(R u91 Z1424 91)⟩⟩,⟨⟨Z455,Z2188,(R Z5471 u100 100),(R Z7642 u128 128)⟩,⟨(R u16 (R u8 Z791 8) 16),Z2670,(R Z6590 u99 99),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1135,Z3178,(R (R Z7008 u99 99) u128 128),Z1135⟩,⟨Z1533,Z3743,(R (R Z7131 u71 71) u110 110),Z1533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1545,Z3750,(R (R Z7136 u71 71) u128 128)⟩,⟨Z506,(R u108 (R Z2273 u100 100) 108),(R Z5712 u100 100),(R Z7650 u119 119)⟩,⟨(R u65 Z866 65),(R u37 Z2703 37),(R Z6885 u71 71),(R u65 Z866 65)⟩,⟨Z1148,(R (R Z3208 u110 110) u128 128),(R (R Z7026 u110 110) u128 128),Z1148⟩⟩,⟨⟨(R u1 Z44 1),Z1643,Z3820,(R Z7167 u71 71)⟩,⟨(R u108 (R u68 Z600 68) 108),(R (R Z2537 u97 97) u117 117),(R Z5870 u120 120),(R Z7686 u128 128)⟩,⟨(R u91 Z971 91),(R Z2827 u39 39),Z6913,(R u91 Z971 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z3380,(R (R Z7047 u71 71) u110 110),(R u57 (R u27 Z1270 27) 57)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z1762 u97 97) u100 100),Z5068,(R Z7279 u110 110)⟩,⟨Z678,Z2587,(R Z6116 u71 71),Z678⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R u121 Z2934 121),(R Z6957 u119 119),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u27 Z1377 27),Z3493,(R Z7084 u71 71),(R u27 Z1377 27)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z2086,(R Z5303 u120 120),(R Z7535 u99 99)⟩,⟨(R (R Z719 u80 80) u110 110),Z2650,Z6481,(R (R Z719 u80 80) u110 110)⟩,⟨(R u85 Z1124 85),(R u121 (R u91 Z3040 91) 121),(R Z6995 u110 110),(R u85 Z1124 85)⟩,⟨(R u85 Z1481 85),Z3642,(R (R Z7116 u71 71) u119 119),(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u91 Z1580 91),Z3755,(R (R Z7142 u71 71) u99 99)⟩,⟨Z510,Z2335,(R Z5774 u100 100),(R Z7657 u99 99)⟩,⟨Z905,Z2774,(R Z6891 u71 71),Z905⟩,⟨(R u85 Z1176 85),Z3219,(R (R Z7030 u111 111) u128 128),(R u85 Z1176 85)⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),(R u37 (R u1 Z1666 1) 37),Z3824,(R (R Z7171 u71 71) u128 128)⟩,⟨Z630,Z2557,(R Z6066 u99 99),Z630⟩,⟨Z989,Z2861,Z6920,Z989⟩,⟨(R u121 (R u91 Z1296 91) 121),Z3388,(R (R Z7051 u71 71) u119 119),(R u121 (R u91 Z1296 91) 121)⟩⟩,⟨⟨(R (R u68 Z191 68) u100 100),Z1821,(R Z5117 u100 100),(R Z7338 u111 111)⟩,⟨(R u16 Z684 16),Z2591,(R (R Z6148 u71 71) u110 110),(R u16 Z684 16)⟩,⟨Z1106,(R u121 Z2942 121),(R Z6976 u110 110),Z1106⟩,⟨(R u91 Z1384 91),Z3572,(R (R Z7090 u71 71) u111 111),(R u91 Z1384 91)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z2135,(R Z5379 u100 100),(R Z7562 u119 119)⟩,⟨(R u16 Z726 16),Z2657,(R Z6490 u128 128),(R u16 Z726 16)⟩,⟨(R u85 Z1128 85),(R u121 Z3138 121),(R Z6999 u119 119),(R u85 Z1128 85)⟩,⟨Z1496,Z3663,(R (R Z7122 u71 71) u110 110),Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u91 Z1596 91),Z3799,(R (R Z7159 u71 71) u110 110)⟩,⟨(R u91 Z550 91),(R Z2353 u48 48),(R Z5780 u100 100),(R Z7675 u110 110)⟩,⟨Z930,Z2778,(R Z6897 u71 71),Z930⟩,⟨Z1206,(R Z3288 u48 48),(R Z7034 u119 119),Z1206⟩⟩,⟨⟨(R u65 Z68 65),Z1726,Z3868,Z7227⟩,⟨(R (R Z666 u69 69) u109 109),Z2577,Z6090,(R (R Z666 u69 69) u109 109)⟩,⟨Z1026,Z2868,(R Z6927 u111 111),Z1026⟩,⟨Z1347,Z3425,(R Z7058 u71 71),Z1347⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R u37 Z1886 37),(R Z5152 u100 100),(R (R Z7391 u111 111) u128 128)⟩,⟨Z688,(R (R Z2641 u99 99) u119 119),(R Z6158 u71 71),Z688⟩,⟨Z1110,(R u121 Z2976 121),(R Z6980 u119 119),Z1110⟩,⟨(R u27 Z1399 27),Z3604,(R (R Z7094 u71 71) u128 128),(R u27 Z1399 27)⟩⟩,⟨⟨(R u1 Z415 1),(R u108 Z2158 108),(R Z5414 u120 120),(R Z7638 u111 111)⟩,⟨(R (R (R Z772 u71 71) u80 80) u111 111),Z2662,Z6554,(R (R (R Z772 u71 71) u80 80) u111 111)⟩,⟨Z1132,Z3173,(R Z7005 u99 99),Z1132⟩,⟨Z1526,Z3670,(R (R Z7126 u71 71) u119 119),Z1526⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1621,Z3814,(R (R Z7163 u71 71) u111 111)⟩,⟨Z565,(R (R Z2406 u39 39) u48 48),(R Z5853 u120 120),(R Z7679 u111 111)⟩,⟨Z934,(R (R (R Z2802 u102 102) u117 117) u120 120),Z6901,Z934⟩,⟨(R (R Z1253 u72 72) u120 120),Z3372,(R Z7041 u71 71),(R (R Z1253 u72 72) u120 120)⟩⟩,⟨⟨Z88,Z1737,(R Z4149 u100 100),(R Z7236 u119 119)⟩,⟨Z671,Z2583,(R Z6096 u119 119),Z671⟩,⟨(R u68 Z1032 68),(R u57 Z2929 57),Z6949,(R u68 Z1032 68)⟩,⟨Z1355,Z3449,(R Z7065 u71 71),Z1355⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R u37 Z1912 37),(R Z5264 u120 120),Z7509⟩,⟨Z702,(R (R Z2646 u99 99) u119 119),(R (R Z6166 u71 71) u128 128),Z702⟩,⟨Z1114,(R u121 Z2981 121),Z6989,Z1114⟩,⟨(R u91 Z1426 91),Z3635,(R (R Z7112 u71 71) u110 110),(R u91 Z1426 91)⟩⟩,⟨⟨Z459,(R (R Z2222 u99 99) u111 111),(R Z5504 u120 120),(R Z7643 u99 99)⟩,⟨(R u16 (R u8 Z794 8) 16),Z2677,(R (R Z6593 u99 99) u119 119),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1136,Z3193,(R (R Z7022 u110 110) u111 111),Z1136⟩,⟨Z1534,Z3745,(R (R Z7132 u71 71) u111 111),Z1534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1548,Z3752,(R (R (R Z7139 u71 71) u99 99) u110 110)⟩,⟨Z507,(R u37 Z2278 37),(R Z5748 u120 120),(R Z7651 u128 128)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2753,(R Z6887 u71 71),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1167,(R Z3209 u110 110),(R Z7027 u111 111),Z1167⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1655 u80 80) u128 128),Z3821,(R (R Z7168 u71 71) u119 119)⟩,⟨(R u108 (R u68 Z606 68) 108),Z2541,(R Z5871 u120 120),(R (R Z7687 u119 119) u128 128)⟩,⟨(R u91 Z977 91),(R Z2829 u39 39),Z6914,(R u91 Z977 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z3382,(R (R Z7048 u71 71) u111 111),(R u121 (R u91 Z1284 91) 121)⟩⟩,⟨⟨(R (R u68 Z188 68) u72 72),(R (R Z1763 u97 97) u102 102),Z5072,(R (R Z7281 u110 110) u119 119)⟩,⟨Z680,Z2588,(R Z6132 u71 71),Z680⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R u121 Z2936 121),Z6971,(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u91 Z1379 91),Z3495,(R Z7085 u71 71),(R u91 Z1379 91)⟩⟩,⟨⟨(R Z326 u39 39),(R u121 Z2106 121),(R Z5309 u120 120),(R Z7553 u110 110)⟩,⟨(R (R Z720 u80 80) u110 110),Z2651,Z6483,(R (R Z720 u80 80) u110 110)⟩,⟨(R u85 Z1125 85),(R u121 (R u91 Z3041 91) 121),(R Z6996 u111 111),(R u85 Z1125 85)⟩,⟨(R u85 Z1482 85),Z3644,(R (R Z7117 u71 71) u128 128),(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u91 Z1584 91),Z3756,(R (R (R Z7143 u71 71) u99 99) u119 119)⟩,⟨Z511,(R Z2350 u48 48),(R (R Z5775 u100 100) u120 120),(R (R Z7658 u99 99) u119 119)⟩,⟨Z908,Z2775,(R (R Z6892 u71 71) u99 99),Z908⟩,⟨(R (R Z1199 u71 71) u119 119),Z3225,Z7031,(R (R Z1199 u71 71) u119 119)⟩⟩,⟨⟨(R u68 (R u65 Z65 65) 68),(R u37 (R u1 Z1672 1) 37),Z3835,(R (R (R Z7172 u71 71) u119 119) u128 128)⟩,⟨Z640,Z2560,(R Z6068 u99 99),Z640⟩,⟨Z1002,Z2863,Z6922,Z1002⟩,⟨Z1307,Z3390,(R (R Z7052 u71 71) u128 128),Z1307⟩⟩,⟨⟨(R (R (R u68 Z192 68) u72 72) u100 100),(R u37 Z1875 37),Z5119,(R Z7341 u119 119)⟩,⟨(R u16 Z685 16),Z2592,(R (R Z6152 u71 71) u111 111),(R u16 Z685 16)⟩,⟨Z1107,(R u121 Z2943 121),(R Z6977 u111 111),Z1107⟩,⟨(R u91 Z1385 91),Z3574,(R Z7091 u71 71),(R u91 Z1385 91)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R u108 Z2145 108),Z5403,Z7633⟩,⟨(R u16 Z728 16),Z2658,(R Z6492 u128 128),(R u16 Z728 16)⟩,⟨(R u85 Z1129 85),(R (R Z3155 u109 109) u117 117),(R Z7000 u128 128),(R u85 Z1129 85)⟩,⟨Z1500,Z3665,(R (R Z7123 u71 71) u111 111),Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u91 Z1598 91),Z3810,(R (R Z7160 u71 71) u110 110)⟩,⟨(R u91 Z554 91),Z2354,(R (R Z5783 u100 100) u120 120),(R (R Z7676 u110 110) u119 119)⟩,⟨Z931,Z2779,(R Z6898 u71 71),Z931⟩,⟨Z1238,Z3317,(R Z7035 u128 128),Z1238⟩⟩,⟨⟨(R u65 Z69 65),Z1733,Z3875,(R Z7232 u110 110)⟩,⟨(R (R Z668 u69 69) u109 109),Z2578,Z6092,(R (R Z668 u69 69) u109 109)⟩,⟨(R u68 Z1027 68),Z2870,Z6928,(R u68 Z1027 68)⟩,⟨Z1350,Z3441,(R (R Z7062 u71 71) u110 110),Z1350⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R u37 Z1888 37) u39 39),(R Z5183 u120 120),(R Z7503 u99 99)⟩,⟨Z689,(R Z2642 u119 119),(R Z6160 u71 71),Z689⟩,⟨Z1111,(R u121 Z2977 121),(R Z6981 u128 128),Z1111⟩,⟨(R u91 Z1422 91),Z3613,(R Z7107 u71 71),(R u91 Z1422 91)⟩⟩,⟨⟨(R u65 Z437 65),Z2170,(R Z5467 u100 100),Z7640⟩,⟨(R (R (R Z774 u71 71) u80 80) u111 111),Z2663,Z6558,(R (R (R Z774 u71 71) u80 80) u111 111)⟩,⟨Z1133,Z3174,(R Z7006 u99 99),Z1133⟩,⟨Z1529,Z3706,(R (R Z7127 u71 71) u128 128),Z1529⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u16 Z1622 16),Z3816,(R (R Z7164 u71 71) u111 111)⟩,⟨(R u16 Z566 16),Z2511,Z5854,(R (R Z7680 u111 111) u119 119)⟩,⟨Z935,(R (R (R Z2803 u102 102) u117 117) u120 120),Z6906,Z935⟩,⟨(R u57 (R u27 Z1258 27) 57),Z3375,(R Z7042 u71 71),(R u57 (R u27 Z1258 27) 57)⟩⟩,⟨⟨(R u1 Z101 1),(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R Z4573 u100 100) u120 120),(R Z7237 u128 128)⟩,⟨(R u16 Z672 16),Z2584,(R Z6100 u128 128),(R u16 Z672 16)⟩,⟨(R u68 Z1034 68),(R u121 Z2931 121),(R Z6953 u110 110),(R u68 Z1034 68)⟩,⟨Z1356,Z3475,(R (R Z7066 u71 71) u119 119),Z1356⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R u37 Z1913 37),Z5266,(R Z7510 u119 119)⟩,⟨Z703,Z2647,(R (R Z6168 u71 71) u128 128),Z703⟩,⟨Z1115,(R u121 Z2982 121),(R Z6990 u119 119),Z1115⟩,⟨(R u91 Z1429 91),Z3637,(R (R Z7113 u71 71) u111 111),(R u91 Z1429 91)⟩⟩,⟨⟨Z482,(R u112 (R u108 Z2250 108) 112),Z5603,(R Z7646 u110 110)⟩,⟨(R (R u16 Z800 16) u48 48),Z2688,(R (R Z6665 u110 110) u119 119),(R (R u16 Z800 16) u48 48)⟩,⟨Z1137,Z3202,(R Z7023 u110 110),Z1137⟩,⟨Z1536,Z3746,(R Z7133 u71 71),Z1536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1551,Z3753,(R (R (R Z7140 u71 71) u99 99) u111 111)⟩,⟨Z508,(R u37 Z2285 37),(R Z5749 u120 120),(R (R Z7654 u99 99) u110 110)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2764,(R Z6889 u71 71),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1168,(R (R Z3210 u110 110) u128 128),(R Z7028 u111 111),Z1168⟩⟩,⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z1656 u80 80) u128 128),Z3822,(R (R Z7169 u71 71) u128 128)⟩,⟨(R u108 Z607 108),Z2553,(R Z6030 u71 71),(R u108 Z607 108)⟩,⟨(R u91 Z979 91),(R Z2830 u39 39),(R Z6915 u119 119),(R u91 Z979 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z3384,(R Z7049 u71 71),(R u121 (R u91 Z1293 91) 121)⟩⟩,⟨⟨(R (R (R u68 Z189 68) u72 72) u100 100),Z1773,Z5089,Z7332⟩,⟨(R u16 Z682 16),Z2589,(R (R Z6134 u71 71) u99 99),(R u16 Z682 16)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R u121 Z2938 121),Z6972,(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u91 Z1380 91),Z3496,(R (R Z7086 u71 71) u99 99),(R u91 Z1380 91)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z2117,(R Z5376 u100 100),(R Z7557 u111 111)⟩,⟨(R (R Z721 u80 80) u110 110),Z2655,(R Z6485 u119 119),(R (R Z721 u80 80) u110 110)⟩,⟨(R u85 Z1126 85),(R Z3100 u128 128),Z6997,(R u85 Z1126 85)⟩,⟨(R u85 Z1487 85),Z3645,(R Z7118 u71 71),(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u91 Z1585 91),Z3757,(R (R (R Z7144 u71 71) u99 99) u128 128)⟩,⟨Z534,(R Z2351 u48 48),(R Z5776 u100 100),(R (R Z7659 u99 99) u128 128)⟩,⟨Z909,Z2776,(R (R Z6895 u71 71) u110 110),Z909⟩,⟨Z1201,(R (R (R Z3258 u111 111) u119 119) u128 128),(R Z7032 u119 119),Z1201⟩⟩,⟨⟨(R u65 Z66 65),(R u37 (R u1 Z1678 1) 37),Z3854,(R Z7182 u110 110)⟩,⟨Z642,Z2568,(R Z6084 u111 111),Z642⟩,⟨(R Z1014 u4 4),Z2864,(R Z6923 u99 99),(R Z1014 u4 4)⟩,⟨Z1324,Z3415,(R Z7056 u71 71),Z1324⟩⟩,⟨⟨(R (R (R u68 Z193 68) u72 72) u100 100),(R u37 Z1876 37),Z5122,(R Z7342 u128 128)⟩,⟨(R u16 Z686 16),Z2593,(R Z6154 u71 71),(R u16 Z686 16)⟩,⟨Z1108,(R u121 Z2945 121),Z6978,Z1108⟩,⟨(R u91 Z1388 91),Z3602,(R Z7092 u71 71),(R u91 Z1388 91)⟩⟩,⟨⟨(R u1 Z408 1),(R u108 Z2147 108),Z5405,(R Z7634 u99 99)⟩,⟨(R u16 Z731 16),Z2659,(R Z6525 u119 119),(R u16 Z731 16)⟩,⟨(R u85 Z1130 85),Z3158,(R (R Z7003 u99 99) u110 110),(R u85 Z1130 85)⟩,⟨Z1523,Z3666,(R Z7124 u71 71),Z1523⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1606,Z3811,(R (R (R Z7161 u71 71) u110 110) u119 119)⟩,⟨(R u91 Z555 91),(R Z2355 u48 48),(R (R Z5784 u100 100) u120 120),(R (R Z7677 u110 110) u128 128)⟩,⟨Z932,Z2797,(R (R Z6899 u71 71) u119 119),Z932⟩,⟨(R (R Z1250 u72 72) u120 120),Z3326,(R (R Z7036 u119 119) u128 128),(R (R Z1250 u72 72) u120 120)⟩⟩,⟨⟨(R u65 Z70 65),Z1734,Z3888,(R Z7233 u111 111)⟩,⟨(R (R Z669 u69 69) u109 109),Z2579,(R Z6093 u119 119),(R (R Z669 u69 69) u109 109)⟩,⟨(R u68 Z1029 68),Z2874,(R Z6930 u119 119),(R u68 Z1029 68)⟩,⟨Z1351,Z3443,(R (R Z7063 u71 71) u111 111),Z1351⟩⟩,⟨⟨(R u8 Z261 8),(R u37 Z1910 37),(R Z5188 u120 120),(R Z7507 u111 111)⟩,⟨Z690,(R Z2644 u99 99),(R (R Z6162 u71 71) u119 119),Z690⟩,⟨Z1112,(R u121 Z2979 121),(R Z6986 u110 110),Z1112⟩,⟨(R u91 Z1423 91),Z3632,(R Z7108 u71 71),(R u91 Z1423 91)⟩⟩,⟨⟨(R u65 Z443 65),Z2181,(R (R Z5469 u100 100) u120 120),(R Z7641 u119 119)⟩,⟨(R (R (R Z775 u71 71) u80 80) u111 111),Z2667,(R Z6561 u119 119),(R (R (R Z775 u71 71) u80 80) u111 111)⟩,⟨Z1134,Z3177,(R (R Z7007 u99 99) u119 119),Z1134⟩,⟨Z1530,Z3742,(R (R Z7128 u71 71) u99 99),Z1530⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u16 Z1626 16),Z3817,(R (R (R Z7165 u71 71) u111 111) u119 119)⟩,⟨(R u16 Z577 16),(R u121 Z2516 121),(R Z5863 u120 120),(R (R Z7681 u111 111) u128 128)⟩,⟨(R u27 Z941 27),Z2821,(R Z6911 u110 110),(R u27 Z941 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z3376,(R Z7043 u71 71),(R u57 (R u27 Z1267 27) 57)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1760 u97 97) u100 100) u102 102),(R Z4713 u120 120),(R Z7242 u110 110)⟩,⟨(R u16 Z673 16),Z2585,(R Z6104 u71 71),(R u16 Z673 16)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R u121 Z2932 121),(R Z6954 u111 111),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1357,Z3488,(R (R Z7067 u71 71) u128 128),Z1357⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R u37 Z1914 37),Z5267,(R Z7511 u128 128)⟩,⟨Z705,Z2648,Z6362,Z705⟩,⟨(R u85 Z1122 85),(R u121 (R u91 Z3029 91) 121),(R Z6991 u128 128),(R u85 Z1122 85)⟩,⟨Z1447,Z3639,(R Z7114 u71 71),Z1447⟩⟩,⟨⟨Z484,(R u112 (R u108 Z2262 108) 112),Z5606,(R Z7647 u111 111)⟩,⟨(R u1 Z840 1),(R (R Z2698 u100 100) u120 120),(R Z6701 u119 119),(R u1 Z840 1)⟩,⟨Z1139,(R (R Z3205 u110 110) u128 128),(R Z7024 u110 110),Z1139⟩,⟨Z1540,Z3747,(R Z7134 u71 71),Z1540⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12718 ok12718)

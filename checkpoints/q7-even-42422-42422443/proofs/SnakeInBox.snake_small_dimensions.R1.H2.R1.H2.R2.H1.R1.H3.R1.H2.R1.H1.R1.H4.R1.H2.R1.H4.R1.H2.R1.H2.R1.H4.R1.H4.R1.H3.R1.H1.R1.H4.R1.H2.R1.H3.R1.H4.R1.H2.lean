import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1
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
private def s28646 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3342663) (lf 155655) (lf 155655)) (node (lf 892965) (lf 1008923973604081750) (lf 892965) (lf 892965)) (node (lf 16040714383) (lf 990869989521514510) (lf 16040714383) (lf 16040714383)) (node (lf 9372026984762366017710) (lf 846758097832984596) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 1466519) (lf 783718704608559144) (lf 1466519) (lf 1466519)) (node (lf 1117015867253227672) (lf 1112519960582537248) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16443547829) (lf 7231862355198526914592) (lf 16443547829) (lf 16443547829))) (node (node (lf 1270064576834265106) (lf 810740301231980584) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1135012671898730652) (lf 8855473070163815612446) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 70925010329693) (lf 1112518863486812228) (lf 70925010329693) (lf 70925010329693)) (node (lf 140204578824415) (lf 8781496945983028166692) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 123705863954585) (lf 954865384912748602) (lf 123705863954585) (lf 123705863954585)) (node (lf 98531217785703672605851654) (lf 8855473093253559795784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913040457) (lf 846754799298101262) (lf 6913040457) (lf 6913040457)) (node (lf 3326223) (lf 8117504244514963456060) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3408215) (lf 1597587) (lf 1597587)) (node (lf 16174669993) (lf 1035951068926492768) (lf 16174669993) (lf 16174669993)) (node (lf 14698586323) (lf 1112477078823108628) (lf 14698586323) (lf 14698586323)) (node (lf 132507192107217) (lf 8781587009179482718228) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 99516071190675) (lf 1026927927625547800) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825541145) (lf 837768497206870068) (lf 3825541145) (lf 3825541145)) (node (lf 16846151899) (lf 1112503468176310308) (lf 16846151899) (lf 16846151899)) (node (lf 2056315) (lf 1153009474127347744) (lf 2056315) (lf 2056315))) (node (node (lf 121506840682645) (lf 1035935127954047016) (lf 121506840682645) (lf 121506840682645)) (node (lf 17114341567) (lf 9150666016837537234984) (lf 17114341567) (lf 17114341567)) (node (lf 123710025113761) (lf 1062963873282097232) (lf 123710025113761) (lf 123710025113761)) (node (lf 70927023743073) (lf 9445669804630327558180) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 3557105701) (lf 954870336271843392) (lf 3557105701) (lf 3557105701)) (node (lf 1646791) (lf 9372026976508780085344) (lf 1646791) (lf 1646791)) (node (lf 7583899689) (lf 9445579720543152078862) (lf 7583899689) (lf 7583899689)) (node (lf 3293467) (lf 8707800059272789360708) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10134610055) (lf 3514795) (lf 10134610055) (lf 10134610055)) (node (lf 1466531) (lf 1135032463510175844) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 1112479278249050138) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 8781370839695903424538) (lf 2007267) (lf 2007267))) (node (node (lf 10268893331) (lf 107214867234874) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550665770) (lf 1035937875927810120) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890928797) (lf 135802839924778) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889492573) (lf 8707755003485306273824) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 122606352326811) (lf 963865987097739310) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953575613) (lf 9298023806540972556346) (lf 12953575613) (lf 12953575613)) (node (lf 8634112179769926238370) (lf 7674512145478718750734) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304359002337) (lf 891820483057057834) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1368103) (lf 1144021520621748288) (lf 1368103) (lf 1368103)) (node (lf 1695883) (lf 135799618560020) (lf 1695883) (lf 1695883)) (node (lf 8389501035) (lf 8781587005880947834894) (lf 8389501035) (lf 8389501035)) (node (lf 3391797) (lf 9445723872015111913552) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1269899) (lf 3506547) (lf 1269899) (lf 1269899)) (node (lf 9002857884217955877012) (lf 1135043454868357240) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101255833) (lf 882803943993278496) (lf 15101255833) (lf 15101255833)) (node (lf 8121131093) (lf 1062934181702877210) (lf 8121131093) (lf 8121131093))) (node (node (lf 10268893333) (lf 139651064234110) (lf 10268893333) (lf 10268893333)) (node (lf 4362575925) (lf 1117018062383415396) (lf 4362575925) (lf 4362575925)) (node (lf 69825364418591) (lf 891816085010481203) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104664527069) (lf 9445795903220870905888) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8191210140077751713934) (lf 1008905281906409524) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 9298276011418640646208) (lf 1630403) (lf 1630403)) (node (lf 1099008066820260004) (lf 7674566188674247294990) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 9482770504547611443392) (lf 1153035862406725674) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 1384615) (lf 963886877818667092) (lf 1384615) (lf 1384615)) (node (lf 7449747535) (lf 806232303759261710) (lf 7449747535) (lf 7449747535)) (node (lf 1135039063399366860) (lf 7674566191972782178324) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3375425)))) (node (node (node (node (lf 1138821) (lf 3260747) (lf 1138821) (lf 1138821)) (node (lf 11142112669538808283150) (lf 1035945571368353878) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7584096337) (lf 1112511163281424398) (lf 7584096337) (lf 7584096337)) (node (lf 9372022478413690945710) (lf 990873288056324116) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14161191059) (lf 107212853936152) (lf 14161191059) (lf 14161191059)) (node (lf 1368215) (lf 1026913084487008296) (lf 1368215) (lf 1368215)) (node (lf 1794139) (lf 90163376373796) (lf 1794139) (lf 1794139)) (node (lf 1040503) (lf 8191093047033168429088) (lf 1040503) (lf 1040503))) (node (node (lf 6862900449933387776138) (lf 864783496760524840) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362592303) (lf 9371810772940340330536) (lf 4362592303) (lf 4362592303)) (node (lf 70925010329633) (lf 936857579513495603) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445881521099734106302) (lf 8117450188125295378468) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 123708011454621) (lf 1008913531397734458) (lf 123708011454621) (lf 123708011454621)) (node (lf 8486466154191170060422) (lf 9372026963314640552008) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584145449) (lf 990869989521440782) (lf 7584145449) (lf 7584145449)) (node (lf 3227925) (lf 9445669817824467091516) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1351813) (lf 3178845) (lf 1351813) (lf 1351813)) (node (lf 131954281660584) (lf 1117015862219309152) (lf 131954281660584) (lf 131954281660584)) (node (lf 12544308438262509879364) (lf 891794094777851924) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16175194321) (lf 8781650059574266019860) (lf 16175194321) (lf 16175194321))) (node (node (lf 117110136316053) (lf 1080971123154092056) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622761) (lf 864793393506025530) (lf 12416622761) (lf 12416622761)) (node (lf 1810525) (lf 999889283538378788) (lf 1810525) (lf 1810525)) (node (lf 8523833403) (lf 8707709967489032486944) (lf 8523833403) (lf 8523833403))) (node (node (lf 990879889489084564) (lf 1116999921246863400) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12819226783) (lf 9150422825756193669166) (lf 12819226783) (lf 12819226783)) (node (lf 141302345474257) (lf 1153035862406725683) (lf 141302345474257) (lf 141302345474257)) (node (lf 70926889590881) (lf 9445723847825856102436) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10773348927599102173218) (lf 1008913531800387648) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1712329) (lf 8855473108646722584676) (lf 1712329) (lf 1712329)) (node (lf 13282196226605658472488) (lf 8191237152325639897102) (lf 13282196226605658472488) (lf 13282196226605658472488)) (node (lf 3457321) (lf 8707863109667572662340) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11342651527) (lf 3178861) (lf 11342651527) (lf 11342651527)) (node (lf 93091568025198314593337380) (lf 1117019160754192486) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967038163) (lf 936833390257528858) (lf 14967038163) (lf 14967038163)) (node (lf 2023651) (lf 7231862351899992031258) (lf 2023651) (lf 2023651))) (node (node (lf 10671546515) (lf 116561320050772) (lf 10671546515) (lf 10671546515)) (node (lf 855787295844221082) (lf 1144024266984898632) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8265136760400524181660) (lf 114361222430762) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224768237) (lf 8191291205416773091360) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 122606352326799) (lf 1080971124630487086) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953559225) (lf 8486403099391829803072) (lf 12953559225) (lf 12953559225)) (node (lf 7315693605) (lf 9445399576558056931342) (lf 7315693605) (lf 7315693605)) (node (lf 141304358904033) (lf 1062957271447273514) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 11745435815) (lf 1008916280780783688) (lf 11745435815) (lf 11745435815)) (node (lf 1794187) (lf 16576307242) (lf 1794187) (lf 1794187)) (node (lf 8389501029) (lf 8781641049076476379150) (lf 8389501029) (lf 8389501029)) (node (lf 3522869) (lf 8781713142954398154832) (lf 3522869) (lf 3522869)))) (node (node (node (lf 5301854223) (lf 3408249) (lf 5301854223) (lf 5301854223)) (node (lf 516147) (lf 1144052853146370172) (lf 516147) (lf 516147)) (node (lf 15101239497) (lf 936847139521822752) (lf 15101239497) (lf 15101239497)) (node (lf 8389566517) (lf 9445579727140221845530) (lf 8389566517) (lf 8389566517))) (node (node (lf 101715631349909) (lf 954849991749959710) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115557187765) (lf 1117019161895043174) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202833862871) (lf 999902477677985843) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445872513900345131228) (lf 891802890870800420) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 53328528793625) (lf 1035926879670681652) (lf 53328528793625) (lf 53328528793625)) (node (lf 55531042054213) (lf 9298113886230101524552) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820014244) (lf 8781370833098833657870) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3227907) (lf 1153042459476590634) (lf 3227907) (lf 3227907))) (node (node (lf 1515689) (lf 1026937272601968724) (lf 1515689) (lf 1515689)) (node (lf 7449862223) (lf 1112479277443743758) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574767) (lf 8781370836397368541204) (lf 69826572574767) (lf 69826572574767)) (lf 3522881)))) (node (node (node (node (lf 1138823) (lf 3211601) (lf 1138823) (lf 1138823)) (node (lf 16040452263) (lf 1117010364661170262) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322191048) (lf 1071955127135223822) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856946257) (lf 1153002877057581076) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7748434236364146507923) (lf 878307490654584856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 1134999475544096808) (lf 1515577) (lf 1515577)) (node (lf 6107586587) (lf 846775147242684452) (lf 6107586587) (lf 6107586587)) (node (lf 2089207) (lf 846764694902751264) (lf 2089207) (lf 2089207))) (node (node (lf 8043618172539877081226) (lf 954855489308098600) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228341791) (lf 9150485872852442087464) (lf 4228341791) (lf 4228341791)) (node (lf 70925010214945) (lf 1112511167039520838) (lf 70925010214945) (lf 70925010214945)) (node (lf 2105473) (lf 9445615761434799013924) (lf 2105473) (lf 2105473))) (node (node (lf 1008911880453079196) (lf 1116994971498381370) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4899528773) (lf 8855473099850629562452) (lf 4899528773) (lf 4899528773)) (node (lf 8121098341) (lf 1152999578522697742) (lf 8121098341) (lf 8121098341)) (node (lf 3408153) (lf 9445732868219250393148) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221798021) (lf 3293533) (lf 13221798021) (lf 13221798021)) (node (lf 16107700392) (lf 1144037459983581280) (lf 16107700392) (lf 16107700392)) (node (lf 121510330785941) (lf 990873288056397844) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153054011731837136) (lf 6051252716781923729434) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 7822230220957885309074) (lf 1135014318682636312) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526425) (lf 1116994972639232058) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057749) (lf 1071946878650048548) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980598971) (lf 8117450185926272122912) (lf 16980598971) (lf 16980598971))) (node (node (lf 1302559) (lf 1144021519011135528) (lf 1302559) (lf 1302559)) (node (lf 70922862567457) (lf 7084387492795500675124) (lf 70922862567457) (lf 70922862567457)) (node (lf 15101206689) (lf 1071977664975962163) (lf 15101206689) (lf 15101206689)) (node (lf 70926889394241) (lf 882808885621522474) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 125906229469349) (lf 1035935129564659776) (lf 125906229469349) (lf 125906229469349)) (node (lf 1695949) (lf 9150666050922397696102) (lf 1695949) (lf 1695949)) (node (lf 7315742763) (lf 7674737325460087685134) (lf 7315742763) (lf 7315742763)) (node (lf 3260715) (lf 8191291226307494019142) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13490266265) (lf 3244399) (lf 13490266265) (lf 13490266265)) (node (lf 103916265447573) (lf 1144040758518464614) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430036119) (lf 738678303241830432) (lf 14430036119) (lf 14430036119)) (node (lf 2056403) (lf 8191093043734633545754) (lf 2056403) (lf 2056403))) (node (node (lf 1253401) (lf 125357413072996) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078618) (lf 1144031963566293078) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298167940976408625308) (lf 135804584968234) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139105067180221) (lf 8191345248612301635616) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122606218076303) (lf 1144009972192886830) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953526433) (lf 8855446067257749012544) (lf 12953526433) (lf 12953526433)) (node (lf 130307497681093) (lf 7231817309306648477710) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304224751809) (lf 990900775847247914) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 11745419399) (lf 1080973871060746312) (lf 11745419399) (lf 11745419399)) (node (lf 14832771277) (lf 135804584968243) (lf 14832771277) (lf 14832771277)) (node (lf 139104396091621) (lf 9445732842930482954254) (lf 139104396091621) (lf 139104396091621)) (lf 3506487))) (node (node (node (lf 927828394254614662) (lf 3506553) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 93696104730989123072213014) (lf 9371846792941266337816) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14295834777) (lf 999887084515123232) (lf 14295834777) (lf 14295834777)) (node (lf 16980582645) (lf 7674737332057157451802) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416458905) (lf 1008913529518686238) (lf 12416458905) (lf 12416458905)) (node (lf 139100906021045) (lf 1135043456009207928) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918371161194702) (lf 1112519962461585468) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9335178535360133824700) (lf 1062939679261016100) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 4362346521) (lf 1116991672963498036) (lf 4362346521) (lf 4362346521)) (node (lf 8412670172896167502018) (lf 8486511190180933402696) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6912794663) (lf 7231862345302922264590) (lf 6912794663) (lf 6912794663)) (node (lf 3416479) (lf 7674728343549600366652) (lf 3416479) (lf 3416479))) (node (node (lf 10994736881380318601250) (lf 1080980468130512980) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14966989007) (lf 846754799298174990) (lf 14966989007) (lf 14966989007)) (node (lf 110621361578709332567638062) (lf 7231862348601457147924) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3227973)))) (node (node (node (node (lf 1204363) (lf 3342673) (lf 1204363) (lf 1204363)) (node (lf 131403384938639) (lf 1144031962425442390) (lf 131403384938639) (lf 131403384938639)) (node (lf 1080987069898653896) (lf 1153057303823384590) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8657969261) (lf 8707745989688981749780) (lf 8657969261) (lf 8657969261))) (node (node (lf 1243039678253408274) (lf 963853892469833752) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 8120639541) (lf 1026916383021891630) (lf 8120639541) (lf 8120639541)) (node (lf 14832853203) (lf 891811143516471332) (lf 14832853203) (lf 14832853203)) (node (lf 13872528070710259515448) (lf 990879885126090784) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 103914386186389) (lf 1008913530189774888) (lf 103914386186389) (lf 103914386186389)) (node (lf 8523341855) (lf 8855464068462118993960) (lf 8523341855) (lf 8523341855)) (node (lf 123710025212113) (lf 999913472794427443) (lf 123710025212113) (lf 123710025212113)) (node (lf 70927023841345) (lf 8117504231320823922724) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 11208532131) (lf 1144021520219095098) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 9371972933313251541088) (lf 13490512069) (lf 13490512069)) (node (lf 8120999977) (lf 8117414147233648443406) (lf 8120999977) (lf 8120999977)) (node (lf 3162395) (lf 7674737355146901635140) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1171591) (lf 3318163) (lf 1171591) (lf 1171591)) (node (lf 417827) (lf 1080989267981631588) (lf 417827) (lf 417827)) (node (lf 16443416773) (lf 720660606197432346) (lf 16443416773) (lf 16443416773)) (node (lf 679987) (lf 7305631313796454940698) (lf 679987) (lf 679987))) (node (node (lf 1237015) (lf 92369446854696) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 1035933477881299008) (lf 16711622809) (lf 16711622809)) (node (lf 1567320846287716436) (lf 103358119960618) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 16846119099) (lf 9445615759235775758368) (lf 16846119099) (lf 16846119099))) (node (node (lf 52228882915343) (lf 878307492130979886) (lf 52228882915343) (lf 52228882915343)) (node (lf 96718788228421268288241696) (lf 8412616116499787612212) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6913040483) (lf 666610812995141646) (lf 6913040483) (lf 6913040483)) (node (lf 70926084087873) (lf 999902477677985834) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 1026913085091496068) (lf 1116999922857476160) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1679499) (lf 9372063014101892137072) (lf 1679499) (lf 1679499)) (node (lf 16846266603) (lf 9445624756539425865742) (lf 16846266603) (lf 16846266603)) (node (lf 3408175) (lf 8781650087062056714310) (lf 3408175) (lf 3408175)))) (node (node (node (lf 900812294652477572) (lf 3482023) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 6936804533563976614036) (lf 1135039056821846128) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711868629) (lf 98417028448288) (lf 16711868629) (lf 16711868629)) (node (lf 9224480056518695862450) (lf 891797393312661530) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1261038684137005078) (lf 136349911965816) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 68723839311931) (lf 1135030261869674592) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701911) (lf 130853897093162) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224719037) (lf 8707863089876363362336) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8191075032088930599054) (lf 878307492533633076) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1597507) (lf 8855464081656258527296) (lf 1597507) (lf 1597507)) (node (lf 134706081079461) (lf 720654008523685902) (lf 134706081079461) (lf 134706081079461)) (node (lf 141303956250817) (lf 990906273405468714) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1384489) (lf 1135017066589290568) (lf 1384489) (lf 1384489)) (node (lf 15906611405) (lf 806225706689396750) (lf 15906611405) (lf 15906611405)) (node (lf 1135039063399416036) (lf 8707556838504631844884) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3440955))) (node (node (node (lf 270351) (lf 3416479) (lf 270351) (lf 270351)) (node (lf 1515671) (lf 963857192145567774) (lf 1515671) (lf 1515671)) (node (lf 16711950489) (lf 1062947929088426016) (lf 16711950489) (lf 16711950489)) (node (lf 16980549861) (lf 9445669799132769419290) (lf 16980549861) (lf 16980549861))) (node (node (lf 32437673615379) (lf 1116999920575774750) (lf 32437673615379) (lf 32437673615379)) (node (lf 139101174472861) (lf 8855220868584682405918) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918370892693662) (lf 936856486645727300) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 115457138711704186634747966) (lf 7674692301558441803812) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 88521357631641) (lf 1144013270727770164) (lf 88521357631641) (lf 88521357631641)) (node (lf 8412670172895966150788) (lf 8486529204579442917448) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720617126) (lf 8191093037137563779086) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3383707) (lf 7674737350748855124028) (lf 3383707) (lf 3383707))) (node (node (lf 499755) (lf 1135023663659057236) (lf 499755) (lf 499755)) (node (lf 16040714439) (lf 1112497969141694478) (lf 16040714439) (lf 16040714439)) (node (lf 132507192058031) (lf 8191093040436098662420) (lf 132507192058031) (lf 132507192058031)) (lf 3162439))))) (node (node (node (node (node (lf 286739) (lf 3162443) (lf 286739) (lf 286739)) (node (lf 892989) (lf 1008923977362178134) (lf 892989) (lf 892989)) (node (lf 8781650092566125265038) (lf 1112510063769780238) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8855513644349823500462) (lf 882786895388819476) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1812111379) (lf 3441023) (lf 1812111379) (lf 1812111379)) (node (lf 1564839) (lf 837761900137103400) (lf 1564839) (lf 1564839)) (node (lf 1117010369560772760) (lf 1153009474127421472) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16443416757) (lf 7305649331493499338784) (lf 16443416757) (lf 16443416757))) (node (node (lf 10404369013426501148690) (lf 878300894658461736) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1135011022429913244) (lf 9372026940224896368670) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 53332690051105) (lf 1071964470836232243) (lf 53332690051105) (lf 53332690051105)) (node (lf 140204578824383) (lf 9445579732637779984420) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 123708011454623) (lf 954870335869190202) (lf 123708011454623) (lf 123708011454623)) (node (lf 8486466157489772093634) (lf 9150620998433449492552) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6913040425) (lf 882783596853936142) (lf 6913040425) (lf 6913040425)) (node (lf 3490065) (lf 8191291220809935880252) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597603) (lf 3490135) (lf 1597603) (lf 1597603)) (node (lf 16174817455) (lf 1035951072684589152) (lf 16174817455) (lf 16174817455)) (node (lf 8043744303020015894674) (lf 738671706172063764) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194349) (lf 9445669795834234535956) (lf 16175194349) (lf 16175194349))) (node (node (lf 99516339658901) (lf 1035911486507892760) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120639529) (lf 864790094971142196) (lf 8120639529) (lf 8120639529)) (node (lf 14967070875) (lf 990882084149420068) (lf 14967070875) (lf 14967070875)) (node (lf 8523849851) (lf 7305757417884556427296) (lf 8523849851) (lf 8523849851))) (node (node (lf 121508719763613) (lf 1080956278874701864) (lf 121508719763613) (lf 121508719763613)) (node (lf 12819325103) (lf 9372026945722454507560) (lf 12819325103) (lf 12819325103)) (node (lf 15101305041) (lf 1112518864292118608) (lf 15101305041) (lf 15101305041)) (node (lf 70927023743041) (lf 8191345250811324891172) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 6778331173) (lf 963875882702389312) (lf 6778331173) (lf 6778331173)) (node (lf 14027399365) (lf 9298276029010826690656) (lf 14027399365) (lf 14027399365)) (node (lf 8120770601) (lf 7305793436785970806798) (lf 8120770601) (lf 8120770601)) (node (lf 3326235) (lf 8781587035567761784900) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 11208351879) (lf 11208351879)) (node (lf 1466515) (lf 1144039659006836836) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672278) (lf 84665818234906) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007251) (lf 9445453626350655242266) (lf 2007251) (lf 2007251))) (node (node (lf 10671562903) (lf 107215269888064) (lf 10671562903) (lf 10671562903)) (node (lf 94905178124558541550665754) (lf 1080973872201597000) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218653) (lf 108856349188138) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889361469) (lf 8781541979780278698016) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 88521357582479) (lf 1008913530592428078) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197744829) (lf 9371846811632964010042) (lf 141300197744829) (lf 141300197744829)) (node (lf 1876069) (lf 8191020979543525720078) (lf 1876069) (lf 1876069)) (node (lf 141304359002305) (lf 936856480001851434) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 3154452519) (lf 954873085252239432) (lf 3154452519) (lf 3154452519)) (node (lf 1794243) (lf 135800021213210) (lf 1794243) (lf 1794243)) (node (lf 68727060930661) (lf 9445669792535699652622) (lf 68727060930661) (lf 68727060930661)) (node (lf 3424565) (lf 8707863116264642429008) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1171471) (lf 3539315) (lf 1171471) (lf 1171471)) (node (lf 466995) (lf 1135043458626453624) (lf 466995) (lf 466995)) (node (lf 16711868617) (lf 1112496870838009888) (lf 16711868617) (lf 16711868617)) (node (lf 8121131061) (lf 1071941381091835930) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805780631) (lf 756691608145297438) (lf 10805780631) (lf 10805780631)) (node (lf 68723839311925) (lf 1135032460892930148) (lf 68723839311925) (lf 68723839311925)) (node (lf 105784551419033653416149022) (lf 936852088599216188) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139104664527037) (lf 9445804910420125663264) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1318945) (lf 1008913530995081268) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 9372062987713613070400) (lf 1728707) (lf 1728707)) (node (lf 1062975421309026468) (lf 8117288046444081840142) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 9482761497348356702400) (lf 999920069864292394) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 12416524453) (lf 963886881576763476) (lf 12416524453) (lf 12416524453)) (node (lf 6375989319) (lf 1112477078420455438) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 8117288049742616723476) (lf 1957999) (lf 1957999)) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 1204357) (lf 1204357)) (node (lf 11142328850567594852390) (lf 1035945575126450262) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12396716473473078771784) (lf 1062947927880466446) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1974385) (lf 999880487445282836) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 756688309610414104) (lf 10403111059) (lf 10403111059)) (node (lf 2023591) (lf 1035920283741765672) (lf 2023591) (lf 2023591)) (node (lf 6376104027) (lf 98417296883748) (lf 6376104027) (lf 6376104027)) (node (lf 974951) (lf 8707601881097975398432) (lf 974951) (lf 974951))) (node (node (lf 8043492070650799079562) (lf 878307491728326696) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362592287) (lf 8412616109902717845544) (lf 4362592287) (lf 4362592287)) (node (lf 70925010313297) (lf 936857586157355078) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445881521099733975230) (lf 8191237164420267802660) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 123708011454617) (lf 1026927929907249210) (lf 123708011454617) (lf 123708011454617)) (node (lf 8486466157489704943750) (lf 9372062992111659581512) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121016393) (lf 999877188910399502) (lf 8121016393) (lf 8121016393)) (node (lf 3277077) (lf 8707854098070271393852) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1613957) (lf 3195229) (lf 1613957) (lf 1613957)) (node (lf 16107552936) (lf 1117015865977405536) (lf 16107552936) (lf 16107552936)) (node (lf 12544308438262509879316) (lf 936830091722645524) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17248952557) (lf 8781713109969049321492) (lf 17248952557) (lf 17248952557))) (node (node (lf 117110136348821) (lf 1116976279800709144) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622745) (lf 900822190525055034) (lf 12416622745) (lf 12416622745)) (node (lf 53332555817045) (lf 1062939679261089828) (lf 53332555817045) (lf 53332555817045)) (node (lf 17114833147) (lf 9445579730438756728864) (lf 17114833147) (lf 17114833147))) (node (node (lf 990895282853224602) (lf 1134999474403246120) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 17114325167) (lf 9371846805035894243374) (lf 17114325167) (lf 17114325167)) (node (lf 123709890896033) (lf 1153057308252569680) (lf 123709890896033) (lf 123709890896033)) (node (lf 70926889590849) (lf 8707863092075386617892) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 99517145063587) (lf 1026926277485690944) (lf 99517145063587) (lf 99517145063587)) (node (lf 876623) (lf 9150621013826612281444) (lf 876623) (lf 876623)) (node (lf 13282196226605524254760) (lf 8707745986390446866446) (lf 13282196226605524254760) (lf 13282196226605524254760)) (node (lf 3506473) (lf 9445732872617296904260) (lf 3506473) (lf 3506473)))) (node (node (node (lf 11342651525) (lf 3309933) (lf 11342651525) (lf 11342651525)) (node (lf 93091568025198314593337364) (lf 1117019164512288870) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134423) (lf 1112511164086730778) (lf 14430134423) (lf 14430134423)) (node (lf 2023635) (lf 7305649328194964455450) (lf 2023635) (lf 2023635))) (node (node (lf 10671546503) (lf 117660831678550) (lf 10671546503) (lf 10671546503)) (node (lf 1126004373065261234) (lf 1026937273742819412) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9298167940976811344028) (lf 135803645329450) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224768221) (lf 8707800039481580060704) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 122608365609119) (lf 1116988374428614702) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953559201) (lf 8855337980866691924032) (lf 12953559201) (lf 12953559201)) (node (lf 7852564549) (lf 5903651735997144842254) (lf 7852564549) (lf 7852564549)) (node (lf 141304358772929) (lf 1071964470836232234) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 15503532199) (lf 1026930679290298440) (lf 15503532199) (lf 15503532199)) (node (lf 1925259) (lf 135802302988339) (lf 1925259) (lf 1925259)) (node (lf 13429788193594314408036) (lf 9445723835731228196878) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359031) (lf 9445795929609149972560) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9961593105864873598982) (lf 3424633) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 417831) (lf 1144052856904466556) (lf 417831) (lf 417831)) (node (lf 16711950549) (lf 1112503467907874848) (lf 16711950549) (lf 16711950549)) (node (lf 7852564565) (lf 7674728324857902694426) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805780629) (lf 954870333990141982) (lf 10805780629) (lf 10805780629)) (node (lf 106115557187741) (lf 1144040759659315302) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202833862863) (lf 1112511166368432188) (lf 140202833862863) (lf 140202833862863)) (node (lf 9445872513900345131196) (lf 936838887815594020) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 4362346527) (lf 1035935128759353396) (lf 4362346527) (lf 4362346527)) (node (lf 1459212463588810818) (lf 9371900862525073948744) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1892455) (lf 9445453619753585475598) (lf 1892455) (lf 1892455)) (node (lf 3260675) (lf 1062971565098647594) (lf 3260675) (lf 3260675))) (node (node (lf 3959808043) (lf 1026937276360065108) (lf 3959808043) (lf 3959808043)) (node (lf 6375989263) (lf 78068748468238) (lf 6375989263) (lf 6375989263)) (node (lf 69826438291503) (lf 9445453623052120358932) (lf 69826438291503) (lf 69826438291503)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 1204359) (lf 1204359)) (node (lf 12819226767) (lf 1117010368419266646) (lf 12819226767) (lf 12819226767)) (node (lf 1080978823360118984) (lf 1112519959374577678) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8657969263) (lf 7674692292762348781588) (lf 8657969263) (lf 8657969263))) (node (node (lf 1220629) (lf 900827138058944536) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 1144006674798854184) (lf 4362543157) (lf 4362543157)) (node (lf 8255135771) (lf 882803944261713956) (lf 8255135771) (lf 8255135771)) (node (lf 2023655) (lf 882793492458586144) (lf 2023655) (lf 2023655))) (node (node (lf 88521223397525) (lf 954870334661230632) (lf 88521223397525) (lf 88521223397525)) (node (lf 8523341883) (lf 9371846801737359360040) (lf 8523341883) (lf 8523341883)) (node (lf 12986944728738600452128) (lf 1071965570347876403) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 70927023841401) (lf 7674737337554715590692) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1008911880453079192) (lf 1116999922454822970) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 5436416071) (lf 9372026969911710318676) (lf 5436416071) (lf 5436416071)) (node (lf 7584129097) (lf 7231970431693979353102) (lf 7584129097) (lf 7584129097)) (node (lf 3424537) (lf 8781713131959281877052) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3342685) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 1144037463741677664) (lf 1466419) (lf 1466419)) (node (lf 14832804037) (lf 1062930883168067604) (lf 14832804037) (lf 14832804037)) (node (lf 1007733) (lf 720660605593452570) (lf 1007733) (lf 1007733))) (node (node (lf 7822230218758660702340) (lf 1143997877564981272) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711688377) (lf 1135009371148746810) (lf 16711688377) (lf 16711688377)) (node (lf 12839492374438441861204) (lf 1071955128611618852) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114816747) (lf 8191237162221244547104) (lf 17114816747) (lf 17114816747))) (node (node (lf 52229017165851) (lf 810743599766863918) (lf 52229017165851) (lf 52229017165851)) (node (lf 70922862534689) (lf 8855274923874838855732) (lf 70922862534689) (lf 70922862534689)) (node (lf 17248821409) (lf 1071986461069115443) (lf 17248821409) (lf 17248821409)) (node (lf 70926621089889) (lf 891816085010481194) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 125906229436549) (lf 1080969473014235200) (lf 125906229436549) (lf 125906229436549)) (node (lf 1679555) (lf 9372026979807314968678) (lf 1679555) (lf 1679555)) (node (lf 7449960491) (lf 8117459183229922230286) (lf 7449960491) (lf 7449960491)) (node (lf 3309867) (lf 8707800060372300988486) (lf 3309867) (lf 3309867)))) (node (node (node (lf 92369178378372) (lf 3285391) (lf 92369178378372) (lf 92369178378372)) (node (lf 101716973625493) (lf 1144040762276560998) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 806234503990509600) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056371) (lf 8707601877799440515098) (lf 2056371) (lf 2056371))) (node (node (lf 1261025489527685140) (lf 126456924700774) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1548349) (lf 1026943870812586080) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 129754385449002) (lf 1826911) (lf 1826911)) (node (lf 139105067049149) (lf 8707854082677108604960) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 122608365592731) (lf 1144021519413788718) (lf 122608365592731) (lf 122608365592731)) (node (lf 17248559289) (lf 9150593972437638709312) (lf 17248559289) (lf 17248559289)) (node (lf 130307497681061) (lf 7674539167076483022862) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304224686305) (lf 1062958370958917674) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 15503581351) (lf 1080973874818842696) (lf 15503581351) (lf 15503581351)) (node (lf 15906513101) (lf 135805524607027) (lf 15906513101) (lf 15906513101)) (node (lf 132507057823949) (lf 8781713106670514438158) (lf 132507057823949) (lf 132507057823949)) (lf 3522871))) (node (node (node (lf 927837190347636870) (lf 3539321) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1515699) (lf 9372026936926361485336) (lf 1515699) (lf 1515699)) (node (lf 16711852185) (lf 999897534305124384) (lf 16711852185) (lf 16711852185)) (node (lf 16712114405) (lf 8191291202118238208026) (lf 16712114405) (lf 16712114405))) (node (node (lf 1319065) (lf 1026927928028200990) (lf 1319065) (lf 1319065)) (node (lf 139100906021021) (lf 1144050655263965304) (lf 139100906021021) (lf 139100906021021)) (node (lf 8265145767599913156766) (lf 1153024870713393212) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445872510601273245884) (lf 1071946878649974820) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6509830169) (lf 1116999922052169780) (lf 6509830169) (lf 6509830169)) (node (lf 7822338331541218279556) (lf 9150593976835685220424) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365720846534) (lf 7305649321597894688782) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3449251) (lf 8191237177614407335996) (lf 3449251) (lf 3449251))) (node (node (lf 4093992997) (lf 1080980471888609364) (lf 4093992997) (lf 4093992997)) (node (lf 16040730831) (lf 1112492471583473678) (lf 16040730831) (lf 16040730831)) (node (lf 110621361578709332299202606) (lf 7305649324896429572116) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3260741)))) (node (node (node (node (lf 1335435) (lf 3391829) (lf 1335435) (lf 1335435)) (node (lf 131404458745999) (lf 1144031966183538774) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839167571) (lf 693635709898276884) (lf 5839167571) (lf 5839167571)) (node (lf 7584194641) (lf 7674737328758622568468) (lf 7584194641) (lf 7584194641))) (node (node (lf 10182981059645284720658) (lf 1008889888743620632) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 4362543145) (lf 1035923582276649006) (lf 4362543145) (lf 4362543145)) (node (lf 16846135515) (lf 1112497970618089508) (lf 16846135515) (lf 16846135515)) (node (lf 16712114361) (lf 999887084515049504) (lf 16712114361) (lf 16712114361))) (node (node (lf 121506572230805) (lf 1026913083346157608) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953575611) (lf 9150611973642008690728) (lf 12953575611) (lf 12953575611)) (node (lf 123710025212065) (lf 999913478498795600) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023808625) (lf 8191291207615796346916) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 15235063971) (lf 900825487919087680) (lf 15235063971) (lf 15235063971)) (node (lf 13490512069) (lf 9371981940512506298464) (lf 13490512069) (lf 13490512069)) (node (lf 6778593321) (lf 8191201123528620867598) (lf 6778593321) (lf 6778593321)) (node (lf 3195163) (lf 8707755023276515573828) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1237127) (lf 3375457) (lf 1237127) (lf 1237127)) (node (lf 417811) (lf 1117018061242564708) (lf 417811) (lf 417811)) (node (lf 14295802005) (lf 806232304564568090) (lf 14295802005) (lf 14295802005)) (node (lf 111830139851395718072385586) (lf 7674566195271317061658) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2080579607) (lf 107213659275304) (lf 2080579607) (lf 2080579607)) (node (lf 9150449853405299277976) (lf 1135012669683630144) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1567320846489067604) (lf 103366105989162) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 9372081034554964132026) (lf 7674737335355692335136) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 88521357615255) (lf 900827139535339566) (lf 88521357615255) (lf 88521357615255)) (node (lf 11806492703664705601568) (lf 9371846808334429126708) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15504023779) (lf 6936642382528994508814) (lf 15504023779) (lf 15504023779)) (node (lf 116061638510497148122693696) (lf 1062952873400696874) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 8412526037914533249156) (lf 1135012668542779456) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1695939) (lf 9372081028500401651824) (lf 1695939) (lf 1695939)) (node (lf 16846282987) (lf 8117504219226196017166) (lf 16846282987) (lf 16846282987)) (node (lf 3440943) (lf 8191345275000580702288) (lf 3440943) (lf 3440943)))) (node (node (node (lf 109962438312070) (lf 3359091) (lf 109962438312070) (lf 109962438312070)) (node (lf 9002857885867424759972) (lf 1135039060579942512) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150809) (lf 135800423792672) (lf 14430150809) (lf 14430150809)) (node (lf 2007157) (lf 936833390257455130) (lf 2007157) (lf 2007157))) (node (node (lf 1261038684137005076) (lf 136352529350776) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 4094124085) (lf 1144037461124431968) (lf 4094124085) (lf 4094124085)) (node (lf 53332690001951) (lf 135805658841130) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224653533) (lf 8781650066171335786528) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8191210140627843104918) (lf 900827139937992756) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 565315) (lf 9150666030031676768320) (lf 565315) (lf 565315)) (node (lf 130307497435301) (lf 6936696425724523053070) (lf 130307497435301) (lf 130307497435301)) (node (lf 9482770506747171700928) (lf 999913472794427434) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 1333096278779019300) (lf 1135017070347386952) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1695823) (lf 1112470481350590478) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152652) (lf 6051252713483388846100) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3473723))) (node (node (node (lf 663567) (lf 3441021) (lf 663567) (lf 663567)) (node (lf 2023609) (lf 1008893188419354654) (lf 2023609) (lf 2023609)) (node (lf 16711753881) (lf 1112518861070893088) (lf 16711753881) (lf 16711753881)) (node (lf 16980549845) (lf 9445795899922336022554) (lf 16980549845) (lf 16980549845))) (node (node (lf 50031738740763) (lf 1144001176099864606) (lf 50031738740763) (lf 50031738740763)) (node (lf 139100905971869) (lf 9371729702649489375262) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371950412022486253726) (lf 1112503470323793988) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 115457138711704186634616894) (lf 8117414159328276348964) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 106113677910173) (lf 1144021519816441908) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630279) (lf 8855464086054305038408) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 8707601871202370748430) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424519) (lf 8117459208518689669180) (lf 3424519) (lf 3424519))) (node (node (lf 7315365931) (lf 1135023667417153620) (lf 7315365931) (lf 7315365931)) (node (lf 13893165199) (lf 936826793187762190) (lf 13893165199) (lf 13893165199)) (node (lf 140203907735727) (lf 8707601874500905631764) (lf 140203907735727) (lf 140203907735727)) (lf 3211591))))) (node (node (node (node (node (lf 1161964990027153414) (lf 3195211) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 1433647) (lf 1026938372113596502) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 999877188910473230) (lf 1712209) (lf 1712209)) (node (lf 9372026984762365821102) (lf 891794094777778196) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (node (lf 1564823) (lf 900812294920405032) (lf 1564823) (lf 1564823)) (node (lf 1117015867253129368) (lf 1153019921635999776) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2023543) (lf 7674584212968361459744) (lf 2023543) (lf 2023543))) (node (node (lf 102815008792731) (lf 837761898996252712) (lf 102815008792731) (lf 102815008792731)) (node (lf 1135012671898681500) (lf 8265006128515753967656) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 70925010329681) (lf 1071964475467087940) (lf 70925010329681) (lf 70925010329681)) (node (lf 140203773386943) (lf 7305793448880598712356) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 106113677893785) (lf 963872584167505978) (lf 106113677893785) (lf 106113677893785)) (node (lf 7896134315035445444742) (lf 9371981927318366765128) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121098343) (lf 891790796242894862) (lf 8121098343) (lf 8121098343)) (node (lf 3178773) (lf 8707800054874742849596) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3539287) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16174817449) (lf 1080987065200279648) (lf 16174817449) (lf 16174817449)) (node (lf 1744981) (lf 806234503185203220) (lf 1744981) (lf 1744981)) (node (lf 141303419363537) (lf 8191345242015231868948) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 117108525703317) (lf 1035935126880305176) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639513) (lf 900818891990171700) (lf 8120639513) (lf 8120639513)) (node (lf 14698569883) (lf 990890335318802468) (lf 14698569883) (lf 14698569883)) (node (lf 8389615675) (lf 7674692299359418548256) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730837) (lf 1080971124227833896) (lf 121508719730837) (lf 121508719730837)) (node (lf 12819325087) (lf 9298275998224501112872) (lf 12819325087) (lf 12819325087)) (node (lf 17248821469) (lf 1071971067906097203) (lf 17248821469) (lf 17248821469)) (node (lf 70927023611969) (lf 8707854084876131860516) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 55528894308389) (lf 963877535526600768) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027399365) (lf 9372063005305799114848) (lf 14027399365) (lf 14027399365)) (node (lf 13282196226605658701896) (lf 7674728318260832927758) (lf 13282196226605658701896) (lf 13282196226605658701896)) (node (lf 3309861) (lf 9445669822222513602628) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3228009) (lf 13355835527) (lf 13355835527)) (node (lf 1482805) (lf 1144039662764933220) (lf 1482805) (lf 1482805)) (node (lf 12618104419007622332438) (lf 846761396367941658) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007219) (lf 738675004102967322) (lf 2007219) (lf 2007219))) (node (node (lf 10268893319) (lf 109961632899144) (lf 10268893319) (lf 10268893319)) (node (lf 138001528627387) (lf 1117002669220626504) (lf 138001528627387) (lf 138001528627387)) (node (lf 139103053717661) (lf 108863664209962) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672658419772) (lf 9445624766435030515744) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 122606352326807) (lf 1026927929101942830) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953575585) (lf 9150611983537613340730) (lf 12953575585) (lf 12953575585)) (node (lf 6778806341) (lf 8707529813608332689422) (lf 6778806341) (lf 6778806341)) (node (lf 141304358969585) (lf 990899676335603754) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 6912548903) (lf 963880284506996808) (lf 6912548903) (lf 6912548903)) (node (lf 1925315) (lf 135800423866400) (lf 1925315) (lf 1925315)) (node (lf 7584194661) (lf 8191345238716696985614) (lf 7584194661) (lf 7584194661)) (node (lf 3473717) (lf 8781650092559614853200) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2080497671) (lf 3252619) (lf 2080497671) (lf 2080497671)) (node (lf 516153) (lf 1144050654123114616) (lf 516153) (lf 516153)) (node (lf 14430052505) (lf 891800691847618592) (lf 14430052505) (lf 14430052505)) (node (lf 8389566565) (lf 1153006175592464410) (lf 8389566565) (lf 8389566565))) (node (node (lf 1253527) (lf 878307491057238046) (lf 1253527) (lf 1253527)) (node (lf 8389140541) (lf 1144039660147687524) (lf 8389140541) (lf 8389140541)) (node (lf 105785658228184424664121374) (lf 1112503469786923068) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139104664395965) (lf 846766893926006820) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2214846489) (lf 1026919680415924276) (lf 2214846489) (lf 2214846489)) (node (lf 1859779) (lf 9372081002112122585152) (lf 1859779) (lf 1859779)) (node (lf 1099004218327990436) (lf 8191075022739054264334) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162371) (lf 1062970465587003434) (lf 3162371) (lf 3162371))) (node (node (lf 1384613) (lf 1008922874092453972) (lf 1384613) (lf 1384613)) (node (lf 7449731143) (lf 738668407637180430) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574823) (lf 8191075026037589147668) (lf 69826572574823) (lf 69826572574823)) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594819598) (lf 1080981567642140758) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 132506252353737) (lf 1112518859862933518) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584211053) (lf 1062930883167993876) (lf 7584211053) (lf 7584211053))) (node (node (lf 14161207443) (lf 810731505138958360) (lf 14161207443) (lf 14161207443)) (node (lf 2023575) (lf 1080956280015552552) (lf 2023575) (lf 2023575)) (node (lf 6241869851) (lf 135800692228132) (lf 6241869851) (lf 6241869851)) (node (lf 974935) (lf 8781388857392947822624) (lf 974935) (lf 974935))) (node (node (lf 8043618172539944263818) (lf 900812293779554344) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8523358271) (lf 8486403086197690269736) (lf 8523358271) (lf 8523358271)) (node (lf 53332555735073) (lf 1112503470458011718) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445881518900173848766) (lf 8707745998485074772004) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 864779649745649816) (lf 1035935129162006586) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1646665) (lf 9372081006510169096264) (lf 1646665) (lf 1646665)) (node (lf 8121016361) (lf 1062927584633110542) (lf 8121016361) (lf 8121016361)) (node (lf 3293461) (lf 9445723861019995635772) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074183301) (lf 3244381) (lf 11074183301) (lf 11074183301)) (node (lf 16107700398) (lf 1135030260728823904) (lf 16107700398) (lf 16107700398)) (node (lf 14832804051) (lf 936847138716516372) (lf 14832804051) (lf 14832804051)) (node (lf 16175177937) (lf 9445795896623801139220) (lf 16175177937) (lf 16175177937))) (node (node (lf 6641530511650192507012) (lf 1116999920173121560) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16711622837) (lf 1008908581582143546) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057755) (lf 1062947929356861476) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599019) (lf 7305793446681575456800) (lf 16980599019) (lf 16980599019))) (node (node (lf 990895282651873428) (lf 1135014319756378152) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114325151) (lf 9150611976940543574062) (lf 17114325151) (lf 17114325151)) (node (lf 141302345474209) (lf 999920069864292403) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926889525345) (lf 9445795905419894161444) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 125905424130211) (lf 1026927930309902400) (lf 125905424130211) (lf 125905424130211)) (node (lf 876635) (lf 9150666049822886068324) (lf 876635) (lf 876635)) (node (lf 1925227) (lf 8781532962685419290638) (lf 1925227) (lf 1925227)) (node (lf 3195179) (lf 9445795923012080205892) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13490135173) (lf 3162479) (lf 13490135173) (lf 13490135173)) (node (lf 93091568007182266614972436) (lf 1135033559263707238) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967038151) (lf 1062934181702950938) (lf 14967038151) (lf 14967038151)) (node (lf 2023603) (lf 7674584209669826576410) (lf 2023603) (lf 2023603))) (node (node (lf 14429708439) (lf 123155772432480) (lf 14429708439) (lf 14429708439)) (node (lf 9224227824150620029082) (lf 1135023664799907924) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298167940976811278492) (lf 120952453488682) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224768189) (lf 8781587015776552484896) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 87421577519247) (lf 1116999921649516590) (lf 87421577519247) (lf 87421577519247)) (node (lf 17248559293) (lf 9150485886046581620800) (lf 17248559293) (lf 17248559293)) (node (lf 6778560549) (lf 6051225688587089690638) (lf 6778560549) (lf 6778560549)) (node (lf 141304224751857) (lf 1153029265336860714) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 11745419427) (lf 1035937874786959432) (lf 11745419427) (lf 11745419427)) (node (lf 8634058124478226382986) (lf 135802974158899) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 132507057873125) (lf 8707863079980758712334) (lf 132507057873125) (lf 132507057873125)) (node (lf 3408183) (lf 9445804936808404729936) (lf 3408183) (lf 3408183)))) (node (node (node (lf 113811198828687) (lf 3449251) (lf 113811198828687) (lf 113811198828687)) (node (lf 417815) (lf 8412616101106624823320) (lf 417815) (lf 417815)) (node (lf 15101239449) (lf 990879885126164512) (lf 15101239449) (lf 15101239449)) (node (lf 7852564533) (lf 8191237158922709663770) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393365) (lf 963857191004717086) (lf 12416393365) (lf 12416393365)) (node (lf 139101174472891) (lf 1117024659453182064) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202833862815) (lf 1071960072789655603) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513900345000124) (lf 990882084149346340) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6509830175) (lf 1080962875944468532) (lf 6509830175) (lf 6509830175)) (node (lf 1459221259681833026) (lf 9371909869724328706120) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 6913024039) (lf 738668407033200654) (lf 6913024039) (lf 6913024039)) (node (lf 3318163) (lf 1153052355081388074) (lf 3318163) (lf 3318163))) (node (node (lf 3959775267) (lf 1035944471856726100) (lf 3959775267) (lf 3959775267)) (node (lf 7449731087) (lf 98415820488718) (lf 7449731087) (lf 7449731087)) (node (lf 110621361578709332567834702) (lf 738671705568083988) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3178821)))) (node (node (node (node (lf 1335431) (lf 3260753) (lf 1335431) (lf 1335431)) (node (lf 16040583343) (lf 1135024763170685014) (lf 16040583343) (lf 16040583343)) (node (lf 1080987069898670284) (lf 1152999578522771470) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 7584211025) (lf 9445579723841686962196) (lf 7584211025) (lf 7584211025))) (node (node (lf 46732801155093) (lf 954846693215076376) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639465) (lf 900815593455288366) (lf 3825639465) (lf 3825639465)) (node (lf 104576584825608357357961242) (lf 1112496871106445348) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023639) (lf 891800691847544864) (lf 2023639) (lf 2023639))) (node (node (lf 103914654638235) (lf 963862688562855976) (lf 103914654638235) (lf 103914654638235)) (node (lf 4228243487) (lf 9298167911833444024360) (lf 4228243487) (lf 4228243487)) (node (lf 12987084341976450695200) (lf 990906273405468723) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70927023841393) (lf 8117459195324550135844) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1008911880453062808) (lf 1135014320964337722) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 5436416069) (lf 9150621006130030886998) (lf 5436416069) (lf 5436416069)) (node (lf 7584129065) (lf 7305757407988951777294) (lf 7584129065) (lf 7584129065)) (node (lf 3490073) (lf 9445795918614033694780) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764852231) (lf 3162463) (lf 4764852231) (lf 4764852231)) (node (lf 434227) (lf 1035953271707844708) (lf 434227) (lf 434227)) (node (lf 16443482325) (lf 1112518860265586708) (lf 16443482325) (lf 16443482325)) (node (lf 958515) (lf 6936696432321592819738) (lf 958515) (lf 958515))) (node (node (lf 7822230220957683957892) (lf 1144021517937393688) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416524441) (lf 1144016570403504186) (lf 12416524441) (lf 12416524441)) (node (lf 1567305453124927572) (lf 1112519960850972708) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 17114816699) (lf 8707745996286051516448) (lf 17114816699) (lf 17114816699))) (node (node (lf 18144022421519) (lf 878300895061114926) (lf 18144022421519) (lf 18144022421519)) (node (lf 11806208975238779568160) (lf 9297996781644673400884) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 141302345375905) (lf 5903624714399380570126) (lf 141302345375905) (lf 141302345375905)) (node (lf 70926621089857) (lf 936852081955274794) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 810740302977712260) (lf 1080971125838446656) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1794253) (lf 9298276032309361573990) (lf 1794253) (lf 1794253)) (node (lf 16040960235) (lf 8707754993589701623822) (lf 16040960235) (lf 16040960235)) (node (lf 3326251) (lf 8781587036667273412678) (lf 3326251) (lf 3326251)))) (node (node (node (lf 109961364422788) (lf 3309935) (lf 109961364422788) (lf 109961364422788)) (node (lf 103915996881045) (lf 1117024658312331376) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101255893) (lf 1112479278651703328) (lf 15101255893) (lf 15101255893)) (node (lf 1859795) (lf 8781388854094412939290) (lf 1859795) (lf 1859795))) (node (node (lf 10330428900450345598996) (lf 131951865454704) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738222026805) (lf 1035951070067343456) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701915) (lf 135805524607018) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304224719085) (lf 8781641058972081029152) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 122606218043535) (lf 837768496066019380) (lf 122606218043535) (lf 122606218043535)) (node (lf 17248559265) (lf 9298167925027583557696) (lf 17248559265) (lf 17248559265)) (node (lf 125909316706469) (lf 8707556835206096961550) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304224686273) (lf 1071965570347876394) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 15503515783) (lf 1117002668079775816) (lf 15503515783) (lf 15503515783)) (node (lf 14832738501) (lf 135805658841139) (lf 14832738501) (lf 14832738501)) (node (lf 139104127590605) (lf 9445795893325266255886) (lf 139104127590605) (lf 139104127590605)) (lf 3359035))) (node (node (node (lf 927837191354310794) (lf 3187075) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1564857) (lf 756691609286148126) (lf 1564857) (lf 1564857)) (node (lf 16711950537) (lf 1112511164489383968) (lf 16711950537) (lf 16711950537)) (node (lf 16712114389) (lf 8707800036183045177370) (lf 16712114389) (lf 16712114389))) (node (node (lf 1515673) (lf 1080971123556745246) (lf 1515673) (lf 1515673)) (node (lf 106115557138589) (lf 1144052854287220860) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161194654) (lf 1153057306910392380) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 2089087) (lf 1153011673150603300) (lf 2089087) (lf 2089087))) (node (node (lf 53330676293657) (lf 1135006071473012788) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412634141899923931268) (lf 9298167929425630068808) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720846502) (lf 7674584203072756809742) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3514795) (lf 8707746011679214305340) (lf 3514795) (lf 3514795))) (node (node (lf 352293) (lf 1117009265149542484) (lf 352293) (lf 352293)) (node (lf 14027448463) (lf 1112496869630050318) (lf 14027448463) (lf 14027448463)) (node (lf 110621361574202983892762670) (lf 7674584206371291693076) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3293509)))) (node (node (node (node (lf 1597579) (lf 3490133) (lf 1597579) (lf 1597579)) (node (lf 1071961176664227982) (lf 1026943869671735392) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6107603027) (lf 720657307662549012) (lf 6107603027) (lf 6107603027)) (node (lf 8657969233) (lf 8707754996888236507156) (lf 8657969233) (lf 8657969233))) (node (node (lf 1243039680132456466) (lf 1008913529116033048) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 4362543129) (lf 1116988375569465390) (lf 4362543129) (lf 4362543129)) (node (lf 14832853147) (lf 936838887815667748) (lf 14832853147) (lf 14832853147)) (node (lf 17249018041) (lf 1062937480237760544) (lf 17249018041) (lf 17249018041))) (node (node (lf 121508719730843) (lf 1026927928699289640) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953575599) (lf 8855473075661373751336) (lf 12953575599) (lf 12953575599)) (node (lf 15101321425) (lf 1112511167710609488) (lf 15101321425) (lf 15101321425)) (node (lf 70927023808609) (lf 8707800041680603316260) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1017911383462019235) (lf 900827140743299136) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 14027399367) (lf 9150666047623862812768) (lf 14027399367) (lf 14027399367)) (node (lf 8121098313) (lf 8707709957593427836942) (lf 8121098313) (lf 8121098313)) (node (lf 3244315) (lf 8117504248913009967172) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1368199) (lf 3440993) (lf 1368199) (lf 1368199)) (node (lf 1482931) (lf 1117018065000661092) (lf 1482931) (lf 1482931)) (node (lf 134705007206549) (lf 738675004706947098) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023669) (lf 8191075029336124031002) (lf 2023669) (lf 2023669))) (node (node (lf 5838675991) (lf 107214061928494) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 963880281889751112) (lf 1531963) (lf 1531963)) (node (lf 123709890977949) (lf 135802302988330) (lf 123709890977949) (lf 123709890977949)) (node (lf 2072701) (lf 8117459193125526880288) (lf 2072701) (lf 2072701))) (node (node (lf 88521357615247) (lf 954858787842981934) (lf 88521357615247) (lf 88521357615247)) (node (lf 11806492703664705568800) (lf 9372026952319524274228) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15369789603) (lf 7231790287708884205582) (lf 15369789603) (lf 15369789603)) (node (lf 141304359002361) (lf 1071960072789655594) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1026919682161262724) (lf 1135014321366990912) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1794255) (lf 9372081032898448162936) (lf 1794255) (lf 1794255)) (node (lf 1941613) (lf 8191291195521168441358) (lf 1941613) (lf 1941613)) (node (lf 3457327) (lf 8707854109065387671632) (lf 3457327) (lf 3457327)))) (node (node (node (lf 109962438312068) (lf 3391859) (lf 109962438312068) (lf 109962438312068)) (node (lf 9002857885867424759956) (lf 1144046256076603504) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101255881) (lf 846764694902824992) (lf 15101255881) (lf 15101255881)) (node (lf 8389599349) (lf 990876586591207450) (lf 8389599349) (lf 8389599349))) (node (node (lf 88520954929301) (lf 138548935221372) (lf 88520954929301) (lf 88520954929301)) (node (lf 68723570860085) (lf 1035953269090599012) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701855) (lf 140746078707754) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224653501) (lf 9445732852826087604256) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8191210140627843104910) (lf 954870335466537012) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 581699) (lf 9298239982621621616704) (lf 581699) (lf 581699)) (node (lf 134705543946405) (lf 7231844330904412749838) (lf 134705543946405) (lf 134705543946405)) (node (lf 9482770506747171569856) (lf 1062963868517138474) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 11342766245) (lf 1144024265844047944) (lf 11342766245) (lf 11342766245)) (node (lf 5436465223) (lf 806229005224329230) (lf 5436465223) (lf 5436465223)) (node (lf 1135039063399416012) (lf 7231844334202947633172) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3522875))) (node (node (node (lf 663585) (lf 3539325) (lf 663585) (lf 663585)) (node (lf 1564851) (lf 1116979579476443166) (lf 1564851) (lf 1564851)) (node (lf 1117015867253227720) (lf 1071944679626792992) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16980549813) (lf 738678302637850656) (lf 16980549813) (lf 16980549813))) (node (node (lf 1270046982769172498) (lf 1144021518340046878) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 864795044787683484) (lf 8855337962174994251806) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1843297) (lf 1112511166905303108) (lf 1843297) (lf 1843297)) (node (lf 141304358985967) (lf 8191201135623248773156) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 123705863954589) (lf 878307492936286266) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630687899719) (lf 9150611991234194735176) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584145509) (lf 8781388847497343172622) (lf 7584145509) (lf 7584145509)) (node (lf 3162383) (lf 8707755018878469062716) (lf 3162383) (lf 3162383))) (node (node (lf 892971) (lf 1144030862913814612) (lf 892971) (lf 892971)) (node (lf 16040845519) (lf 936847138313863182) (lf 16040845519) (lf 16040845519)) (node (lf 140203773452463) (lf 8781388850795878055956) (lf 140203773452463) (lf 140203773452463)) (lf 3227975))))) (node (node (node (node (node (lf 1106053) (lf 3244363) (lf 1106053) (lf 1106053)) (node (lf 61026049810447) (lf 1026938375871692886) (lf 61026049810447) (lf 61026049810447)) (node (lf 7583965257) (lf 999897533097164814) (lf 7583965257) (lf 7583965257)) (node (lf 9372026984762097385646) (lf 936830091722571796) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10403094675) (lf 3309953) (lf 10403094675) (lf 10403094675)) (node (lf 2023615) (lf 1008898685977493544) (lf 2023615) (lf 2023615)) (node (lf 1117015867118911640) (lf 1153057305031344160) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 991351) (lf 8117306070738196004896) (lf 991351) (lf 991351))) (node (node (lf 102815008776339) (lf 878304193193394216) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362592315) (lf 9150449844055423057960) (lf 4362592315) (lf 4362592315)) (node (lf 53332689952801) (lf 1112519962998456388) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445881521099734106334) (lf 7674728330355460833316) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 123705863938201) (lf 1008908580441292858) (lf 123705863938201) (lf 123705863938201)) (node (lf 8486430125394151096454) (lf 9150666034429723279432) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584145481) (lf 936826793187688462) (lf 7584145481) (lf 7584145481)) (node (lf 3195157) (lf 8781587031169715273788) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1220741) (lf 3440987) (lf 1220741) (lf 1220741)) (node (lf 12886327464) (lf 1080987068958376032) (lf 12886327464) (lf 12886327464)) (node (lf 51132995510293) (lf 81367283351572) (lf 51132995510293) (lf 51132995510293)) (node (lf 17248952559) (lf 8707854076080038838292) (lf 17248952559) (lf 17248952559))) (node (node (lf 99516071190661) (lf 1080947482781679640) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526453) (lf 1135006072613863476) (lf 12953526453) (lf 12953526453)) (node (lf 16846119067) (lf 1112510065246175268) (lf 16846119067) (lf 16846119067)) (node (lf 8523833435) (lf 8191201133424225517600) (lf 8523833435) (lf 8523833435))) (node (node (lf 846764701413228692) (lf 1116985075893731368) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 17114325179) (lf 9372080988917983051816) (lf 17114325179) (lf 17114325179)) (node (lf 15101304993) (lf 1112519963803762768) (lf 15101304993) (lf 15101304993)) (node (lf 70926889590897) (lf 8781641061171104284708) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 6778429477) (lf 1008911878976176192) (lf 6778429477) (lf 6778429477)) (node (lf 1646789) (lf 9372081019704308629600) (lf 1646789) (lf 1646789)) (node (lf 13282160192310947151912) (lf 8117450176030667472910) (lf 13282160192310947151912) (lf 13282160192310947151912)) (node (lf 3408169) (lf 8707854102468317904964) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13356032135) (lf 3309929) (lf 13356032135) (lf 13356032135)) (node (lf 33538661720085) (lf 1080990367493259366) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104422856248573974) (lf 891797393312735258) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056439) (lf 6936714446720102334490) (lf 2056439) (lf 2056439))) (node (node (lf 14429659287) (lf 109964250284104) (lf 14429659287) (lf 14429659287)) (node (lf 138001394393243) (lf 1135017067730141256) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298167940976811344076) (lf 114354578415658) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 114852565098911132447113276) (lf 8117504229121800667168) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 105014166282383) (lf 1035935128356700206) (lf 105014166282383) (lf 105014166282383)) (node (lf 17248559295) (lf 8412616123096857378880) (lf 17248559295) (lf 17248559295)) (node (lf 7315693637) (lf 8781316789903305113614) (lf 7315693637) (lf 7315693637)) (node (lf 141304358969537) (lf 999906875724562474) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 6912598055) (lf 1008916277022687304) (lf 6912598055) (lf 6912598055)) (node (lf 1925339) (lf 135800692301860) (lf 1925339) (lf 1925339)) (node (lf 8389533805) (lf 8707854072781503954958) (lf 8389533805) (lf 8389533805)) (node (lf 3506485) (lf 9445732879214366670928) (lf 3506485) (lf 3506485)))) (node (node (node (lf 3154370575) (lf 3375481) (lf 3154370575) (lf 3154370575)) (node (lf 466967) (lf 1144050657881211000) (lf 466967) (lf 466967)) (node (lf 16711868569) (lf 936836688792412192) (lf 16711868569) (lf 16711868569)) (node (lf 8389566549) (lf 7674692296060883664922) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805780629) (lf 900827138461597726) (lf 10805780629) (lf 10805780629)) (node (lf 8389107765) (lf 1080990364876013670) (lf 8389107765) (lf 8389107765)) (node (lf 140202833862875) (lf 990895278289027123) (lf 140202833862875) (lf 140202833862875)) (node (lf 139104127525053) (lf 882795691481841700) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 35736342749209) (lf 1026927929504596020) (lf 35736342749209) (lf 35736342749209)) (node (lf 1613893) (lf 8855392028460266979400) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 8707583856803861233678) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195139) (lf 1071977664975962154) (lf 3195139) (lf 3195139))) (node (node (lf 12416524453) (lf 1008922877850550356) (lf 12416524453) (lf 12416524453)) (node (lf 5302181903) (lf 806234502782550030) (lf 5302181903) (lf 5302181903)) (node (lf 62129856897071) (lf 8707583860102396117012) (lf 62129856897071) (lf 62129856897071)) (lf 3506497)))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 1597573) (lf 1597573)) (node (lf 11745419407) (lf 1080981571400237142) (lf 11745419407) (lf 11745419407)) (node (lf 8855446076609906966728) (lf 1071934784022142990) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 70926084202605) (lf 1071938082556952596) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14161240211) (lf 864774700667502616) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361316282518) (lf 1116985077034582056) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6376087579) (lf 846766893926080548) (lf 6376087579) (lf 6376087579)) (node (lf 2040055) (lf 9445471644047699640352) (lf 2040055) (lf 2040055))) (node (node (lf 8043618171440365453450) (lf 900827139132686376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228341807) (lf 8855337967672552390696) (lf 4228341807) (lf 4228341807)) (node (lf 70925010313249) (lf 990900775847247923) (lf 70925010313249) (lf 70925010313249)) (node (lf 9408965512754617893054) (lf 8781532974780047196196) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1008894837821505688) (lf 1080971125435793466) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 44535120453701) (lf 8486511196778003169364) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912811049) (lf 1071934784022069262) (lf 6912811049) (lf 6912811049)) (node (lf 3375385) (lf 8707863105269526151228) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221666949) (lf 3277149) (lf 13221666949) (lf 13221666949)) (node (lf 131954281660584) (lf 1135030264486920288) (lf 131954281660584) (lf 131954281660584)) (node (lf 14295916741) (lf 1112503467102568468) (lf 14295916741) (lf 14295916741)) (node (lf 17248952529) (lf 9445804903823055896596) (lf 17248952529) (lf 17248952529))) (node (node (lf 7822122132367603810436) (lf 1134990678310223896) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526441) (lf 1026922980091658298) (lf 12953526441) (lf 12953526441)) (node (lf 68725718605909) (lf 1112518861339328548) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599003) (lf 7674728328156437577760) (lf 16980599003) (lf 16980599003))) (node (node (lf 990895282853224596) (lf 1144006673658003496) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1581121) (lf 8855473078959908634670) (lf 1581121) (lf 1581121)) (node (lf 17248821457) (lf 1112518865097424988) (lf 17248821457) (lf 17248821457)) (node (lf 70926889525313) (lf 9445804912619148918820) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 125906229436579) (lf 1035933476740448320) (lf 125906229436579) (lf 125906229436579)) (node (lf 1486246157188972610) (lf 9298276031209849946212) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 7449976939) (lf 9445615749340171108366) (lf 7449976939) (lf 7449976939)) (node (lf 3244331) (lf 8117504250012521594950) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13490266245) (lf 3211631) (lf 13490266245) (lf 13490266245)) (node (lf 103916265447589) (lf 1135033563021803622) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967038103) (lf 1112518860668239898) (lf 14967038103) (lf 14967038103)) (node (lf 2056419) (lf 8117306067439661121562) (lf 2056419) (lf 2056419))) (node (node (lf 7895918115861830975622) (lf 123158389817440) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1126003273486450842) (lf 1008923974744932438) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9298154428528259072156) (lf 122052099334186) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139105067180253) (lf 9445669802431304302624) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 105014032031887) (lf 1135014320159031342) (lf 105014032031887) (lf 105014032031887)) (node (lf 141300197728417) (lf 9371846814931498893376) (lf 141300197728417) (lf 141300197728417)) (node (lf 59930162274341) (lf 693632410759413774) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304224751841) (lf 936857579513495594) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 15503515811) (lf 1035937878545055816) (lf 15503515811) (lf 15503515811)) (node (lf 14027432133) (lf 135803645329459) (lf 14027432133) (lf 14027432133)) (node (lf 139104396091627) (lf 8781650056275731136526) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424567) (lf 9445732885811436437596) (lf 3424567) (lf 3424567)))) (node (node (node (lf 783713206178758790) (lf 3473785) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 516119) (lf 8486403077401597247512) (lf 516119) (lf 516119)) (node (lf 16711852233) (lf 1112510064977739808) (lf 16711852233) (lf 16711852233)) (node (lf 7852433461) (lf 8707745992987516633114) (lf 7852433461) (lf 7852433461))) (node (node (lf 1253525) (lf 1008893187278503966) (lf 1253525) (lf 1253525)) (node (lf 103916399665309) (lf 1144046257217454192) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699579551) (lf 1071960077420576828) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872513899808129212) (lf 999889283538305060) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 53330676293663) (lf 1080971125033140276) (lf 53330676293663) (lf 53330676293663)) (node (lf 1459221260487139394) (lf 8412724213885960978504) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7449927751) (lf 6936714440123032567822) (lf 7449927751) (lf 7449927751)) (node (lf 3326211) (lf 7305793462074738245692) (lf 3326211) (lf 3326211))) (node (node (lf 7181131819) (lf 1035944475614822484) (lf 7181131819) (lf 7181131819)) (node (lf 14027448519) (lf 135799215833102) (lf 14027448519) (lf 14027448519)) (node (lf 110620845065368920025317422) (lf 6936714443421567451156) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3195205)))) (node (node (node (node (lf 1597575) (lf 3293521) (lf 1597575) (lf 1597575)) (node (lf 16040452239) (lf 1135024766928781398) (lf 16040452239) (lf 16040452239)) (node (lf 1080987069898670280) (lf 1153019920428040206) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 70926084202577) (lf 7674728321559367811092) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1243022086067363858) (lf 954870333587488792) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 3825639449) (lf 1008901984512376878) (lf 3825639449) (lf 3825639449)) (node (lf 14967087323) (lf 891802890870874148) (lf 14967087323) (lf 14967087323)) (node (lf 2039929) (lf 936836688792338464) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682651) (lf 1008898684836642856) (lf 121506840682651) (lf 121506840682651)) (node (lf 8523341871) (lf 8486529186987256873000) (lf 8523341871) (lf 8523341871)) (node (lf 15101321437) (lf 1112510068198965328) (lf 15101321437) (lf 15101321437)) (node (lf 70927023841377) (lf 8707755005684329529380) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1335331) (lf 1144016569262653498) (lf 1335331) (lf 1335331)) (node (lf 114912455614661) (lf 9150612004428334268512) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121000009) (lf 7674692289463813898254) (lf 8121000009) (lf 8121000009)) (node (lf 3522841) (lf 9445804925813288452156) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9666409167489918418951) (lf 3211615) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 483379) (lf 1080989264223535204) (lf 483379) (lf 483379)) (node (lf 14832803989) (lf 1071938082557026324) (lf 14832803989) (lf 14832803989)) (node (lf 1007667) (lf 7231844337501482516506) (lf 1007667) (lf 1007667))) (node (node (lf 7822230220957885309060) (lf 107212988186654) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711622825) (lf 1026926278626541632) (lf 16711622825) (lf 16711622825)) (node (lf 1567320846489067610) (lf 1153011673150677028) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16846250171) (lf 8781532972581023940640) (lf 16846250171) (lf 16846250171))) (node (node (lf 52229017165839) (lf 878304193596047406) (lf 52229017165839) (lf 52229017165839)) (node (lf 11806492703664705601592) (lf 9298023803242437673012) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9445746397716005126304) (lf 6051198666989325418510) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 70926620958785) (lf 990895278289027114) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 1026919682362613922) (lf 1116998270033264704) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1925325) (lf 9298276037806919712880) (lf 1925325) (lf 1925325)) (node (lf 15906726115) (lf 8781541969884674048014) (lf 15906726115) (lf 15906726115)) (node (lf 3359023) (lf 9445669823322025230406) (lf 3359023) (lf 3359023)))) (node (node (node (lf 109962438164612) (lf 3342703) (lf 109962438164612) (lf 109962438164612)) (node (lf 134702859460773) (lf 1117024662070427760) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430150857) (lf 87964353118240) (lf 14430150857) (lf 14430150857)) (node (lf 1859763) (lf 882790193923702810) (lf 1859763) (lf 1859763))) (node (node (lf 1261038683667218452) (lf 131954482839664) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362575931) (lf 1117015863360159840) (lf 4362575931) (lf 4362575931)) (node (lf 53332690034719) (lf 130849266098218) (lf 53332690034719) (lf 53332690034719)) (node (lf 141304224719069) (lf 9445723845626832846880) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 7010483411371519295630) (lf 864790093830291508) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9445602264933595545760) (lf 9371954901322555981888) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 134706081079493) (lf 6051252710184853962766) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304224555201) (lf 1153030364848504874) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 8486285992611741450374) (lf 1117002671837872200) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906480325) (lf 140754065293363) (lf 15906480325) (lf 15906480325)) (node (lf 9298240007368016167116) (lf 9445804900524521013262) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3391803))) (node (node (node (lf 7600842271574514024582) (lf 3219847) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1515687) (lf 900806797362266142) (lf 1515687) (lf 1515687)) (node (lf 15101141145) (lf 1062937480237834272) (lf 15101141145) (lf 15101141145)) (node (lf 16712114357) (lf 8781587012478017601562) (lf 16712114357) (lf 16712114357))) (node (node (lf 1269787) (lf 1116979578335592478) (lf 1269787) (lf 1269787)) (node (lf 139101174472885) (lf 8486285987109820284958) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918371161129118) (lf 1112497972765573188) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023726687) (lf 7231970443788607258660) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 6510092321) (lf 1135014320561684532) (lf 6510092321) (lf 6510092321)) (node (lf 8412670170696942895236) (lf 9371954905720602493000) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108012517094375590) (lf 8117306060842591354894) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3547567) (lf 9445615774628938547260) (lf 3547567) (lf 3547567))) (node (node (lf 7315218469) (lf 1117009268907638868) (lf 7315218469) (lf 7315218469)) (node (lf 14966972615) (lf 891790796242968590) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735783) (lf 8117306064141126238228) (lf 140203907735783) (lf 140203907735783)) (lf 3342661)))) (node (node (node (node (lf 1335443) (lf 3359063) (lf 1335443) (lf 1335443)) (node (lf 12953444521) (lf 1026943873429831776) (lf 12953444521) (lf 12953444521)) (node (lf 14430150867) (lf 806232304161914900) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363565) (lf 8707800032884510294036) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1243039680132481045) (lf 1026904287253135384) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8120705081) (lf 1135002774078980142) (lf 8120705081) (lf 8120705081)) (node (lf 14967070931) (lf 936847139790258212) (lf 14967070931) (lf 14967070931)) (node (lf 1153058410315284664) (lf 1071944679626719264) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914654638229) (lf 1035920282600914984) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953575583) (lf 9150620980841263448104) (lf 12953575583) (lf 12953575583)) (node (lf 15101321377) (lf 1062963868517138483) (lf 15101321377) (lf 15101321377)) (node (lf 70927023808577) (lf 8781587017975575740452) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1351717) (lf 954868683447631936) (lf 1351717) (lf 1351717)) (node (lf 14027399367) (lf 9298240000213807661152) (lf 14027399367) (lf 14027399367)) (node (lf 8121098281) (lf 8781496933888400261134) (lf 8121098281) (lf 8121098281)) (node (lf 3277083) (lf 8191291225207982391364) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1630343) (lf 3490145) (lf 1630343) (lf 1630343)) (node (lf 1532083) (lf 1135032459752079460) (lf 1532083) (lf 1532083)) (node (lf 9003002017000365523092) (lf 806234503587856410) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056437) (lf 8707583863400931000346) (lf 2056437) (lf 2056437))) (node (node (lf 5838725143) (lf 107214464581684) (lf 5838725143) (lf 5838725143)) (node (lf 33539064422427) (lf 1026930676673052744) (lf 33539064422427) (lf 33539064422427)) (node (lf 139103053766813) (lf 107764152565802) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889607261) (lf 8191246169420499304480) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 105014166282395) (lf 954870335063883822) (lf 105014166282395) (lf 105014166282395)) (node (lf 11806492703664571351072) (lf 8412580091001303466042) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 15504007331) (lf 7305577264003856629774) (lf 15504007331) (lf 15504007331)) (node (lf 141304359002353) (lf 1153024867290284074) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1026919682362613892) (lf 1144019867797536832) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1925327) (lf 135799215906830) (lf 1925327) (lf 1925327)) (node (lf 7315742821) (lf 8707800029585975410702) (lf 7315742821) (lf 7315742821)) (node (lf 3375413) (lf 8781641085360360095824) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1171595) (lf 3424627) (lf 1171595) (lf 1171595)) (node (lf 9002839869819446395028) (lf 1144046259834699888) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711950551) (lf 1112492472791433248) (lf 16711950551) (lf 16711950551)) (node (lf 8121131109) (lf 999883785980166170) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268893333) (lf 138551552606332) (lf 10268893333) (lf 10268893333)) (node (lf 8389107771) (lf 1080989265364385892) (lf 8389107771) (lf 8389107771)) (node (lf 69825364451359) (lf 1112496872717058108) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304224522429) (lf 8781713116566119088160) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8191210140627843072142) (lf 963869285632622644) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1614019) (lf 9372026958916594040896) (lf 1614019) (lf 1614019)) (node (lf 1099008066820260036) (lf 7305631307199385174030) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 9482770506746634698944) (lf 1071971067906097194) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 11342766245) (lf 1144024269602144328) (lf 11342766245) (lf 11342766245)) (node (lf 6376005711) (lf 720654009127665678) (lf 6376005711) (lf 6376005711)) (node (lf 1135037413930598604) (lf 7305631310497920057364) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3350935))) (node (node (node (lf 149538950348814) (lf 3359103) (lf 149538950348814) (lf 149538950348814)) (node (lf 1466535) (lf 1144001177240715294) (lf 1466535) (lf 1466535)) (node (lf 1008923978503880856) (lf 1071955128343183392) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16443547861) (lf 6936714450018637217824) (lf 16443547861) (lf 16443547861))) (node (node (lf 1270064574955216914) (lf 783718703467708456) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 1135012671898730676) (lf 9371972897029367824414) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 53332690051153) (lf 1062957276212330564) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358887647) (lf 8707709969688055742500) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 106113677910169) (lf 900827140340645946) (lf 106113677910169) (lf 106113677910169)) (node (lf 98531217821735768226848834) (lf 9371972920119112007752) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8121016421) (lf 9445471634152094990350) (lf 8121016421) (lf 8121016421)) (node (lf 3211535) (lf 9445624781828193304636) (lf 3211535) (lf 3211535))) (node (node (lf 499749) (lf 1144030866671910996) (lf 499749) (lf 499749)) (node (lf 14966972559) (lf 1112503466699915278) (lf 14966972559) (lf 14966972559)) (node (lf 9372026984762366017742) (lf 9445471637450629873684) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p28646 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x106c3378095017a035c3c787910ef21dc440f881b088614042154795923611bc23a82b90d360acc13c827704ea09cc05c8295048a08d4148868f00c2006c004893d03760e842bb864f05a21e544cf888f135619bc04a80bd034a035c12688ef91d21e423cac01900120914059829508820f241e0806100be245405e8941123e13c40b088ef0e4a27f433780950f2923be1e48441078213c44f28a1d146223bc04a81a509c237e24a0c941144a165450e4941852a08d40ba873901b227c451b87910cde02540d287710f82093249ec01b001224cc29d8399120924ce29d8576923f17dc2bc49118fc623a643c87c091331ad438545fd84f209d4030805f02c6059c0ab88e888cf07140e189ed127a15e483a85fd13e21c8c4fe44598ef21f2c13842918d1e004400484670d3e0ae482a868f08ce1a7c22c826f04da0ab415c82b30522247c237846313c2257c4d18899140219bc04a891102ea0b5412589278f821dc43f18334923f1a3c233869f12370ae4823490193f21cc44cf488b92ea1cc44ab446780120044445846308ce016247fc8b30e2e22ba446c01b00221c2438585fb0bee113c828488b8ce619c431f868f0172281450a907114021cc439687171346283450c83210b061c242fb8a0888b302e414882b305722234445845908d6268c44c891114020c1c16a817511db03643c98773112b1f9419a488b8172223415c82b3052209d41398061111622544f0899f08be2794398872502ea27e44fe80d90d561e4c168877313021f9418382d50669223615682b905660a4413a82730d1e0184446895712be117c4b087390e621c940ba896d12ea25e406c86ab0f1e0b44384877912aa17ec2fb87cb046e0c1c49989690386238e34582709117002415c82b3002219bc445868b123602544718235052209e413a806100be268c48882d504961f043b8879101aa058c0b3815711d9222e159827704ea02e402f88ff1202268c488888b0386250410e85f90bfa28343918a18920b06d42b248ff91fe0ae44824795846a1c940ba899701aa0b543ca824b0eea1f1a48dc2b9056609d4347888f1146226422f8915913640fc39c8725114e22cc35585f70e1123fe0e288ff11162404488c27504e601844c282d10d6a1ac450c871914292416008800911c62822480c2b90022002447148ff85720acc00880091346238e2318058911719bc11a8291060e0b5413887cb0ef21efc223c1a1049102e603089270d1e41bc4919071122e02e448490410e4a19c4497869f0d5609cc13a829105720ab4385870905a2222c48084d30bf617dc4828175046a23fc48f83070d16071c223891508b213bc48888e3012a02ec06a890d84e23fc43c744478d1602f413887d10eea208c221844712220df4237890c817341c448b906f12461a3c030801b00220acc34f863f0c8a196c33986710cea19dc48d892b1222240438b8235125e0c84385870905a2134c2fd85f7120a247c0eb86a50d1614e414780b9089e245420d8ff9088541d60e985f90af141ce3c9886d0fc941be837891720e311e4819506f8d1e1ce4396890912560acc836c6710d3d41ae19086ab20d34034385506780220024832c47700ad418e329828ea0c311240a280cea0bf1aac32c500d87920f04030805f003a006c008800909e640340bf8156a0bb1a0412f505b81e6016282cc15709e5415e23c905588ea0162829c9b70e7228a2828c1d7051d413e3ba8794a09b13bc0b0504b94520f241e089b720221cc43488a610d561c1c384832d09e5412611f86910d6a1962823c01100120162822c1a303422592821c23d04b5097e11e825ea08324ac4848731122d40fe44d88af0e62223a81ec011001240ee0778058a0730c3c81bc1eb206b1a94160c237058140ce008800900a540c6440881ea05f1aac384502d80220e340048056a057149c814c0eb02420652813d023013140960cc81d6a0471fcc3c5c8530f15408624e810a8de708fc1658647051d096611e82588ddf1bcc31f86eea03f08fc35882cea03b08fc1644b098cf61bc2583c309067a09c47f887e08ad31a4c0e7853f0ae9158e2b186410ad12c165848b050e3a2c1a80dcb5717421cd45d24bb796b62edc38c8bb8a0331d2c190870aa02f0d4c1a3828ea02b11341c248478fea169c3b6c76d108d1fc643287f0a0271a34223420d841a1eee13887bb10da1f3a1c3c361070d40465328a290e4a26da3dec8590f79403e0e58578a01b030c06084f307920092805c05f00e540260e9853b0ae90ad602f807100e6015c02a80cd06520ad47f05007802a00340295005854e0d5a801c853105d1ece3b687b2a003039c0564fff8c5a10527fec7f50f4b20e43d24ffb893e19623d6c8770f593fe631d88211fef21e442e47f990ea1fe27fac015001a015a7f9c2710f7e3fc644087ca9fdf079402b4fed87a618847f5c3f308253f8e19686ab1fc51df643a877c9fd3038c1474fe790ea1e6220cc3f500e5105e20b83b1083120fe420883e9fcb0c1c11b81eb05ae0b02221c41b08853f8e34884ed0e821c2a7f0c69303960a3a7efc32705a13f7634885fd1fb7074c2bd4fd99fb22ec42ca8b1e9fb315f42c18b209faf15f42c08b869fab072c2ba40c788a6031c2434fd3852608d40d382e104912e56345868d17292ca6183830916513f4614982d5066d) (q (ReplayFast.packedGroup 6 0xcd40b788f701860cb40ab4901852201840ae80b9089a25c43c9844711ff03bc0934447852a08d403081630a4e048c514903302f2061447b89b70e620c2c53084c5203e27d44c8866f05aa0cd43f187710f82111a0aec29111b105660ac828502b923b62c7859b149228ec453c53b114d238e71b83911c711e4e1488061113624043c9903c915f1a448354793812622bc44d80b9052211344b88295046a018400c800908e2115c45580ad142204ac05e82d30f260be453086690496238c3e0479388d2115c3c948af913602e4148844d12e20a540308019001222bc4768a61120a02cc05a847702560be447f905314a923fe4b8829513ea19bc4828093046a018400c8009016a04ac169824b0f7e1de43db88ed14c20be44db82f313220c1c059846508ee412c2f1901111fe29240e285fb129607ac105490580c2240609488d891ff018400c8009016602d423b846502560be482585f7202123b64b889f50cde08d4030801900122364094812b012602cc169847708ca092c5148a110f8e12c420d8775103a10aa457c2911136018446c903d0251229e00d80091209226e07990328f2728a44db90532022412c3988a550bee298452486ab0cf61ba42e88583147517f619688a6889b0a4405c806111b222bc2268129025a0bec17a8a61136e1cc451481870bfa22aa226c8af0522236481689d5089a08f405c83c90772006c00487930a4e048c263867d04ba0984153905320222954355889b0dd51e4e03081270f260b4c17d82ef05ea11dc22e851714c226444db88ab14220a6c1838719017a299447f88f702ce23b247fc06100be0cb40ae48e38ee21e4406b48b39d4e38f415f8e9a915f0a4446c80a320651fa63bb87e8911703bc05747cb81e6014a3c9c3c907720184094812705f6131a2fec2a100c204a4096816302fa062416988f7136e0c2c05d88ec88cf21b43c9444d80220024226846d08d20162164c31b05911136341823d052202e4514846714221a5422b841f13aa11344db90110e62298435586590b1e166c524853b1475113605c829108ce284422d88ab05421a542fe8a5514521a0c11e82a71146298438b8a650642223435a8991114e23dc05d816901b21e3c3bc87cb089a1c342fb85fb1492252c345888a889b1ad44c888a711ee0c4411b864f0d2a113422787010ae60a3c52481c111c5229e030805f019a4132451c2a70d0608f400d80091145119e14885fd14aa28a411e83c9078201842208467050e191c34882d109e2299480889910e2e13645308cd118960bdc15f8cea8bfb28a4341823d0e5a1c848298a6114ca0a9c17b86ab04ba10dc3764467852228a4341823d0172006c0048467054e17f4532871714c2228e17b825b04ba10dc44fc6ef113717440dc45fd8bfa40ca445c23705420a9c11e81c3061e09c43e587cd0ef21dc43c787d711160d5c12e8163111f024c06a488b861e0b4c17b903714c117f6190844108e240344ea870d0bee163c5244467888228a411e89b72022412c39885f714c2292423388ab08e2163c4ea44678bf6252c18485f714920714355829b0d1a28a403080bd02ea03643c787790f963f7c138823713210a46008800905220f2e237847300b10a463ca84670522110434780b907920f04030805f20e225841e586730d3e09d413c82b312ae222c39c872512da25e42e886ab0dd21bac38585fd20b10f2e3ca89610882007400c83c908461a3c1e5801b12ca223c34f827304ea0acc4ab888b0e721c944b689790d56196438485f70a81223e347863f0ce2222c4ba872d0e2e25b44bc83210e1217dc2c1896890b71a3c339893304ee1a7a3cac68f0cee0ab434f44678022002482b801b048a002434784670d3e19cc0dd86750ce2196c31f80b90522223c42d879513f227a4396871713e227f419087090bee160c4f6479581720a4434784670d3e196c33986710cea006c12280090376216c44783b90792131c31f82950882006444d8a3f0e2e290c190870b201a02cc44f90450f29226e1dc83c9098e1104347859b113611ec4ec871713ba0c84834489b834a0a541228019001202cc3ca88af11fe0c84384872d114e160c2fb88a28f2b08d434680bd012a09346fb87bf0a021de43ca485b87720f24263801d00120de414a8245046a1a3400c89e5143a28b420d81a50b36271c23d80b3113602541268df71be21efc35f854510b5223e14a8235111e22cc4f28a1d145a069417182490f821dc43c8859b138e11ec81f80bd012a035a459c88f052a1cc44808a3f034a22cc81f847b0b362762459c235017a02540ba824d11de0352447c3b90792131c00e800906f2091400c899f134e26ac4dd81a509623c241b4899b08f602cc81f80951bed216e3bc885b0c751e5640f84428d3740c43c745fd87920ee42fe44678522110400e80190792246c237842308ea0ae434d82b304f209d413980b9052a1a3c1e583c10772018402f801b00221e541c5888f08ce40fc44d87390e4a229c45986ab0cb21c2c2a084f30ba2055c37486eb0bfb048c264446784ee09d41398295046a1a3403080bd122a279423385fd12021c9406c89fd0f1e1aac3bc82d10f9626041838270922b02f411a868d00c2106c337809501ae1e3c3c887790ee2207c3e0881b0886092c21582d305aa140480e8986911f1a344cf89a7111e) (ReplayFast.packedGroup 6 0x3c40f4805293d3039c4cf899183d207844258991031927961d883bd09912786107902493bb017c09e90210322004c045834506a201bc4ecc20f051d215641c885493ab1bdc2f849919096017c1a2821f051e0104037443381e606521eac02b07aa0d7c21989908a53039c29449d186a226ea4e3c02d037126ee01d89ba937f0d1410a822e937700f414745298a5202ba3e6c56f0b4914a6009805284331cdc2d5405d83fa3cd202dc05b000e01720dfc3d10a5210520dbc2710c763fdc3e64073837e00340db404380be010c10c8072936f053414749b3893219624b8c97107c60f947e247d384e21fac3e949618ebe25843b0479b90ee1e6a4d7c35f079e0dca4bcc05f094605444bc49ab86c60f32429c9a913821c744dc482f905e214c3f9497992f2042a4d3cb25162a1c7459349a3816604b24cfc039004e014a4cdc50f096d0b3611f82cc859708fc165499781e6064a42ec85d0c7526461d38372930f10941484985802a06e24c0c015036925e6009807092eb20ac408478790ee1e1a3c4c8650f1120f643d883c8f331e6443a87ec91bb125c46e407580be01d24b8c96d1f6a0fa47d8496d87c20f7c7dc49698752105a4b2c3d10a5610424b0c6710de1257e35882ca92af0d9432c49558752015a4a8c501096d252e0738054905721dc415494180c2021c810493d80be00e403844fb8d2a1a4427d49338d2a1a44278492f84fe195c2ba4847908e0db2495c1230329248e04080ae8f3f214c3cf491f8c4e1812366c6cd0db2196248dc43b015d245e27c8830922b090c12080249097050c0a3828e89f320e442544f589f20ef427a48998d220c9c44c470b8d221c2a484c02b074e0dda482c23d01460aac12e48ff84a203b405648fb81d60652476c5270999237628d84cc901b20341d748cd8fde2042457c47900a922ae33a816e91470abc02942c3846e0b0a43fc88110fd227e247813901fd226e04180fe8eff1dfc3f7c8770fdd21ae395886a911b03bc02a47c390da1f0a437c09504951f5644087d490d70a7c343865d0d3221ac43687e505ca0ce240fcd5d0f9301ec75747a9839615da004c019001203ac057479380fa361a12dc679055e08f417b81b104b50a1634884e90e160a1422947798d1e41b23bac42d0cb11a7e00880090bfb03cc02a44f38ca21bb215bc68f056e41b2260c32b0c050bae33c82ea852303bc059416f8d1e0adc34f41658d1e1a7a0aec0a9099102e63d4881e803702e400d87370e3a1ccc44d815d11fe40cc1e483c100c2017c0b2829102de24bc2d1858d0b3227745288a4308ca1a4c29d86790ba213c450c855f02b20e6447d907509b625440b680671ac905be158832102de0be41ab4291924629744768465115d05be15883c907721a4445783210d56116c2fe870909e6132431186e882cb05944d989090d5621ba00dc15d11fe40cc05c801b0012245c0b7829114621c6c51284c10b1a16645108a1d0a7619e42e881b50ac1130647f80b92066057448b816f052228c438d8a2505620f241dc801b001208f433e88f711460bdc051825b0992227a148c8af08ca168c4e3416f817223fc48b815d02ca269c3558735144a1a442c6859914421e4c50e4165898222aa0aec0b911fe0574466872911b9057614880b911fe05943bc83210d2240cc158877502de0ee4030805f003a006c0048185025604a417a80a501c206d40ab84f302ba0de41b98465201a1c2c386864f0c461582279c69107920f0431f86450e1622342794291817223fc0b28779064240cc15883c9077213342638433086a061414883568eef1ddc3e4424b846a092a480c6910d561c1a40dc879103523fe833903291ef08f417b82a70cfa0972476c59f0b46274242cc69312651f060b380d88f53220443347a790b21ea23b8c7c10ee21e9c0ed48ab937e1cdc51848a78fca21ee436886a90df1a442c68599135e26ac3c9c5f70a7615d414187088ef31de4518871314591de6394871d14d11dd63ba8a250e5229623bac7270e6628b23b9c6790dd91b1e827887084c308f413044c18e3a1c7c4d342c980c208fc164444d8d561baa223c7a910b221ba214c23d054e0972175c5d10dd50a461e483b9099a05940b782f502b905be48b8729125505960b28a2d0e56269a0b2c7290e6e26ea0aec58d0b3205743948a1d114e28820aeca3f114e293205cc0610036002405c8291089a25c411a82950f2612a40ae844702de05945148429086e1314219812714c20b4c3348731136e0bac0da899103421a9412487c30ee621ec36385bd0b92158c51d4429945222ac4b883c90772018400d8019001227d405984c7012a049c17c89b7036a05d40d08dda82cb22ac4b8823500c2017c00c80090a2e130c260815914c227d405988f70cd2025409380bb05a6092c3e087710f22059406a416f81720a4422689710f260574223806111fe1e4c0b78901052211344b88a610cd202e40ae8447052a08d41e483b905a6068412487bf0f8e1de43ba881f103a10a4263843508e223b44ea44298952018402f851708da11dc230815913ea275450888f70d1a106c05f8445072210a2480c3c9077200740048433098e11dc1b9416f81720a4422689710f2605742238295046a018402f84c3098a28a44fa866f12020b4c17c82f3136e40444c88307034209243e087710fc6))) (q (q (ReplayFast.packedGroup 6 0x3441ae83e520b2419c00087850131217e0018ce519c6065c4f490151df2384c1c683a71ee215341b687ed1fce149c079819719c633944ee818f1cce04c40a4885f113521de200887686ff0f942b7837ea0f700e402981e903c2212c037821f031941e6079895e9e6b16e42db8658870302b405786832085000e1d383811fe23e047b88d9710ba338c672887503ca3e1c00183a11ef1000e01480031e690e061d38d9707420e0283bc083113d026e0da81b90ab20972040c01f010206d4122809a87033dc41c6819710ba338c6728f7907ce00d40798527031e0654098834506aa0d444dd907712be3be453090511f0e1fb42da86230efa1fe40358381040a15ac3015077806a0f9c42e83d9032e0ef41df84cd09921b3c212836b0fda1df43fc806b070208142b5856f1f0e188c1fe870b0c0103c601583d70ab607941bc807303721a0c00a805301ce03c412e50758c561bb2838c5b30fa141be2cb8a8ea0db150c1b6505986ba065c53483e50ade0e043fd90590fa141ae1f28a60923700bc48d503f87ae40fa4e3c01f037102de4e3825c816302dc00580b0a0d30f642ac855320d11296252865893571b8436789b313561962834c9b3099a13243678774a0cf065c534877b20b316cc79a505587f6402a829c427013141461c8903ca09b00ac7eb49d187ca2742825c3a700a9411e01c8179028e41160a1904190c6014a81fc55b146140f62a6836ca06f00ac0798fd6897f109c1b544bd897e125c24d84bd0e1e1d7a819c7630ec21aac38745758a7615d2817c3b1205b0efc2ed502780e2010414750258b6a408631185daa03f1e7c1d750198a86176a0cbc1971b2e3fc480ac029007207943e5480d891e20343d180fea02316e42db8ff7885e10e432c4197832e3f7c42e8ce319ca21d477c49bf891a040243ac0290c46079411589bf046208447f48874832f3fdc0cb8ff0a01f122c25a4fe981e23fa2806c38d0bf929862a6839114c13f4e3fc87ec94c30db42b787ed0ff20e020cbcf871ee23cd40f280291fa6048408b8e131cce020c0cb8a60a013409c1b54fd3805207947b88f81000629867bc803f13f30e8402b42bd83320872001c035040e16cc1f6835b032e0e442b7808100060e043fd87ad0fa207c4244848d1fa60af4530419787da00d41ad83910ade0e043fd87ef0ece0db40cb89f89ff30f5c2ab85df0cf60de2625c02b0876312a7fbc85d00623fc677c8fdf83ea3cd27edc67b0dd900c61eb80310ab60e9c1ba4f099e12226a7ebc39b007e01527eac0c9019600927e9c48d0916399c0a08f829fa319fc21f45bf884e17042df8fb9897220bc5214f098f32290a675c01300a933462128c4b874e0dca5cac09100492c9e22d8384964b1dbc4064b1581e6016a534c48d0916399c4028f82910726ec02947df8df61f7c4414a6586aa064a530c1111ccd1f8e3eb87e294bb15bc2f74a598332009252ac469032929461aa8627045d29361d3805a94931f74442455d822621922aac5550aba1962521c42706dd28fe0718862947721542f74a37891a020c08049d18ade0e024bcc3810bde25c642a87fe92bf00a44af496d83ca08c24afc1e500a5221e043810a9103014c43cc34513a121de10b900a90eb274402940e981ba03a4147486d87f20e12432c087015d218e0f081e9051d21861fd804500e1217e2478f8290bb01747c2484786b6211a15ac0390569031e34a80c687ef0fdc80a436b86b60daa1b7c35b06dd0db61ad836c88871a3422146998d0e1a62222c68d08891bee34486fa8df31a2437c437f86ba0dfa1c0c35d070121362bf8fd6849308d4124424d846a0932422c3071fa1210611f895e8fd71fac4b8480587fe25e23f5c3dd12d91f763f587dc8f2f1fac3cb47df90da20123b5c86d0ed500de43680368edf1f7c3b747b58fbe1ed23d1c7df0f451e063ef87808fa321dc3e8476790ee1d9a411c84110452076420881c8f0721043c1483990f221723ebc8790fad1ede44087b6906b20e4443476990ca1da2413c86510891ff643287fc8ef721d43bd476590ea1d92405c8751099202643a88348c77218c31d480790c218ea402c85f0c7512564138494875f20241d74803900e0eba3e8c805075d1f3e40583ae8ef7200c1d742718fa209c23b5c7cf04e100de3bd8036800b1dac00247678ece00123b7c76f00091da63b480048ecb1d940024a3180560dd2484c35f12111ea634987a8945b1a448174a298d2641d2512c691203128860309020943b1a4c8044a198d26403a086c061021904260308108821f0184087411180c204421c5c36107150e0e1b0838280df017c037407780be01da383c6910e0d0b4611f82d0859f08fc167470f8d221c3a384c6910e11042e030810a88470d8c211437386be0dca386c6910e190246121809084bb08f412e45778d2615da50ac6931fb515ee349857a8ae71a4c2b94a118cda3f4a497c6931fa915d634985748af31a4c2bc438986c20e221c2c361070915061b2854086e30d7c1b8437986be0de21bbc35f06ed0dd61af8374833b09040ce407180be01c220cc05f0831114e34a845280871004021464d8c9a24ba506c3f5127928263a682b680371c4400d4a058d0e2e52500c03f01ce009c1d0805493fb0fe41e649b3893626ca4fcc543037127d60f481e113e304fc09d828e93db) (ReplayFast.packedGroup 6 0x77c0cc81b4a283021406f80b28bdb16cc2f645a98ab2154c32c45a58d2e1e542d485a503b244fe2a18072a14b0ed4852437780560dda89ec3e1097e233485447df8542076a3e9c23706221f4a353c531132d137e353831909be1f7a89dc1b900e6066c12b86589e5b147479651398426083c7f4884b032544de1f7852321bd44d628c841089670dac41784b2a2671fd427c85caa26314bc20b512f9fe64312896c3b5082144ae36e85d8a16f0d240f182308f8b0f643e2509587b24252133c297216d036e05f844281a7036c13380d2a2530a6434c512787de0fc422945ed8dee17b2063c0c708f9449620d842a8a730c8489141b78a7206da891c2b106ad3cb61f884108dc3448c37286e10dae3e5433e867903fe01cc796437980560de2891c6d70dc21b947ca81ff03ca3cb2890c6610d31443e276832d0e192c465888d710a8e35ea588c54d0a9236aa586d10f162216145865113840207f47724ef1840607e40ff8ef0841b02a488940c5838e0832060c0c50182009288fc79f102944762a3911b872a0db288cc61f2165445e03d8d9ca22b1a543478480a2271a0c12f47778192009231dc7770c7520ee43f883a960f070c5835105806a0f9c0354b0ba20a2c2a888c58d15cd443e2cf8589170544362c3859d0b422c7a885c6930d2217fa884c02d0159441e04280aca20b441488385a10b262c6a883d1051642166c5d651058b3a168c2cb8b18a20726ec02c4b0b9616440c5bd8599170d440e2ca859f16f92c2e5878b110b222c2a880c00b000e033a48fc5af07c21dea37fc6ff123d43fe0a88a0ca1fb123407f50fb8262064a87cc7ef097d134624583df0fa1132e26583b509a1072602a8057039229a225dd003097543de41484b6a1eb0fd420850f38dee1392878c8090fd943be1a5822ca1db052c0a288629443045c51050eb8a62105a874c02b07360ad2873ca37013a0b7425c50e5891a226a871c53107de1042870c3a91fd9437e1cf8410869f14cc1a7819490671e8c41950dd8296064a86dc0e70a62065286cc36b105e12d2820c087027e04ec47f89bb2081435e0738027068a0d2c1a883811376021482050d5829a365a869c13d141943462918410a19f015402b80c310c543361aa853308651abe01c88768bc31e540da45d98bb20edc2f04169817605a406c46ad8d5a1abc1e64317862e1be210dc21b028e01d2865c3d10a561052864c6a90585431e0c482f506ad41560229054a18b199c14e82e310dd430e01f838508c20152860c73f065617ec5164339861a0ce285fc5f70e1942f61e78a30a1770bec48250a18cc21c7c8508698a17319f448250b7812a035285ad0b516222c342bf8b0aa16b42d42cc858d16f142d65c1858316f942ce2da85dca1631aac385440f87a6103a4a8c48b12a142be24b83fd079942b631184010c0542ae27f840a8edf1dbc40050a98a16185c20547c58a4a4252256c4ad0b951e9e3d387c4a14f0c9442050a5878e176a851c3c7099142864538336a13f10b421a8f34a13b0ebc80184b2a1370ffc0a48070a1330d540ca509786aa08c26f7ce0103ea37ba84ac6db098d1ff63fe8812901b020c4064ffd9ffa0db2849c4a302bd3de67bc83cca12316d4302508d94761f3a844d01f02010b3635882cca10703bc4cf507187ca41c283ec05d02ab055403850598942127c733454f8a9e0dba7efc5b10ef53e163f690509f033e041b542b587f600fc15a43f7807e0d841d083f69f07109c25f8f81905e41fa7b8c6c10a1e12ea77cc80910511fde3b787f706d926de04189b69d4b1ad419387089ccf15442ab865887330e641b94d97807201744318d969c27145c2634d9781da267a672c02b06be0f5c51883730aa2404483e8ff699c700e40388057029a053c4314a6981ea039414749d98c561772001cfdf000520161f4877a856b0e1415a838680073be482c8d97210a03bc001405d80e2420c8054003a0b2365c0018ea521020e347098e67211a3dc402e8f81025e109c534880506d63e0c3f98503200612d202ece6720b2365c842908103ca00a46718ce5093a01747c283d913b211c407a846508ee422404d84c70aa6156400f86cf211f108c32c4e679c2641646cb908501a242041c68e67010642347b8908f1f02109c804508f8006049c82c8d97210242140f28ce319ca11c407a847700ba3e141ec906909a201cc370825ca11b41646cb908b874e4202218c4311e69276601c908500e2402c07280f5029e2762844c3bf07b2177c37081e5210a01cc843c0f504b9421601c895ea1070ca44ec5081805200e47f7507f8a06403a83ec4a7079941ee08d8087021d3de608786b7059506be0d78024936f04cc24780fe900f0f5c7bc4493829e26da248c491092610ac40e8806a0cf3cd41e65059800601e4752503b864e1ad41654ff1805e0f5c21d837293fb0d844fe4f87804e40ea432c11b10c9222e0438027086e222a224c449084510f61ec86e1087a133a7bcc55b204927f62da89fc800703cc0014cd1802a026a0d5c1ab004927760568683015d000e001805b03ca3fc242fc14907fe24f242ec48f1135065e21b80b08007000c01c838d202a3be443b8f8710be3e040cb8f7106b615341d0836d1ef21fb41f29066832f065c6718ce513d2384c01c88771f0e0e3442e83d700560e6c668907b1ef2)) (q (ReplayFast.packedGroup 6 0x31f403d8d251f1a34c44408033006a344c1f7839f22d6252c61b8e690f161fcc52185430a9a32c4699c02922e522061ad823b04721d943c288811a260e7c01f894b1cd230da440c35b047608e43b287ed17aa08cc7c283910fee414425f8d33196230dc316896d03ca039c4404f8d80f6349403c8c7d12ca344c01a83a912ca344c29584170c5a34cc3fb83d51a051fde1ae823b0472151c1c887f69f0b0d7411d8239005600a43b28d031f0a32c27c4c13f068a06424b2c3ef073e25927c3c53b125d3dfe1d08f869eef00b48a24f0387ae312a755c23b04720d6c73480058f160012734c23b046a109c04e49418236250270ac39b1461384e1d290bc9b430fbc8af4cf587a2148c87a4cf387b21b9c671815b092e384a671c49d023a133a51fc3e10c2a41444bac8cd081515562aa8055147e015a2aac03d00763fa4251c86300b5108617682f3031907260a084a30217045408540ff99e633d407f8f8903923ddc01583a5079e10848448da100f225d4755442183923ddc07f8f89079e385484d8f8d1f2203fc7c481c91eee00ac1d289af084a1084755907f10523f9c67a8cf3136e01e47348da107ea338a210c0f301fe3e2484d8f8d1f22122c0e48f77074a42f401589af0cfe10947eb805500b63dfc008803b02de108425a84fd090a10bc22944218842426c7c68f9101fe3e240e48f77079e0d7c41483e30b5a0f341f98f970b5e46547ca442181fe3e240e48f77074a0ef41e78e1901fe3e240e48f7700560e944d78421217a33d467991a51cd2129c73385551e05469684d8f8d1f2203fc7c481c91eee00ac1d289af084a3aac83f88291fce0f3c09990e51c2b312c70a509b83920f547bb41c994c23aac0e4909aa26f0f4489b41c9807246946798cf501fe3e245068419039200a48d451a581fe469284dc0791b41146628c841494c303fc7c483a914c2368401c80ff1f12426c7c890d31cd2123c506813107ea252c4b28e151f1a109c44d8f091fce151c4148f95096a0f4c27e90f494c303fc7c48a61007e0fbc1cf853101e6104402a83d300523c0e7ca82011e05465e1e991969297009c4a54a6181fe3e241d48a60a34f039c4af4a619efe29841c891a70ff61fbc8288f031fdf00a47f751a7806a03fc7c489d11f2e3cfe31490ea94c300d467a8cf310f229847ca81fd1e7d298607f8f890c5a3fb44b68f9720d63c0a2fec0390bf903fe03e8eab00f6368407f8cf519e6415479f8213041e3fa484281f51e0503fe03d8da10d5e3e5c30a91a71eee0f8401c807d1d56426c7c88f7f235a01bc098813d1cd2123c07f90151e0503fe3578f9720a229843f680011fce03fa8d6c6af1f2e15bc67a8cf3040a084c1078fe91e7e42142d98f030bde41443f7884ea35715bc42351a780f6368403e8eab234e07948d4cf0303ea3cfa8d3c03900561f2a8d2c3a91f11468e1f78384a34300ec8938484a33f0ef4038508d87d242327ffc3d31ffd46760508024a337122c25b495786c6255a1cbc3ef072e104a7f5c6291fd51dbe3b789d087c70d7424583e30ef54666276870aa32f18b4209439980560e628cad1951b4201e4755862d074a43aa8cac3f523270f3c31683a3082546462458804a31f0e4c4e8518d8c520e941e78fea92eb0fc44ba5089807228340e48418949305fc891460786261aa41608a490df1180630383bf0c01296615f85b32111011e1b0804714b1462e34180a9210d07be05181eea31310dc12e516586264592453c663114d461e0fe8ef4a30b19a412551838cc609228c0c2a722ff19f4821517d840245ee0fa8e9ca2f307f46b6517783fa39f28bac20103fa3baa894c663225145ce0f281b885871a94161517186561c32191c32305a1229e4539128a2df1f8443f86f8a1db43b4029516d8d521bea8b4c6232165459e15486810362097a8b2c6a909ba1bea8abc31f06ad4546156825ca1730ab433b90429f5318a486540ab8d0602ac2144b258c561b742ee41ef80c23ea20f6c1ed03de2c927d4c127030e3ea40964fad8dce17727d4c0a307920ee4155812304ba42e434184c69f4f1fc44014f49873a105a0e4c32903912236013888c8d4f1c34190832d0d4d39be014824f03ce06d2372c6e50cb13866298841092eb14842084259855609620c0c18122d23e844ba83931f35340601a89d099ff039402e49758742459a42ec975096d06068b48fa122a245a47d0818100fa3ad20c0d1691f42455c3058cff1a023e9c27e885f00723ea41ef840b10221e6c0c0806f0426083c7a48fe9210a45920c0c85f1f5204c40c0813d133e39bc42e8e189f4f217c7d4916d1f5a3e9c079908512563c340ff8f74a2db45a47d0885f1f520f7c305840b10221e6c079885f1f5200e48ab899f1c3245b4098813d10ba39ba8b6c193044601ba5a6c0ef00b50ae615c8778930b1c945a64007800e26128b5c0150ad20e1a8b4c3a922cf455c02d8f4901e63ad40fa80791e1a42046d5516583ea3c328b1c5ef0f6a215a8b0c3ef073e457e01f8386a2bb01e475a515b8a7615ca8acc0791b55455e0f291559e1a454e0fa8f48a1bf0fbc86f515180f636aa8a7c0d109fa064a8a6c0d10319106601c84189f5b13fc2808fa10c5e3eb28a5c03903d20784425806e92570d2c4955149827e0632045c08b0276042a8a3c2a904b1451612a81b4a287) (ReplayFast.packedGroup 6 0x31c41ff815498fb349403e8c7c991f32e407f8ce119d215bc2f64c7783ea32c2623c34b044d311612a807297a720441028bd2960f0a6c5834c3d853e42822f6c3e90bd930e61d090c28b7f0f8485443ad875a16fa586d10d161923fe01388fe9867080c8894c31854e431a614c21721590e5e1e7839694930c7c5244c27804e4502611c2992305306e0149142981f0c4c8b6449f8626432210dc4010435112624f844881570bd405549fd85ee4602106c2ab04191e8633e90ba895f19cc0b74005800a303a0dfc3bf0bb9022e257807b183601e4045823704721e8437381bf0c1618b4315862318ce331c69480050246081c1f685b3184506fe04584af00f201ec3d086e71836177485983bf0b5a001461381bf232e432c1cf8c8318ae3194309856f13f9309e045807900f6319c663834b03ea25b464e4c2383e223743d68d19109e27523d0c35b047608e43d08c6d1a2a00d41a5862d0eca25b43f690511945306e1e983d91a292f4e3d681f093fb0fb411b8239040e458c0f8476f87b23eb2080c34b046102de05b80728117022c08083d900f201ec3b781f91986331c4b28c568edf0d6c11d8239006a1d943f689fd0ede00124fed0250a86222e1c8836c8edf0d6c11d82390edd200e1c889d08ecf00fc1cf8fee894723341b64101895e040403d87a0820312bc1ad823b047200d41c8807b0eca1d9c68a87ed0ff60f4c1b689d10a864094002408b997212bc6738101188a127403083d9046e08e44018ce113fa00142d9820703e21ebc3f884a3071a022c08d888a89470db42a1854d191e34cc2b491610945200e1ad823b047200d41c888030ece188c3fd8bd290070f641ad823b047200d43b487af1836150c4014c1b846e08e42ed90250b5a3e14002489f8186057a401c35b047608e401a87650fda0db41c6838f00061e962918416894701ec0014101895e0d6c11d823900f604043ce8769006a128c3d0c8031a1d128e1ad823b047204043ce8769006a1e9467081f9198504061ad84a3095e08ec11b8239113e03f4080806500ce0eb43b487af03e2333c03d87a11a2a0fc42908ffe8f43146c3d08bc187e23ffa401cf951a291fde1f7839f08251e9603d84a312ca14623d0c07b198d146600181f9198d128e03c807b095e0d6c11d823918ce31b41e984a318ca00d43b4879d113e31c431683f10a31128e03d8f9518cd022e03d88030fee01e463384af1a2a00fc0458c49094641dc1fb8d18894708ec11c82350f421e743d28789012e03444af805b193a07642a681a881172f3c119849d022e022c29380f31f12128a401c3ef232d1fde2578c310fee200a440c6e719c51fde3fb888118462f041ad823b046608e401a87670ff601e460e887507222f4e4e880048fef30cc2578c3100f201ec60e8c2b12ca30a401a87f6910307d4613480380f630a403c8c2b12ca3072257c4af0fe61e2c734880306b608ec11c87ed0eca01ec6238c2a827704ec0c64803910212bc3f68fe7137e0d6c11d82390eca00cc01a807900f6200c1d48d029007009c4a58c6718723194030808706c20fbc8b58024895f3e3403c8c1b095e3e445e985471006150c1e9862d205a465a5e9c02706da0dbc212855d01de01541c8803f18c9200e1198c7717a6347a257cf8d110200141f6835b047608e461e8c470eca1da43b388490ff612bc619880306da27442a68c291a2600fc6d04803871a0e448cb83ef185112be1ad85af0a8e1834401836f095e172a623c033006a30a41f7839f1b42465c1008c32987b01e47c684bf14863aac01980351879138e24584e2987b0e347f78c3d0a9a314261ec38d0a9a32ac64b83d321c5306e6238f97183612fc5218eab071a00cc7f7854d18793e5e7c68881000a0fb41ad823b047212344df879d0f3e1e243b483af1cd200d42d78c2918663e561f7839f232d311e03c8881000a0fb41ad8f91188e30e424689bf0f3e0ebc2d98c569f230ea47c64c4781ce0d6c11d82391296016c019803f0ed21e744df8c4703ca414461e4f8d9f1a3e4401f807b1856290c03c8c6701e6257c2a68c9c9f2301ec6158d09006a3aaa7c6c881000a0d6c11d823900f201ec6338a011a121dbe01a83910edd3e1610381f0989b1404879488191020ea46264d31897e408c7344c4d80f222041ad823b04723fb46558c4d0fda1d940198d31040236844a58fef18a136867f78c22989b22047f68cab00f20d6c11d82391f0a1da43ce89bf1b420e443fb836b186631dc62684250ab93e1601a8da187e618a420b8531183a319401390c29a6330cc4a58c76995739a4755878b00661fcc52185470a9a3fbc6554c378d02157a440cc3706b608ec11c807900f6319c4408c49137e1e743c487691cd200cc4a58c2a910301e403d8c67179e30dc11d8233046a347c6158427013a1e2c3f98a430a8e15344404d1f804e252c07381130aaa21e48a44c37986e340a689c3a11851157601380e70ab926fe11d8237137d340e03d83a11a1130de1ad823b046608e401a87650fda01e403d8c67179e1fdc82888819a3e21d464e44c1898217fa002c23317aa01e403d8c7d1a4a220468183cf00560e9485e89af0aaa10941418d310aea3684689835d000a312c61b4005847608e411a8005013934c603d8d251102340c1d290bd005600cc01a80571a263e1c6d0488180f2)))) (q (q (q (ReplayFast.packedGroup 6 0x4392430cf690a0a3d8a42bc1ff03ea3cf240bccb303ea3362134c0e7133d086e110914a8197085c134821b0b6a10043118605019608b432983550e15201637385d88f9f0f841ee8ec281c3021407080ce8f6b13fc2858edc8f670ad482a8213041e21841fd83610072017c0138ca3133e24540768d9700fe1086349838a856b4154109886107f61abc01c81e9056a013c1c383850c9a03347f042b583d24154109820f10c20fec1b086af0072017c48a82b500fe0e2c349856908411ec663f8c8114d11ebe1ec85d7078e131a3d6cc5b18b229a20dfc3b1037d1e1e1f086150815078e2b481b903c63f823b4ce5b136e3d6a3b2cdf503ea381a31cc48f0ef518de24585b3100917c684280f509a91466246848b1ce5141e077899f03d213561ff803920f90c0e11e823f060512ae121823f021d129628385111f9d0536038814d00b9125628880fe84db129c252426b876a0f1c2ef426987fe052403a423b801e008c0da4239849e01ca119c087022107c61d883bf0bbd0736340904283530bfc08a82d0820718fc327856481fb212c81340cb842e10042da8c2910ee1814115822d00ea032c19682af1fc1025e21684ce811704a417e407f8d2a0334147403785fe04141824005811608dc11c803700fe2fec3168097000a2fac2d981f517ca07943b3822b04622fdc102839103e21ebc3f8831d06da08742a181cd1a65025e045803700fe2fec31683d3177e08ec1198237047208d41ad8fed07e642cc812838d082a150c1b687ed0eca00cc5f581f517ca079443a895f045608c410a875722460bb417b82f9154101fe01b808b00fa2f7c5f58097000a07d45f281e500fe07e45f8407f8b6608dc11c834b00fe2f4c1134097811600dc5f5807d17be2efc119887503ea2f9203fc3e1072a1854205807f0c5630542df8505180230141ec86e70246237203fc34b047208d44b6810117ca07642a68ffd035100de03f862d012e146404b807f0c5618b4305808b00fa27541f0803707f60ffc59f89bf178a205c80a839503ea102c6548505196d00de4ea83e100fa00e431c826d047618dc135823704720d6c038900b0262081408185b303e21ebc3d887b30f5a1fc43b4879f102e1f3c42785ef0be209a442f84ab09520e542b7840b006e135407e849484d307e462e41038262315c42f813d0205025e03f862b0c5a182c357823b046a09a41fd83ff0f6a331c6928d291a1234642b781f50bda327442790850f0e0344077809718551ed61ff83fb07b608dc11c807d13aa2cfc2d98bc503ea40544ba8c97196e08142b781f10f6a32a437b88570be52f166418c6518e20e545e1c56f0a0a17b4205880b9016203a59fccdd18ae333c66183950a0a28fc80a8c8893ab1abc63e8cd703ea4054658426980fe18ac316860b0d5e00e411d8237047201c48058131040a09a46638d251a5216cc0f887b10f5a1e7c42789911a32054407e8c4893230fa44ea426980fe00e4805820f044208140388329026218ac316860b046e08e41ad826907c2264442f813d020616cc0f887af0f661eb43f888170f9e213c24485f109560f64373812311d912ae1ca836b081612ac26a8d2c820708ec11b8cdd199e310c1ca8505091e040c88f840a932301f411b823918ae2f142d9839503e207d43d78c510fe2093c89f836c84d300e4805820f00e20ca43578cd704d207d40148cb092eb08cc03e89910696089c8a58bd1179a2f1c4ba8bd694b3141451f4991990631c46328c5112eb14143c1c395147d09a6357803904662f5463e8fe9208901fe357807f04d20f6c1d883bf07ea0fec1ff85db0bba150c4ba86cf0db61c1c8ad8519132218543c189bf0fea446a4dfc85503f2323a4c8c6af132125d62ed854312ea331c6928d09137e222a4bac5db0a8626444ba911b137f16cc3f681f919ce33841f18ce892eb333466783950c2a13fc4ba836c932333b40fc8cd684d309a403f8b330a311f9e89182308f07330c66e8ccf0eef15bc30986f71765108601c805f10c6013c3bb4269807201c403f86af047608cc1ad842110be04f41348bc917aa2f445e58bc307c2123c52c442180fa31740fc8c5684d300e4038814320160ca4431805d06a208c2131c6790ac901fe045826304d20b4c2108bcf1322058c1a5810100fe08b44b681e103d21e0c10987e7066a26fc5068cc703ea32724dfc233046e0d9c09e884b0c7a191c32489bf05a2159459f4bcf8d5e00e41ec86e70bb217742a183bf0b5a402c1028a1d166608dc11c8cc703e21ebc3f8836d071a0e441c38d08932310844c883b1077e0fd41fd83ff0bba31b46638c671a2a342468c86bd0b66140c24583e321ed2646210899116670ea48cb49bf8a9a2f1a4c8c039201608140388329046608dc11c8c6d179e331c68a85b303e21ebc3d887890f3e39a44df8c2b21aa3122210c039080a01f4636842118ae30741ec86e703ea177462883bf03ca01c4805823106520814107834d06922f12210c40518da00e41198237046a0d2c080822d12da07840f4821318ee212c7f4807113220ec41df811f0bb617748b384210c2a2cca63bcbc703ea2f2260ecc57072a30740fa8c5101de4212636c6af18fa0d2c4b68c7719ad30766368d311839328e06f899e978b08cc11b823900fa0f846418c57178a185c2d981f1051e1eb442785f10dee) (ReplayFast.packedGroup 6 0x3d5c6808f6c8a57151c0fe852b1ece3d8c707452b8b5e0fb447d85ef0d8215bc7a843ab869614ac1d581910d7a04c447d8f0903ca1d9c1138f55040a441246ec07b069607f42de8367199633240f2896d044e18c4108821511ba3fa400a895e91bb00a40f28d33036a08f412b8da111b92b8e2938d2891bb00a40f28d1481d3080c0fe8d8103fa14b46c8854706da1fd427c81fd010a18640748d391b0e3d8c6c4812307561af447d8f091b1d0eae1a5852b03220f441808d0f064a14ac1e88d1d032223740b040e983fa021469c80e9024604546c48d4f0a1632a2074c08503fa151c1b687f509f2186469c87f30f160d2c07483ab07be172c6c586bd0d822cfc6c482450a36330c212819513bb034404f40e98c32151c1b687f110263aaa042c2b90a5a07f4101808513ba01ec00180e90c5232f465d896d01ce2ade43c895e81d3151c1b6807b00061fb43fc87f509f229840168ae3068a0d44074818502422adc6778cf116b103a61a883450a8e0db403d80030fea13e43f6802d06b603a46778cf101ce2d660f2888281d323ec35e80e895c7151c1b6807b00061fb43fc87f509f2298457181211e7a2ade47d86c1156d2b8e2de896d01ce07940ca8f8500b503a63fc85af07da23ec3bd86c1091203a455bc7671a023dea4eec2b904aa260601680e703ca1ba64c0895e85fb16bc30785ca810b080c0fe80851b0107760908ce681d314ac1e884cc810b0ae40fe854706da1fd427c802d0a5a16f41a5811f04aa2cfc17e86bd0d6208fc47d8d8f1b222fbc30c85cb07562adc6c3862907e6040485b822d2196077410a86e9051e03a404289dc956f151c1b687f110263c0420548fb8b5e18342e542b98a5a247c47d82b90a430d2c61942b9986601ec2a381fd040216f41b3856305723bd41b687f50eda13e40fe82010c3214840918115156e18a41188b5903b216ac6f68eed1c8a1cdc6544ab79bea3d8c78c452195be18a477542b98402461c2de83670ac601ec100854706da1fd427c876d1dca1fb47f3877d0c320ae409181150a421b042e585af075a37f2290cdf7194a329c72790771e4614840798193026205140a5886300b6089c1cf8205220a3c5215ccabf156e3da40ca8ad30e621cdc57182b915c13b962de8f210c623c7c30c823116b216bc0ec8ee50b9523ee29688fb123d3b9639585aa91f708040fe82031dca07f4100807b0b7a0d9c2b1834b023e151c47d8ef5023e2afc30c8adf081a3baa7b4c5bd1f0a2b7c30c8f689f0b10343184f698c1a3cba7b1c6c1075a172a784c3f31f513c0607384fd032924ae12a892a8a53009c2944d97847a08fc17e4c7d877a0ed42094c6d81d6048421b8c7d19cd24ae6368f768a530484294452d8b7a0d9c1aa852d071a346410082030a8e0e54001853301e606545328d971256047c08a81311bea3c646598e4c9dbb00fc7f74e6983ca2c52698c68f0d221d82296c52d07523462296ce691a6214b2755c40b1ce713f42194e698b7a0d9c296820300f6000c0798d969b4319242af4d9783ca0d54113802912be005400381b51cde08f434085330abe2994324832913753496098806a8a5b34940fe82031b0e151c313860b06b644743fa87ed0fe213e44098d810a5a36242568d8e8a5b14b4694c0f3125534567378d149a4b34946948d31840207f403d8eea9a5b009c0738ccb1992410472d4d29923e34961aa896c9a3b065406181909a3318bc68c491f840245e2256c5af0f0e12b448f4d1b84da044268cc535082d34567f48882882b0eec1d984149a27131c3bac4350ee9266e360899a9a1f127408e84cc9a13009c8444beb82362faa681c50323351246246849099db151c676488b8a8e222a676c60d072246aa674cf5b1956396a673c527086e132a670c31b05da210266ec3650336009266bc23d0165333e68e8d1b14d133360e9857890771274088444f889e440215dc6fb10761452127c24f0575331e0778437090d330e09184ca99730a9c1474cb78c7a192c347843f090532ce2468f089963123c846425184a202c2655c3e90c7105260a48d1d1a36212a419cca310664392654c4bf105e328e2468c9d884e12d264bc6950d2213d23e8c48f0fa2213a2d3c56f0b4d323e1ef90aa945b1d0c5164c898cfa132a641c07f19031a3c2424c7da2fe02c263bc085004931c62d7919098db007c8844c678b5e0f943bd4c6586421c3262ec4bf084e12ee25d87f298af1adc1674c159dde3bcc72283df182915060cd854098a329a40294c49897e376a621c23d048206ea615c47708e2131a614c02701be021405741df83ce077c1474c1d8232043a60ac5af0c7130163fc89d0980315bc5c04bfba2b62e02129c02903ce094a022c3fb00892fde1c88d0c97e3095417f4beb893a133a129c25303692f96213907e97bf127483d4bd79dd641447a74bd580be00e4014891497a70ef41d884cf08d2133203ac21300ea0c7c11641af836606ba4e3c00b138d2f4674b8f5b1c0e3e0c7ac4bcf83f207fc7754233825e08cc0954155808205525e6cf191f063c6a5e5cc9f179307d46644bc79e4207d47b04bc58a9a39325dfc54d1e3d2cfe1a5830487170ed41e385dc808b1a4c34a80450715275677785051de926fe1d0899f81e625d242bc8571e0207e477941478426051c0374975856a016a3ccc4bf0f32)) (q (ReplayFast.packedGroup 6 0x3cc29883a914da121c68c80950f2a2ce234bcf1d03ea3d722d5c34b0912387c2d581e512da1d9c1138e0d0c1618a470e82051c560f9c01a856f0b6625e22d5c34b09120d9c2b18dfb207a15343fa87f30eda400c7848e270b5640b408a8dd9091a12d425c83a91a322d1c3988e2c8b571094079853107520eac2438b150c161a5c0ec85aa9e1325947848e1d1c56355601a906a83930d2c49184891a8a3aac01481e512da182c5718dc7097e109c65187f30fe235543c588130102373464782b91b7d020608a81c90282453404049dd83ca001c039895f048a27724c0cd1d1d95248e24490411246260403d807914763b2a822cea903f23a724c0c9232082122403d81e5130209545a68d2d800607e47ae49239246410424480791e6d248e24489231a5a07d40ff8f3a9a5b12247788efe9247410403d811f0696436c1a5811f01ce06340988f8909fa009c2448f1d1a5a40f43f687f31fce400c8158fbd091a12d487e8425124534b61a5811f01ce063478e81f51a59410624490411ace01f46df8a3b1d5541062448eab130209548134eab89123aaa816c3a9157d409e6ce81f91b192f0628e8bc0994712fc3f990030f16109c3cc8083194604c48a78098a04707fc001501f807e0e7c8d14ffd8c5a1e92182c12306961b9c182880522ce04027f0ca6900b53f5e0ff8ef49f9f3f3c0fc81ff1cf92a9603d80791bc1091e1238aa49b0336040fc81ff1ad937be6f781f903fe37b27e7ce9103ea39fa7c8c2771f213eb603d80791d953ea603e8d668f4b0ea43d24f978c5a0eaa7c8c27504393e36145821c9f13047c1a581949ef71e5c06a4f698d8625427b2c1331aa53d8e1e384ce956f039c55b90d6857b34cc81282bc9eaf1b9c402876f071616dc21e85649eab044c0564d819ade33560fa8d80995f33540fa8cae9cbb332c0fa8ca09c9f39740fa8e4e9ea73d940fa8f249e2f3d4c0fa8f169cc339840fa8e529ea33a140fa8e969e7f3a642858f3d9d4207d47474e999d3207d47434f37a2f63a2a780c6e707b2177a772cf1903ea3d62755cd7b1c1f07d46c64e0187da123c09c90f2947707945a644899c02122410181fd1c1e1abc20c820518663cf43b385470b5e1834799836d07ca15bc51d87f49c1f1224042820303fa3a4403c8d80980b30143f64e018912080c0fe800300fa12240428e9099db09041158231063a405c8914ce980f635a260ac07d1829335e1908604982b01ec6ad4beb842233a24c8c24319ad23ee1d4841289f30d044dd44ad869a08c2244cbeb132242041d48991005207941208beb210a42040fe8085091233b40fe8beb0d5e26440f29083010a42048428029048212242a3836d0fda03d4072847108ee00e41ad85f100ba0ec41de807d182a2f4408e84c8891300e4357835b1d2e316c74f85470c1a44741f085af0fea1fb43f884f90ef6204c47d84ad09121af474c80e5185603d41d8805c848308f412081b499db01f4665499197d61abc0fe82011de616bc6768419040a151c306836d0fea215470089911dd1380620c8213041e322c646839f14d225d2676c20103fa021473e807d1dd52fae0fe80850a8e0db43f687f919da2fac700807903fa151c1b687ed0ff233b45f5876703ca2fb45f78d8507523fbc02d8033007a27445348d8f068218a41184e018ece07940148e951ab2316462d803513a23a7c31490b70456084410a87ad1105368603c8d6c9b2318bc8984b4d87522d32694c9bb1a3b0ea47f74beb97d601e448f4beb83fa2faa677c3a91e5933b667681fd0f2533b60fe8085199333246ac479380f21e4a674c215051d332603d8e96997b01ec6ab4beb810a080473e4bdf8a3a105a4a0c94117be429c5f54cb9847a32e260acf5f0b5e33a2307c34d045114863f7906c82170d341164085810a00e483c80850072042c0378143083241540a386af0b7a08040fe8c8b0c1e148411383550c61183e0ec8863196a33b464d410b810a405408580850d5e08040fe8521197a076415a8cc88217183c04286af19de083c01c8147044218bc42f803906b608040fe8cbd186632346458eeb0b5e44747f483e10fda014c3bd8c150016122409e810a99df08048c34cdb822a063266cccdb19b2212a52eccab101d26461f28a5c8c1f33bc042860f0fa30ea4840460f99de021420c820521a61abc42f835b040207f465e8eef1c8a16bc30783e90fa2264268ac813197533be38880850b7a08040fe86af01e626fc31890850a42076465e8cc999da3ba2661c8cd197532f610081fd1de514862908230997714142054ca987d61dea295c3e90a55329e3ca81ba8a5b1fcc3c5809e810b02141c68ca71e7e02141c68e69194e02141c881fd040214b47798ef51dd2247c1f6896507ee3bb42958eee994f02141c8839503fa08041c68eeb1dba3d3a5acc681210d25a6247901f20ed237601f83888a571b042d7835b0a02122c8c8909d10920da417e43ab8a6225a215cc1e501d30ea458a4085810a0ae429681fd040603a41d580ff0a8e18641b687f50fda13e43fc807b000638047b18f371e123cf43b38d011e650eae07481fd010a0ae4296834b0a8e0db43fa87ed09f221543fc88dd0756048c29543ab8a5a0ae404280e911ba151c1b687ed0ff21df43fa885509f20d2c0fe83ab0a5707943b3896d044e182c31482050a56) (ReplayFast.packedGroup 6 0xf6424b80ad0a2e33cc0298457001e13c41e685b90e111d6e1d0825b9ea2138c3e7825a89c7185430e8ee289271b7489581030e1e1d7c23a875a87f704947ab41e3877640bc0df86790aca192429e8c77051d03260e6917f0bb102b637383d9007203942388c2b19e6467a036c3bd00da0442027c0450912013c05681e507f502b6027804509121abc1158227015a18c41a6807d1a5902b63578e9d03f225d4754404f807201bc098900b07fe0efc1d883db08aa01140f181e5009e01442498a6f133e2f3c001810b015a032429b8bc71dca143c4f08f81084a20242ef86bd1412340c24084e3105120262a184af06da12043f684e38882202427149e19eb607d478d499f80fa124e22a81e300a2013c0f081e903ca076401c900b07fe0efc1ed806f20aa011435784931f9e042c056860b04b5078e01c900b07fe0eec037905508aa0114357822b044e18ac18f9083133e29bc842802917aa030c158912308e2078c67989e1051e01f46178ccf1f06345a537c3bf00fa2f3c3b28003179a3c04373854317a60db408e87ed1fce1da63b481f51c9a26dc78d499fa0aa11541159083007201bc113831f0c56182c80583ff07760f6c02286af04b642140148bd501860ac4891847103c633cc4f0828f0f6234a44c0cc6f184244f4643425b9ea234547478e7d1d1a3a0c5e18e8883c7456c0f140c9824a1b9c5e940ad877a02b411681bf010e0bb460e40ad845a40bc0df831f05f2096c0ad80c90159042e315810a902f1854423469780fa315222ac0450d5e420434b899f162a076450c8a6f0442115440b8bcb0c2a2d245c0856f1931115601c86af008a420434b814706ce2c540f481e114de088410f80f300aa002c4cf8a1910be1fac4a58981167213f429385330e1a2e5422a80cf196e218a22acbd103f2117c22a8b9115fa185430e8f2e95fb2bf45b38b8716962e241858c3c97231d947728f1f178e3c4c213856f0c262e425e8cef51bda3bac779913d1dd92e560fa903d0fe61fc48018813172a102c3c3861d1ed92e563b28ee51eb6109c8074a6f86ce011434b8b1503c207a40ec899f0072252c0a3908109121abc02f900b00de0ec41dd83bf0262050c09e8a6f009626041b386450cae205c5e585650c2a2d246458cad187e07e42ef8c910dce32943cc8c24969307d42a691ab198929be48a90cf0c92192c0ce8b949303050c4c0828f00fe149c64046978d5e01148408c0d0d2e076415a8a190442300403e80452102303410782130d2e0ad410f86af03b228641108c0117962f4478f8ca11e2629a42b78b4902e229ba5e8c6af008a4204606869703b20ad450c8221180200e44468765179e000c5e581e903ea40f47af8ccb1e9e1fb426a856f1fce2f44560811d0ed130067a88c831d1a3a0c30a8c008d2f3034109820f2102011434b805b06ce01f46ad46e58d261b926adcbcb1ab51a5e02d8c0d0426083c84080450d2d12b631584ac8d2f0d9c34b8d5b94d21a4c31e86490d1e159485a4c2d985e30b45344d2998d631a45344c5f98f631e45344c0d8072402c1ff83bf00de415484080450d5e223462f8c0d03b207a40f0849300fa0d9c5e7876500062f34780876f0dce040c8b3822505fe00dc19282d0892704c47e78f5119063a0c62a8c531d1a376c2b784930c2a38c442387990a863c0474c4c8383ea153474f8e950c2a46aa606cc5f0072223480583ff077a0ec41ed806f21020114357805b00ae030c005822b044e182c315831f1492056c1698c0d01ee343c641876500fa34546ed4c83990601f45e6cbcd03ea2f42687c6e71a1d320e7a88d151d1a3a3c89e8c829a2b40f40fa87f11d42345474d4c839d0e38c473f86e719c611b46874c5fa10230ce022848907f525d61a686308f5b38340fa8dfa8d2f1eb40fa8c5287f71a5c03e8f36808b0e341fd84190426083c1fa919721021abc619804512ea1b948b04c33872230ca1fdcc5f0426083c1c6908100721abc1fd8a6c98bf0e34840905514d90fee02283fb12ea0e1c372c64d14d11b4e36986e498673c5c10081fd1dd11a5e8ba8696981b14dc236811d19c60bb408744a58a1a1292602c50f1f752dbe3239062843330cc10c4b47979e000a59cc21f0326320c89c4b0f822204b2536c395072228a678981f51e9d2606425807f196d248e62f81f918b521465868b871702163458748279ab607e46ac45ab807e3dfa0e4d093021d02062448081039201ec03c85ab104e0ae48224827891234b22d5c48904333bc479d81f51dfd072624490270103248c2448081039201ec03c8ecb18f6379c63c85ab1da612fc3f687f9043207943b38ec1006a274476f8629216e08ac5f5803b130116ae2448ecb07a208640f287671d8200d44c083a9000e3fac2a18edf0b4b30141b6421989123cda0e4c4890102359c03e8dbf1d5630346058d8d03920d041a48d2883931d9c6da81e50462089c305862f0c5208145148dd30b660f942b785ef109e21443f7882706da16942a183a92169020649184890696072403d85ab15c608640f282b900523ef425f842719461fcc73a878b200604540408fc3091639cc25a42198b560d2c24483670ac61a5c536836b0fea1db4079853107520eac0ca8b151a32182c08a81d91672394c73d854d16de08645a34b3999463d4a536c3670ac610942138f250a9a))) (q (q (ReplayFast.packedGroup 6 0xe9c2a545078a0e18e4100917503fa01f473e463980560e9484445ed80fa3a0a2d3c3930b4d152e53480548a0f0114279c20103fa3b9a272c3a91fc1138e42785ec89ab01f474044bd897a07fc0fc8ee6897b3bdc0fa8f30892701f474944918ade28d222ac39507223c4a1d7c7ef06d909061ca8bf684370e541c88fb2829315bc2a6881681930d941d983c50bba098c2ed40b180520902056c79b106e1392027d081210a11c423b81e507b20ef44f28c2b0f8a1b9c3d080730ba2013c3f3406d84b2016a027c039042601bc18f822e808b00e40228489009e106450682130162050c0a4806d234e09a40aa8caf10c501b60a4804f0162434c50681310832083c022848900da03240f280ad186a34bc3cc8c4e819301b40a480b1009e1064109820f008a12240648155195e3fa2058c04f007234740228489009e05240588155195e078e1d48d08816301b40278045091200e40a48d1d141a04c43d68f371ea63e0c3cc8e6121fe02c20a4c04f01fb0fd459940b19e5607d47b5406d809e0ea467a404f808a122401c804f00da02c48d3821902aa32bc08f89e8816301b4027804501e6421405880c9891208643d68f530696138c6518e608163013c079908500da2b8c10c40ad8072051c842802904823fa2036c039009e051c42f845506ce1abc03687b301ce469c13481e903c2286405680b10696047c2498d97031a27a438681491a4e343469586f70ade2baa058c0ad00da013c07381e2815b01b43d9804f04d207840f48039234e039c0498005008a1abc056834b023e3e242718d97031a27a427e80b119b207d465a40b18d0a0d6c3c388110fde0db41b5903d0a8a152c6468c411936124483840ad80da1ecc1b38455009e09a40f081e90d5e217c3f58039234e039c0a3804506b631b405880c9075e215c0568615207a0db427985431916323410d902f01f90ebe09e8113031907c630e8cba819309a40f081e901ce009c01c814710be1abc315853308ae34c4819884b08de2642058c26903d200e48d380e706aa087c112900b00de40bc0df80c902f6040c7ed80b080db00e4027814710be115402283670d5e26fc07987eb210a01b40f1834b15c6124c2718ee50eca27845e38ca30a022e5472641e3a10a2d1a036c04f01e64214357885f137e1fac22a8039028e01141b3806d06962b8c24984e303e213540f181f51ece328c73141f18d5e0d9c22a804f10be00e40a380f3210a01b41a5849315c626fc02287eb06b607c430a83af1bda37fc6fc8df704b632ea1d7c1f51c1638147088e090a0228fa0f8c7eb06b607c425f86151c9e40f45e88f231e5216cc52e8cba83e30d6c3f687f1102618543c384fd032604c40f881f50b661dec1d78e510f323c8a1d7c48b19763ca20f8c4bd0f322182036c04f01e642143578def10ae013c07990850d5e217c4df87eb008a0d6c0f8813d00da115c0c68193022e13f45ca8bd10f0e07e42d988111dfa134477d41f1809e03cc84286af10be26fc3f584550072051c022835b075e02b41b6836b0a86109430a903d09e612f44ea8eef091e102c40c87a317a2226c29381f121f513ce0fc85b301fe391c77e8639101e32ea0f8c52707b207c481790a5127a05ec26440ad86b61fb43f888130c2a1e1c05689d503f216cc7238cab1df902b60fa81ff1e7232ec05644d59bfa38bc26a8e2880db00e409e806f00e2051c111821f037e1f2c420800b00d9138e09e8cda89ab40f430e8cc2892718ac24944bd9cbe39147328a591cb10ebe3158355075d115e079853314c907c631580f3137e217c01c83510446402c03781f10286060c0bd877913ca1204229864309e50fee2938ba0875f14cc0ca9033025a12f4237909484b718dc40741e39e4e328c72a40ad9fae2982027c1e3210a02b40278213041e01142448c5f00fa34846918a6883c702b4619415599a607d4656415198f231ec14740ad809e084c10784550d5e096c0a89085005207948418241015a055425683a108ee1b942388a6900fa30b468b8d271a1a34ac213856f0a1e2e3a056c151009e42141098455015a05560a881e500520904027908504b6084c1078a6900fa000c0fc8cca82a3096c0278213041e1154022836700721abc02f83a102a2009c077908303d2088410f815509c61d7c5e581e300e204c403f83af1cba141a1d7cee506ce1fac4f084930a063e0429b84250902202415b85d882ab07a407780270072017c1ec843707f625044c880c903c6309c03884d502b5054612d8045007205543af87651dca2f341ff8071026205443cc87b082ab1d6c22a83a104b6013c10980450d5e1d7c5e58765056a0ebc1ff8155092e145c22b893310c50ebe1ad87eb13c21da43ce879f0fe20db45eb8bbf178a16cc24783ae856b1b9c1ec82b48f63396c0fa8e4c8ebf01f412d475b84b6138e03e8b4689ab03bc01384970a2e10dc499899110c50ad667184691a1d096e12d804f03ca420c0148241210a084c1078455008a1abc15a84ad1a5202b453489810f610ad60f2802904824214109820f124629a212dc04f0426115402283670d5e3f3c7a884e303b207a415a8221043e320c6298c5509aa124c12d44e39ea23f3c027821308aa011435784ad2106138c3ad84571d323cfc1d087cf081620443f7903d1891115e01c83ff00e2055425686af00be) (ReplayFast.packedGroup 6 0x18ac895480b860631a2353c0611ef10ae6621913a81d300e440b80030752212c7be83f710963df440b8003103214c435383d11f160f3c7ba87b3082e18a431782b901d245840408f9301fe158c497880b0dee14045cc864f0e0d212e40b80030d4e0f3c427481990323672353c81700061a9c79687b28d4f367440b80030d4e3df442590de8d4f205c0018feb0d4e312c427c8371ee91a9e40b80031b3a1a9c425c53110311a9e1bd8f93102e000c26984170c5e03fc37b856f106e3dd470983d522b63e2c2808ad517361a9c09748378722020240cc0791d51205e01c9116902b0e84446480b8a9a3bfc1c887671ef920261ae8c668dff0ff437f47b38f66000c01c807b1b350dde70a837707622c9a3d9c7b30072366a3d9c7b300f23a9a3f3c7ed0ff2200a3afc02f0ebd1d6e1e7875a8f671ecc7b985310746105c3168f8f04020ae477e47d18c5a02023e7c5f914391ece0428f971f1d1ec6015904a8f5f002c675460d81ce047c0c645ef9a0225c4306856f0b5e0f942f7477f8efe44123d6c5fb06561c223d3c00b0026015a3d1c31d0652064a3cfc799176e1e763cc879c8f371e7c5db87990f351e7e38d87230e2a2d823cec72f17791e6639a871f0f311e6e38d871316b91e663958bba8ed31c4c38e8b548ebf0e8c21d89ae8eb70e8c70c473ba05604840cb89fd19cd1b9608185d68d5f01846724387807e0e1c7c380568d2f0fc489a46858dba446229fc1cf0a7e15da126c297012a093231cc55b1c2517f62fe8aa105ae2a8a2fec2e105b62aa22f8c5f10bfa2d4c3918ba48bfb1c8439c8b628be31cd4399871b16ad17b60168255037913ae35482c089cf13ac27383cc8a4b0f6436d911889cb0e6c76e448f860600bc21d848e89c701ec01c84d4832f0484075819689a3009c26844d597da02c40fa8be689a308f412180e71ea912ae0139000892716d41ec90ae891f039c4c84419843a089a181c03900f601f45f042fd871e02020f1c12503c5096e13e8281047e090c0849093095502c60f280b083c71b9c181414395760b74554413d9f82140c7e341338f4e0922070c6c306621cea056ca1922b615a40dc408b89a22044647405f8c56149436d83d90f5e427c2eb404f826626dc24780ac808b1b0417e40398116017c84083a70072013c0f1403984b6013c02f804500721abc68e8fa2809f017c84280f300be422c027804518c6106409e404f80be4214079804e8117405402f404f80be42041d3804f00be420402284d507423ab2027c05f21020e9c027405d9e6a3c02027c08b008a03841ae808b00be0114249804f00fa17c4759404f808a135475a80451d26022c02f9081071a421401c80f501ca185402e804f02863ac226ac07d0115124e022808b00fa03f60fe8e928117017c84083a70116017c02284930ece3d0407e81fd1f35124e02f9081008a0e847cc408b8116096e845805e8117022c12d84198fa2017a12dc05f008a33e42f88f9e8117017c84083a706ba017c0f29085008a00e468e80f501ca33e47a1856f00ba07f40fc8fa10006013c2568f9d1f4a122c309907109c5017e045805f00560e9c2fe405f84b6017c34b825b00be07d403e8c5a84b7022c12d805f0c9218f41fa83a51c26465c2b0425b9cba017a0a3c3a7146104f603e8cfa8117017c0228cc103ea325202fc04500721abc02f808b028e04f468241e3808a1abc03e8eb6828f078c31c81e30072096c0a3821284b7022c357825b1e3e01f4746425b81161abc12d826983ea3a7a12dc07d0d5e083e0fa8f5e83c71abc022808b1e1e07d47a5408b808a00e402f808b027a32fc0fa8c92827b0d7c015891481c301f4630408b811604f40138039028e039c4a5826913d2218c8a59047043e038422e8192827b022c01c813d074e22320a1c25b191d04f604581e3008a04f40a181f509a9050e0fa8f06827b3a4c03e8f42811700e40458147027a10641078a0d0286218c272413d8072022c0a38213027a01144df84931e0904f60458039028e084c022813d1c0607d46f8413d8ade0d74357808b10be26fc3f58039028e084c02285ed0c2a0e4c3428ee70b661d6c42f80451e161b946588f111c9204f422b46858072051c10980450d0a1d6e102914b188e12f2342c85f008a07d47a386850dca115c7a646e58dee32ec40585f28d0b0114098813d03ea12f472b8ae3091e226c7a2879f102a323a2f6c0450a973c1c283c1f51e85084e01583a70aa9022e022808b0c720fd4283821316663c32249c1f51e81084e045863907ea141c02283a9232e454a0a7c62d0461022e02284930116053c10990e90bd9084e02284d4829f3c1c8748f128117124c02280390d0a084c805806f076201f4740802b074e0f54867805706ea053c192831f22ce022c7e74213808a00e4107821300fa152c7404685892601147838e850ade1b9402286851e0d124e0fa84930eb6011403e8e9521d23a4a3adc0451e8643a47a7449383ea011401c86af06f615bc3ad8393092601bc03e8e9300560e9c1ea90cf00ae053c50c81291581124e0fa80450072083c109854b09251d6e2b781f5008a1d6c7a186e51ea11d6e0fa80450072083c109854b1e851b9601c900b076201bc874802b0d5e0e9c1ea8375219e01541b9915b029e0c7c236812915aa05dc55c46858072083c109854b8056)) (q (ReplayFast.packedGroup 6 0x1192482c31905060a2c155823d1376015c07782ab001a0bd417b85d90b42188c18c83a104be19042b986f2918f0ecc1e285de8633003417b82250bb10aee35184dd06320aea24fc0f7093d20f641e8514918b231446380248de724143798ae0920b2414544857f151524162c6859915b90c5e2f48316917319843338af0909b1ca438b8af288cb22e44264385870a119246aca7d00ce2a7245cc8b90b3641ba45ccae10b462a22428c57711b121364fe8abe8faf2b5c5698599150d0b2616487d6876b0c740e88cb882ff05fc1da483b8e3a2bd23ddcad715b21c4c56d46b7917a070c45d463180720ed20ccc199037118261d983c3099116863ac879489c30edc7b140db89c2036a12ccac90e262b12043c1e514b90036155823d04b2003434786770f2a11ec12e8905068e405c3ac81df0c1216845618a85118e16240438ac08b43168446b8a8d010e163c57345a18b42161c45d80871515182646a88c50b4222e20e4c1c910a22c342c585a3163912563048630876b0c7c0ab4385870a162c2d18a8a870b2a142c68ac0801b003434082ab09290b7e21186bb0cb1029e1af80478ba2157a006c04704b21adc16f83b5001a462c00387bb014e028c0dc81990f922b9441d847711b214fc2b483f908c20e1241dcad3155e1c743548a8915322b2c151858d0cc21a6456e88670ad221fc2f183168f931a441908cb88f7709641da80070f761f247f747bb8556097431e823d1492405c0cc87ba8f930aac12e863d04b20ed44e3800d008e34cc0cc8cb9068a0e8429f8109133e2b72223c2a303b6111c34c47b986c215da35bc2df076a088c35381070d022414304c6090b3e4442304ca8d0b0a2a2a16fc3b505be088c35381070d02241430446a7863a1a4c0e98cb88c130b7c11183b5055608f43048631951e2bb42c48ae88c131a4c5f58a1c839321445868bb10b1e2c820abc1c902ad0b7e155800d05be2b84340849581de0972232cac5151e163c57442df876a003412c8047047a06143d089050c7a1a045a28b2d175e00a400381b91fde34740cc81eb05be11dc80b80031d2212545cb400d801a0ed60f28258859321343dc8b830b222e02006c5432316242400642bf8a860ed416441ef80f21f22037d1591d69003612c806f001a00b43dd406f94c211dc12c8543037206644e38a6114b207bc0238a651492448c1438321063a33b403780a3021304bc41d812680df150c003806f138e33740dc838d231608f408482bf0d4e322430442bf871a15a4232862309ea28343d980811f563d1c15f8e6c8c131a9c4f289bf136613241ec860907a218c215fc2bf0d6d1a9e53786a703f21bbc31687931d2e01ec4134a6f982a000c316808101d207f47984a6594c20e342a18047047a405c349863d020e241431587550d4e337c24480e894c3150c12c8a5d800e3fba52cc259068a150c15580eb04ba18f465c8a4d833234ca4feca850b322b1246cc597216907be0f788d90b3222e24cfcae10b1a2a222cbc99f0b02166c2cb8b1e933f267c2c5858f1635267e58b85a317551f5e3eb899f175216745d5499f8b16161c5d647d796fa2de42c28b7a8f73164c2cb8bb084b303bc12c46f395d2160c54746b7955a2ac438e8ab48d4f1a9c16f8a830b322ac2353ca910b322bc20e4c1c90211021e0e78086876b16642c88924859324a452b85951479011e155831b008e1f5c82141078d4e3f645d6899f1755021e0ea87b8808f0c6c155823d0596191c4dd8a4d05920aac18d82cb16de0ed44fe8087203a041c31f825d014e011c11e864703be1adc327903b22461bcc3dc81d707762964302857294b3189c8ad80b6949b0aac18d82cb16de18fc12e823d0c8e077c35b864f10821bcc16481d1044602dc3dc835f076628fe2ee855e93fb1f5c482408785560c6c165901d0c7e021c12e488798ea01e460443b581d627f2043c887077a0f0c1da8086941b283451f8acf09c22b6a51fc4dd09b62b42506ca7b14f2136453f49fd85560c6c12e87d78c7e0b2a3ddc2ab04ba1a0469946f383321bca3dcc0a723390b0618487ba84170c3c0f5820b05821f5c3dc49e981e629324f0c48b09fe27824a8c6c112a127861c789d5884e43623f1c0030fc600e403d8d928fc7000c2448393072a3dba3ddcfe50fc60cda359c6b30e0d103e310840e889f1eec1044145871e122203fc0f3162a07a40f0844f0296051403f8c8110c5113e58a80f3192e064c43c834500aa113c43149bf876e428a29ec4c305f21bba0cec53d033926de31f864f0acd267e2c48b1a9323081c57d8af70bca2be2353c6a713222c642bf8b1c932316642c68ba88d4f167c2c28591162d129e2538e8b0a9a3ad2253c5470a923a02043d01d0596021c25386a693030d7c82c906692eb0f5c1cc49718f2a121a19fc3a5067e384a4a0c3a31e5924f6041900892470ea434b489b80b6015c01e8a68867f00ac4d7842f0a6203cc3ad805b0f6212bc8d042ad855a46220c1c31f0306057a19dc3112069099619f826506751d163a287ac90c30b9c16f8b3090bf0ef41df86ba909f0b5c17282e116691e663cd8bb70f322d7a425c03f073600ac826805708b63e1c46e47b580560e6c01f80588f371bd43cd47698e3e1da2064c35f0191143628687b490330d74838424d8cde0932275c31309d51a5e1e88696902f) (ReplayFast.packedGroup 6 0x40645214561891632a221ec3a700ff147c03f4431878e10f4218452d807e205215ec0391a960af403d8e3a8a4300fc1d08fee8a2f091402644ef8722122215ec2bd1c7e07f471942bd8c5a438472082bd07ea0fbc6a58e39006a13bc7188639205e38dc47184f58a861692277c2bd07ea352c1f78e39006a0fc48708e410c5a41ac71b83a51c26155c8ad8e3d037e0a0472186dd03fe38d215ec2bd1c62465c8708e410c5a0f4c01c87f7074a352c71c8d551c6d0af68cb838d21c2390431683d3007218e43b381e51a9638dc71c822b0462340418e87fb0a420af203acf37040245da020d00b008208ac03a81de893b08d41858ff309390aee38b82ba89d71b1c89440b98cc2036c05c869889c30acc0b244cb982a000a255c661083620e224ec66905c60922247c24d11de099a1d5c67722a10306060800c81af02f420d8095088a1a6c06b42cd85e60b32164c6b312021772140c5e30e22184c37b890117122ecc2c5858f177205bc59142738aca40ba0a8c0b1093a0ea40a885e302aa193432b864504b602c42b2827305020594164428182aa44c213ec3a917bd054625581550756123c63f8c59101609fc13e82730502132c7f681fd02a1132e1d4880a891f00e4181807917fa30441d48fed17da07f4605425b84b61d7c1cbc25b091e2f240588c9e84b7138c01c825b072e0e9c7348bca872f0c0c405807917f9096e01c81550cae09fc1e7918d074a0e5c2098c7d082e15ec1ed83f109fa1e941d59131099613ac12d8c1f00f22f6212dc27d04fe087412d828102be13bc6088c0717c213845ee44ef8ca609f438784ef00f231ca277c15500f230ec63f8c5902722642275cc8500f2305a270c6f7009d132e13e8281047e090c298875f02be044409444958f361e7c5b24155895618b424a819f0402055224ac4ab0c5a12540588cac892b02c424a44ab816212762718bca892b07f46454465806a463a223cb05134e1c64395873117490f2611e824309550d0e0f289e8857326b44dc857f1361097e1c88ca2841f0ea4868420d8b1628f20d9c3f30eb5060e277832d019a1c2c328845282ff0c5405d84588123155c4c0404b8c5a06fc7ff400d81e60032024c03d00ad00360068343009206cc15c818305ea0ba411e804b08b611c401c80570f4e05fc01e87c909ea28341a088871135012e00682b900960bd41078039001a0d0c02481b3033e0ae40c1804b047a02441d4847d0d2a097a048c2f505d20bdc05080910792125423282f505ee2a7c540820d088d11960f58ab308ca2a0a24acaad03d62a5a232c1c3088f1ca4223444f889e2a9469a444f954a01f46a0434380920aac077905c85171aec4ab418380920a2c0c142a387e2104a12fc34111350966270876e84171aa410541838096003417a8183041f1a9c11184948307003417a81831502083c23b8a94841f003417a804b0b462a72106c2f50382071454d8693068232e20c1c04b001a0bd417482f705a6060c5788ab1151e0c3c0f5903903861f6c3de820900c623540bf800b002641920c1c00d05ee0ba417a804b08da060c106847705a6096412f85a310ce2b1c55587d5207108360c1800d05ee0bd4025846d07920ba4024820f0d020b4c5488a83041a2a4c35281eb0fba1c4c303887d0bc617ac362822b151616f429d857503aa3e147f785608307003417b82f505d20b4c3e484610306070423b82a315222a0c53a830f03d640e403387db0f7a0822151c6870546168c1a143c9917219745664343955629dc55e8237061e07ac03380bf089d096612c85a3158d09662d1825885bf370c03e8d6a830713b40c142b980920a2e077916684bf0a8c23b86990cc219742d18b68841f0d34006420d95262a040f584ea809703bc02541ab86421c2a087c20f1e3d012e024847b001a0aac025905c809b290c213852c809706cc8b3868f047a226c1a1879480930124106802903ca11c42d04049809a012400682f501de012c155800d047a0d04043825f0c7a218c44d404b80961192026c6770d1e012400682ab047a1e541a180ef04be077c52e404988f6003417a847700920d2c1a6838d009a014448483a9007202040f787d71aba143c6d74049801a0d2c1c68049009a24241d48039010207bc6d3410d98aa01e45f440a18f263322048cab103d62a72024c00d021e0bd417482ab0092007c05085170356060c08680910c8634cc12f41838072060a0d5c49d09320242024c10f08c2003417b82f5021e11b415c81ab05160ecc024428b801a0bdc087846d05ea06ac15c84cf0786012634786490c7a0a2c34982ab01de11dc12f88dd009221420d5c10f03560c841e4823d10c60aac0778477120906ae006810f05be06aa1e4c00d021e0b7e33b847705ea08f41a0886308c906ae00682f705ea043c23684e105d20aac11e82df035603bc12f42b987720f220d5c64f06ca195401482b9035601241e4c3c9099d0b7e4d982de821f003417a82f709960834054842d08e2043c1e483c3093a02440248a5c821f003417a82f7099602a4238842d041a0ba42668969021e007c6994969812229740d5c3b30772012601480490355241652e825e87d704e4419431987d625a2026c00d009a0d0418c45a1800e015a18cc2f505ee176465c82250d1e1a4c379404d949a003417b85d905ea168418c8905009a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f06485872b12511eae525872b1361076e1b083650ae6076c527834194c6163449641db833e0d841b28573029223bc4eb8a4b125207141a089b90e620a6c38c8a2b03b6299c887845d08ee1eac47c8a13115a413c05f87c091df0524395834113621634485434182aa008c00b82230682075c471ca6912bd23764ce89d70e56276a46ac151099d22e603d8d708fb71f6c52d8a570e5626d2455c87d145628bc3938a269137237c46b872711b5221e1e1802102f22c3a43ec87d14b61ccc531487d8e5a1ca452b48519392276c39689d2907b258c392897a8fbf1f7c391873514cd20e638d89528fbf270438d89b88fb71f6c4de872713711f6e39a872f14c51f3e39a8a2a8f9b10143e6414982920d843ed87df0f9e00e41dd83a9232e20da3efc0390fbd209e007801700a91f7e0a4835f0fbd20562c287f78b1224a23efcdaf00f23ae23eec47711511f6e7628079007236e23ebc1cb0af51f3e0a487cd0f9d06ee33e81ba8f9b01ec3e647cf82923b3c03c87cd80720b7a370c017001e255234dca39123a167c51e424385ae0b6c4ac414982920d7c01c8daf067e01ec7d2414984861f34007801706c21a6c3e5803903b2079403d8dd71b7205246bf469b8f9a054400b887701020eec1e28623221621d406444cf878a0ecc34d4243867e090c71180851f960d847db80170072469c6e18f21006a41ac7e686230191090e19f80851f961f3c0a886e10d9e133c121812301fe39e41b083c30766005c29384c7084a1f5c49e80d103fe257c79047d787223eda370c33f1a560f0c1d9836512ae1b842938d1284870cfc7e58d2b07860ecc12144cf867e3f2c69583c30766045c121c24312ae1b8421a84ce84870f0c12147cf81260cfc0428fcb1f82109c3e787d7022a03fc0fc8f608faf0f141d9835f06c6232421f867f0cf6177a3e7c33f1f820d847db8e790f9e03fc1c885748f9f0cfc1b08fb70696097a3e6c00f002e4032171c6790abd02461eb80908287050c16a82e31565146e28d902884870f6436788ec811f090c04785a88967122c28084b283e30f7c0f847c58ae60fcc3c9c6c710b217fa224c7750891108e231842287cb0f944bc46eb8d5619c439e86ea854313147ed4133854219a40d081330fbd1d7604a87928eb30a4c50889110f891bc635886f08cbf19cc2af46359d2e07f4765441f929e1cac4a642ab83ce00a402d8ff5055606d2192c17301b10b0617a842884df1d4427042658eb205ba069c0bd04cd02a60698b8b0f9a2cec05488730fd22d3c5bb8737053e09bc132875d01fe2b241778b43060e0cda137c2e5171a09963d08ac881a72ddc5a78a7102ea2e2c3e68b3b015221cc3f48871209e1cdc14f833d04de0362054cb4f16ee1cdc14f912116d602a453881750d32197432f8b8d16fe0b045899167055206c4049917f05a6034c839826485830a7c34c865f16fe19745c686350c661a0c11e86870b3e16345c48b850d261f3c29d8b2b06122c1c19e80bd0fc22db43ea841f1fca0c9432c40a9969e0a7c5bb873722422dac8c580a9162616645bf82d3053e1a642cf86330cba16345c48b8d170a0bc43e78b4305822caa054cb4f053e1cdc8908b6b0152459c5bf865f0d311f365c58b77169e1cdc8948b4f16ee21cc3f48b8b05c21cdc0bb82648f931fa43e4448f817a123a192c6b1168504160828325059919b633682488f930c2419e47c586120cda3dec4af0bb1133624b84cc8f4f19d4270479f8d1a09c441190128f270a5c8c2417f8d1605fa3adc83d0d3105fe0e3817e8d8f17fc0e98604890f0f5c1b9447f8a7e15dc1b2802480bf1b6c1ec862b00be17741c585591e6a10b43e2433f8a620ea420b80f300b60cfc1128192867f0ea4079805b0a620cfc68c847e867f033419f86430c8214c41d4841702aa03cc02d807f0c52114c4979160867f0ea468c833e890b00ac4d7433f819a14c41d4841702aa03cc02d833f02de121c20f848500fe114a242c965140210fa23fc47f11561212218c69519010ef61de912c84b31b9c3b7843104b1195e5ce8b9f0e562d42107c3d1041d0e0e34a8693070518e65d28ba70e562d5a13cc27904ea057a2d2c3ef073e0e1a248c35f1aba195c1af8d5d06c2357c1c885a509220ecc1dd88fa8b4b18b4248c4910b4a150c0a7835f1aba008c0078225037218e22d2c543078a0ecc2ed4491878a0ecc2d285db06c2357c1b286231ad215cc24845a586be35741b687f110261fd43b683611abe35841ee86c70d8a182c20585a50c56188c6b58d690e521f32363c3611abe0f741b2836317c62f8432686791ad61964367861d1ac6142c20546c5878a0ecc2ee414f9ab2053c353c1f51aad1a6e2d085dc8c7315346ab4607801e005c02b414f8d4e150c1af8d5d0c72181c1b687f1102607940a78d610d3608c41b08d5f07ba182c31585d1081635ac39885a4829f1a9c1af83650046003c0da8681029e157a353c0231a6518e631c869b86be357432bc361106e357a31cc3c507662f8c5f088270b42177431183611abe0d9431c464d8d921b544ab46399ad215cc2b789b08c0f0d7c6ae83610722357a2d2c3611abe0f141d983650bba188c6b485730ade293a2d0c6d10dc6255a12ec67d04b915d6041848d084e12fc3f687f31fce1e2c80190e6896b109c1ad84b5105220b43bd87f10b5a) (q (ReplayFast.packedGroup 6 0xda448e858f146916862d089ee8af7076c2578475093a2a6431f816e893b277c522836913fd060e0a4873103b60d941b089811286060c1848a030d1a1274257879502de1ea450f89630cea288c11a829313ce071c1b489c908f6227405e912e893b052439c84bd13010cce05181490e620ccc4c08739128623c424e84bd897a0b0c50f44bd923224e42c18a22893b0c240a4873103b60d941b084af0f2a05bc3d48a1f12c619d451182350526279c34581c706d2272423d84bd11390cce051832f03b60d941b0847505ca0b0c463846b06661e543d484790af6172407482ff093a0da410d89ff0a3a226224ec93b11ce273c4ad88930d16071c14981a7017612722bdc9eb128a23cc51a896711420c2434581c7046a0a4c25ed0c501763fca199ca6501450b0e25784bc82cf11d44e940f791e60da44754077802e0eec03b832f1276053c47340a382921cac19780170776236c3ed896901ee23e405189930d6a1eb403b832f083e25a419386b520760b4408a814e814703dc0a48953065e1f6c39582d902ce24f40c382c306660a6c14984fb12e6028c8b38a3d118e08842e4841f03d63a72161c149112a08dc47c857b029225a44a9917109d2284c05f832f06c20d947ee87ab05860c2c3ed822109f607143b587e502d60cd22bdc953030e23e41978017077615ea44ac953030e23e44b4832f0fb6005c1dd85fb0af7107c03b814e82cf08dc19781490e56254c4b482c301ee23e418587db053a02ec0b3876b038217dc2fd87ab038e107a0e0c1c102921f6c1b283610af61eac0e381c5083e088427d42c382921f6c1b283610d161a343d58a130bee15ec27482830e19059e0a4872b01ee23e40b3829d05b20c2c44a40f7829225a44a9832f0fb61cac1b0832d02fa259450684ed030642fc2fd899314261eac502841f165208dc16c81c7153622b414e80bd0ed61f6416180f714e2056254dc149065e1f6c4a9896909da0cb40618a7102bd2a661969198952f0da450f4a9594720da44f94a93930227044de871713512a4654189c10e4226d239cca9114b61ce45174a918e5e1cc45134a898cfa1f02429ca8910a525a64b4872b0e3e29aa547c36506be30da546c5991481197e653836506be197a541ca830e721c8c51944c386ca0d7c011800f0cbe06e2226c14909860bec33e844d15111f3e54687cf144d2a3639c873714ad2a2e2bf8a2295132a24519871f14552a2639b872514cd2a1e48c873712512a1648c872512612a0e52f8725144d2a06392899894ff11d453ec479104d29ee50f8737147929e62cc890a94ef1e5453ac023001e1fdc0de4a65801e005c82b41db94ca07940ed836506be008c00781b9186e06d2538c017077601c480585fb221d29be1b2835f0ce6159a532c1db14c30d7c279414f82d6019c0a74a5d94ae297c3898a5a94b31c7452b4a4d8e5a233a0ddc023001e19e40dd42f785ee4012279c4f322a92876007801700a5046e18e8cd68233046408d835722ae0c6c11948df91be236c39488ce941b13b444c493986ca0d8449c4a0180f63e824fec6790d35279633984e0937f186430e8fa0935f24b44ed859b1481269e51c85c914b51a6e15f869a8d8b0d941b08277055e15dc362499f933e269c5198713145d269e38e872914d5267e5318a670e2e28aa2fcc36506c217e450a49918342068c4b34981930229ac3928a2e93031cc438c8a3292a7254c5318737145d25e623489f292d3299c38c8a6292cb05244a9872b0e32443c5334955829226f44dc87130e52270488789a892a71cac3988a2a927b22b43958890927317dc2b9492f86ca0d844d887a9121524461b28361146a1ea448e4905802e1f2a40aca4b0b2228d2318c8150c62295a3e0c6910d56255a3b9c9b90bb715fc4d6420d8bb608344e545db8b021dca2d0c9c30b0227aa20fc41f1271076e2ed81da89f71f0449641db89f6076c2e8836106ca16842b98905029212bc11287aa920b293c0a4800f002e248425e8a4b0b461ca44e78a230bc311dc02944bd86ca0d7c011800f0bc219cc2b241db83b60d7c48281e5097924161af8023001e06e425e45db89f618b42d085da91f7003c00b85810afe160c487892911df11ec02947738afe275a2edc03911a913ee0a883c50766176c1e283b3029216842ee80c911de076c1b185a909f61dca477c36106ca15cc1af8cf71a0e15bc3098a468ee703243b987f78046003c3ca84af03691dce1e283b3029216842ee86b106c20d942b988ef0fbe23ec3b9858514cd1dce1af871b0fee264c10f8773129923ee525871b14a51fde38d87f691df05242d083c507661774358836106ca15cc1af8a57148e297c4c7871f136a1dcc4a4821f0c611dce0f585eb1e951b1652b8a470c63163449245a186c2076c0a883bb078a188c88585a10c6213ec3c9463187660f1481045a18c461b1227dc3c507660d9400e83bb13561aac3b941db82920f141af83bb03b613ec6838623221513ee1af836119ee1a44347828d0d260f0c1dd80210ade292c52987130e3e1bdc52789b119fa0d2c17682f90c6213ea0edc1db0b4123561af836111aa15bc7cc807b1b4523561af8fa3117301ec6d647ab8f56293a2d0c8d506be18b401c85a111723c1a2d0c35f03ea360c03d8f4283b723540aa85a10c46008c00781e50bc2005c0ed838d1fdd) (ReplayFast.packedGroup 6 0x3c00b88ee82cf059c05f82230586076c00b83bb118e05d6805808082cf02fc0078017071a089402b40bf814602fc0ba89a902de22440db817302cd05d605f80a301af11ac4d0817503b502fe05189b90292031402c89c1036e256433487db05321ca44d480bf113225f416e81c101ae23720e1c13905790706206845d0a6e2694254847708d222444d0809510de449440e87c6817f028c0a489b90e5226a40db8959053219a411a80591382134c27484ed134a239405f81c312fa1a9416e81c11122071446e8265088608da132c0a313720a6441088e910de08de23489a0838b028c4dc82350532070c4be80bf0d0e052411b88250fa607142c5892e846f02fc0ed83912025070e05f80a313721a1c0a487db00b227041b283630d6a412475287ad0bee107c3d58315038e09c4411857f088626b433f89a08383028c02c89c1029226e439489a909d2269427688e5017e134c0db895905321a1c3ed823508da26842218821104a12ac3e989390ada1eaa0dbc795014605243ed8059138206dc34089390ee61eaa0dbc691047a255c3ed89b912721eac3b9835f020606c42c684fa81af24e40db40c5818a1e5405180c501ae05bc0b1816682df0b0c4d681db08e626841b4847b1339059e4ac82c3135a076c448816713420da44ce8463134a15342474167858626b433a846f02de26742cd890a81af059c06b418b94be1cb4519416794ee031206bc34b078a0ecc06b85dd0431035e06282c30696008c112800f053503160a480d70e5203140b3818b113a0614467418b8312062c44440d9801e005c06c4167818a05240b388ab0312226a0b3c017018a0344099c00f01b3089402940c58292035c394805901460d941af87db138226a40628955153217dc311863f0f56157c2ed40c58146035c0a48729135204cc448816712fa08dc152805913821a1c0b188e501760c4406281c1062202ec11b82a50d0e09c482780d8818b1f6c2f185fb0bee107c3d580670189059e02c80a302ce2702099c14901ae1ca405189a9030e04ca0b3c51f1131036615280d88267028c46140d7814626e406b82a7047a016453383210d22052400788db0312061413388aa81af028c4dc814912e6236c0c48185115622b41118225129a24a417381c30265016605181490dea016406b8a5d02ce1c4c4dc826502921c4c4b98669044608944a6892905ce070c14a81a10ee20922145c9730046003c00b83bb044608940da900b129a24a40d081eb1b4239f2132c059014605240b3871313721bd406b8a5d02aa267c011800f05160bd46188265044a1a0414dc8c703720862145c1490e26236a133c225110509961e283c3050e0c6c1454183801e005c236805482cf060c0b38a4f00b20d020c1c0a3137a052402c86f501ae089452e416780b2298c0a486f5133e0d94007801706c21ea449685a30bc2276a06bc71b0e2a298a02cc6f50292060c02c816708d6099414d826712ee076c1b0845f08ea11e450b89db11620da414b8a4110b6035c527429b88d608f4174426782921c5402c816708d609940ed836112de117c23a8479141e274c4548a95052e216c06b8a4684cb27ec38a89f282cf059c38a8717144d059e52d8721145d016637a814907860ecc00783bb004201640b3847b08ea11bc4588463145e1e544fd84c7142e13c44bb80b309b202f404a829708863894412850f1ef5059e161805902ce276a02cc2c302aa060c37a81490e2e016450f846b05d211e4161896708ea11ac4f588a1052e272c22f8a070656244406bc37d01ad016635181490e2e1a240ed866500b211ec23a846f113a118c3ca89e71406099c4b1405982921c5c0c1800f002e0a6c53e89e708e619d413280588657003c00b81d900b10a6e35181490e2e1a240ed836905362722174c68f078a0f0c007802108f219dc4ab86bb06360ba461880af07550a6e0ed83690cca11e43ca845f1126256c4e282678836093611a854d0a8a18ec12641838dea028c0ed8149152611ac4d08175858611d44d683691339028e0ed8149065e028c37a8719152625a423a846b0586276c4fd83691481028e19781750146060c1338606838b1f6c0e281c30f5617e420f426794c6052446e836506c21ea40dbc58b0f55060e051817514c60a7c343814912a60cbc3ed8a6b127211dc22e84690f5622c450b89fb017a106c0b880d90f1e40c4222844309a615c444c8995046e0c1c22c41758586028c0ed8149148205d40c1873882eb028c52081db02ea28bc0c1c47513b60da423589fa82eb028c5358939149e1a2c3ca8977046a0a4c0b389db08de27ec0c1816f08c611ec31f8a1711621d1405e8175129e099c18481c71219060e52085831259059e52081db071a0da44fd867502de26ba051c1490e62028c0c1816713021ce43d6863f02de12f20b3c1830146076c23582c302ce11d42fc849d08be0cac2fd87ad221e1c3431f86a10d6a134c23c816f036e03dc1858333122627bc44b89e30536260a199c369123a28d44508a0713160a6e14d81c5017a0df411b879e836f243c4e189cb112627144bf89cf0536071433380bd0d1a106c11b8307036d059e16181490e5e076c54a81668307028c0ed8333030611ac2bd85a108ea0b0c24e45a182921cbc0ed910f08ea0b0c2d089d3121e272c2fb8583139d168654a85f70b42))) (q (q (ReplayFast.packedGroup 6 0xecc2ef835f010213ca025c221044a0d941b087a906be06e402589bd14c6028c2bf862b0ac62902025c38d0096189c315862f010223520dcca4f149622944d88947061205c4435406f80860f141d9836506be0d843d481b900de079417a83c507660d7c2c2857d062101be02181e50086074c03781b9078a0ecc2eb836106ca1ea40ec82e9047506e6037836106ca010c3d483c50766291c0dc8a5703a6175c51c8581047700e404041d3878a0ecc1b2835f0ce628fa0dcc36106ca010c3d48a47078a0ecc1af857f1472079413f406f86c20d9402187a9078a0ecc1af81e500de291c0dc8a570afe09fc51c41b98086079415383c50766175c530406f8072010c0f281db078a0ecc1af82e50b0a15f418a82a70bae074c11d81b900dd0c561e283b306be0c4613f8a3c85cb010c1b083650f5207941e283b306be0b9417ac27f10290b96021836106ca1ea40f281d905d20b9452781db078a0ecc15385d71222170c16e835f1f4211d42048a2285d3161c2ce859314960a9c48842e5939e16142be89d7054e272a0e9c9a70b8e171452041b98a6a105202bc00f002e23bc02b40e5801e036600b9065143901662f38a528087016402583c30766003c00b804301ca18ac317803900ae014c23b84711856246448984b101b1039602180590096003c00b892500ae014c37080e508f611dc3b18919069a0034204890305ce000a021c3c50766008c007804303a606e40da85dd151d0b762978414855b309c0af423b940236aa06cc35f01b1074e0218059009618ac0e98a8f0475036606c8f9d00f6369a0e9c1d306c20d9402c804b0c4e15cc15682bf946a163451e42ad80b202fc02541d380b2012c31584c300870164025836506be003c00b8361017e010c313862b0ae6158c51a858d0b1e28f447789ca8087016402580bf078a0ecc1af804303a609fe2ee856283a728e42c48a348087016402583c507860ecc1b2836307760d8434985770ae60a2413f828303a6010c30286ff14a2057c117874b0dfa0d343a386590d3619fc263903b0466236c2cf88d6817f0f141b283bb06c216642c1859b0b2a02fc15f8a470aee15cc0e986050e8e08ba05fc365001e005c1b086270ae6273c4778a4a80b30d941b0892d00b229042c18595149e296c2b98627017d016602c8a63078a0ecc1b2835f0ce60ab42af89d90fed0ab602c8a63054f19cc1b2835f0ac9016649682a700b20ab41b0862722b60b9202cc05914d624b416e893905cb163452742dd925a0ab62cf8a5a854f2a3449642a587922ada14dc4fd152109c63a48a7084df1a0c156426785ca21820c5c723031509961f9840e849b1d5c29e4237879e25020ebc67104dd07161d2848483830c84516404b8d7a012a04bc499012d068e1d386ae8317182c3ce41758c2a169a0b3c4d11a3d03160588874817f012c05189bd00b229ac0a880bf02ce24b40628a5b038205d20b3c04b014626f402c8a6b02a202fc1e283b30bba059a0bac59f14c5059e00b88770096028c4de805914d6076c0a883210d22003c0b381751b7e01e40408ecb071a15520bac04b014626f402c8a6b02a202fc52d86190291059e025801710ee028c4de805914d6076c0a880bf14b6101c04040d98c0e0e3404040c58096028c4de805914d6054405f8a5b02920f141d98a2f10fa031410f85dd082a10244f2892d0046003c52081b90b8a068c78e40c58096028c4de805914d6054405f8149009628bc43e83c50776180c06c80c514b503661b283610f510316025836110b629042ca892c817f0c843488023002e088c11285f703ae003c00b8c50809705240118017017e059c0ba899f11561a44190822502aa0364111804b0bee075c534404b817e05240b38175133e1a4406288ab01b2055411b8223064208941b2835f1d4a1c2431f818b0e5224644c4894303d60284025855f0b32287a0c5c14902ce05d405f88ab018a267c06c83212246264c14582f511bd036605f814902ce05d406c88aa82eb062c23b817501b202fa0bac167017e01640a481c5064205d4393824d12de30c444d424d82ea062c0a487270fba05d40c5814900b2059c0e2845d0e4e283c34881db02a202fc062832104ce0d5c26782d30cba1a1c1b2835f017a09943df87c72062207423489f308360254221842b09a61afc0d5824d0c7e157c51c426782ea05240b387270d8a02fa132c75d12f105d61e283b30bba062c1c681db002e09941dd817484cb059c0a48059038a02fc1b283611fba292c10f8630846f005c1dd82b119fd062e0b3818b046e295c4eb81db078a0ecc1dd8361082617742e3821a846f062c007801700ae052439389d303b60ecc1dd83610826079453641c594ce1c9c52f418b817e0894303416782ce11d40c541a7932224740d389028383138431f851d1449062e53e8167817e1e9c0a481670382214406280bf056601640c5868f06420d5c0a884cf0046071453784af1eee29d433982c1149a235a0e2c1db02922a543968a9713cd070623d846f0292059c0e0879512c61cb44b741c1848a031405f82b3029201640b3818b0d1e0c841ab8151099e0b4c1e183b3001e008426380b30382279c44e8a27012a07143608a7514de37ec0d38a1e838b186471341c18cd21cb44f988a909621d7404a87c7103a118c8928a0e836f003c00b822500ae) (ReplayFast.packedGroup 6 0x233a02ac0d9029201540e380bb0e421c6c51540bb94b2289a02ac0d902a2010c02c867b0f82052400780171466297c3998a6708e611bc02a40b58ce21f0202cc0ab00b22322055c043001e005c17c80b50156054405d824d0266448c06440bb8156054405d80b500860be402c800f002e279c26280a50dde04cc064c8a306ad02ae05d804305f2016438887570ea20d1c4f38a2b015619ec06f80a512c6024c44e82972252198c43488e904960b6c42089888177032427e804305f201641dd80bb082a3ffc31487550382053205dc1510212055c06480bb016a016402187550e86193409a88b502e610246354157808602d40a88109026602ec17c82af06ad04ce17c83c507860ecc1b2801d07760a1c18d831f135608ca084c0c900860be402c813302120d1c190814d8dde13144ff413381760aba084c0c9017602d402182f900b20d5c3aa87430ea227fc53384c502be2c22064c0bb016a010c17c80170776042405584c5025604cc3aa875105ba03240ab86470ca61b241a9814d02be264c4b982db0995057e1af800f002e014c4af81e105ca26dc13f41578086042426282f9078602d406482330cf604ac09987550ea20c7c27e83c306ca0d8c00b83bb02a21964349828d1266057c805821f0621032602180b502120be4262812b02661d5433d80bb002e1bc44af80c8826719ec06f80ab05f20f0c0a482a102321c8438e86b10566264c1458a568213016408481490e421c744f981b713ed042602c80bb112e05cc27e80b500861d5420a89f310161024635864d0c6902ee27e80b500860be402c87a1014a257405d89ff02ae1c443aa8751082a27cc4fb8409225204cc433887f0211055e4ff84fd07860eec0108a49224613dc475831b02da137408888b3130502ee3a18538814b029405d413585f2297c3a1815682671bd427e83c3077623ac27b816d09ba3b22084c1051306303c26984d90146278a05dc67b01bd02d6021817b030a06240b182f900b202d40848a2713ce227447880ab0cf6131406f80bb12c6024c14b80d50f2e21cc09a86ed0d5604cc51941358e221d448948a2a826701644f381490e3628ac2378332821302d4021810906aa0524390871d03ae295a084c0590086042411e80ab0cfa1f044ff4109808605ec0c2816300b2042438887430ea225ec09984eb14cd042602182f900b204244ae813512f50426021805905f204240abc9f314be04d635582a0821305240bd818502c6010c17c805908121ccc084879702661aac150889711d602ec14b8324826727fc47e88b50cf6037c05d8297111d04260b180590086210c08481d714cd042617c86ab064242c415084d313ee144c33884a90dd9037e1af8363098a10fa05ac017030a04ca02cc05903b2003c00b80b50086037c3d0805281bf010c05a88f7084a003c01080af01be003205ac0d903a601642128043021218240ab80b50eaa076c21381d90046003c11188bd052a0764011800f05da23040da81a703d63bb205ac2090086055c3aa800f084a008408480b501b2182417a82b105a60bb40eb813485eb0d0422742b180860eec7ff86ee852b06d40d38efb03f23bb2104c00f00b2076448241578212074c46b410982120b8c021410982ae010c17c802104120ac40c28a4906ae0c6c084420985ea01620abc00f0042261a06cc00f00b2076406c413580b2010c0e981a705ea008c0ec800f036a005c1dd802111ae22fc46088db044608d414a86871846402c45e86b70f7e055c18781eb08b21edc45b8209026a39f217ac1d91439069e0ec8023001e06d41b2835f034e19e42b385d1034225ba106c36506c60c4434d8693041619e482f41d3838e0164305815103b2010c0e989fd0f81074e0e380590c1607640e9820b86ca0d8417a857283a7182c18841c780b203960ec805680b30f141b283bb06c20cac07283ab00b2087c0e940598e220f2410680430382087c670840700b2071c1054407907225221e4c04319c2087c10681c1038e0f2415b894c879308340e0820b00b30f2402c8a5e879317a42f58a468417079442b41c785a60be445e88d71182234c47085e5038e082a1d5c22501c90cce00b894a81cb0cac02183331262070407283ab12322494399805712510eae355869106ca0d8c0aa85f70cb2248433c8671123a15fc494433380860cac19980e51231055e18f80c302ad0d0600b83bb0446402a199c71d03ae24a2195c04302920b8e3aa87510e860d941af836105ea15cc19581e5054e0324171432b86c20d9417a857306210abe1578a1c862b23ec49043118c622484523859f14950bd61e2800f003a005c1dd802106c21b1c23f85fe84770bd43d4823a85eb0d941b08a5705d31ea413f42a784760a9a13fc23b04fe291a153c2a7148d08ee11d881485cb0d943dc42a794ae09fe2bf8a38847715f42c28a3c841b0d941b087d683a71ea430140cd9352250c0a788f081470d8c1b080cd08a501be53384d91455012e025817102e626a2025c89102ee2272021c04303ca003c021806f04420eec00b900b044a0d941b087a906be012c02a80a303a6158c315862d0292076c53688dc83a7028c1e283b30bbe08340dc87ab0291028e1e283b3054e177c0dc80a302dd06e61af83610c5e06e44e58a6d09e506e61af8b1100f203cc253404b871a014402582a7078a)) (q (ReplayFast.packedGroup 6 0x1bc26280b90d1e1a5425488cf11b622fc47088cb053e198c26c875a817305dc467406f80a218240a480cd017e010c1e183bb0d2a0a34143868f0d2224cc037896313ce28cc5018a2b052644a405c886711e21f5408281791312056c16a849e80df05243488695019a02fc02884a9008605dc037829f030a21c4439883f0fd2145406c8a1b061a0cf206cc17709b2136c47e810502f60cf2037c3c3077624cc348868f050e1a540108a67142601bc26c8105059a288463a40cd819a030e0619114819b010c02886cb0dae0d941b180c982a21962061c0550096014402186db0d960d941af84c5032a04cc3ba843118f6318c1c68488817f010c02886cb0dae1b7c1b28363047a196413d825d017e10dc88a40bf87860ecc3d0815c81471aa418986f522ca1bec0a688e480df25cc037899280e327dc4f7857f13d501be1498a6705aa0ce43f0887f181e4594269806f02ae23e2028c04306ca0d84051805103b202fc33c86710186052431380708187076402a804310a6430411340bf80a2028c0aa80430f8202fc02a814901ca214a05fc04303b20d941af83610c4e18ac3a6855f00e315cc05f82be80a3028c0aa805500860d941af836100a21f04034890b150a0524313862b0abe15cc18a891c80d3055402187c100aa005c1dd82211412402c42981490c5e18ac0f2835f06c213cc536808080a30154021836506c219e43388051121601963d482b880a3010c33e86710cb60194051817700a225cc4818737053e1a6411088730f9224d2028c00f002e01440348053052601940bb80430cfa19c433c80a3044201c40a4873714f606244a68a110612249a038c017008619f4007867b004202cc31e815500aa1b64097812d13da07844f8819280d3010c007867d00a201940bb86710cf2028c02a8023032a06f446d8737029218ac03a405180ca010c33880691176014406f814880a3008c05182210776005c80580430cf219f400781bd0c5601440dc40698086028c03482f3008619f4338867900aa008c00781bd2076214c0a4862b043101a602186710cf201940518069120e262c4c982210e6e24dc170875880d30a4c0328177008619c433d830705aa0cd43f2887b00d224a44898a87224101a616a82930cb60c1c0328177066a1f943e1824b0126010c33886790c7a028c0aa83c306ca0d8c0108069022204b43668149142229ea034c0430ce218f402a836506c6030c0bc812f0d9a218c0a4832d10a50196051805500860d941b0806500d2012c46781050f4226244b18057123228243d48a2b019a288c33c807080af010c0ec80c900ae033602a89a9145603644538844819319e433880c9143d01a602a89a90146010c0668963014a196c33c8671143e01a4064891880d308844a1830900d103262cc8a2a814b01544d4829302aa010c1b283630f8228cc18680a50cb21ac44c482d5066a1f943e180f9019205244298a090586246450f81a50cd903e62e88a11143d0336051815500aa010c33e87c101f218ac06640f981460554021867d0f82015406480cd82120522064c36506be0d84313874d0abe15cc5158a8b143d02961b2835f0d261a3c0558a231456052431580c880e315fc50f406580aa26a40518043002e0eec03888f102d60c2c03286b1014a033411080f90cfa0bc483a86f081f324640aa860b06ca008c007836312c606d40d38069021a196c32c40a5808601544d488f1061605ac0c88193014a1e844f389630cde01a6149836506be0b84034406580aa26a4478830b02d6010c1b2835f02be0b4c032819103260bec052896313ce0a4c3378069866a1f943e18a110492287c0cf826280cb00841e18111131201544d488f102d60eec00b80710146010c1ac8491019a0af40328069218203e407d813909ee07b474d415f8786057c11988ce82bf262402a89a911e20c2c02181910326221c05287a10126279c4b1866f05260b54493824a8147010c0a880b5029201540db80a30ec219c40af89b506ca0d7c105855f136215f44d6415f81460d7c0a880b5029201540db836300860d9469886cd12c21ac43b0867102be263c105855f131a15f44c5415f86be10540a880b5029201540db836300860d9469886cd06c20b5c3f180e8826b0d941b083170df224d42f185e5142a25aa051c0a3008605443e0867d06c602d40a4836500aa34c436681b70d562c24007802102be04d40a880b508ae05220afc04302a21f0433c80b502921cf40af40a3808605443e0867d0cf20d8c05a814906ca015469886cd036e1aac584873d002e0cb40b9870f10ee057c05181c102f212020e0c2ad025d05ce02181510f8219f433c8363016a05241b280551a621b340db86ab16121cf4007802102be04d4007802102f205044d1415f91ae236c2c888d0816b0154021815f016a05ca0dbc055008634c4326418985c225ca0c2c0a522521a64330895c82f70c34183899882e71f3c4d489b90e6626d20b7c00f002e05bc029415f85362a0c4d441578146284a0a6c4d30146016209ac291025d04ce0aa8415101504263ca885281bf1cdc46d40d980aa26a4021885314561f0439a8155144d03262bf855f143d02ee079880a81571a3c348885280b3269426c89c080ab010c17180ab0086054402c867b0f82238405d8055044a052438e80570156236a05dc0ab01b2) (ReplayFast.packedGroup 6 0x12b403482df12be44f4077844e80ef18542b7838f0a9a1e0c423850b03b212b43e640718a1a3b5a037c03905f901b601c8405099607e40504069871e00cc003918f0a860ebc3fd4065840e16cc1f24059a28e01b202bc039103d015635c82ce80a335942828d6a809717b40218f76808f1b04762404383962162011d01f22c2384c0e28f8708b61ed2010c2a90362073200ec00f039e0754012401790561fbc25b84bf091637e2007c05900a205540258149003a01540218021001e11d423489f70e3e27fc7f190c104e21f04475893f0cf2053c28f89010bee01c2007c01d001e005c457802100b201440258149003a0154021802313ee1c7c4ff8fe3218209c403488eb127e028c241402383060072010c01d008600842988057003a0144206842500b2012c0ed80550086008c24e8fe3218209c403b836901ee053c4a240238096076c00e8051081a01640a4800f002e1c7c45780228043109402c804b03b6052400e804700ca11e40378021093a1c7c011c9d706d228f2010c04700860074032805900a2008c007801700423f8c86080a500ee061c46240a5803a0144138804321823f8c212804b03b60194037805900aa0da407b8945014703cc0a7406f8086015e33c805680d3012c00e804306c60d84355828480cb209c023c059003a11d422e8477008e0a7414f88ac808f0164028804b029200740218065008e19e40378a3d1142281c11a81710e3e034c522878f1fc643044798945127205fc51a404780b20144025814900860d941af80690e3e011c51e406f8cf219f44b3406980a2055402187c100ae2912032c05900a20554025814900860d94007801706c219ac02987a900d2019438f857f14a62a244b54065808625cc03282a90126097417d88da80d3012c0ed854d00b201bc2bf8a1300d222b2037c05914162294034c171091d019602c805102aa012c00e804312e6284c456867d02e202f43e080d514ce1e3c3c890311036110c06d912509a623e4254853702fa236a02cc05100aa012c00e80d700860d941af80590cf2011a02cc9b90ee626b42cc892e80af01440218365014d014602a8057136a010c028805714ae016402581490e3e297c0a887c080b30d941b086450cf20ba4106405780a2012c0a4805500860d941b087df02a21f0410686790475014653f801c8097010c00e87530e9e0144025867d0ad60d941af8631054e06c42b2404b80ae014400e80430e821d4c025858514bd012e032805900960c3402b829f003a010c3a9871100d2263c03788a7067901be0b588d7020a23d2034c0570b0a014202cc05700a20074021875300b10196025830d00ae01442b5801d00861d3c3a987110d5201a44b78065026901a61b2835f05aa21143f282a70f8619e42b2819f1845019644287e9108a01662c2896e80af0144025801d00861d043a787530e22295c53385e5061a015c4b9805913261aa48b7884480b3012c00e80430e9e015c3a08a6700a21d4c52b85e507760f142b585ff0d6208fc4b98293061a1c441e283b306ca0d7c1b18189066e1f943f087c310fe284437c8a3d0c6619e41248659033e33c4592856680af007402187410e9e299c028875314ae1794025871106ca0d8c11e867d00ae264c35882f10cb20a1c1654057861a1aa437c88850fd2016414e805680a3007402187410e9e1d4c028820b1495016619e817100af236c3d088ac80a3007402187410ea601441058a4680a3007402187410ea60d941af85910b3e082c48889210cf207942b2404b803a010c3a7875300aa26d44dc85850b3e24ba00ec05500860074025814900a21d3402b89b880a3010c028804b02921b2c36b805506ca0d8c69880c880af015400e804b029202fc4ac86630532010c02886cb0dae26a425483c306ca0d8c1dd836102aa1cfc32c89c10d2a1a4c49989a500b226c468880c30d320df44338871133a21fc41f847101461454304897d02da0414472404b80aa0074028804306ca0d8c38880ab00ae0554369804b10a626e435582eb135a29e400e80550e22010c02b81550096214c1b2805101560d8c36986ab05d60d84032404b80ae1c44025405782a202d2025c055003a010c504816e803b014402a804307860ecc1b2836300de02ac02582d302a20074264867b0f82196442986b104de17f200ec01d06ca0f14028805500de02ac1dd83b30086012c0a889ab05a61c4402b8069014a214c0c4824320761cdc4c440a5803a0d941e2805100aa01bc05583bb0766010c025833102a226ac05a82d306c619c43758659107a1ac416a8a81014901a685c844c80af00741b283c500a2015403780ab07760ecc021815113561c44011800f00ae06ec3e0865f10a5015e00e8365078a014402a806f01560eec1d9804302a226ac05a87110046003c5048069089a19e40de404b80de0154055805100860f141d983650046003c1b1801d077602e405d804b02ee05ac3d0815112c623c436980b5135604144c48057123201a433c81bd043102ee037871103b60154055805100860f141d9836506c600741dd836102a21b4c4d580e9017613bc75140bb81d21c4404281da8173015405c80cd02aa04cc20a80bb03290336021805107860ecc264867b00aa01bc00780170f8202d44298a09079501be028804306ca0d8c0a486d70d9602fc0a887c10cb2)))) (q (q (q (ReplayFast.packedGroup 6 0x1e54270819705fe132a0ddc4e10375065e3ca84e1032d06f601f83a120b501c603881bd03823014764416b82d63d946b041b9817e07940dc413d8da20b1417f40e381c6003460d8fe880e301c409e8ece838314242808ec6837b144428685051da106ee257823081770d2c05d41b9807e02fc01489f8836f195c0db8ba30e6a2d520dbc72f0e5a1c9c5a9414382862a8455382d9154506c63dd884d10762bc20d7c6390ed22e8c38c8b5283531a5421041a7865a0ca430241a58c4608c20d0c5f120362e7438f8b50832f213c1338b3705b62d020c5c79b092a1e640c5872716c501c6252807082f7153408240bf8072065c05f817a833b07bc6d2419780f602fc03e80691aad064e13c9156820b290c4178c9c817f02fc01f83a110da11441fc83830c462c540a881048323109c7dc41798a9a0e5425181f0820b0414431410d83fe364a05fc6230b6a02fc3b7808d021a408c789410d817e188c2da876f01f701ec6c040bf811a02fc058c0b11a1902fe0468a2901e6054431180fb011a05e41a590ef0202041410881e9021a064478a8f051c960e546518df3017e3e220c8c07b03ea36120bcc08d032202340bc410d869604320c8c07b1ae5062642c860082f307d40ff8f3281f740dc0bc8397011a343407d4179872e188c04685b502f2442c81b80fa82f30fe407d80b180f62fe2020d10b0081023601c808d031205e431180b103ca08ac118821504220334635807917fd03360f28029019a238a0c4c08d02f205ee034817a830b00ac1d3842f090d05ee6ba80791d0905e6046837b02ef01f402840dd805a095408f80dd220d041610a83450459032e280848b13a9023604685b50c461dbc065408d828e0232065c08d029e02f60f28156811b032c04640bb83522cfa046c62302a2023407380bb168e43bc7c482150422397405f40bb811a039c0a886230b6a02ec05e90ef1f120854108817b017f047c01380be817b0234049815100f6036408240bb9e0602360a8837b0c4616d40bc83d7005605dc8778b25017604047fc9025042a08440f48043033a02f438585ff0782023472e815102f2188c0bb90ef07ae02ec812810103d20dec108819d0b6a010c10a8b2500563fe405e870b0bfe0f04046807b17d207d45f7408d842a00ac04640bd8aa2084410a83d70c4616d41fe80bd221600640088beb1cce3fa4830408d97d6399c012c9bb011a00920bbc17902a20dec0bb80fb17d207fc5f940fb80560f5c31183a713d204cc06d83730086154407d4183806603da07dc0fb1fed05fe1eb82610d06155c1bc40fb842a03ea0bcc15102f205fc0c183930c4604040f490ef069616d43b78185018634dc5f480e9194604346a641858c4604040f490ef069616d43b7818703ea06145f7810d822a04320c3c1f51b0506160fa8d891a72328c6a741839b0e07d46ba417f82f236020becd6f03f235b20bcc1510c4616d40bb876f069643bc08081e902f20454086817b8c7a1924139910a821b0844086417980f61d940bc8e4d1e0e097c78c41798a0e0e440fa8e5b19463d620bbc07b168d05ce361885d02e3142c30e840a82df1df4035416d8efa34920b5c1370385032629381dd032e03ac21b86db12e102f606480bc809714fc025415f8d0a026a0aec28310b213020adc1e5188d055e21b8528829f079401480c50f9609ec668414d87b222020a4c4490b51051e31185b5018a079431e86472216425c08086ed037d051687c87fa827716dc2a0401d803a11fa09ace6706e104ce1eb8146825f00e46be410d842a0a3c7f4813a821314cc84c41058196188c5f48d3701e6009c6b681f91ade04041a5811f1f1207841168215017f02fc234855481f71c0c30040f98072372207bc0f30f6103b601c8d7881d300e46bb40e591fe26ea06fc121054a146a06dc25b042503660ff8cd481af00e46bd40d5807234da069c57519460d541a580fe81930ff406440cd802a00ec1da81b4819312842dd806c818f190c21a80c6818700e46b840c1807236aa05fcc29051e03b412840bd87fa442c7fd806c81730e5481e405180a200e403d8d5e81230e9c01580b880a301ec02880391ace101405340518726024402880390056201c03d8d5717c60f5c181840507aa0e9c62584871462113c33f842f1cce02ec2658261025e091a05dc623017502462028039072601ec6b486150ade01445f183d51ac602446b380a783fa0282048c3a707aa00ac181840507ae3fc424380bd146210bc80887cd22b6399c2858b8116e2273456085d10a6e04bc0948091014e0b1c42f4065806a019205ec3d70c562fec51840bb8da242ca05cc43b01de242402d87af036202ca05ac3a701de1ebc48d400f801e3f52055c00f0181029e00784e6814b003c24940a3801e06ba03bc00f122901be00786ac80db003c1e64025801e0092028c051080a051402b405180a201bc75a405180a2101402b405180da0c0c03d803917c6014431180771aae00a40f290b7045608541088a69110501de202806983ea0282028c06d00f600e45f183031ad201dc6b183d90dce014465e81e500d2257c7f78c2b0932126c2d4826a80a31b9c1ec86150ade01ec1c784050a9a40f48358783108e1fcc00084fd03b21e2c2568051092e133426381250342109404e844e80ef0e3c03d80391ad2101403b8cbd03ca) (ReplayFast.packedGroup 6 0x4134007838710960122007c03f07360dda004c527024240ac21b80eb0e7600b400480af031e219400f831f001d05260068418828f3a240fa8e9a82771e8c10e40e380fa038a09bc07d1aad023634a808c82170d34085813706460bfa09bd16720ba04d67c88226824b35dc0fa8d8882470f5c2dc9011026904661c98786821b205c09640f99b6e00346da40e39ace00346b440e189760dba067c3930115033631e864b087e4452064c80f0ff2060c8c7409d8da2177204cd1331485020e246808321ca28dc25c8099013a0cec14b87d908ce05a205fc547032102ee1c880b7897e3f4c68040b58a8e0412050c11f0169025e073811f069d0256414907e811b1a4c1c4404987620e62021c85900860122038c3d71c2a212c4ba4059830a399c099401980fa01ec01c8d68802f006400b809500f200e46de4017802e0064764807b0072359200cc039001a025400c805900e2005c04b8003011a1bdc19887110c26000c1ec800d0592028409b81f91b0d025e01c8711001a054404b86f70ede16dc2dc83d905921b9c0df8613016e053415a877517120e0c12040b782d605645814071812a005c0384059802e1c4429b80190a12025400680b700b21bdc04640598e2201645d0832f120245c40db87bd045102de00c80950c26025e006808d80f200e46e040718072067200cc017012a3abc0388019011a000a00cc3d906b631ac40586e70ede201474b80190b5a16e40fa8de11d0a16a404b811d057a0c6401c8d60811b07e474b40718e2214dc038800d1d9a1bdc046800d0c263b32050cb0303262d7a04ac039002e01f4028807b01421484353408d97423194480808d036d022603e8ce8802f00e400b4059974231945a84017802e02dc05f800303fe003438881510112005c1ec80bb017e02dc78f8f1b1aea1bdc309805917120e840068f1f0c263c4c2b780651dd50166001838d019203cc6fa805914e62cf45778095172613141738bba817f003400b80b707b21c440a880890176033405f87b303fe01ec6bc40bf82f2141430e80bf00f635f2066c0cd00f636a2066c71107b202ec28288b90c2e02fe37b83fa81771acc38389010dc902de1ec86e702460e2c4764017816e05440448017168d02de0a88089001a01ec05b8da901da373c0668dc4816f01ec0a88089001a02dc00b80bb017e05e46bb40bf87be141424580bf019b0e5405c88cd0b7d02fe6b7839502e502ee03d810d0199005e3888151011200341a590ef020245c405d80bf03c21af400b40b79b5a35f407c861d01630e5405c88cd191d005e07980b709fa0874194860d031a045400b854b016207d47ac8e070a3205ea058cf1b1aea3c6472683eb1be9005e30e80cf016e13f41ca80b107421fac2058811101e1fbc3fc903d002e3c9c78a84651aed033e066807b030d033603d80c2817f02ec15b81008177003405f83d70696176416485dd0aae062c2dc81650f2a09d405d40bf811200341a585d902061c1c0c58673037502de2f881a1016e1cdc3928bb8816f06842f88b5f0e3a2d6a044c029001a25b41a281e501123e3411540b196962e1c38f8b8881130d141a88088814b074410e408983ca0222046c70d0e0e09d431f81648113038c441404b8a1e0382020c113023100660f18018806f154c09d402589a60a0200ec53b0f8900660928258801f003c0b0400d817e02340dc8025001a006436a86dd0c3e16d4066874306a6007481785ff212214fc10f80b6803b0064066808d0372009400687430c3e16d43c984010162006404681b9004a00343a185b50c3e1e4c1e080cf0baa02fc0148353068e1b242d4804b1376180400e853f0112057a00cc08d0372009405f8041028e0f6401b9025014a00641fe808d0372009400686cf017e16d42a985d12216052201bc14707b2409404681b9004a00340a386cf019a06ac2e880bf0dce033c01b8157029d051e04681b9004a02fc0a38041880216d431182170081051e0ae83fd019a02340dc8025001a02fc2da86230236442c01481e5028e012c17b86030a7e06d20aec0cd011a06e4012800d017e16d431181e5028e00dc817807302360bda01bc0bf03ca00a431180cd011a06e4012800d006e42c417b81b50a7e1804058804a819f010c10f8600819b06940f280be804b138c685400da2d2057405f83b9001a06e406687050d221c042d48025019e174c025822a82bb188c2ec40cf8c46176431180bf001a0ff40dc85b522161e4c0ae87010b5208c401283b9216503160288eba81473374847403785060c8418e8188804b00a40f381ad004a077a006c0bf001a187c2da81bf221617640dc9119019a1bf42d4815d077200a40f2803701460d4c02589bb0c06007429f80890135028e05f800d0c3e25b201bc0bf001a187c2da81bf221603140f280290bb206e488c80cd0dfa16a40ae83b9071614941a6860f0422065c04781c103ca183c108834d14d2093c4dd8beb0146112c01b80ce838307042378422838329a434e9102832f0b441808bf1025103362da83b10ba61e4a054c0a9019a1da44c240cd96ee2dd43898b72801b06e405f85b50c46201c8b481bf0bb20f64885855902ba1e4c38588990ca200a401c81e5018a14dc0cb823100960034301404b817e0844066400d8aa614fc2bb81b5051209dc006845306ae12040258fd0832f)) (q (ReplayFast.packedGroup 6 0x7a44318beb023608b210cc5210432068410080f08433148410c81ab836e07d40d5421d83fe000a10cc521010a01e410080d8817f122c1ad8547017e290c2e085610fd9085e04281ca80ab315c02a806c842b1b0425942138a8e152407841df83f2061a06ec34b01ba077a108c11f1255083636086190b95082e77081fd1d41077e1168231042a077a104cddf1bba35546ed41fb8182042c6aa818883db07b400141a581b204dc0fb81a483e300d43f341ed83f6052a0f5c2650019079e7f6800c81471884006407780ee028a080c101000507861ad83ed0b5e07820f1cef91c01011648b804483c33e9c2a741dd835602140a541db80ae355406241d9a32618b40df41d781e207cc0a5400f801e14620e9c00f0c69043e007810e83a3003c5a341cf801e45d20e6c00f179d072e0078fc88007003c00141c7801e3b320e1c00f1a5507060078d268377003c63541b9801e2ffa0dbc00f1e3906b60078fb28357003c7ae41a5801e3b2a0d0c00f1f4106760078f98832f003c7ce4193801e3e7a0c8c00f1f49063e0078da48317003c70b4189801e33ea0c3c00f1c0d06160078e208307003c6f0417d801e3e8a0bcc00f1f8905de0078fbe82eb003c7e64173801e3b3a0b8c00f1d8d05ae0078cca82d3003c7354161801e396a0afc00f1aa505760078e7682b3003c7264157801e39c20a7c00f1eb105360078f4e8297003c7a1413d801e3d6a09dc00f1ec104de0078e96826b003c6c34133801e3d7a097c00f1f6904960078fb08243003c70d4119801e3c4a08bc00f1f5d042e0078d0c81f3003c7db40f1801e3c1a076c00f1e35038e0078f2081b3003c74240d3801e3baa067c00f1e3103360078df48187003c78f40c1801e328205cc00f1a8102c60078dc0815f003c6b0408b801e36f2044c00f1ae901f60078dba80f7003c6d84069801e36fa028cdc3001f00e4028807b080a03042de80e300a201ec20280c1001a01a46e4807d001e14846be400f801e101403d80c1001a36b41fb852d1b9e351c24584ff02f501f6007840500a201ec060800d00d237246d683950b7a03e41ee807d005207943e580e5000e375c2a184a302e101f6202805100f603040068d7d03ea363a028c03900d201f402880890a4205da044c395005201ec06080f303ca148402980e50066001c2a1836d0fda1fc43fc8813231e1e1c6d9850b1b7101f603d808901820144007807b03ca01a46d3802907c239a40de87cb01ca0e34057803301da36ba028c0690c2a01441fb80c3011601f4078408b872a00fc1d0808d07ee185403d894b019e07d46c580b11b110146034807b01860e5403e805101e6033404580b90fe2204c3c384fd1f120362045c069018601f402880cd01a60e541ad861500f603a46bc808b0b6635b2069c0f300f6147c7c480d901a503560ff8d9881a701ec0be40cd80fa014430a807b019a034c06a80b103ea362a06ac0b90fea1db42a6807b018236cc6e2817502f207640728dca81a701ec0748d7301aa27846bc40cd80fa0144079839500f6003c28f80cd019e034c0fa8d3881a70e5405c87f110261e1c03d8117227a034c06c81f50696042c6a7411780f60492067c0c1022e0d5431580cf0461045e03d80e901aa44f46bf40c380f6003c061807b001e061a034c0690a4201a40bb80290182101400680f315c607940298157002a026c1a8813481f7005443c8135013501a607d840500d201ec09b40fb80f62b8c6c0408980fa0222078c07b1ac6355c0588d6481db463c3fe817081cb18ac84b40cf880a078407980c109c60034315853308ae433409d89f521de04b2060c0c100720e5404040c98a3e4372060c00f019201ec06040c981920e5424440c981921484064802902a201ec00780af06ba0f7403e8089007207945fa80f307261f2c30d801510f2360c2d880cf1b52022c6d3852702ae265c0ca8d3d0262045c4068d50819f003c01c8d8301e62fd40f280290a3e265c0a5888303f639bc6c940c9801e01ec10080c2815f003c01c8da28113003c01c8d5c8093007c118400f880a003c0068039009201ec7d4803900921014007800d00f602241a18d7a811300e40248405001e003405740198696183408f80e70296006487640498092139403d8049206e00e403e8d5903ee355a024c04900f600e448f4049868605da00cc01301c9003e1ea80390112003c00c807b1b3205dc0248dc701e207fc0744089819e10141cb801900f6300c06d80cf003201ec6e3804984020d0c6bb401980920324044801901e201ec6cf81ff025d0226064804909c6022403d8c1301b70e9c7f880d681130224064c049019e032407880fa8193033c02484e307ae01ec0648c4b17b6035a064c00f0092033c03d80db012603241a584e307ae18541c981190b7e323c08580ed087a3742076c34b0c562c9440b86dd01d9042e27e8115086503b64b685b9021503260078049019e01ec06480db87ae036c6258d3e81b72fe4271809301af0d2c1d3813300b22c5406d91670279033e007817680930124067807b1ba5033e024807b03fa363a024c00f00fa0144024807b019e0d0c06b40cf809202be03d8e0e8093003c03e80510686003c03e8051080a01ec024835d0c2216bc1cb83a700fe080406780ec809308041a18d72805b0e3403f401f869213e2007c39b0056) (ReplayFast.packedGroup 6 0xfb4051807922b6150c016862d075200240308563005234740f2801500b606d40688245009a03f475a4061805a18b42548009002201d2021ce831d163a3c744835d002716bc1064011838a19fc212802b075236440498d1d03ca0aac0098011002a00cc02d81b502ca0344236824516b202ac1c283bd013e089c09482ef0f0a08140b68110807f00b405180790012018c76183a9007e3adc70981c50056010c030862d1dbe07f474f40618752105c23581c903ca01561348e8c807f0e441d48d911dc61f443d2827d1daa032c76d403787a2131a017c3a91b2100b600f8009006e05440048079005a00d40628137001200ba016c009005a031409b802f83ea148406c402d86f600bc00480570376018c0ed88370ade0e4401680d902e2017c0b9861300ca04da017c02f0062002401f807901b100fe004807903ea04da017c009005e3eb201bc079038d00be04b8009867e00dc00680090126054401781c102fa0d0c06b821d018500be0a88037001a024c0318061000601b403883d7068600bc1ea83a701ee05fc201869f007e016443c81a300de04b402a814280db01840018009012600dc0eb818901e6054400680630052079407d895e80c300dc004834b00c201b407885211cd225b40ce838d0c1615bc032814a80db002401b806103ea052a030c15101260d0c06b803f818207d40b54037806e00fc19f800900c2080c100800301e21484734815b033a0e3410285ee80c30d0c0e7403f867e002405981a0806f0cfc01b801f039500de19f801f03fa04ca016c8030722051200bc1f11115003e2a18517036900260a880df067e03cc0758009001e2c541c683a1002e02dc4af80070a860db43f687f91a02045c085815710f2328a00bc38d074203ac19f81ff207a000c3f6834b0ff200fc6808116801f037c00480eb067e05440428017005a08740fa8037007e01fc007842705a615340bd8a430fda1fcc7f3878b2006020c0b0403f80120cfc1c683a1207a328c3f681570ff2340201bc33f029d00b61a5821c802f079419f815106ce05640db80cf006e0d541a5822501c6000c00b802d0ae900de19f80cf02b203cc0a8809319460e3403f80ed07d604e427e850119660654071854302190026079833f02a200dc1a58115031a018400481e5018227d2004c06101e600dc1a58115031a00fc09f80eb067e0d9c0048063162a0e3405b8227014a257a030c0f3006e0d2c08a818d007e065428f810901d60cfc0a88367033e07ec4fa8b15071a40f43f687f91a02045c09280cb01f100fe0a883a1007e2c5404689f4806f0cfc0428063000600dc040821b0a4207fc0db4037867e00dc29081d0806f03ac19f8093000603cc03081ff006e02dc01481e512be0054003809b0ba60d444b64061867e0e3473481ff08a900de075833f0126000c03080f302a20fb41b3800900c607fc05b802903ca257c05680150066001c01b809b0a86156413d835106da09b44b682270fda1734102877d00da01ac20181310203147c4cb40b7819e02dc08c40eb867e2b8c0798101200e0cfc57180eb00c60e3404081010a4e03cc1f6809303a200a44af8d33036a00cc2a1855908520db44cb82270fda04c4102816e8203000c0f281cc81d70cfc5718e6903a1037e1b3800902a2037c19f852715c6000c075838d1cd207fc06140eb86ce002419f81c101e607fc061852103ca257c0978879000e265c1138543026208143bf836c81bf0d9c004810101be13f429885330a3e05dc0ba81790196122c1c6817b01d5040619f821681d739a406140df86ce002419f817701be18ac0ba80eb01e60cfc1a58997032a04c408a815d1066328c280838d00fe05e2075c33f000607e409940df867e0d9c0048133021e07e40f28100814307e409e401f8012007c0d980de8043028401040df801a037c00f800901670d0c0d5402f872e10f2010c0eb087600bc1d389e912121ebc01080b281bf073c00f8343001103764f489f5132d029e1e783a30c520a8a00fc01f01474634004409780c6029a00fc079001a074a004c0090a5a046a004c01f0c52037404b819d07ce0d740c4801f014606040aa811b00c6009c313800902ce06440cb816901be006411040df891a064c4a888291fbe052a06ec1ef012f007c3148097003e028c0d68085046a025e00f80a30083018c41b401f84520544031801f0082046c19f81a103da0cfc0c481a101ba047c04b8563042608ec56f400981be0022020c08501020e34875821a803f08f408d802701de007c10f83f3075228ec7f58c7d1b222d3444687af076e07a401d910b07022fac09580410459007e08d821f07e60ea47f58b4d111a0edc0f4803b22162fac00f822c847b1e9410fc1ef00c6020410f821a847726fc0c8423580f203120b3c11301d60a940b38a550ab908ce3129130841b1584106411b823608a6870800c841b2124106411b823608a4119833f22b908ce08d807904520cfc07e4229834207f40a542218406000a08dc11b044208a40318079067e20dc6ef42298442046c11442318a8e08ae1d680988453018c0408629071a3fac1e88079106e088c19f8ec08447021475e80bf04fa3afa110c0630102046c10d8085043f01e427780c484330fcc10741a980f2377208dc21907f200fc0d4901f073e18a40a88feb082e0edc228846100b6))) (q (q (ReplayFast.packedGroup 6 0xfc05c80270c1a0064296813101161fac03d802d21e2414201fc005007e0104080808a808b00140fe813480870014057804500d200140428043031d011600280af008e02e4315804480870f5400280470172010c1008068808f14cc0738f890439011600280af0126010c182813503e6000a021c00501260d540dc84d508ae14cc8668041031e035c06e812c80830014098807d007e15340458cb30282057a01fc00500fa122c01f80af010a01a4020850100a2115c1aa862b219a04c44b680890a9a07fc6598003022a057a020c005084e43640bd838d1cd2022201fc00500fa122c213850317ca041441685430f12277401ac08903ea04d2010c0050b5e20243bd835b1b45004e0028151007201f460180131b8e007c0748021000a00e403e80131b8e2f046e283a90c5a465c7ca802f1b96178c81781bf22b61b8c0124021800a00e406a401f8c5a0ea451d8fef03ca00a400a80490556026a009c005007207f46c44011878e16dc2dc85cf1a2500260228f70800b007c00980050266007c0098005021e004c004801f000a061407781e500f2010c0e34005804200d400880130a5a0014069803f029500160fa80350a5a0084008801301e2001408c403f9aaa0532010c035002600841d38ff1002201e40d240358026002400880cd03ea061a008c013001200a40f28041068606f401a8013007e0044020802903ca06f473480f306860844023816902ae00140b0404782ce044c2ae86470d1e1a4486684691fb606c40e140418082079400980090b562a92020c041002608d2020c079002604dc00980090306024400280568023079401480130022010407781f9000609543744043842207e40014041802207940148013001201e40c18343037a062c00281208023079401f801302a200240c3816b029e03bc03c8137068608448d381dd0006005401d803d10f20394129828f0276032400880a0807f00fc296801300820f5403c81ef018a001409b4041817a1cea01fc0130012018c2278ae303be000a01ac18b0242004c0048005030d004e031833f00260f543d28037226e00fc3e88391006900fe00481a88027004c19f801f001200fc51d8013067e007c03c80548027002419f8013008201e46f1852d1d7901060098061067e018c1bd8079008e18b4026401380c2018c00983f719de0f4c0208a3b09e620dc19f80791d823a0c0fb8e94808301840098cef07a60fdc19f8009006a01040d44035801201e46ef40138012004c03c833f075237947598a3b111a14b4744803320d63afa009c079005e0cfc00480350086019c6ef8ddd1f2a1d9c1ad8de7094e004a033c33f00f228ec2968e8303ea3a52021cec50a5a37aa01ac0350012010c03c802f067e37ac75c8a3b20d63a3a021c067008601e41bd833f07520024043820880870d741bd802f067e0ea400f806314762d3450c8079008618b441b84a700263ad2033c6f70c2615bc1ae837b005e0cfc1d4801f0012150c8ad801300f2019c51d81030ac61c1c3168bb280cf37746f383910c5a2e02030c02f067e0ea400f800900561d7c70982370a8616948ad806100f237ac6f18de51bbe0d740098de70c5a010e0218416800b00d42d9820707da018c41b83910ade200c00283e50ff61ffc40086130fde206442a878106da0dac2fa91050cd6151420e868909bd0186004803e806f2d341d48523086e331c20b83bd141200da01fc0791bd100b62458c4c80233da428081e28013007c03c802d00220fbc1078011005a008c01f800900c21d9c7404061805a00441fb803f001201847438e89017e3e54745406180221d9c016403f802200b40118009007e07d4749403f802200b41fb8f95002200b4004802f226e00fc1008ed8807f002401f80bf091605ec2808ee0807f080476940178a560202008c02d00c200442918066802300b40048079007e005c023862d07da018c769804d1c2608040088e8680cf00b41d483bd00c2002403c803f002e011c316860b1b22028c1ea820f0d2e0f040368563005234740f28015006600ec02d80f500ce031c2af86550c9e449c383847d084a03441f68009036a09140558227041608141c2809f098a1e343c28447015206bc42a877d0b46163c2f9806b05762ed2036c02d00da0ea4043406d805a002403c803f002e011c316807480cf1de4239803680c300b40048079007e005c023862d0752364405180630ae615e48ad8a190caa1904327828904ee0a0c0ea8e1300b605943848fef009a148c34b802d0c5a01e400484a700c6114c44f847d084a01847568ec51d823a0c75f86f703c22bfc26b8b9880c300b4316800900c620dc0c08e8103ee3a4a026cebd106e3ac2023c3a91b22028c3d2827d082e3af476b8ed1008633342b9915b143208bc32084e11615010e309856f0eee443c8b88b0100ce2cba00bc02d0752364401f80a300f20024023827d082e13f400b854322b601340f28061038a19fc036917d008501b6016800903b2051c0128f3c80c301842b181bf232d01862a186bd0cf20184032c4270976290a030ceb9004a3aca026c05b08f2072200bc02d00f20024709801700c240bc8cb4017805a384c2548079001203f400b8222808f00b41d48d91007e01e4004860b0c5a013470980610b5e03f400b8547008e0262030cec101763ad2026c02d007e) (ReplayFast.packedGroup 6 0xea41f99197002d000e00080050006001c009800b014e009a005c003000e00140008013075214740f583f7106e022a003c007001600fc002400b800218bc006801b000a004400a800b01510056002801507ee007641b80aa802b001436083f7106e0122008c60b00220054052823100f5005600e801f002a143c62e854707220fdc055401f8062151c035401d8c1600742878031045601aa00ec0650029006e002807907ee20dc046400d800a08dc0004007800a09f40004005801a00140038009002b00540544009a1c20002002c0050012001c000801d067e0ea40f38233003e006c0108391015500860048007003a007c00083a9091618a420b84fd0169007e00083a903ce02840fe8060803b001c00083a903ce014c0fe805c8037109c7c1807d042a0292002c151001a0014003400b8d8201aa002c001073a18a41f9838300060cfc7ca901f0ece3fac2288563000a3d2463e83b71872117c0058b0b03d2218c5f581a70c0a0c9c0888129157e2b7c2ce8ae080130004004839d000e079c0018017815a07f40474009801a000c0138007011600041d481e7106d001e0018013001200340a880030002005c003833f00f60004017806b00d20fa424580190152266c414820100421d9c0424019800200bc03583a900d202bc1e9862d1f2a007c8cb804f010a0efc0ff801900d9001e2458007000218b41e983a9232e003c1ed84b4800f02041c6801b005207947f7805b01a2001a00dc001067e109c1ad848b004a08040528503000a041200bc009001a054403c8001005e028c1d480770132005c1e9801f232e18b47ca8083077e02340ff809b00330274383902f003a1dda00bc0170141002600681510006015404f807500020cfc02f83a900ae109c01780510032014c10080090036150c04340198032000400f801b03ea0172006c15100060004006805500320e8c0158075038a384c19f84250a86017c01780510012014c81f80592022006c04881ff0f650036001800d005a00ac0008023011500b6059800d02a200040158023009a00040e2842f1c26150c2128089012e0e9483f8831106a00bc02486130dee002402580ab00de01640918090801b0034015d18d0001003601e81510019003e27e800f08210036000833f084a000c006802b00260d7483f882907c600b402385b100e500b683f882918e218dc016402b814a07f4033402580660114021804118e20252006c001079e0e8c015837508720dec2a8855b0ae6018c022807f202218b401785dd004a0032031c43903ea00041d1862d03b200bc006802500e500f60e2800080070f540008ffd007a000c0388001106e0cfc026403d8002000c19f807a8007000c00083d10a4600f486f8081072202ac0fe806280e344dc0004003800602a401ecffd0001000e03c80710162015c000852300d20804042802f0ece3474035804f007a142410180030ade15e40368093023a2b52058c219000101c64918000807f2f040004013802601c2008c33f016100360068011074640fc01f81c500b240440ff80ff01230f4c316809c802b07f4048400f81620cfc05883f5001e02dc00a802f00a102de05883f50a060054017807c802b003c28080b107ea143c19f805e801f0ffc1f88000800f0054007800681670cfc00040b180720002002c005162102be0028bf4815b00146e340ab800a36d2054c0051b5502960028d66814700146a440a1800a351204fc0051a85026e0028d3a813300145ed4097800a36da049c0051aa102460028d82811f00146c4408d800a34fa045c0051b6502260028bf8810b00146b84083800a34da03fc00517d101f60028d6a80f700146ae4079800a34f203bc0051a8d01d60028dce80e700146c74071800a3722037c0051b2901b60028d9280d700146d74069800a36b2033c0051ab1018e0028d8480c3001469c405f800a359202ec0051b15015e0028da880ab00146e24053800a3732028c0051ba1013e0028da2809b00146af4049800a36e2023c0051ba501160028d7c808700146bd4041800a355a01fc0051afd00d60028d72806700146bb4031800a3752016c0051b19009e0028da6803700146bc4019800a3022008c005183100360028c16800300140228069000200c401a4001800a000401a40038dee0fa4284804e8003001402280690052079400681b909aa00041ec805f00a2006c00c8d33000e271c03981350ad21e540fc81070de6236400182fb1e02095c02e826b002216e4216845d00ed006600281e509aa06e402280690002017c028801b07b2063c014800d016200640b185430ab2154c4d9802706da1fb429087f900f627441bf803308823fbc02980ef185611dc23886e70d9e41a4093808f00ed009e0028027031d0006002818f00fa00b42a18027000a00a40f2804500d20034058836d0fda1fcc29087f90f1601ec4e880330002014c06880ef20a602e2016c00500fa063c022806900520794006801902c606e426a8d330332271c0398135033615a40fc80030472311412b881702ca02e42cb86f31f0604a416082ef011605240a98d1a804f0e44290807a8033001400c808903ca02bc0798b15068614844af838d031e01ec0198081001a02c427a800680330014057804300a20114034801915c6087200cc21d000a003403e80b1037213541a580db031e)) (q (ReplayFast.packedGroup 2 0x28ec8cb805b111a003c006902f037e00ec2a184af0d7a19e42b28655224e120c21280e0801b006402b4007800600043af852d000d0026004800d0006000451d800300021d7c054801184020212006c003000220dc51d852d006a0804055400b805e0002003c01d015100160028003006e0002002c0010026) (ReplayFast.packedGroup 1 0xe40018001000a28ec296800300021d7c00885bd106e080401a40058002001400483a9000603bc005875f02a2001c1e9862d04fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28646 : (runProg 6 (evenMask 217) (s28646,get4 s28646 0) p28646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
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
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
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
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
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
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h6 h8 h22 h52 h68 h70 h85 h88 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u2 := (R u22 (R u8 (R u6 Z259 6) 8) 22)
  have u14 := (R u22 (R u8 (R u6 Z261 6) 8) 22)
  have u38 := (R u22 (R u8 (R u6 Z263 6) 8) 22)
  have u72 := (R u8 Z353 8)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s28646 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 (R u6 Z1114 6) 22),Z4622,(R u22 (R u6 Z1114 6) 22),(R u22 (R u6 Z1114 6) 22)⟩,⟨(R u101 Z2000 101),Z6145,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2854,(R Z7216 u85 85),Z2854,Z2854⟩⟩,⟨⟨Z406,Z3881,Z406,Z406⟩,⟨(R u91 Z1385 91),(R Z5074 u14 14),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2272 108),Z6344,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2981 121),Z7401,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u14 14),Z4262,(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,⟨(R Z1550 u86 86),Z5303,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2438,Z6560,Z2438,Z2438⟩,⟨Z3251,Z7520,Z3251,Z3251⟩⟩,⟨⟨Z810,Z4478,Z810,Z810⟩,⟨Z1788,Z5779,Z1788,Z1788⟩,⟨(R u52 Z2650 52),(R Z7096 u85 85),(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3390,Z7706,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3718,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1234 88),Z4654,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u121 Z2096 121),Z6176,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2888,Z7270,Z2888,Z2888⟩⟩,⟨⟨Z488,Z4100,Z488,Z488⟩,⟨(R u27 Z1402 27),(R Z5115 u14 14),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2316 101),Z6372,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3105,(R Z7422 u85 85),Z3105,Z3105⟩⟩,⟨⟨Z710,Z4296,Z710,Z710⟩,⟨(R u91 Z1586 91),Z5412,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2470,Z6618,Z2470,Z2470⟩,⟨Z3272,Z7545,Z3272,Z3272⟩⟩,⟨⟨(R u22 Z894 22),Z4520,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u108 (R u68 Z1853 68) 108),Z5849,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R u52 Z2666 52),Z7127,(R u52 Z2666 52),(R u52 Z2666 52)⟩,⟨Z3447,Z7745,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4688,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2170,Z6240,Z2170,Z2170⟩,⟨(R u121 Z2932 121),Z7305,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4144 u14 14),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1469,(R Z5152 u14 14),Z1469,Z1469⟩,⟨Z2368,(R Z6412 u85 85),Z2368,Z2368⟩,⟨Z3172,Z7458,Z3172,Z3172⟩⟩,⟨⟨Z754,Z4390,Z754,Z754⟩,⟨(R u88 Z1634 88),Z5661,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2537,Z7045,Z2537,Z2537⟩,⟨Z3293,(R Z7588 u85 85),Z3293,Z3293⟩⟩,⟨⟨Z936,Z4552,Z936,Z936⟩,⟨(R u101 Z1897 101),Z5886,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u22 Z2762 22),Z7150,(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3564,Z7807,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3840,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1358,Z4722,Z1358,Z1358⟩,⟨(R u108 Z2256 108),Z6310,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2949 57),(R Z7329 u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4188 u14 14),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u22 Z1511 22),(R Z5180 u14 14),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2401,Z6497,Z2401,Z2401⟩,⟨Z3201,Z7487,Z3201,Z3201⟩⟩,⟨⟨Z776,Z4442,Z776,Z776⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5750,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2589 u116 116),Z7074,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3315,(R Z7611 u85 85),Z3315,Z3315⟩⟩,⟨⟨(R u88 (R u68 Z1021 68) 88),Z4590,(R u88 (R u68 Z1021 68) 88),(R u88 (R u68 Z1021 68) 88)⟩,⟨(R u37 Z1961 37),Z6110,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2805 u86 86),Z7194,(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3666,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1169 u24 24),Z4630,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u8 Z2031 8),Z6152,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2858,(R Z7221 u85 85),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z441 65),(R Z4052 u14 14),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1390 91),(R Z5082 u14 14),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2276,(R Z6349 u85 85),Z2276,Z2276⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7406,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z665,Z4270,Z665,Z665⟩,⟨(R u27 Z1558 27),Z5372,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2445,Z6569,Z2445,Z2445⟩,⟨Z3259,Z7525,Z3259,Z3259⟩⟩,⟨⟨Z819,Z4488,Z819,Z819⟩,⟨Z1815,Z5785,Z1815,Z1815⟩,⟨(R u52 Z2654 52),(R Z7101 u85 85),(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3415,Z7711,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3742,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u88 (R Z1249 u86 86) 88),Z4662,(R u88 (R Z1249 u86 86) 88),(R u88 (R Z1249 u86 86) 88)⟩,⟨(R Z2138 u44 44),Z6197,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u88 Z2895 88),Z7285,(R u88 Z2895 88),(R u88 Z2895 88)⟩⟩,⟨⟨Z501,Z4108,Z501,Z501⟩,⟨(R u91 Z1422 91),(R Z5127 u14 14),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2329,Z6381,Z2329,Z2329⟩,⟨(R u57 Z3118 57),Z7441,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z719 u70 70),Z4304,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u91 Z1596 91),Z5529,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2475,Z6625,Z2475,Z2475⟩,⟨Z3276,Z7556,Z3276,Z3276⟩⟩,⟨⟨(R Z907 u2 2),Z4528,(R Z907 u2 2),(R Z907 u2 2)⟩,⟨(R u108 (R u68 Z1862 68) 108),Z5853,(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨(R u52 Z2672 52),Z7132,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3512,Z7760,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3810,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1329,Z4698,Z1329,Z1329⟩,⟨(R u108 Z2197 108),Z6261,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2936 121),Z7310,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4156 u14 14),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1494 u85 85),(R Z5156 u14 14),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2377,(R Z6418 u85 85),Z2377,Z2377⟩,⟨Z3186,Z7463,Z3186,Z3186⟩⟩,⟨⟨Z759,Z4408,Z759,Z759⟩,⟨(R u88 Z1643 88),Z5712,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u52 Z2554 52),Z7052,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3298,(R Z7594 u85 85),Z3298,Z3298⟩⟩,⟨⟨(R u91 Z967 91),Z4564,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1902 101),(R Z5902 u85 85),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u22 Z2771 22),Z7161,(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3570,Z7815,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3859,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u27 Z1367 27),Z4730,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2260 108),Z6318,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2953 57),Z7352,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z603,Z4218,Z603,Z603⟩,⟨Z1527,(R Z5184 u14 14),Z1527,Z1527⟩,⟨Z2414,Z6513,Z2414,Z2414⟩,⟨Z3205,(R Z7492 u85 85),Z3205,Z3205⟩⟩,⟨⟨Z784,Z4450,Z784,Z784⟩,⟨Z1726,Z5759,Z1726,Z1726⟩,⟨(R Z2593 u116 116),Z7080,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3321,(R Z7622 u85 85),Z3321,Z3321⟩⟩,⟨⟨(R u88 (R u68 Z1032 68) 88),Z4598,(R u88 (R u68 Z1032 68) 88),(R u88 (R u68 Z1032 68) 88)⟩,⟨(R u37 Z1972 37),Z6116,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2815,Z7200,Z2815,Z2815⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3690,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1181 88),Z4638,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z2059 u72 72),Z6162,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨Z2862,(R Z7226 u85 85),Z2862,Z2862⟩⟩,⟨⟨Z455,Z4080,Z455,Z455⟩,⟨Z1394,(R Z5086 u14 14),Z1394,Z1394⟩,⟨(R u37 Z2294 37),Z6358,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7412 u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z670,Z4278,Z670,Z670⟩,⟨(R u27 Z1565 27),Z5379,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2455,Z6584,Z2455,Z2455⟩,⟨Z3264,Z7530,Z3264,Z3264⟩⟩,⟨⟨(R Z827 u72 72),Z4502,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u52 Z1821 52),Z5807,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2658 52),(R Z7106 u85 85),(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3433,Z7726,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3747,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R (R Z1253 u72 72) u86 86) 88),Z4670,(R u88 (R (R Z1253 u72 72) u86 86) 88),(R u88 (R (R Z1253 u72 72) u86 86) 88)⟩,⟨Z2150,Z6209,Z2150,Z2150⟩,⟨(R Z2906 u116 116),Z7293,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z508,Z4116,Z508,Z508⟩,⟨(R u91 Z1426 91),(R Z5135 u14 14),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2341,Z6393,Z2341,Z2341⟩,⟨(R u121 Z3138 121),Z7447,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z724,Z4312,Z724,Z724⟩,⟨Z1622,Z5587,Z1622,Z1622⟩,⟨(R u108 Z2479 108),Z6665,(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨Z3280,(R Z7578 u85 85),Z3280,Z3280⟩⟩,⟨⟨Z924,Z4536,Z924,Z924⟩,⟨(R u101 Z1889 101),Z5863,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 Z2710 37),Z7137,(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3522,Z7771,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3821,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1345,Z4706,Z1345,Z1345⟩,⟨(R u108 Z2205 108),Z6293,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2940 121),Z7315,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z565,(R Z4168 u14 14),Z565,Z565⟩,⟨(R Z1499 u85 85),(R Z5171 u14 14),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2381,(R Z6432 u85 85),Z2381,Z2381⟩,⟨Z3193,Z7474,Z3193,Z3193⟩⟩,⟨⟨Z765,Z4418,Z765,Z765⟩,⟨(R u88 Z1649 88),Z5734,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2573,Z7058,Z2573,Z2573⟩,⟨Z3303,(R Z7599 u85 85),Z3303,Z3303⟩⟩,⟨⟨(R u91 Z979 91),Z4574,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1933 101),Z5934,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2790,Z7166,Z2790,Z2790⟩,Z3578⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3863,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u27 Z1377 27),Z5020,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2264 108),Z6329,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2973 121),Z7362,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z608 68),Z4228,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1533,(R Z5190 u14 14),Z1533,Z1533⟩,⟨Z2429,Z6528,Z2429,Z2429⟩,⟨Z3209,(R Z7498 u85 85),Z3209,Z3209⟩⟩,⟨⟨(R u8 Z794 8),Z4458,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1759,Z5769,Z1759,Z1759⟩,⟨(R u52 Z2604 52),Z7085,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3331,Z7689,Z3331,Z3331⟩⟩,⟨⟨(R Z1068 u5 5),Z4606,(R Z1068 u5 5),(R Z1068 u5 5)⟩,⟨(R u101 Z1986 101),Z6125,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2830,Z7205,Z2830,Z2830⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3696,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1193,Z4646,Z1193,Z1193⟩,⟨(R Z2063 u72 72),Z6168,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨(R u52 Z2870 52),Z7254,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R (R Z481 u2 2) u14 14),Z4090,(R (R Z481 u2 2) u14 14),(R (R Z481 u2 2) u14 14)⟩,⟨(R u27 Z1398 27),(R Z5109 u14 14),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2307 101),Z6366,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3075 u44 44),(R Z7417 u85 85),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z703,Z4288,Z703,Z703⟩,⟨(R u27 Z1572 27),Z5404,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2463,Z6609,Z2463,Z2463⟩,⟨Z3268,Z7540,Z3268,Z3268⟩⟩,⟨⟨(R u65 Z859 65),Z4512,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u108 Z1846 108),Z5842,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u52 Z2662 52),Z7122,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3441,Z7733,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3756,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4680,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2157 108),Z6233,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2928 57),Z7298,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z512,(R Z4126 u14 14),Z512,Z512⟩,⟨(R u91 Z1430 91),(R Z5143 u14 14),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2354 u14 14) u38 38),(R Z6405 u85 85),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨(R u121 Z3150 121),Z7452,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z739,Z4380,Z739,Z739⟩,⟨Z1629,Z5611,Z1629,Z1629⟩,⟨(R u57 Z2490 57),(R Z7040 u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3284,(R Z7583 u85 85),Z3284,Z3284⟩⟩,⟨⟨(R Z932 u86 86),Z4544,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u101 Z1893 101),Z5870,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u101 Z2734 101),Z7144,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3538,Z7789,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z191 68),Z3830,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨Z1354,Z4714,Z1354,Z1354⟩,⟨(R u108 Z2252 108),(R Z6298 u85 85),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2945 121),(R Z7323 u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z4178 u14 14),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1504,(R Z5176 u14 14),Z1504,Z1504⟩,⟨Z2388,(R Z6442 u85 85),Z2388,Z2388⟩,⟨Z3197,Z7480,Z3197,Z3197⟩⟩,⟨⟨Z772,Z4428,Z772,Z772⟩,⟨Z1659,Z5739,Z1659,Z1659⟩,⟨Z2585,(R Z7069 u85 85),Z2585,Z2585⟩,⟨Z3308,(R Z7606 u85 85),Z3308,Z3308⟩⟩,⟨⟨Z989,Z4582,Z989,Z989⟩,⟨(R u101 Z1939 101),Z6102,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2801 u86 86),Z7185,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3593⟩⟩,⟨⟨⟨(R u8 (R u6 Z355 6) 8),Z3875,(R u8 (R u6 Z355 6) 8),(R u8 (R u6 Z355 6) 8)⟩,⟨(R u91 Z1381 91),(R Z5065 u14 14),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2268 108),Z6338,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2977 121),Z7376,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z630,Z4244,Z630,Z630⟩,⟨Z1542,Z5231,Z1542,Z1542⟩,⟨Z2433,Z6538,Z2433,Z2433⟩,⟨Z3233,Z7514,Z3233,Z3233⟩⟩,⟨⟨Z804,Z4466,Z804,Z804⟩,⟨Z1763,Z5774,Z1763,Z1763⟩,⟨(R Z2645 u116 116),Z7090,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3341,Z7697,Z3341,Z3341⟩⟩,⟨⟨(R u22 (R u6 Z1103 6) 22),Z4614,(R u22 (R u6 Z1103 6) 22),(R u22 (R u6 Z1103 6) 22)⟩,⟨(R u101 Z1996 101),Z6136,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2839,Z7210,Z2839,Z2839⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u22 (R u6 Z1115 6) 22),Z4624,(R u22 (R u6 Z1115 6) 22),(R u22 (R u6 Z1115 6) 22)⟩,⟨Z2009,Z6148,Z2009,Z2009⟩,⟨Z2855,(R Z7217 u85 85),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z411 1),Z3883,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1387 91),(R Z5076 u14 14),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2273 108),Z6345,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2982 121),Z7402,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4264,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1551 u86 86),Z5309,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2439,Z6561,Z2439,Z2439⟩,⟨Z3252,Z7521,Z3252,Z3252⟩⟩,⟨⟨Z813,Z4480,Z813,Z813⟩,⟨Z1812,Z5780,Z1812,Z1812⟩,⟨(R u52 Z2651 52),(R Z7097 u85 85),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3397,Z7707,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 Z1236 88),Z4656,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2112,Z6177,Z2112,Z2112⟩,⟨(R u88 Z2889 88),Z7271,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z497,Z4102,Z497,Z497⟩,⟨(R u27 Z1403 27),(R Z5116 u14 14),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2317 101),Z6377,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3106 57),Z7435,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z713,Z4298,Z713,Z713⟩,⟨(R u91 Z1590 91),Z5414,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2472 108),Z6620,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3273,Z7552,Z3273,Z3273⟩⟩,⟨⟨(R u22 Z896 22),Z4522,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R u108 Z1855 108),Z5850,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u52 Z2667 52),Z7128,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3449,Z7746,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4690,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2193 u44 44),(R Z6241 u85 85),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2933 121),Z7306,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4148 u14 14),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1470,(R Z5153 u14 14),Z1470,Z1470⟩,⟨Z2371,(R Z6413 u85 85),Z2371,Z2371⟩,⟨Z3174,Z7459,Z3174,Z3174⟩⟩,⟨⟨Z755,Z4396,Z755,Z755⟩,⟨Z1636,Z5671,Z1636,Z1636⟩,⟨Z2541,Z7048,Z2541,Z2541⟩,⟨Z3294,(R Z7589 u85 85),Z3294,Z3294⟩⟩,⟨⟨(R u27 Z941 27),Z4556,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1898 101),Z5890,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2764,Z7151,Z2764,Z2764⟩,⟨Z3566,Z7809,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z300,Z3841,Z300,Z300⟩,⟨(R u27 Z1362 27),Z4724,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2257 108),Z6312,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2950 57),(R Z7330 u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z596 68),Z4190,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1513,(R Z5181 u14 14),Z1513,Z1513⟩,⟨Z2404,Z6502,Z2404,Z2404⟩,⟨Z3202,Z7488,Z3202,Z3202⟩⟩,⟨⟨Z777,Z4444,Z777,Z777⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5751,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2590 u116 116),Z7076,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3316,(R Z7618 u85 85),Z3316,Z3316⟩⟩,⟨⟨(R u88 Z1026 88),Z4592,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u37 Z1969 37),Z6112,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2806,Z7196,Z2806,Z2806⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1170 u24 24),Z4632,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z2032 u38 38),Z6158,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2859,(R Z7222 u85 85),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z443 65),Z4058,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1391 91),(R Z5083 u14 14),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2278 37),(R Z6350 u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7408,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z666,Z4272,Z666,Z666⟩,⟨(R u27 Z1559 27),Z5376,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2449,Z6570,Z2449,Z2449⟩,⟨Z3260,Z7526,Z3260,Z3260⟩⟩,⟨⟨Z822,Z4492,Z822,Z822⟩,⟨Z1817,Z5787,Z1817,Z1817⟩,⟨(R u52 Z2655 52),(R Z7102 u85 85),(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3417,Z7720,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3743,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u88 (R (R Z1250 u72 72) u86 86) 88),Z4664,(R u88 (R (R Z1250 u72 72) u86 86) 88),(R u88 (R (R Z1250 u72 72) u86 86) 88)⟩,⟨(R Z2140 u44 44),Z6201,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u88 Z2900 88),Z7290,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z504,Z4110,Z504,Z504⟩,⟨(R u91 Z1423 91),(R Z5128 u14 14),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2330,Z6389,Z2330,Z2330⟩,⟨(R u121 Z3132 121),Z7443,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z721 u70 70),Z4306,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u91 Z1597 91),Z5550,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2476,Z6628,Z2476,Z2476⟩,⟨Z3277,Z7558,Z3277,Z3277⟩⟩,⟨⟨Z911,Z4530,Z911,Z911⟩,⟨(R u37 Z1880 37),Z5854,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u52 Z2673 52),Z7134,(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨Z3514,Z7762,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3816,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨Z1330,Z4700,Z1330,Z1330⟩,⟨(R u108 Z2200 108),Z6276,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2937 121),Z7311,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4160 u14 14),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1495 u85 85),(R Z5159 u14 14),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2378,(R Z6420 u85 85),Z2378,Z2378⟩,⟨Z3187,Z7465,Z3187,Z3187⟩⟩,⟨⟨Z760,Z4410,Z760,Z760⟩,⟨(R u88 Z1646 88),Z5713,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u52 Z2555 52),Z7053,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3300,(R Z7595 u85 85),Z3300,Z3300⟩⟩,⟨⟨(R u91 Z971 91),Z4568,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1903 101),Z5910,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2774 u38 38),Z7162,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3572,Z7816,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3860,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u27 Z1368 27),Z4732,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2261 108),Z6320,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2954 57),Z7354,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u108 Z604 108),Z4220,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1529,(R Z5186 u14 14),Z1529,Z1529⟩,⟨Z2416,Z6516,Z2416,Z2416⟩,⟨Z3206,(R Z7493 u85 85),Z3206,Z3206⟩⟩,⟨⟨(R u8 Z785 8),Z4452,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R (R Z1734 u2 2) u38 38),Z5760,(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨Z2594,Z7081,Z2594,Z2594⟩,⟨Z3323,(R Z7624 u85 85),Z3323,Z3323⟩⟩,⟨⟨(R u22 Z1044 22),Z4600,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u37 Z1973 37),(R Z6117 u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2824,Z7201,Z2824,Z2824⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1182 88),Z4640,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R Z2060 u72 72),Z6164,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u52 Z2864 52),Z7240,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z459,Z4084,Z459,Z459⟩,⟨(R u27 Z1395 27),(R Z5087 u14 14),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2296 37),Z6362,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7413 u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z698,Z4280,Z698,Z698⟩,⟨(R u27 Z1566 27),Z5381,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2457 u44 44),Z6593,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3265,Z7531,Z3265,Z3265⟩⟩,⟨⟨(R Z828 u72 72),Z4504,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u52 Z1824 52),Z5813,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2659 52),Z7118,(R u52 Z2659 52),(R u52 Z2659 52)⟩,⟨Z3434,Z7730,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3749,Z88,Z88⟩,⟨Z1254,Z4672,Z1254,Z1254⟩,⟨(R u108 Z2154 108),Z6221,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2915 57),(R Z7294 u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z509,Z4118,Z509,Z509⟩,⟨(R u91 Z1427 91),(R Z5136 u14 14),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2350 u38 38),Z6394,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3142 121),Z7448,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z728,Z4370,Z728,Z728⟩,⟨Z1625,Z5594,Z1625,Z1625⟩,⟨(R u108 Z2480 108),Z6701,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3281,(R Z7579 u85 85),Z3281,Z3281⟩⟩,⟨⟨Z929,Z4538,Z929,Z929⟩,⟨(R u101 Z1890 101),Z5865,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2716 37),Z7139,(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3524,Z7773,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3823,(R (R u68 Z188 68) u72 72),(R (R u68 Z188 68) u72 72)⟩,⟨Z1347,Z4708,Z1347,Z1347⟩,⟨Z2222,Z6294,Z2222,Z2222⟩,⟨(R u121 Z2941 121),Z7317,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R Z4172 u14 14),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1500,(R Z5172 u14 14),Z1500,Z1500⟩,⟨Z2382,(R Z6438 u85 85),Z2382,Z2382⟩,⟨Z3194,Z7476,Z3194,Z3194⟩⟩,⟨⟨Z766,Z4420,Z766,Z766⟩,⟨(R u88 Z1650 88),Z5735,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2574,Z7060,Z2574,Z2574⟩,⟨Z3304,(R Z7602 u85 85),Z3304,Z3304⟩⟩,⟨⟨(R u91 Z980 91),Z4576,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1934 101),Z5942,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2791,Z7170,Z2791,Z2791⟩,Z3579⟩⟩,⟨⟨⟨(R Z349 u72 72),Z3864,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u91 Z1378 91),Z5053,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2265 108),Z6330,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2974 121),Z7372,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z4232,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨Z1536,(R Z5191 u14 14),Z1536,Z1536⟩,⟨Z2430,Z6530,Z2430,Z2430⟩,⟨Z3210,(R Z7499 u85 85),Z3210,Z3210⟩⟩,⟨⟨(R u8 Z795 8),Z4460,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1760,Z5771,Z1760,Z1760⟩,⟨(R Z2641 u116 116),Z7086,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3333,Z7692,Z3333,Z3333⟩⟩,⟨⟨(R u22 Z1100 22),Z4608,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u101 Z1987 101),Z6128,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2831,Z7206,Z2831,Z2831⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3708,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1194,Z4648,Z1194,Z1194⟩,⟨(R u57 Z2067 57),Z6169,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u52 Z2871 52),Z7257,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R Z483 u2 2),Z4094,(R Z483 u2 2),(R Z483 u2 2)⟩,⟨(R u27 Z1399 27),(R Z5110 u14 14),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2310 101),Z6368,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u108 Z3094 108),(R Z7418 u85 85),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z704,Z4290,Z704,Z704⟩,⟨(R u91 Z1580 91),Z5405,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2465,Z6610,Z2465,Z2465⟩,⟨Z3269,Z7541,Z3269,Z3269⟩⟩,⟨⟨(R u65 Z866 65),Z4514,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u68 Z1848 68),Z5846,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u52 Z2663 52),Z7123,(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3443,Z7738,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3758,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4682,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2158 108),Z6234,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2929 57),Z7299,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4128 u14 14),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1446,(R Z5146 u14 14),Z1446,Z1446⟩,⟨(R (R Z2355 u14 14) u38 38),(R Z6406 u85 85),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨Z3155,Z7453,Z3155,Z3155⟩⟩,⟨⟨Z751,Z4384,Z751,Z751⟩,⟨(R Z1630 u24 24),Z5616,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u121 Z2516 121),Z7042,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3288,(R Z7585 u85 85),Z3288,Z3288⟩⟩,⟨⟨Z933,Z4546,Z933,Z933⟩,⟨(R u101 Z1894 101),Z5871,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2740 101),Z7146,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3539,Z7803,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u72 72),Z3833,(R (R u68 Z192 68) u72 72),(R (R u68 Z192 68) u72 72)⟩,⟨Z1355,Z4716,Z1355,Z1355⟩,⟨(R u108 Z2253 108),(R Z6300 u85 85),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z2946,(R Z7324 u85 85),Z2946,Z2946⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R Z4180 u14 14),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u22 Z1505 22),(R Z5177 u14 14),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2389,(R Z6444 u85 85),Z2389,Z2389⟩,⟨Z3198,Z7481,Z3198,Z3198⟩⟩,⟨⟨Z773,Z4432,Z773,Z773⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5747,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2586,Z7071,Z2586,Z2586⟩,⟨Z3312,(R Z7607 u85 85),Z3312,Z3312⟩⟩,⟨⟨(R (R Z1010 u4 4) u24 24),Z4584,(R (R Z1010 u4 4) u24 24),(R (R Z1010 u4 4) u24 24)⟩,⟨Z1958,Z6104,Z1958,Z1958⟩,⟨(R Z2802 u86 86),Z7188,(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3594⟩⟩,⟨⟨⟨(R u8 (R u6 Z357 6) 8),Z3876,(R u8 (R u6 Z357 6) 8),(R u8 (R u6 Z357 6) 8)⟩,⟨(R u91 Z1382 91),(R Z5066 u14 14),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2269 108),Z6340,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2978 121),Z7396,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z634,Z4250,Z634,Z634⟩,⟨Z1545,Z5234,Z1545,Z1545⟩,⟨Z2434,Z6540,Z2434,Z2434⟩,⟨Z3234,Z7516,Z3234,Z3234⟩⟩,⟨⟨Z806,Z4468,Z806,Z806⟩,⟨Z1765,Z5775,Z1765,Z1765⟩,⟨Z2646,Z7092,Z2646,Z2646⟩,⟨Z3343,Z7699,Z3343,Z3343⟩⟩,⟨⟨(R u22 Z1104 22),Z4616,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u101 Z1997 101),Z6137,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2841,Z7212,Z2841,Z2841⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3663,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z1148,Z4626,Z1148,Z1148⟩,⟨Z2011,Z6149,Z2011,Z2011⟩,⟨Z2856,(R Z7218 u85 85),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z434 65),Z3886,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1388 91),(R Z5078 u14 14),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2274 108),Z6346,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2999,Z7403,Z2999,Z2999⟩⟩,⟨⟨Z647,Z4266,Z647,Z647⟩,⟨(R Z1552 u86 86),Z5366,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2443,Z6562,Z2443,Z2443⟩,⟨Z3257,Z7522,Z3257,Z3257⟩⟩,⟨⟨Z815,Z4482,Z815,Z815⟩,⟨Z1813,Z5782,Z1813,Z1813⟩,⟨(R u52 Z2652 52),(R Z7098 u85 85),(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3412,Z7709,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3724,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1245 88),Z4658,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2117,Z6178,Z2117,Z2117⟩,⟨Z2893,Z7278,Z2893,Z2893⟩⟩,⟨⟨Z498,Z4104,Z498,Z498⟩,⟨(R u27 Z1404 27),(R Z5117 u14 14),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2320 101),Z6378,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3112 57),Z7436,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z716,Z4300,Z716,Z716⟩,⟨(R u91 Z1591 91),Z5415,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 Z2473 108),Z6621,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3274,Z7554,Z3274,Z3274⟩⟩,⟨⟨Z898,Z4524,Z898,Z898⟩,⟨(R u68 Z1857 68),Z5851,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u52 Z2668 52),Z7129,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3495,Z7747,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3795,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1307,Z4692,Z1307,Z1307⟩,⟨(R Z2194 u44 44),Z6249,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2934 121),(R Z7307 u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4150 u14 14),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1477,(R Z5154 u14 14),Z1477,Z1477⟩,⟨Z2374,(R Z6414 u85 85),Z2374,Z2374⟩,⟨Z3180,Z7460,Z3180,Z3180⟩⟩,⟨⟨Z757,Z4400,Z757,Z757⟩,⟨(R u88 Z1640 88),Z5695,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u52 Z2544 52),Z7050,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3295,(R Z7591 u85 85),Z3295,Z3295⟩⟩,⟨⟨(R u27 Z945 27),Z4560,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1899 101),Z5894,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u22 Z2766 22),Z7158,(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3568,Z7810,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3854,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u27 Z1363 27),Z4726,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2258 108),Z6313,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2951 57),(R Z7331 u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4212,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u22 Z1515 22),(R Z5182 u14 14),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2406,Z6504,Z2406,Z2406⟩,⟨Z3203,(R Z7490 u85 85),Z3203,Z3203⟩⟩,⟨⟨(R u8 Z782 8),Z4446,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5752,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2591 u116 116),Z7077,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3317,(R Z7620 u85 85),Z3317,Z3317⟩⟩,⟨⟨(R u88 (R u68 Z1027 68) 88),Z4594,(R u88 (R u68 Z1027 68) 88),(R u88 (R u68 Z1027 68) 88)⟩,⟨(R u37 Z1970 37),Z6113,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2811,Z7197,Z2811,Z2811⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1173 u24 24),Z4634,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2054,Z6160,Z2054,Z2054⟩,⟨(R u52 Z2860 52),(R Z7224 u85 85),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u65 Z447 65),Z4070,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1392 91),(R Z5084 u14 14),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2285 37),(R Z6352 u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7409,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z668,Z4274,Z668,Z668⟩,⟨(R u27 Z1560 27),Z5377,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2450,Z6572,Z2450,Z2450⟩,⟨Z3262,Z7528,Z3262,Z3262⟩⟩,⟨⟨(R Z824 u72 72),Z4496,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1818,Z5788,Z1818,Z1818⟩,⟨(R u52 Z2656 52),(R Z7104 u85 85),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3418,Z7722,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3745,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R (R Z1251 u72 72) u86 86) 88),Z4666,(R u88 (R (R Z1251 u72 72) u86 86) 88),(R u88 (R (R Z1251 u72 72) u86 86) 88)⟩,⟨(R u108 Z2144 108),Z6202,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u88 Z2901 88),Z7291,(R u88 Z2901 88),(R u88 Z2901 88)⟩⟩,⟨⟨Z506,Z4112,Z506,Z506⟩,⟨(R u91 Z1424 91),(R Z5131 u14 14),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2332,Z6390,Z2332,Z2332⟩,⟨(R u121 Z3136 121),Z7444,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z722 u70 70),Z4308,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u91 Z1598 91),Z5574,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2477,Z6653,Z2477,Z2477⟩,⟨Z3278,Z7565,Z3278,Z3278⟩⟩,⟨⟨Z913,Z4532,Z913,Z913⟩,⟨(R u37 Z1885 37),Z5857,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2700,Z7135,Z2700,Z2700⟩,⟨Z3519,Z7767,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3818,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1331,Z4702,Z1331,Z1331⟩,⟨(R u108 Z2201 108),Z6281,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2938 121),Z7312,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4162 u14 14),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1496,(R Z5163 u14 14),Z1496,Z1496⟩,⟨Z2379,(R Z6425 u85 85),Z2379,Z2379⟩,⟨Z3188,Z7466,Z3188,Z3188⟩⟩,⟨⟨Z761,Z4412,Z761,Z761⟩,⟨(R u88 Z1647 88),Z5714,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u52 Z2557 52),Z7054,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3301,(R Z7596 u85 85),Z3301,Z3301⟩⟩,⟨⟨(R u91 Z973 91),Z4570,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1904 101),Z5918,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2780,Z7164,Z2780,Z2780⟩,⟨Z3574,Z7817,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z346,Z3861,Z346,Z346⟩,⟨(R u27 Z1369 27),Z5015,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2262 108),Z6325,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2955 57),Z7357,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z605 68),Z4222,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1530,(R Z5187 u14 14),Z1530,Z1530⟩,⟨Z2418,Z6525,Z2418,Z2418⟩,⟨Z3207,(R Z7495 u85 85),Z3207,Z3207⟩⟩,⟨⟨(R u8 Z786 8),Z4454,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R (R Z1735 u2 2) u38 38),Z5767,(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨(R u52 Z2598 52),(R Z7082 u85 85),(R u52 Z2598 52),(R u52 Z2598 52)⟩,⟨Z3326,(R Z7632 u85 85),Z3326,Z3326⟩⟩,⟨⟨(R u22 Z1047 22),Z4602,(R u22 Z1047 22),(R u22 Z1047 22)⟩,⟨(R u37 Z1974 37),(R Z6118 u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2827,(R Z7202 u85 85),Z2827,Z2827⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3692,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1183 88),Z4642,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R Z2061 u72 72),Z6165,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R u52 Z2865 52),Z7247,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z475,Z4086,Z475,Z475⟩,⟨(R u27 Z1396 27),(R Z5105 u14 14),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2299,Z6364,Z2299,Z2299⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7414 u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z700,Z4282,Z700,Z700⟩,⟨(R u27 Z1570 27),Z5401,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2458 u44 44),Z6605,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3266,Z7533,Z3266,Z3266⟩⟩,⟨⟨(R Z829 u72 72),Z4508,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u52 Z1830 52),Z5829,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2660 52),Z7119,(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3437,Z7731,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3750,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4676,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2155 108),Z6224,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2918 57),Z7296,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z510,Z4120,Z510,Z510⟩,⟨(R u91 Z1428 91),(R Z5137 u14 14),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2351 u14 14) u38 38),Z6396,(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨(R u121 Z3144 121),Z7450,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z729,Z4372,Z729,Z729⟩,⟨(R Z1627 u24 24),Z5596,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2481,Z7038,Z2481,Z2481⟩,⟨Z3282,(R Z7580 u85 85),Z3282,Z3282⟩⟩,⟨⟨(R Z930 u86 86),Z4540,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u101 Z1891 101),Z5866,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2729 101),Z7142,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3525,Z7774,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3824,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨Z1350,Z4710,Z1350,Z1350⟩,⟨(R u108 Z2250 108),Z6296,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2942 121),Z7318,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4174 u14 14),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1501,(R Z5173 u14 14),Z1501,Z1501⟩,⟨Z2385,(R Z6440 u85 85),Z2385,Z2385⟩,⟨Z3195,Z7477,Z3195,Z3195⟩⟩,⟨⟨Z768,Z4422,Z768,Z768⟩,⟨(R u88 Z1652 88),Z5736,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2577,Z7065,Z2577,Z2577⟩,⟨Z3305,(R Z7603 u85 85),Z3305,Z3305⟩⟩,⟨⟨(R u91 Z982 91),Z4578,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1936 101),Z5946,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2796,Z7171,Z2796,Z2796⟩,Z3589⟩⟩,⟨⟨⟨(R Z350 u72 72),Z3866,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u91 Z1379 91),(R Z5057 u14 14),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2266 108),Z6332,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2975 121),Z7374,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z4240,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1538,(R Z5192 u14 14),Z1538,Z1538⟩,⟨Z2431,Z6532,Z2431,Z2431⟩,⟨Z3211,(R Z7500 u85 85),Z3211,Z3211⟩⟩,⟨⟨Z796,Z4462,Z796,Z796⟩,⟨Z1761,Z5772,Z1761,Z1761⟩,⟨(R Z2642 u116 116),Z7087,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3337,Z7694,Z3337,Z3337⟩⟩,⟨⟨(R u22 (R u6 Z1101 6) 22),Z4610,(R u22 (R u6 Z1101 6) 22),(R u22 (R u6 Z1101 6) 22)⟩,⟨(R u101 Z1988 101),Z6132,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2832,Z7207,Z2832,Z2832⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3713,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1200 u85 85),Z4650,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u57 Z2070 57),Z6173,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u52 Z2876 52),Z7262,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R (R Z484 u2 2) u14 14),Z4096,(R (R Z484 u2 2) u14 14),(R (R Z484 u2 2) u14 14)⟩,⟨(R u27 Z1400 27),(R Z5112 u14 14),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2311 101),Z6369,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u108 Z3097 108),(R Z7420 u85 85),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z707,Z4292,Z707,Z707⟩,⟨(R u91 Z1584 91),Z5408,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2466 108),Z6612,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3270,Z7543,Z3270,Z3270⟩⟩,⟨⟨(R Z878 u85 85),Z4516,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u108 Z1849 108),Z5847,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u52 Z2664 52),Z7125,(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3445,Z7742,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3760,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4684,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2162,Z6237,Z2162,Z2162⟩,⟨(R u121 Z2930 121),Z7302,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4136 u14 14),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1447,(R Z5149 u14 14),Z1447,Z1447⟩,⟨Z2359,(R Z6408 u85 85),Z2359,Z2359⟩,⟨Z3158,Z7455,Z3158,Z3158⟩⟩,⟨⟨Z752,Z4386,Z752,Z752⟩,⟨(R Z1631 u24 24),Z5649,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u121 Z2523 121),Z7043,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3291,(R Z7586 u85 85),Z3291,Z3291⟩⟩,⟨⟨(R Z934 u86 86),Z4548,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u101 Z1895 101),Z5872,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2753,Z7147,Z2753,Z2753⟩,⟨Z3540,Z7805,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u72 72),Z3835,(R (R u68 Z193 68) u72 72),(R (R u68 Z193 68) u72 72)⟩,⟨Z1356,Z4718,Z1356,Z1356⟩,⟨(R u108 Z2254 108),Z6305,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2947 57),(R Z7326 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z592,(R Z4182 u14 14),Z592,Z592⟩,⟨Z1507,(R Z5178 u14 14),Z1507,Z1507⟩,⟨Z2392,(R Z6445 u85 85),Z2392,Z2392⟩,⟨Z3199,Z7482,Z3199,Z3199⟩⟩,⟨⟨Z774,Z4436,Z774,Z774⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5748,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2587,Z7072,Z2587,Z2587⟩,⟨Z3313,(R Z7609 u85 85),Z3313,Z3313⟩⟩,⟨⟨(R u88 Z1016 88),Z4586,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u37 Z1959 37),Z6106,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2803 u86 86),Z7192,(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3596⟩⟩,⟨⟨⟨(R u8 (R u6 Z368 6) 8),Z3879,(R u8 (R u6 Z368 6) 8),(R u8 (R u6 Z368 6) 8)⟩,⟨(R u91 Z1383 91),(R Z5070 u14 14),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2270 108),Z6341,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2979 121),(R Z7398 u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z639 u5 5) u14 14),Z4252,(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨(R Z1547 u86 86),Z5273,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2435,Z6552,Z2435,Z2435⟩,⟨Z3239,Z7517,Z3239,Z3239⟩⟩,⟨⟨Z807,Z4472,Z807,Z807⟩,⟨Z1773,Z5776,Z1773,Z1773⟩,⟨(R u52 Z2648 52),Z7093,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3382,Z7702,Z3382,Z3382⟩⟩,⟨⟨(R u22 (R u6 Z1105 6) 22),Z4618,(R u22 (R u6 Z1105 6) 22),(R u22 (R u6 Z1105 6) 22)⟩,⟨(R u101 Z1998 101),Z6138,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2850,Z7213,Z2850,Z2850⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1164,Z4628,Z1164,Z1164⟩,⟨(R u8 Z2030 8),Z6150,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2857,(R Z7219 u85 85),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z437 65),Z3891,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1389 91),(R Z5081 u14 14),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2275 108),Z6348,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7405,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z656,Z4268,Z656,Z656⟩,⟨(R u27 Z1554 27),Z5370,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2444,Z6564,Z2444,Z2444⟩,⟨Z3258,Z7523,Z3258,Z3258⟩⟩,⟨⟨Z816,Z4486,Z816,Z816⟩,⟨Z1814,Z5783,Z1814,Z1814⟩,⟨(R u52 Z2653 52),(R Z7099 u85 85),(R u52 Z2653 52),(R u52 Z2653 52)⟩,⟨Z3413,Z7710,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3737,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u88 (R (R Z1248 u72 72) u86 86) 88),Z4660,(R u88 (R (R Z1248 u72 72) u86 86) 88),(R u88 (R (R Z1248 u72 72) u86 86) 88)⟩,⟨Z2135,(R Z6181 u85 85),Z2135,Z2135⟩,⟨(R u88 Z2894 88),Z7280,(R u88 Z2894 88),(R u88 Z2894 88)⟩⟩,⟨⟨Z499,Z4106,Z499,Z499⟩,⟨(R u91 Z1421 91),(R Z5125 u14 14),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2322 101),Z6380,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3117 57),Z7439,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z718 u70 70),Z4302,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u91 Z1592 91),Z5417,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2474 108),Z6624,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3275,Z7555,Z3275,Z3275⟩⟩,⟨⟨(R u22 Z901 22),Z4526,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5852,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R u52 Z2670 52),Z7131,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3509,Z7756,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1324,Z4696,Z1324,Z1324⟩,⟨(R Z2195 u44 44),Z6257,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2935 121),Z7309,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4152 u14 14),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1483,(R Z5155 u14 14),Z1483,Z1483⟩,⟨Z2376,(R Z6417 u85 85),Z2376,Z2376⟩,⟨Z3183,Z7462,Z3183,Z3183⟩⟩,⟨⟨Z758,Z4404,Z758,Z758⟩,⟨(R u88 Z1641 88),Z5711,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u52 Z2553 52),Z7051,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3297,(R Z7592 u85 85),Z3297,Z3297⟩⟩,⟨⟨(R u27 Z954 27),Z4562,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1901 101),Z5898,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u22 Z2768 22),Z7160,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3569,Z7811,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3858,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u27 Z1365 27),Z4728,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2259 108),Z6317,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2952 57),Z7345,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z602 68),Z4216,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u22 Z1518 22),(R Z5183 u14 14),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2411,Z6509,Z2411,Z2411⟩,⟨Z3204,(R Z7491 u85 85),Z3204,Z3204⟩⟩,⟨⟨Z783,Z4448,Z783,Z783⟩,⟨Z1712,Z5757,Z1712,Z1712⟩,⟨Z2592,Z7079,Z2592,Z2592⟩,⟨Z3319,(R Z7621 u85 85),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z1029 68),Z4596,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 Z1971 37),Z6114,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2813,Z7199,Z2813,Z2813⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1180 88),Z4636,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2058,Z6161,Z2058,Z2058⟩,⟨Z2861,(R Z7225 u85 85),Z2861,Z2861⟩⟩,⟨⟨(R u65 Z450 65),Z4078,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1393 91),(R Z5085 u14 14),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2291 37),Z6357,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7410,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z669,Z4276,Z669,Z669⟩,⟨(R u27 Z1564 27),Z5378,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2451,Z6577,Z2451,Z2451⟩,⟨Z3263,Z7529,Z3263,Z3263⟩⟩,⟨⟨(R Z825 u72 72),Z4500,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1819,Z5797,Z1819,Z1819⟩,⟨(R u52 Z2657 52),(R Z7105 u85 85),(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3432,Z7724,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3746,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R Z1252 u72 72) 88),Z4668,(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨(R u108 Z2145 108),Z6204,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u88 Z2905 88),Z7292,(R u88 Z2905 88),(R u88 Z2905 88)⟩⟩,⟨⟨Z507,Z4114,Z507,Z507⟩,⟨(R u91 Z1425 91),(R Z5132 u14 14),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2335,Z6392,Z2335,Z2335⟩,⟨(R u121 Z3137 121),Z7445,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z723 u70 70),Z4310,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1606,Z5577,Z1606,Z1606⟩,⟨(R u108 Z2478 108),Z6664,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3279,Z7566,Z3279,Z3279⟩⟩,⟨⟨Z918,Z4534,Z918,Z918⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5860,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u37 Z2703 37),Z7136,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3521,Z7770,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3820,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨Z1344,Z4704,Z1344,Z1344⟩,⟨(R u108 Z2203 108),Z6284,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2939 121),Z7314,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z560,(R Z4164 u14 14),Z560,Z560⟩,⟨(R Z1498 u85 85),(R Z5165 u14 14),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2380,(R Z6429 u85 85),Z2380,Z2380⟩,⟨Z3192,Z7467,Z3192,Z3192⟩⟩,⟨⟨Z764,Z4416,Z764,Z764⟩,⟨Z1648,Z5716,Z1648,Z1648⟩,⟨Z2560,(R Z7055 u85 85),Z2560,Z2560⟩,⟨Z3302,(R Z7597 u85 85),Z3302,Z3302⟩⟩,⟨⟨(R u91 Z977 91),Z4572,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1932 101),Z5922,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2781,Z7165,Z2781,Z2781⟩,⟨Z3575,Z7836,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3862,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u27 Z1372 27),Z5016,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2263 108),Z6328,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2956 57),Z7359,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4226,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨Z1532,(R Z5189 u14 14),Z1532,Z1532⟩,⟨Z2427,Z6526,Z2427,Z2427⟩,⟨Z3208,(R Z7496 u85 85),Z3208,Z3208⟩⟩,⟨⟨Z787,Z4456,Z787,Z787⟩,⟨(R (R Z1737 u2 2) u38 38),Z5768,(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨(R u52 Z2600 52),Z7084,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3327,Z7688,Z3327,Z3327⟩⟩,⟨⟨(R u22 Z1051 22),Z4604,(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨(R u101 Z1985 101),(R Z6120 u85 85),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2829,Z7204,Z2829,Z2829⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3694,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1184 88),Z4644,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z2062 u72 72),Z6166,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨Z2867,Z7249,Z2867,Z2867⟩⟩,⟨⟨(R (R Z480 u2 2) u14 14),Z4088,(R (R Z480 u2 2) u14 14),(R (R Z480 u2 2) u14 14)⟩,⟨(R u27 Z1397 27),(R Z5108 u14 14),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2304 101),Z6365,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3052,(R Z7415 u85 85),Z3052,Z3052⟩⟩,⟨⟨Z701,Z4286,Z701,Z701⟩,⟨(R u27 Z1571 27),Z5403,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2462 108),Z6608,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3267,Z7536,Z3267,Z3267⟩⟩,⟨⟨Z830,Z4510,Z830,Z830⟩,⟨Z1845,Z5840,Z1845,Z1845⟩,⟨(R u52 Z2661 52),Z7120,(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3439,Z7732,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3752,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4678,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2156 108),Z6225,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2925 57),Z7297,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z511,(R Z4124 u14 14),Z511,Z511⟩,⟨(R u91 Z1429 91),(R Z5142 u14 14),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2353 u14 14) u38 38),Z6397,(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨(R u121 Z3149 121),Z7451,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z733,Z4376,Z733,Z733⟩,⟨(R Z1628 u24 24),Z5606,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2485,Z7039,Z2485,Z2485⟩,⟨Z3283,(R Z7582 u85 85),Z3283,Z3283⟩⟩,⟨⟨(R Z931 u86 86),Z4542,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u101 Z1892 101),Z5869,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2732 101),Z7143,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3536,Z7775,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3825,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨Z1351,Z4712,Z1351,Z1351⟩,⟨(R u108 Z2251 108),(R Z6297 u85 85),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2943 121),(R Z7322 u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z4176 u14 14),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u22 Z1502 22),(R Z5175 u14 14),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2386,(R Z6441 u85 85),Z2386,Z2386⟩,⟨Z3196,Z7478,Z3196,Z3196⟩⟩,⟨⟨Z771,Z4426,Z771,Z771⟩,⟨Z1655,Z5737,Z1655,Z1655⟩,⟨Z2584,Z7068,Z2584,Z2584⟩,⟨Z3306,(R Z7604 u85 85),Z3306,Z3306⟩⟩,⟨⟨Z985,Z4580,Z985,Z985⟩,⟨(R u101 Z1937 101),Z5950,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2800,Z7172,Z2800,Z2800⟩,Z3591⟩⟩,⟨⟨⟨Z352,Z3868,Z352,Z352⟩,⟨(R u91 Z1380 91),(R Z5063 u14 14),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2267 108),Z6337,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2976 121),Z7375,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z618,Z4242,Z618,Z618⟩,⟨Z1539,Z5230,Z1539,Z1539⟩,⟨Z2432,Z6536,Z2432,Z2432⟩,⟨Z3219,Z7512,Z3219,Z3219⟩⟩,⟨⟨(R u8 Z797 8),Z4464,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1762,Z5773,Z1762,Z1762⟩,⟨(R Z2644 u116 116),Z7089,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3339,Z7696,Z3339,Z3339⟩⟩,⟨⟨(R u22 Z1102 22),Z4612,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u101 Z1995 101),Z6133,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2837,Z7209,Z2837,Z2837⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3716,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1232 88),Z4652,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u121 Z2093 121),Z6174,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2887,Z7269,Z2887,Z2887⟩⟩,⟨⟨(R (R Z485 u2 2) u14 14),Z4098,(R (R Z485 u2 2) u14 14),(R (R Z485 u2 2) u14 14)⟩,⟨(R u27 Z1401 27),(R Z5113 u14 14),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2313 101),Z6370,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3100 u116 116),(R Z7421 u85 85),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z709,Z4294,Z709,Z709⟩,⟨(R u91 Z1585 91),Z5409,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2468 108),Z6617,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3271,Z7544,Z3271,Z3271⟩⟩,⟨⟨Z883,Z4518,Z883,Z883⟩,⟨(R u68 Z1851 68),Z5848,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u52 Z2665 52),Z7126,(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3446,Z7743,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3762,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4686,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2168,Z6238,Z2168,Z2168⟩,⟨(R u121 Z2931 121),Z7304,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4140 u14 14),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1455,(R Z5151 u14 14),Z1455,Z1455⟩,⟨Z2365,(R Z6410 u85 85),Z2365,Z2365⟩,⟨Z3161,Z7456,Z3161,Z3161⟩⟩,⟨⟨Z753,Z4388,Z753,Z753⟩,⟨(R Z1632 u24 24),Z5657,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨(R u121 Z2529 121),Z7044,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3292,(R Z7587 u85 85),Z3292,Z3292⟩⟩,⟨⟨(R Z935 u86 86),Z4550,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u101 Z1896 101),Z5882,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u22 Z2760 22),Z7149,(R u22 Z2760 22),(R u22 Z2760 22)⟩,⟨Z3563,Z7806,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3837,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1357,Z4720,Z1357,Z1357⟩,⟨(R u108 Z2255 108),Z6308,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2948 57),(R Z7327 u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z593 68),(R Z4184 u14 14),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u22 Z1509 22),(R Z5179 u14 14),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2398,Z6496,Z2398,Z2398⟩,⟨Z3200,Z7486,Z3200,Z3200⟩⟩,⟨⟨Z775,Z4438,Z775,Z775⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5749,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2588 u116 116),Z7073,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3314,(R Z7610 u85 85),Z3314,Z3314⟩⟩,⟨⟨(R u68 Z1018 68),Z4588,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1960 37),Z6109,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2804 u86 86),Z7193,(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3613⟩⟩,⟨⟨⟨(R (R u8 (R Z378 u4 4) 8) u24 24),Z3880,(R (R u8 (R Z378 u4 4) 8) u24 24),(R (R u8 (R Z378 u4 4) 8) u24 24)⟩,⟨(R u91 Z1384 91),(R Z5072 u14 14),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2271 108),Z6342,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2980 121),Z7400,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u14 14),Z4258,(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,⟨(R Z1548 u86 86),Z5302,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2437,Z6558,Z2437,Z2437⟩,⟨Z3245,Z7519,Z3245,Z3245⟩⟩,⟨⟨Z809,Z4476,Z809,Z809⟩,⟨Z1786,Z5778,Z1786,Z1786⟩,⟨(R u52 Z2649 52),Z7094,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3384,Z7704,Z3384,Z3384⟩⟩,⟨⟨(R u22 (R u6 Z1112 6) 22),Z4620,(R u22 (R u6 Z1112 6) 22),(R u22 (R u6 Z1112 6) 22)⟩,⟨(R u101 Z1999 101),Z6140,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2853,Z7214,Z2853,Z2853⟩,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28646 ok28646)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def s31512 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105473) (lf 57349) (lf 57349)) (node (lf 11208532131) (lf 1116999921649516590) (lf 11208532131) (lf 11208532131)) (node (lf 1630403) (lf 8486529189186280128556) (lf 1630403) (lf 1630403)) (node (lf 106993846205060452603936802) (lf 8560289127390813863950) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 110511187370119) (lf 3326241) (lf 110511187370119) (lf 110511187370119)) (node (lf 12550774947) (lf 1144040762276560998) (lf 12550774947) (lf 12550774947)) (node (lf 1794255) (lf 16577003528) (lf 1794255) (lf 1794255)) (node (lf 13282128667113555558440) (lf 7231970443788607258660) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7822122132367603810436) (lf 3195229) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730989123072213014) (lf 9371720694350722990108) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14295916741) (lf 7231763262812585050120) (lf 14295916741) (lf 14295916741)) (lf 1941737)) (node (node (lf 6241361941) (lf 878300893584719896) (lf 6241361941) (lf 6241361941)) (node (lf 68723570810925) (lf 9298023791147809767454) (lf 68723570810925) (lf 68723570810925)) (node (lf 9224371956933029675162) (lf 107761535320076) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17249018041))) (node (node (node (lf 1597575) (lf 17249067257) (lf 1597575) (lf 1597575)) (node (lf 99517413499043) (lf 1008913531397734458) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687899719) (lf 9371846811632964010042) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678058756990325784612) (lf 7231862348601457147924) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 94568470126724) (lf 3424565) (lf 94568470126724) (lf 94568470126724)) (node (lf 12684992653) (lf 7379472332187444281368) (lf 12684992653) (lf 12684992653)) (node (lf 14832738501) (lf 1112496870032703508) (lf 14832738501) (lf 14832738501)) (node (lf 7449976939) (lf 122058944790596) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671546503) (lf 3359079) (lf 10671546503) (lf 10671546503)) (node (lf 1515577) (lf 9297996768450533867548) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672278) (lf 90169080578056) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2023635)) (node (node (lf 121508719730837) (lf 878304192388087836) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472877) (lf 9371720700947792756776) (lf 139101174472877) (lf 139101174472877)) (node (lf 123709890928797) (lf 8560289126291302236172) (lf 123709890928797) (lf 123709890928797)) (lf 9372081034554964132026))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 6912548903) (lf 1008916280780783688) (lf 6912548903) (lf 6912548903)) (node (lf 57729259970569) (lf 9298113886230101524552) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041039229092) (lf 8707745989688981749780) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 122889) (lf 3350935) (lf 122889) (lf 122889)) (node (lf 16040583343) (lf 6420178592157042720796) (lf 16040583343) (lf 16040583343)) (node (lf 1695887) (lf 14899634270) (lf 1695887) (lf 1695887)) (node (lf 13429788191944845590572) (lf 127558247841886) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 828746454143238280) (lf 3342703) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526425) (lf 9371846795140289593372) (lf 12953526425) (lf 12953526425)) (node (lf 14430052505) (lf 7305793433487435923464) (lf 14430052505) (lf 14430052505)) (lf 7852564565)) (node (node (lf 105014032031887) (lf 1026927928028200990) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341807) (lf 8486529186987256873000) (lf 4228341807) (lf 4228341807)) (node (lf 105785658228184424664121374) (lf 6936714440123032567822) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 139105067049149))) (node (node (node (lf 10134560903) (lf 3195157) (lf 10134560903) (lf 10134560903)) (node (lf 10920940896786378440712) (lf 1026938375871692886) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1908937) (lf 9298185950421209350228) (lf 1908937) (lf 1908937)) (node (lf 9076870068535266394310) (lf 140747824168986) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 83417800140907063963435012) (lf 3195211) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93091568025198314593337364) (lf 8264898035527627112476) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 882808889044140092) (lf 14295916691) (lf 14295916691)) (node (lf 13503516619794991923246) (lf 8707755023276515573828) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 981886983952629915) (lf 3391869) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9224227824150620029082) (lf 9150620974244193681436) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1117015867253129368) (lf 7231790286609372577804) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 974951)) (node (node (lf 6509813785) (lf 1144021519011135528) (lf 6509813785) (lf 6509813785)) (node (lf 1581121) (lf 7822320301741961707564) (lf 1581121) (lf 1581121)) (node (lf 70925010329693) (lf 140747018862606) (lf 70925010329693) (lf 70925010329693)) (lf 9445872510601273245884)))) (node (node (node (node (lf 548869) (lf 70927023808609) (lf 548869) (lf 548869)) (node (lf 1859747) (lf 878307492533633076) (lf 1859747) (lf 1859747)) (node (lf 55531042054213) (lf 9298276000423524368428) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 9445777878926756741134) (lf 15504007331) (lf 15504007331))) (node (node (lf 756688309476966532) (lf 3326245) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128654538801314) (lf 5829873772398985314328) (lf 128654538801314) (lf 128654538801314)) (node (lf 1925339) (lf 1112473779751305228) (lf 1925339) (lf 1925339)) (node (lf 16712016103) (lf 8707863092075386617892) (lf 16712016103) (lf 16712016103))) (node (node (lf 7822230220957885309060) (lf 3342685) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515671) (lf 7895990175650529263644) (lf 1515671) (lf 1515671)) (node (lf 14832804037) (lf 6051198663690790535176) (lf 14832804037) (lf 14832804037)) (lf 958563)) (node (node (lf 33537050976269) (lf 954870333587488792) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557187757) (lf 9371846796239801221150) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332555767837) (lf 127552744914956) (lf 53332555767837) (lf 53332555767837)) (lf 8523849851))) (node (node (node (lf 873787397950718084) (lf 17249050873) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229469349) (lf 1144021520219095098) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821735768159698950) (lf 8486403099391829803072) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307497681061) (lf 120956211920916) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 918828892453707908) (lf 3359031) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130304812884133) (lf 9371720692151699734552) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832738445) (lf 16577232932) (lf 14832738445) (lf 14832738445)) (node (lf 1941739) (lf 140750642741316) (lf 1941739) (lf 1941739))) (node (node (lf 1253401) (lf 3309929) (lf 1253401) (lf 1253401)) (node (lf 8120639541) (lf 8265006121918684200988) (lf 8120639541) (lf 8120639541)) (node (lf 14430134471) (lf 107761266884616) (lf 14430134471) (lf 14430134471)) (lf 2056371)) (node (node (lf 990895282651873428) (lf 1008913529384468508) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 139100905971869) (lf 8412616109902717845544) (lf 139100905971869) (lf 139100905971869)) (node (lf 8265136760400524181660) (lf 8707908114877520871436) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70926889558125))) (node (node (node (lf 10000375941) (lf 3211529) (lf 10000375941) (lf 10000375941)) (node (lf 11342766215) (lf 1135017070347386952) (lf 11342766215) (lf 11342766215)) (node (lf 110514274869385) (lf 9371954905720602493000) (lf 110514274869385) (lf 110514274869385)) (node (lf 9003074085041038983332) (lf 8560289130689348747284) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1812111379) (lf 3195205) (lf 1812111379) (lf 1812111379)) (node (lf 1071961176664227982) (lf 7895918118056491204636) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040845519) (lf 16577790056) (lf 16040845519) (lf 16040845519)) (node (lf 13429788191944442740780) (lf 129757942218856) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 85232590831888008332066826) (lf 3539315) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622809) (lf 9298113862040845713436) (lf 16711622809) (lf 16711622809)) (node (lf 15101239449) (lf 8781641045777941495816) (lf 15101239449) (lf 15101239449)) (lf 16712114405)) (node (node (lf 122608365592719) (lf 878296496611885096) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341871) (lf 9372080988917983051816) (lf 8523341871) (lf 8523341871)) (node (lf 123710025162911) (lf 8191093037137563779086) (lf 123710025162911) (lf 123710025162911)) (lf 141304224653533))) (node (node (node (lf 11208351879) (lf 3326229) (lf 11208351879) (lf 11208351879)) (node (lf 101716168319113) (lf 1144031966183538774) (lf 101716168319113) (lf 101716168319113)) (node (lf 647245) (lf 9371981940512506298464) (lf 647245) (lf 647245)) (node (lf 9076870067985174806694) (lf 8560172040397571784730) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 83418980840616371656237060) (lf 3342675) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101716973625493) (lf 9297915703657241051164) (lf 101716973625493) (lf 101716973625493)) (node (lf 8043744303020015894674) (lf 5460866824533992112136) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114718439) (lf 8707908145663846449220) (lf 17114718439) (lf 17114718439))) (node (node (lf 1946378261) (lf 3359103) (lf 1946378261) (lf 1946378261)) (node (lf 35738222026781) (lf 9372080982320913285148) (lf 35738222026781) (lf 35738222026781)) (node (lf 8255152219) (lf 84671790792716) (lf 8255152219) (lf 8255152219)) (lf 2023655)) (node (node (lf 237593) (lf 1008913530458210348) (lf 237593) (lf 237593)) (node (lf 141300197728441) (lf 9298059827641410191404) (lf 141300197728441) (lf 141300197728441)) (node (lf 15101321437) (lf 8781496933888400261134) (lf 15101321437) (lf 15101321437)) (lf 70927023595583)))) (node (node (node (node (lf 548883) (lf 70926889590849) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 1026927929504596020) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681115943859833552900) (lf 9371846805035894243374) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 59930162520133) (lf 84672327663636) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 900812294652502150) (lf 3506473) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1417261) (lf 8264843990133075312664) (lf 1417261) (lf 1417261)) (node (lf 5167947789) (lf 990890333708189708) (lf 5167947789) (lf 5167947789)) (node (lf 15638241481) (lf 120958896275516) (lf 15638241481) (lf 15638241481))) (node (node (lf 5838659591) (lf 3293535) (lf 5838659591) (lf 5838659591)) (node (lf 1466519) (lf 9297942725255005323292) (lf 1466519) (lf 1466519)) (node (lf 14295802005) (lf 7305577260705321746440) (lf 14295802005) (lf 14295802005)) (lf 111830139851395718072385586)) (node (node (lf 86322065875085) (lf 1035935126880305176) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021045) (lf 9371954882630858309662) (lf 139100906021045) (lf 139100906021045)) (node (lf 105181121531399715726983244) (lf 7231970430594467725324) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 17114833147))) (node (node (node (lf 2483101701) (lf 17249018081) (lf 2483101701) (lf 2483101701)) (node (lf 6641602578041397330052) (lf 1008913531800387648) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466157489772093634) (lf 8486511185782886891584) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 134705812644037) (lf 130851816718356) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 96217938911367) (lf 3506487) (lf 96217938911367) (lf 96217938911367)) (node (lf 1433647) (lf 9298059816646293913624) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 16577429564) (lf 7449731143) (lf 7449731143)) (node (lf 1925347) (lf 129755660517446) (lf 1925347) (lf 1925347))) (node (node (lf 10330428896601853558792) (lf 3260781) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825541145) (lf 9371810766343270563868) (lf 3825541145) (lf 3825541145)) (node (lf 9076798001593970114710) (lf 127552476479496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2007157)) (node (node (lf 2080595991) (lf 1144021518205829148) (lf 2080595991) (lf 2080595991)) (node (lf 9298023808194401632412) (lf 9371846801737359360040) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9298167940976408625308) (lf 8191020979543525720078) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 68727329235005))) (node (node (node (lf 13221666949) (lf 3244301) (lf 13221666949) (lf 13221666949)) (node (lf 11745419399) (lf 963886881576763476) (lf 11745419399) (lf 11745419399)) (node (lf 15638012103) (lf 9371972920119112007752) (lf 15638012103) (lf 15638012103)) (node (lf 61029942616135) (lf 103364428267546) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14161191059) (lf 3342661) (lf 14161191059) (lf 14161191059)) (node (lf 1532083) (lf 9150296715071022415900) (lf 1532083) (lf 1532083)) (node (lf 1679561) (lf 16577822828) (lf 1679561) (lf 1679561)) (node (lf 16980484325) (lf 140753327095916) (lf 16980484325) (lf 16980484325))) (node (node (lf 102815008792731) (lf 3424633) (lf 102815008792731) (lf 102815008792731)) (node (lf 94905178124558541550665754) (lf 8486511165991677591580) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711950537) (lf 8781713103371979554824) (lf 16711950537) (lf 16711950537)) (lf 16980549845)) (node (node (lf 999903581552459918) (lf 900827139132686376) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575583) (lf 7379562415175108132908) (lf 12953575583) (lf 12953575583)) (node (lf 140202699579551) (lf 103363622961166) (lf 140202699579551) (lf 140202699579551)) (lf 139104664527037))) (node (node (node (lf 7305658333200028598407) (lf 3490073) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 828755251310133384) (lf 1135030264486920288) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 876623) (lf 9150621013826612281444) (lf 876623) (lf 876623)) (node (lf 57731273498665) (lf 107763145932836) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 117110136283283) (lf 3490133) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702859460757) (lf 7084324429206577840156) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327672045637) (lf 8117197971152999383048) (lf 64327672045637) (lf 64327672045637)) (node (lf 131407411994799) (lf 8781713150650979549278) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 15944730714125) (lf 3506559) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860085) (lf 9371720695450234617886) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832853203) (lf 8191048000041778364428) (lf 14832853203) (lf 14832853203)) (lf 113643749955258445950943288)) (node (node (lf 794653) (lf 1135014320024813612) (lf 794653) (lf 794653)) (node (lf 140750441922748) (lf 9298113870836938735660) (lf 140750441922748) (lf 140750441922748)) (node (lf 17248821471) (lf 8117459183229922230286) (lf 17248821471) (lf 17248821471)) (lf 115457138711704186634616894)))) (node (node (node (node (lf 1335429) (lf 14167680482238421270592) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 1144021519816441908) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412634141899923931268) (lf 9371846808334429126708) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 59930430971941) (lf 8191048004439824875540) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 221195) (lf 3440943) (lf 221195) (lf 221195)) (node (lf 59927477723149) (lf 9297870665461944008728) (lf 59927477723149) (lf 59927477723149)) (node (lf 1679557) (lf 16577052686) (lf 1679557) (lf 1679557)) (node (lf 16712016041) (lf 130854501072956) (lf 16712016041) (lf 16712016041))) (node (node (lf 10268893319) (lf 3342691) (lf 10268893319) (lf 10268893319)) (node (lf 1368215) (lf 8264979100320919928860) (lf 1368215) (lf 1368215)) (node (lf 9003002017000365523092) (lf 8707529810309797806088) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007251)) (node (node (lf 121506572230797) (lf 878288799225069596) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557138605) (lf 8264916056523206393896) (lf 106115557138605) (lf 106115557138605)) (node (lf 105181121517887267174711324) (lf 8707745985290935238668) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 17114816747))) (node (node (node (lf 4630618117) (lf 9482770506747171569856) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 1135014321366990912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 9298185939426093072448) (lf 1646665) (lf 1646665)) (node (lf 134706081079461) (lf 8560136008302017871892) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 113261375897743) (lf 3440955) (lf 113261375897743) (lf 113261375897743)) (node (lf 1360147564766552102) (lf 9298167903037351002136) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 7449731087) (lf 16577511494) (lf 7449731087) (lf 7449731087)) (node (lf 68726792478765) (lf 127558113624156) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 101715094446217) (lf 3211631) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622761) (lf 8412616103305648078876) (lf 12416622761) (lf 12416622761)) (node (lf 15101255881) (lf 7305757404690416893960) (lf 15101255881) (lf 15101255881)) (lf 8121131061)) (node (node (lf 6375596047) (lf 900827138461597726) (lf 6375596047) (lf 6375596047)) (node (lf 4362592315) (lf 8486511172588747358248) (lf 4362592315) (lf 4362592315)) (node (lf 69825498701855) (lf 6936669404126758780942) (lf 69825498701855) (lf 69825498701855)) (lf 141304224768221))) (node (node (node (lf 4764803079) (lf 3162383) (lf 4764803079) (lf 4764803079)) (node (lf 57727112224777) (lf 1117009268907638868) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638012101) (lf 9298276015816687157320) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563847118569510) (lf 122056126218266) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 29139004497941) (lf 3293511) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538930286613) (lf 6420223628153316507676) (lf 33538930286613) (lf 33538930286613)) (node (lf 5839167571) (lf 16577839214) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 8560172059089269456956) (lf 1957999) (lf 1957999))) (node (node (lf 120407194820755) (lf 3539321) (lf 120407194820755) (lf 120407194820755)) (node (lf 16845873339) (lf 8486529180390187106332) (lf 16845873339) (lf 16845873339)) (node (lf 1117015867253227720) (lf 78074720927756) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 16443416757)) (node (node (lf 4362330141) (lf 1026927928699289640) (lf 4362330141) (lf 4362330141)) (node (lf 17114325179) (lf 8486367059599694495788) (lf 17114325179) (lf 17114325179)) (node (lf 9371954918371161129118) (lf 122055320911886) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9445872513900345131196))) (node (node (node (lf 4899282953) (lf 3277083) (lf 4899282953) (lf 4899282953)) (node (lf 1044936279962452104) (lf 1135032463510175844) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1679555) (lf 9372081032898448162936) (lf 1679555) (lf 1679555)) (node (lf 66527500738633) (lf 127554355527716) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 99516071190661) (lf 3424599) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759956) (lf 8412490002516081475612) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308438262509879316) (lf 9445363544462503018504) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1958125)) (node (node (lf 51129237069837) (lf 878288798956634136) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221977645) (lf 7822284265248361283614) (lf 35738221977645) (lf 35738221977645)) (node (lf 16846151899) (lf 7231862344203410636812) (lf 16846151899) (lf 16846151899)) (lf 17249018101)) (node (node (lf 794689) (lf 900827139535339566) (lf 794689) (lf 794689)) (node (lf 565315) (lf 8486511174787770613804) (lf 565315) (lf 565315)) (node (lf 2105569) (lf 9445624756539425865742) (lf 2105569) (lf 2105569)) (lf 9445881521099734106302))))) (node (node (node (node (node (lf 90117) (lf 70927023841401) (lf 90117) (lf 90117)) (node (lf 1351843) (lf 1135014320159031342) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 9150611975841031946284) (lf 1728707) (lf 1728707)) (node (lf 15504023779) (lf 8707863079980758712334) (lf 15504023779) (lf 15504023779))) (node (node (lf 92919001325701) (lf 3178789) (lf 92919001325701) (lf 92919001325701)) (node (lf 15772115117) (lf 1135043458626453624) (lf 15772115117) (lf 15772115117)) (node (lf 1925327) (lf 891787497708085256) (lf 1925327) (lf 1925327)) (node (lf 13282196222757233557544) (lf 7305793448880598712356) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 7822230220957885309074) (lf 3244381) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515699) (lf 6862972507520915324956) (lf 1515699) (lf 1515699)) (node (lf 14295916693) (lf 7305550239107557474312) (lf 14295916693) (lf 14295916693)) (lf 2105581)) (node (node (lf 4093878285) (lf 878304192119652376) (lf 4093878285) (lf 4093878285)) (node (lf 68723570745373) (lf 9371810767442782191646) (lf 68723570745373) (lf 68723570745373)) (node (lf 1810525) (lf 108861046964236) (lf 1810525) (lf 1810525)) (lf 16712016057))) (node (node (node (lf 1335443) (lf 141304358969537) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 1026927929907249210) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768226848834) (lf 9298167921729048674362) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 128108474425541) (lf 103364025614356) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 112160656171140) (lf 3473717) (lf 112160656171140) (lf 112160656171140)) (node (lf 15906349229) (lf 8264916047727113371672) (lf 15906349229) (lf 15906349229)) (node (lf 15906480325) (lf 12013748250) (lf 15906480325) (lf 15906480325)) (node (lf 16040960235) (lf 127556503011396) (lf 16040960235) (lf 16040960235))) (node (node (lf 14429708439) (lf 3408231) (lf 14429708439) (lf 14429708439)) (node (lf 4362543157) (lf 9371783744745506291740) (lf 4362543157) (lf 4362543157)) (node (lf 12618104419007622332438) (lf 7231862342004387381256) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2023603)) (node (node (lf 121508719730829) (lf 878307490923020316) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472861) (lf 9297996775047603634216) (lf 139101174472861) (lf 139101174472861)) (node (lf 139103322218653) (lf 8707863078881247084556) (lf 139103322218653) (lf 139103322218653)) (lf 2072701))) (node (node (node (lf 10000343173) (lf 3547567) (lf 10000343173) (lf 10000343173)) (node (lf 6912598055) (lf 1026930679290298440) (lf 6912598055) (lf 6912598055)) (node (lf 1477237857281671176) (lf 9371900862525073948744) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 8707908163813707907236) (lf 8560181044298291658772) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 106505) (lf 3522881) (lf 106505) (lf 106505)) (node (lf 16040452239) (lf 7084261378811794538524) (lf 16040452239) (lf 16040452239)) (node (lf 14966972615) (lf 14899142750) (lf 14966972615) (lf 14966972615)) (node (lf 13429720636300764741676) (lf 129757271130206) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1269787) (lf 3482023) (lf 1269787) (lf 1269787)) (node (lf 16711688377) (lf 8265096193911231774748) (lf 16711688377) (lf 16711688377)) (node (lf 16711868569) (lf 8781532959386884407304) (lf 16711868569) (lf 16711868569)) (lf 7852564533)) (node (node (lf 122606218076303) (lf 1116999920575774750) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341791) (lf 9150611973642008690728) (lf 4228341791) (lf 4228341791)) (node (lf 140202833862875) (lf 7231862345302922264590) (lf 140202833862875) (lf 140202833862875)) (lf 141304224719085))) (node (node (node (lf 11208302727) (lf 3227925) (lf 11208302727) (lf 11208302727)) (node (lf 10920940896786378424328) (lf 1035945575126450262) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1646729) (lf 9150621006130030886998) (lf 1646729) (lf 1646729)) (node (lf 9076870068535266394278) (lf 7231970438291049119770) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 83418980732527781374738436) (lf 3260747) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93091568007182266614972436) (lf 8412471988117571960860) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698602707) (lf 1044942877702815812) (lf 14698602707) (lf 14698602707)) (node (lf 13503584176538449985582) (lf 8560280149878373056580) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 981886983818403986) (lf 3416479) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1548349) (lf 9298194926834138529820) (lf 1548349) (lf 1548349)) (node (lf 1117015867118911640) (lf 8117234002149041668108) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 974935)) (node (node (lf 532511) (lf 878297596391964716) (lf 532511) (lf 532511)) (node (lf 8657575997) (lf 8265042159511796252716) (lf 8657575997) (lf 8657575997)) (node (lf 6510338141) (lf 7231970431693979353102) (lf 6510338141) (lf 6510338141)) (lf 2089087)))) (node (node (node (node (lf 155655) (lf 70927023808577) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 900827139937992756) (lf 1351717) (lf 1351717)) (node (lf 97926681115943860034904130) (lf 9372062976718496792620) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8634112179769926238370) (lf 8781713106670514438158) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 900803497552822404) (lf 3375401) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 128655344124076) (lf 6198808653873847435288) (lf 128655344124076) (lf 128655344124076)) (node (lf 1053962173398220994) (lf 12013633548) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 15638257865) (lf 9445795905419894161444) (lf 15638257865) (lf 15638257865))) (node (node (lf 2080579607) (lf 3162463) (lf 2080579607) (lf 2080579607)) (node (lf 2023609) (lf 8264925057125391384604) (lf 2023609) (lf 2023609)) (node (lf 16443482325) (lf 81372987424776) (lf 16443482325) (lf 16443482325)) (lf 958547)) (node (node (lf 51129237020685) (lf 963877532842246168) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557187741) (lf 8265096195010743402526) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725987057693) (lf 129751768203276) (lf 68725987057693) (lf 68725987057693)) (lf 8389615723))) (node (node (node (lf 1089541) (lf 141304224751809) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 900827140743299136) (lf 99517413499013) (lf 99517413499013)) (node (lf 118210990497927) (lf 9298059838636526469184) (lf 118210990497927) (lf 118210990497927)) (node (lf 125909316706469) (lf 122055723565076) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1171471) (lf 3408183) (lf 1171471) (lf 1171471)) (node (lf 130303739076749) (lf 8265006119719660945432) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906480269) (lf 882803944261713956) (lf 15906480269) (lf 15906480269)) (node (lf 16040943843) (lf 120959567364166) (lf 16040943843) (lf 16040943843))) (node (node (lf 1677910037) (lf 3178861) (lf 1677910037) (lf 1677910037)) (node (lf 4362543145) (lf 8412580074508629049372) (lf 4362543145) (lf 4362543145)) (node (lf 14967038151) (lf 108860778528776) (lf 14967038151) (lf 14967038151)) (lf 1859795)) (node (node (lf 990895282651873420) (lf 1026927927893983260) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139100905906333) (lf 8486403086197690269736) (lf 139100905906333) (lf 139100905906333)) (node (lf 9298167940976811344028) (lf 5682263785514463297550) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70926889492573))) (node (node (node (lf 11074117765) (lf 3227913) (lf 11074117765) (lf 11074117765)) (node (lf 15503532199) (lf 1144024264971190283) (lf 15503532199) (lf 15503532199)) (node (lf 1646791) (lf 8486529204579442917448) (lf 1646791) (lf 1646791)) (node (lf 1892455) (lf 8707908119275567382548) (lf 1892455) (lf 1892455))) (node (node (lf 5570207763) (lf 3227973) (lf 5570207763) (lf 5570207763)) (node (lf 434227) (lf 8264852999531353325596) (lf 434227) (lf 434227)) (node (lf 14966972559) (lf 15838576691) (lf 14966972559) (lf 14966972559)) (node (lf 15906726117) (lf 130857453863016) (lf 15906726117) (lf 15906726117))) (node (node (lf 85232590957989897477251082) (lf 3252619) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9150449853405299277976) (lf 8265105201110486532124) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16711852233) (lf 8560289124092278980616) (lf 16711852233) (lf 16711852233)) (lf 16712114389)) (node (node (lf 855771350710796430) (lf 878297596123529256) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341855) (lf 7084360466799689891884) (lf 8523341855) (lf 8523341855)) (node (lf 140202833862815) (lf 8560027918612425900046) (lf 140202833862815) (lf 140202833862815)) (lf 141304224653501))) (node (node (node (lf 13355835527) (lf 3227927) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160357) (lf 1026943873429831776) (lf 128105521160357) (lf 128105521160357)) (node (lf 745549) (lf 9298276029010826690656) (lf 745549) (lf 745549)) (node (lf 1908841) (lf 8560181047596826542106) (lf 1908841) (lf 1908841))) (node (node (lf 86321931657363) (lf 3375445) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025317) (lf 9371702679952213475356) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 5682227753418909384712) (lf 1744981) (lf 1744981)) (node (lf 16040911023) (lf 8560289158177139441734) (lf 16040911023) (lf 16040911023))) (node (node (lf 1946378253) (lf 3383707) (lf 1946378253) (lf 1946378253)) (node (lf 68723839311931) (lf 7379472335485979164702) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241869851) (lf 6936669403027247153164) (lf 6241869851) (lf 6241869851)) (lf 2023639)) (node (node (lf 4362313753) (lf 1026927928967725100) (lf 4362313753) (lf 4362313753)) (node (lf 106115624304824) (lf 9371846803936382615596) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101321437) (lf 8560172033800502018062) (lf 15101321437) (lf 15101321437)) (lf 69827243663455)))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926889394241) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 1035935128759353396) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182341) (lf 8264979113515059462196) (lf 125908377182341) (lf 125908377182341)) (node (lf 59930162520101) (lf 6936669407425293664276) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 900812294652502148) (lf 3522857) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 33538124849165) (lf 8412417942723020161048) (lf 33538124849165) (lf 33538124849165)) (node (lf 7315628109) (lf 1153019920293822476) (lf 7315628109) (lf 7315628109)) (node (lf 15638241449) (lf 122058407919676) (lf 15638241449) (lf 15638241449))) (node (node (lf 84023517438318590189256710) (lf 3318163) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564839) (lf 9371729701549977747484) (lf 1564839) (lf 1564839)) (node (lf 16443416725) (lf 8117233999950018412552) (lf 16443416725) (lf 16443416725)) (lf 2023669)) (node (node (lf 103914386186389) (lf 1116999920173121560) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916399599773) (lf 9298185920734395400222) (lf 103916399599773) (lf 103916399599773)) (node (lf 105180088500219139439820828) (lf 8117414146134136815628) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 16980599019))) (node (node (node (lf 4630585349) (lf 17249018049) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113757855906) (lf 1026927930309902400) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7896134315035445444742) (lf 9150593972437638709312) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134705812644005) (lf 140747421515796) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 95668115988614) (lf 3522871) (lf 95668115988614) (lf 95668115988614)) (node (lf 61026049777679) (lf 9371846792941266337816) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302181903) (lf 13154803780) (lf 5302181903) (lf 5302181903)) (node (lf 2056427) (lf 130855172161606) (lf 2056427) (lf 2056427))) (node (node (lf 84122774184073) (lf 3309933) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120639529) (lf 7822320292945868685340) (lf 8120639529) (lf 8120639529)) (node (lf 15101255893) (lf 129751499767816) (lf 15101255893) (lf 15101255893)) (lf 8389599349)) (node (node (lf 2080595983) (lf 878294296917508126) (lf 2080595983) (lf 2080595983)) (node (lf 9298010295745849426076) (lf 8265096200508301541416) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1826911) (lf 8559955861018387841038) (lf 1826911) (lf 1826911)) (lf 68726792364093))) (node (node (node (lf 13221798021) (lf 3260685) (lf 13221798021) (lf 13221798021)) (node (lf 15503581351) (lf 1008922877850550356) (lf 15503581351) (lf 15503581351)) (node (lf 13490512009) (lf 9150620998433449492552) (lf 13490512009) (lf 13490512009)) (node (lf 61029808365639) (lf 107762474844186) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 14161240211) (lf 3162439) (lf 14161240211) (lf 14161240211)) (node (lf 1466531) (lf 9297870667660967264284) (lf 1466531) (lf 1466531)) (node (lf 1843405) (lf 15972810803) (lf 1843405) (lf 1843405)) (node (lf 15906676909) (lf 140753461313646) (lf 15906676909) (lf 15906676909))) (node (node (lf 120407194837147) (lf 3449251) (lf 120407194837147) (lf 120407194837147)) (node (lf 11585104751532957909018) (lf 9150593952646429409308) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101141145) (lf 9445795890026731372552) (lf 15101141145) (lf 15101141145)) (lf 16980549813)) (node (node (lf 999903581552427150) (lf 954870334661230632) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114341567) (lf 7822284272944942678060) (lf 17114341567) (lf 17114341567)) (node (lf 9371954918371161194702) (lf 107761669537806) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 139104664395965))) (node (node (node (lf 1122313) (lf 3162395) (lf 1122313) (lf 1122313)) (node (lf 1044936279962468516) (lf 1144037463741677664) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 876635) (lf 9298276031209849946212) (lf 876635) (lf 876635)) (node (lf 66527500755017) (lf 108862657576996) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 86321931657349) (lf 3539285) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702322458773) (lf 7379472334386467536924) (lf 134702322458773) (lf 134702322458773)) (node (lf 51132995510293) (lf 8559919828922833928200) (lf 51132995510293) (lf 51132995510293)) (lf 140203773452463)) (node (node (lf 33537051025429) (lf 3178881) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064438813) (lf 7084360459103108497438) (lf 33539064438813) (lf 33539064438813)) (node (lf 16846135515) (lf 8707556834106585333772) (lf 16846135515) (lf 16846135515)) (lf 13872528070710259515448)) (node (node (lf 532505) (lf 1144021519279570988) (lf 532505) (lf 532505)) (node (lf 140750441922744) (lf 8265105209906579554348) (lf 140750441922744) (lf 140750441922744)) (node (lf 1843421) (lf 8191246159524894654478) (lf 1843421) (lf 1843421)) (lf 141304358887647)))) (node (node (node (node (lf 1597573) (lf 141304359002361) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044227608580) (lf 878307492936286266) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8412670170696942895236) (lf 9298167918430513791028) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731139018789) (lf 8707556838504631844884) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1155085) (lf 3457327) (lf 1155085) (lf 1155085)) (node (lf 12684992677) (lf 6346436649659320827928) (lf 12684992677) (lf 12684992677)) (node (lf 1810637) (lf 1112473780288176148) (lf 1810637) (lf 1810637)) (node (lf 15638012073) (lf 140750105870396) (lf 15638012073) (lf 15638012073))) (node (node (lf 14429659287) (lf 3391845) (lf 14429659287) (lf 14429659287)) (node (lf 2023591) (lf 8412553052910864777244) (lf 2023591) (lf 2023591)) (node (lf 1761367) (lf 84671522357256) (lf 1761367) (lf 1761367)) (lf 2007219)) (node (node (lf 121508719730843) (lf 878294296783290396) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557138589) (lf 8412490009113151242280) (lf 106115557138589) (lf 106115557138589)) (node (lf 105181121531399715324264476) (lf 8191345237617185357836) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 17114816731))) (node (node (node (lf 2483200005) (lf 3162371) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113757855876) (lf 1144021520621748288) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 57729259987013) (lf 9298276011418640646208) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307497435301) (lf 7305793440084505690132) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 927837191354310790) (lf 3473723) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11745419407) (lf 9371954879332323426328) (lf 11745419407) (lf 11745419407)) (node (lf 1695943) (lf 14765416540) (lf 1695943) (lf 1695943)) (node (lf 68726792429645) (lf 129757136912476) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10268876937) (lf 3260783) (lf 10268876937) (lf 10268876937)) (node (lf 12416622745) (lf 8486403079600620503068) (lf 12416622745) (lf 12416622745)) (node (lf 16711950551) (lf 8117414143935113560072) (lf 16711950551) (lf 16711950551)) (lf 8389566565)) (node (node (lf 52228882915343) (lf 954870333990141982) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592303) (lf 9150593959243499175976) (lf 4362592303) (lf 4362592303)) (node (lf 69825364451415) (lf 8191048001141289992206) (lf 69825364451415) (lf 69825364451415)) (lf 141304224768189))) (node (node (node (lf 4764852231) (lf 3260687) (lf 4764852231) (lf 4764852231)) (node (lf 10920940896786378440740) (lf 1135023667417153620) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 13490495625) (lf 9372062992111659581512) (lf 13490495625) (lf 13490495625)) (node (lf 128108608643271) (lf 127553684439066) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 46731190542357) (lf 3342663) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538661720085) (lf 6862945485923151052828) (lf 33538661720085) (lf 33538661720085)) (node (lf 102157552558725185994768402) (lf 17181335680) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 69826438324271) (lf 9445615774628938547260) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 120409073901723) (lf 3187075) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001394393243) (lf 9150611967044938924060) (lf 138001394393243) (lf 138001394393243)) (node (lf 1008923978503880856) (lf 5682263784414951669772) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 9298276040562678857908)) (node (node (lf 6509813789) (lf 1035935127954047016) (lf 6509813789) (lf 6509813789)) (node (lf 12819226783) (lf 9150449846254446313516) (lf 12819226783) (lf 12819226783)) (node (lf 9371954918370892693662) (lf 127552879132686) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9445872513900345000124))) (node (node (node (lf 40134926082057) (lf 3293467) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745468579) (lf 1144039662764933220) (lf 11745468579) (lf 11745468579)) (node (lf 1794253) (lf 806221308240166920) (lf 1794253) (lf 1794253)) (node (lf 66527500738601) (lf 129753378816036) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 117110136316053) (lf 3490135) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002839869819446395028) (lf 8486276978811053899804) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308434414017740820) (lf 5682236760618164142088) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1958121)) (node (node (lf 51131384569883) (lf 878294296514854936) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738221977629) (lf 8265006123018195828766) (lf 35738221977629) (lf 35738221977629)) (node (lf 14967070875) (lf 8560027917512914272268) (lf 14967070875) (lf 14967070875)) (lf 16712114409)) (node (node (lf 10625756967207314882584) (lf 954870335063883822) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 581699) (lf 9150593961442522431532) (lf 581699) (lf 581699)) (node (lf 6913040483) (lf 8191345238716696985614) (lf 6913040483) (lf 6913040483)) (lf 9445881521099733975230))))) (node (node (node (node (node (lf 155653) (lf 70927023841377) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 1144021519413788718) (lf 15235063971) (lf 15235063971)) (node (lf 1859779) (lf 9298185928430976794668) (lf 1859779) (lf 1859779)) (node (lf 15772459235) (lf 9445732842930482954254) (lf 15772459235) (lf 15772459235))) (node (node (lf 110511187370117) (lf 3260709) (lf 110511187370117) (lf 110511187370117)) (node (lf 15772115119) (lf 1144050657881211000) (lf 15772115119) (lf 15772115119)) (node (lf 1794243) (lf 1112470481216372748) (lf 1794243) (lf 1794243)) (node (lf 15638257893) (lf 8117450188125295378468) (lf 15638257893) (lf 15638257893))) (node (node (lf 7822230218758660702340) (lf 3277149) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564857) (lf 7379481341585722294300) (lf 1564857) (lf 1564857)) (node (lf 121510330785941) (lf 8707502788712033533960) (lf 121510330785941) (lf 121510330785941)) (lf 2105577)) (node (node (lf 6241361933) (lf 878307490654584856) (lf 6241361933) (lf 6241361933)) (node (lf 95509714830349899516968988) (lf 8486403080700132130846) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 68725718605909) (lf 120955675049996) (lf 68725718605909) (lf 68725718605909)) (lf 9445854497302812360888))) (node (node (node (lf 1597587) (lf 17249067233) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 1116999922454822970) (lf 99517413531813) (lf 99517413531813)) (node (lf 98530627489893313900199942) (lf 9298185936127558189114) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474425509) (lf 107762072190996) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 112161729912964) (lf 3506485) (lf 112161729912964) (lf 112161729912964)) (node (lf 15906218125) (lf 9150359763266782461976) (lf 15906218125) (lf 15906218125)) (node (lf 13758931085) (lf 16577151002) (lf 13758931085) (lf 13758931085)) (node (lf 15906726115) (lf 129755526299716) (lf 15906726115) (lf 15906726115))) (node (node (lf 14429642887) (lf 3457383) (lf 14429642887) (lf 14429642887)) (node (lf 3825639465) (lf 7379562406379015110684) (lf 3825639465) (lf 3825639465)) (node (lf 12618104422856248573974) (lf 7305649318299359805448) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2056419)) (node (node (lf 846763051944411276) (lf 900827138327379996) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 103915996946589) (lf 8265006128515753967656) (lf 103915996946589) (lf 103915996946589)) (node (lf 139103053717661) (lf 8781650055176219508748) (lf 139103053717661) (lf 139103053717661)) (lf 70926889607277))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 11342766243) (lf 1035937878545055816) (lf 11342766243) (lf 11342766243)) (node (lf 13490512069) (lf 9371909869724328706120) (lf 13490512069) (lf 13490512069)) (node (lf 9003056068993060733092) (lf 8191345242015231868948) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1204243) (lf 3547567) (lf 1204243) (lf 1204243)) (node (lf 131403384938639) (lf 7379409283991684235292) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040714439) (lf 16577708126) (lf 16040714439) (lf 16040714439)) (node (lf 13429788191944845393964) (lf 130856782774366) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 32437673631771) (lf 3359091) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416524441) (lf 8412670146501176623132) (lf 12416524441) (lf 12416524441)) (node (lf 15101239497) (lf 8191246156226359771144) (lf 15101239497) (lf 15101239497)) (lf 7852433461)) (node (node (lf 122608365592731) (lf 1135014319085289502) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341883) (lf 9150620980841263448104) (lf 8523341883) (lf 8523341883)) (node (lf 123710025195679) (lf 7305649321597894688782) (lf 123710025195679) (lf 123710025195679)) (lf 141304224719069))) (node (node (node (lf 13355786375) (lf 3277077) (lf 13355786375) (lf 13355786375)) (node (lf 92919941079177) (lf 1117010368419266646) (lf 92919941079177) (lf 92919941079177)) (node (lf 15638012041) (lf 9150612004428334268512) (lf 15638012041) (lf 15638012041)) (node (lf 9076843046387410583718) (lf 8117414153830718210074) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 83418980840616371656237074) (lf 3293515) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 103916265447589) (lf 8486258964412544385052) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 1112516664463523908) (lf 14430134419) (lf 14430134419)) (node (lf 17114718443) (lf 8707854102468317904964) (lf 17114718443) (lf 17114718443))) (node (node (lf 981886983952621714) (lf 3441021) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738222026805) (lf 9298275991627431346204) (lf 35738222026805) (lf 35738222026805)) (node (lf 1794139) (lf 8559955859918876213260) (lf 1794139) (lf 1794139)) (lf 2040055)) (node (node (lf 794655) (lf 878300894926897196) (lf 794655) (lf 794655)) (node (lf 11806492703664705601592) (lf 8486403088396713525292) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8657838175) (lf 7305757407988951777294) (lf 8657838175) (lf 8657838175)) (lf 70927023726687)))) (node (node (node (node (lf 155659) (lf 70927023611969) (lf 155659) (lf 155659)) (node (lf 29140078370853) (lf 954870335466537012) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926090784102505085681668) (lf 9372080991117006307372) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 9445795893325266255886) (lf 1876069) (lf 1876069))) (node (node (lf 900812293645844612) (lf 3408169) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 128655344107682) (lf 7084252369413516525592) (lf 128655344107682) (lf 128655344107682)) (node (lf 6241755205) (lf 16577036300) (lf 6241755205) (lf 6241755205)) (node (lf 15638257833) (lf 107764756545596) (lf 15638257833) (lf 15638257833))) (node (node (lf 5838675991) (lf 3211615) (lf 5838675991) (lf 5838675991)) (node (lf 1564851) (lf 8412499009715336232988) (lf 1564851) (lf 1564851)) (node (lf 14832803989) (lf 6936642379230459625480) (lf 14832803989) (lf 14832803989)) (lf 1007699)) (node (node (lf 51131384569877) (lf 1008913529116033048) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472891) (lf 8412724190796216795166) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725718556749) (lf 130851279847436) (lf 68725718556749) (lf 68725718556749)) (lf 8389615675))) (node (node (node (lf 872488965) (lf 17249050849) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 954870336271843392) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007083520135) (lf 9371846814931498893376) (lf 127007083520135) (lf 127007083520135)) (node (lf 130307766132933) (lf 127553281785876) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 3154370575) (lf 3424567) (lf 3154370575) (lf 3154370575)) (node (lf 130304812884109) (lf 9298023787849274884120) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 1112496871106445348) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 122059079008326) (lf 16846282987) (lf 16846282987))) (node (node (lf 1677893641) (lf 3195245) (lf 1677893641) (lf 1677893641)) (node (lf 4362543129) (lf 9150449837458353291292) (lf 4362543129) (lf 4362543129)) (node (lf 14967038103) (lf 120955406614536) (lf 14967038103) (lf 14967038103)) (lf 1859763)) (node (node (lf 990895282651824268) (lf 1116999920441557020) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 9298023808194401697964) (lf 9150485872852442087464) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9298167940976811278492) (lf 81373390077966) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70926889492541))) (node (node (node (lf 13221601413) (lf 3326217) (lf 13221601413) (lf 13221601413)) (node (lf 11745419427) (lf 1144024264971190339) (lf 11745419427) (lf 11745419427)) (node (lf 15638012103) (lf 9150611991234194735176) (lf 15638012103) (lf 15638012103)) (node (lf 57731273482311) (lf 90170288537626) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 10134659219) (lf 3260741) (lf 10134659219) (lf 10134659219)) (node (lf 483379) (lf 8412426952121298173980) (lf 483379) (lf 483379)) (node (lf 16040714383) (lf 15839158380) (lf 16040714383) (lf 16040714383)) (node (lf 16980484331) (lf 140753058660456) (lf 16980484331) (lf 16980484331))) (node (node (lf 85232590957988797898440714) (lf 3375481) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1531963) (lf 9371909845535072895004) (lf 1531963) (lf 1531963)) (node (lf 14295834777) (lf 8707863076682223829000) (lf 14295834777) (lf 14295834777)) (lf 16712114357)) (node (node (lf 999886538786652302) (lf 878300894658461736) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575611) (lf 7379535393577343860780) (lf 12953575611) (lf 12953575611)) (node (lf 122610245099679) (lf 8707601871202370748430) (lf 122610245099679) (lf 122610245099679)) (lf 141304224522429))) (node (node (node (lf 13355901063) (lf 3375385) (lf 13355901063) (lf 13355901063)) (node (lf 128104447385737) (lf 1035951072684589152) (lf 128104447385737) (lf 128104447385737)) (node (lf 876621) (lf 9372063005305799114848) (lf 876621) (lf 876621)) (node (lf 66527500755045) (lf 8191345245313766752282) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 99516071190675) (lf 3391829) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025301) (lf 6420241642551826022428) (lf 134702591025301) (lf 134702591025301)) (node (lf 51132995625029) (lf 76974940848136) (lf 51132995625029) (lf 51132995625029)) (node (lf 17114718415) (lf 8707863110767084290118) (lf 17114718415) (lf 17114718415))) (node (node (lf 4093878299) (lf 3408255) (lf 4093878299) (lf 4093878299)) (node (lf 33539064504365) (lf 7895981169550786134046) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376087579) (lf 7231817308207136849932) (lf 6376087579) (lf 6376087579)) (lf 2039929)) (node (node (lf 6509797401) (lf 1035935128222482476) (lf 6509797401) (lf 6509797401)) (node (lf 1153027620231151800) (lf 8265096202707324796972) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843423) (lf 8707745986390446866446) (lf 1843423) (lf 1843423)) (lf 115457138711704186634747998)))) (node (node (node (node (lf 1106053) (lf 70926620958785) (lf 1106053) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 1116999922052169780) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172896167502018) (lf 8265006135112823734324) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 55531981545509) (lf 7231817312605183361044) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 106507) (lf 3359023) (lf 106507) (lf 106507)) (node (lf 59927477723173) (lf 9297861658262689251352) (lf 59927477723173) (lf 59927477723173)) (node (lf 6241755149) (lf 9529876494) (lf 6241755149) (lf 6241755149)) (node (lf 136904835899561) (lf 127555966140476) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10268893331) (lf 3342687) (lf 10268893331) (lf 10268893331)) (node (lf 1564823) (lf 7379535384781250838556) (lf 1564823) (lf 1564823)) (node (lf 121510330671253) (lf 8191020976244990836744) (lf 121510330671253) (lf 121510330671253)) (lf 2056437)) (node (node (lf 121506572230805) (lf 1135014318682636312) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100906021037) (lf 7084324435803647606824) (lf 139100906021037) (lf 139100906021037)) (node (lf 105181121531399715726983196) (lf 8117450174931155845132) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 16980599003))) (node (node (node (lf 1409392645) (lf 141303956119745) (lf 1409392645) (lf 1409392645)) (node (lf 8412490009117514285188) (lf 1035935129564659776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486430125394151096454) (lf 9298167925027583557696) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474179749) (lf 7231970434992514236436) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 113260302033030) (lf 3359035) (lf 113260302033030) (lf 113260302033030)) (node (lf 61027123585039) (lf 8412724187497681911832) (lf 61027123585039) (lf 61027123585039)) (node (lf 7449862223) (lf 16577495108) (lf 7449862223) (lf 7449862223)) (node (lf 1941613) (lf 140750776959046) (lf 1941613) (lf 1941613))) (node (node (lf 10268893333) (lf 3342701) (lf 10268893333) (lf 10268893333)) (node (lf 8120639513) (lf 7896107269240841109532) (lf 8120639513) (lf 8120639513)) (node (lf 16711868629) (lf 130851011411976) (lf 16711868629) (lf 16711868629)) (lf 8121131109)) (node (node (lf 6375596059) (lf 878300893987373086) (lf 6375596059) (lf 6375596059)) (node (lf 9298023808193998979228) (lf 9298113868637915480104) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 69825498701911) (lf 8781316789903305113614) (lf 69825498701911) (lf 69825498701911)) (lf 114852675792889672658419772))) (node (node (node (lf 7231862348606289805445) (lf 3293453) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503515783) (lf 1026937276360065108) (lf 15503515783) (lf 15503515783)) (node (lf 128106595147913) (lf 9298194951023394340936) (lf 128106595147913) (lf 128106595147913)) (node (lf 108203214782563847118798886) (lf 108861986488346) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7748434236364146507923) (lf 3211591) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466515) (lf 9371657643955939688476) (lf 1466515) (lf 1466515)) (node (lf 1843401) (lf 15973376110) (lf 1843401) (lf 1843401)) (node (lf 16980484269) (lf 7305793462074738245692) (lf 16980484269) (lf 16980484269))) (node (node (lf 120409073885339) (lf 3473785) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819341499) (lf 9298167905236374257692) (lf 12819341499) (lf 12819341499)) (node (lf 16711950489) (lf 9445804897225986129928) (lf 16711950489) (lf 16711950489)) (lf 16443547861)) (node (node (lf 2080612377) (lf 963877533915988008) (lf 2080612377) (lf 2080612377)) (node (lf 12819325103) (lf 8265006130714777223212) (lf 12819325103) (lf 12819325103)) (node (lf 8265145767599913156766) (lf 108861181181966) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 139104127525053))) (node (node (node (lf 2751668233) (lf 3195163) (lf 2751668233) (lf 2751668233)) (node (lf 1044928033423917192) (lf 1035953271707844708) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99740291233317385855844362) (lf 9372063007504822370404) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 66527500754985) (lf 120957285662756) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 99516339658901) (lf 3359063) (lf 99516339658901) (lf 99516339658901)) (node (lf 6936804533563976614036) (lf 7822194192156302082076) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262509879364) (lf 8707493781512778776584) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 9372022478413690945710)) (node (node (lf 51129237069845) (lf 3309953) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570860077) (lf 8264952079822667284510) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832853147) (lf 9445426597056309575692) (lf 14832853147) (lf 14832853147)) (lf 13872496543863466164280)) (node (node (lf 794649) (lf 878300895061114926) (lf 794649) (lf 794649)) (node (lf 140750441906360) (lf 9371909854331165917228) (lf 140750441906360) (lf 140750441906360)) (node (lf 17248821469) (lf 8560181040999756775438) (lf 17248821469) (lf 17248821469)) (lf 140203773386943)))) (node (node (node (node (lf 1204359) (lf 17249067261) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 900827140340645946) (lf 95119098552483) (lf 95119098552483)) (node (lf 8412670172895966150788) (lf 9298185932829023305780) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 59930162274341) (lf 9445426601454356086804) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 3020136461) (lf 3375413) (lf 3020136461) (lf 3020136461)) (node (lf 11611185293) (lf 8264898033328603856920) (lf 11611185293) (lf 11611185293)) (node (lf 1941709) (lf 12013699092) (lf 1941709) (lf 1941709)) (node (lf 9150634525732254580904) (lf 108864805060676) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10671546515) (lf 3457381) (lf 10671546515) (lf 10671546515)) (node (lf 2023575) (lf 8486340029205837201436) (lf 2023575) (lf 2023575)) (node (lf 52232641470535) (lf 8117261021547782684680) (lf 52232641470535) (lf 52232641470535)) (lf 2056439)) (node (node (lf 103914386137229) (lf 878297595318222876) (lf 103914386137229) (lf 103914386137229)) (node (lf 139101174472885) (lf 9150359772062875484200) (lf 139101174472885) (lf 139101174472885)) (node (lf 123709890978005) (lf 8560280119092047478796) (lf 123709890978005) (lf 123709890978005)) (lf 17114816699))) (node (node (node (lf 4630683653) (lf 3227907) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 954873085252239432) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 9372062987713613070400) (lf 40136939708425) (lf 40136939708425)) (node (lf 134705543946405) (lf 8117450179329202356244) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1006739465) (lf 3277117) (lf 1006739465) (lf 1006739465)) (node (lf 16040452263) (lf 6198817663272125448220) (lf 16040452263) (lf 16040452263)) (node (lf 1827023) (lf 16577691740) (lf 1827023) (lf 1827023)) (node (lf 68726792429613) (lf 130856648556636) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12416393365) (lf 3285391) (lf 12416393365) (lf 12416393365)) (node (lf 16711622837) (lf 9150485866255372320796) (lf 16711622837) (lf 16711622837)) (node (lf 15101255833) (lf 8191201120230085984264) (lf 15101255833) (lf 15101255833)) (lf 8389566549)) (node (node (lf 87421577519247) (lf 1008893184392585246) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592287) (lf 9298167911833444024360) (lf 4362592287) (lf 4362592287)) (node (lf 69825364418591) (lf 8707556835206096961550) (lf 69825364418591) (lf 69825364418591)) (lf 139105067180253))) (node (node (node (lf 4764917767) (lf 3326223) (lf 4764917767) (lf 4764917767)) (node (lf 10920940888539839889416) (lf 1144030866671910996) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 15638012101) (lf 9372081006510169096264) (lf 15638012101) (lf 15638012101)) (node (lf 131407277777095) (lf 129752707727386) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 46732801155093) (lf 3457353) (lf 46732801155093) (lf 46732801155093)) (node (lf 93089501971846011145191444) (lf 7379454319987958022172) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430150867) (lf 17181892736) (lf 14430150867) (lf 14430150867)) (node (lf 69826438291503) (lf 8117459212916736180292) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 837756402579759250) (lf 3219847) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325083) (lf 9298185919634883772444) (lf 12819325083) (lf 12819325083)) (node (lf 1117015867253227672) (lf 81373255860236) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 991351)) (node (node (lf 253977) (lf 1116999921246863400) (lf 253977) (lf 253977)) (node (lf 17114325167) (lf 9298023798844391161900) (lf 17114325167) (lf 17114325167)) (node (lf 9371950412022486253726) (lf 129751902421006) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445872513899808129212))) (node (node (node (lf 79791760605869319544422404) (lf 3326235) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12550791341) (lf 1117019164512288870) (lf 12550791341) (lf 12550791341)) (node (lf 1925325) (lf 1112466082901360648) (lf 1925325) (lf 1925325)) (node (lf 57731139051561) (lf 130852890460196) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 117110136348821) (lf 3539287) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857884217955877012) (lf 9150359765465805717532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308438262509764628) (lf 6051171642093026263048) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 2105583)) (node (node (lf 1946329101) (lf 878296495538143256) (lf 1946329101) (lf 1946329101)) (node (lf 68723839311925) (lf 8412580075608140677150) (lf 68723839311925) (lf 68723839311925)) (node (lf 14698569883) (lf 8707601870102859120652) (lf 14698569883) (lf 14698569883)) (lf 16712114361)) (node (node (lf 1335331) (lf 1008913530592428078) (lf 1335331) (lf 1335331)) (node (lf 811075) (lf 9298167914032467279916) (lf 811075) (lf 811075)) (node (lf 7181475939) (lf 8707854072781503954958) (lf 7181475939) (lf 7181475939)) (lf 9445881518900173848766))))) (node (node (node (node (node (lf 286725) (lf 70927023841345) (lf 286725) (lf 286725)) (node (lf 1368227) (lf 878304193998700596) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 9150620983040286703660) (lf 1613893) (lf 1613893)) (node (lf 15772475619) (lf 8707908115977032499214) (lf 15772475619) (lf 15772475619))) (node (node (lf 110512261243017) (lf 3309861) (lf 110512261243017) (lf 110512261243017)) (node (lf 102266259734690) (lf 1144052856904466556) (lf 102266259734690) (lf 102266259734690)) (node (lf 1925315) (lf 806229005090111500) (lf 1925315) (lf 1925315)) (node (lf 128108608659625) (lf 8707745998485074772004) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7822230220957683957892) (lf 3293533) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515687) (lf 7822203199355556839452) (lf 1515687) (lf 1515687)) (node (lf 117112149942421) (lf 9445372551661757775880) (lf 117112149942421) (lf 117112149942421)) (lf 140753462198504)) (node (node (lf 6241624093) (lf 900827138058944536) (lf 6241624093) (lf 6241624093)) (node (lf 106115557187765) (lf 9298059819944828796958) (lf 106115557187765) (lf 106115557187765)) (node (lf 68725987057749) (lf 122055186694156) (lf 68725987057749) (lf 68725987057749)) (lf 2056315))) (node (node (node (lf 1597603) (lf 17249067201) (lf 1597603) (lf 1597603)) (node (lf 125905692598437) (lf 1135014320964337722) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 8412616123096857378880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307497681093) (lf 108861583835156) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 112161730035853) (lf 3522869) (lf 112161730035853) (lf 112161730035853)) (node (lf 103915460010125) (lf 9297933715856727310360) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906611405) (lf 12013830180) (lf 15906611405) (lf 15906611405)) (node (lf 16846266603) (lf 130855037943876) (lf 16846266603) (lf 16846266603))) (node (node (lf 7895918115861830975622) (lf 3539303) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639449) (lf 7822284264148849655836) (lf 3825639449) (lf 3825639449)) (node (lf 14967038163) (lf 103363220307976) (lf 14967038163) (lf 14967038163)) (lf 2056403)) (node (node (lf 990878240020267148) (lf 954870333855924252) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 139100905971885) (lf 9298023796645367906344) (lf 139100905971885) (lf 139100905971885)) (node (lf 9298167940976811344076) (lf 9445732841830971326476) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70926889607261))) (node (node (node (lf 13221568645) (lf 3178761) (lf 13221568645) (lf 13221568645)) (node (lf 11745435815) (lf 1117002671837872200) (lf 11745435815) (lf 11745435815)) (node (lf 13490512069) (lf 8412724213885960978504) (lf 13490512069) (lf 13490512069)) (node (lf 9003074083391570215076) (lf 8560280123490093989908) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1543675923) (lf 3178821) (lf 1543675923) (lf 1543675923)) (node (lf 131404458745999) (lf 7822131141761518780444) (lf 131404458745999) (lf 131404458745999)) (node (lf 13893165199) (lf 15570722920) (lf 13893165199) (lf 13893165199)) (node (lf 110016824868412175078228012) (lf 140752387571806) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 32437673615379) (lf 3391859) (lf 32437673615379) (lf 32437673615379)) (node (lf 16711622825) (lf 9150539909450900865052) (lf 16711622825) (lf 16711622825)) (node (lf 16711950549) (lf 8560181037701221892104) (lf 16711950549) (lf 16711950549)) (lf 16980582645)) (node (node (lf 122606218043535) (lf 1144021518340046878) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228243487) (lf 9298275998224501112872) (lf 4228243487) (lf 4228243487)) (node (lf 140202833862871) (lf 8117306060842591354894) (lf 140202833862871) (lf 140202833862871)) (lf 141304224719037))) (node (node (node (lf 10134610055) (lf 3293461) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402121) (lf 1135024766928781398) (lf 128104447402121) (lf 128104447402121)) (node (lf 15638012041) (lf 9298185957018279116896) (lf 15638012041) (lf 15638012041)) (node (lf 9076870068535266164902) (lf 8117450182627737239578) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83418980840616371454885892) (lf 3342667) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103916265447573) (lf 9150341751067296202780) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698569875) (lf 1112511167039520838) (lf 14698569875) (lf 14698569875)) (node (lf 16040943791) (lf 8560289157077627813956) (lf 16040943791) (lf 16040943791))) (node (node (lf 1286173) (lf 3539325) (lf 1286173) (lf 1286173)) (node (lf 35738222026797) (lf 9372062967922403770396) (lf 35738222026797) (lf 35738222026797)) (node (lf 6376104027) (lf 8707529812508821061644) (lf 6376104027) (lf 6376104027)) (lf 2089207)) (node (node (lf 6510092319) (lf 878307491996762156) (lf 6510092319) (lf 6510092319)) (node (lf 141300197744829) (lf 9150485875051465343020) (lf 141300197744829) (lf 141300197744829)) (node (lf 8657838173) (lf 8560136005003482988558) (lf 8657838173) (lf 8657838173)) (lf 70927023726655)))) (node (node (node (node (lf 286739) (lf 70926889590881) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 1008913530995081268) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926681079912863791333380) (lf 9150422825756193669166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139264581) (lf 9445804900524521013262) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 7379454317793297612932) (lf 3457321) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128655344124066) (lf 7379400274593406222360) (lf 128655344124066) (lf 128655344124066)) (node (lf 7315497029) (lf 846775145632071692) (lf 7315497029) (lf 7315497029)) (node (lf 16712016101) (lf 108864268189756) (lf 16712016101) (lf 16712016101))) (node (node (lf 5838725143) (lf 3277151) (lf 5838725143) (lf 5838725143)) (node (lf 1466535) (lf 9150368772665060474908) (lf 1466535) (lf 1466535)) (node (lf 16443416773) (lf 7231790284410349322248) (lf 16443416773) (lf 16443416773)) (lf 811091)) (node (node (lf 51131384569869) (lf 1026927927625547800) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399665309) (lf 9298167906335885885470) (lf 103916399665309) (lf 103916399665309)) (node (lf 68725718556701) (lf 140746884644876) (lf 68725718556701) (lf 68725718556701)) (lf 8523833403))) (node (node (node (lf 1409359877) (lf 17249050817) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436549) (lf 963877535526600768) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023044231) (lf 8412724209487914467392) (lf 127008023044231) (lf 127008023044231)) (node (lf 130307766132901) (lf 129752305074196) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 81605370723245044522893318) (lf 3473719) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1062952877763625100) (lf 8486403077401597247512) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6375989319) (lf 12617932860) (lf 6375989319) (lf 6375989319)) (node (lf 1958123) (lf 127556637229126) (lf 1958123) (lf 1958123))) (node (node (lf 3825410069) (lf 3244397) (lf 3825410069) (lf 3825410069)) (node (lf 8120705081) (lf 9298023790048298139676) (lf 8120705081) (lf 8120705081)) (node (lf 14430036119) (lf 122054918258696) (lf 14430036119) (lf 14430036119)) (lf 9224480056518695862450)) (node (node (lf 1302559) (lf 1135014318951071772) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401697948) (lf 9298059825442386935848) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9298154428528259072156) (lf 6936642382528994508814) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70926889361469))) (node (node (node (lf 11074183301) (lf 3178765) (lf 11074183301) (lf 11074183301)) (node (lf 15503515811) (lf 1144024269602144328) (lf 15503515811) (lf 15503515811)) (node (lf 13490512009) (lf 9298185943824139583560) (lf 13490512009) (lf 13490512009)) (node (lf 57731273482279) (lf 7231862351899992031258) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 10403094675) (lf 3293509) (lf 10403094675) (lf 10403094675)) (node (lf 1482931) (lf 8486213928416270598172) (lf 1482931) (lf 1482931)) (node (lf 1695945) (lf 15838666860) (lf 1695945) (lf 1695945)) (node (lf 139104127639781) (lf 130857722298476) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 87421711769747) (lf 3408249) (lf 87421711769747) (lf 87421711769747)) (node (lf 11585104751533025091634) (lf 8412724189696705167388) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16711852185) (lf 8781650052977196253192) (lf 16711852185) (lf 16711852185)) (lf 16980549861)) (node (node (lf 999903581552459926) (lf 878307491728326696) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 7822257251347178405932) (lf 12953575599) (lf 12953575599)) (node (lf 140202699612319) (lf 8781388847497343172622) (lf 140202699612319) (lf 140202699612319)) (lf 139104664527069))) (node (node (node (lf 13356032135) (lf 3408153) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160329) (lf 1117015865977405536) (lf 128105521160329) (lf 128105521160329)) (node (lf 745551) (lf 9372081019704308629600) (lf 745551) (lf 745551)) (node (lf 57731273498697) (lf 103365099356196) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 99516339626131) (lf 3473749) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915996881045) (lf 6862963500321660567580) (lf 103915996881045) (lf 103915996881045)) (node (lf 51132995624981) (lf 6936606350433440595976) (lf 51132995624981) (lf 51132995624981)) (node (lf 17114718383) (lf 8707908159957497610334) (lf 17114718383) (lf 17114718383))) (node (node (lf 6241361947) (lf 3441023) (lf 6241361947) (lf 6241361947)) (node (lf 33539064504349) (lf 8264916051025648255006) (lf 33539064504349) (lf 33539064504349)) (node (lf 14967087323) (lf 8117261023746805940236) (lf 14967087323) (lf 14967087323)) (lf 13872528070710259515496)) (node (node (lf 532509) (lf 1116999921515298860) (lf 532509) (lf 532509)) (node (lf 1153027620231151800) (lf 9150539918246993887276) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17248821471) (lf 9445615749340171108366) (lf 17248821471) (lf 17248821471)) (lf 115457138711704186634747966)))) (node (node (node (node (lf 1204357) (lf 14167680482238421467232) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044227608610) (lf 1135014320561684532) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 7822338331541218279556) (lf 8486367063997741006900) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 59930430971973) (lf 8117261028144852451348) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 122891) (lf 3408175) (lf 122891) (lf 122891)) (node (lf 59926403915789) (lf 8264852997332330070040) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315496973) (lf 12013649934) (lf 7315496973) (lf 7315496973)) (node (lf 16712016073) (lf 129754989428796) (lf 16712016073) (lf 16712016073))) (node (node (lf 10671562903) (lf 3514795) (lf 10671562903) (lf 10671562903)) (node (lf 2023615) (lf 7822257242551085383708) (lf 2023615) (lf 2023615)) (node (lf 134705007206549) (lf 8559955857719852957704) (lf 134705007206549) (lf 134705007206549)) (lf 2007267)) (node (node (lf 103914386186381) (lf 1144021517937393688) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100906021021) (lf 7379472340983537303592) (lf 139100906021021) (lf 139100906021021)) (node (lf 105181121531399715726917660) (lf 8560172032700990390284) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 16980598971))) (node (node (node (lf 2483134469) (lf 17248821441) (lf 2483134469) (lf 2483134469)) (node (lf 8412526037914533249156) (lf 1116999922857476160) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489704943750) (lf 9371954901322555981888) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 134706081079493) (lf 8117414150532183326740) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 113261375774854) (lf 3391803) (lf 113261375774854) (lf 113261375774854)) (node (lf 1360121175480778766) (lf 8486511163792654336024) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 6375989263) (lf 13289021510) (lf 6375989263) (lf 6375989263)) (node (lf 59930565189677) (lf 122060555403356) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10268893321) (lf 3162479) (lf 10268893321) (lf 10268893321)) (node (lf 12953526453) (lf 8265042150715703230492) (lf 12953526453) (lf 12953526453)) (node (lf 14430150809) (lf 140746616209416) (lf 14430150809) (lf 14430150809)) (lf 8121131093)) (node (node (lf 6375596055) (lf 878307491057238046) (lf 6375596055) (lf 6375596055)) (node (lf 1564735) (lf 8412724196293774934056) (lf 1564735) (lf 1564735)) (node (lf 53332690001951) (lf 84671925010446) (lf 53332690001951) (lf 53332690001951)) (lf 114852675792889672658288700))) (node (node (node (lf 1006706695) (lf 3326221) (lf 1006706695) (lf 1006706695)) (node (lf 1384489) (lf 1035944475614822484) (lf 1384489) (lf 1384489)) (node (lf 1646789) (lf 9371981927318366765128) (lf 1646789) (lf 1646789)) (node (lf 108203214755541699262988326) (lf 120956614574106) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1220629) (lf 3227975) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 6346436651858344083484) (lf 1482805) (lf 1482805)) (node (lf 123159128408264) (lf 15972884590) (lf 123159128408264) (lf 123159128408264)) (node (lf 9298226494919463764140) (lf 8117450201319434911804) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 102815008776339) (lf 3506553) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107355) (lf 9371954881531346681884) (lf 12685107355) (lf 12685107355)) (node (lf 16711753881) (lf 5682236762817187397644) (lf 16711753881) (lf 16711753881)) (lf 16443547829)) (node (node (lf 253981) (lf 1008913530189774888) (lf 253981) (lf 253981)) (node (lf 12819325087) (lf 8412580083304722071596) (lf 12819325087) (lf 12819325087)) (node (lf 9371954918371161194654) (lf 120955809267726) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445872513900345131228))) (node (node (node (lf 4899151881) (lf 3244315) (lf 4899151881) (lf 4899151881)) (node (lf 1044936279962468488) (lf 1117018065000661092) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1695949) (lf 9372081021903331885156) (lf 1695949) (lf 1695949)) (node (lf 57731273269289) (lf 122056797306916) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 117108525703317) (lf 3408215) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424759972) (lf 8264916049926136627228) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544200348022960848916) (lf 8781280757807751200776) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 16040960233)) (node (node (lf 33537051025421) (lf 878287699444989976) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860061) (lf 7379562407478526738462) (lf 68723570860061) (lf 68723570860061)) (node (lf 14967070931) (lf 90169349013516) (lf 14967070931) (lf 14967070931)) (lf 13872528070710259417144)) (node (node (lf 6510092313) (lf 878307492130979886) (lf 6510092313) (lf 6510092313)) (node (lf 1597507) (lf 8412724198492798189612) (lf 1597507) (lf 1597507)) (node (lf 17248821469) (lf 8707754993589701623822) (lf 17248821469) (lf 17248821469)) (lf 9445881521099734106334)))) (node (node (node (node (lf 1335431) (lf 141304359002337) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 954870335869190202) (lf 99517145063587) (lf 99517145063587)) (node (lf 1630279) (lf 8265006138411358617658) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280612) (lf 90169885884436) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 81000834017453136196747268) (lf 3391797) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 15906218149) (lf 7084324427007554584600) (lf 15906218149) (lf 15906218149)) (node (lf 1679501) (lf 882803943187972116) (lf 1679501) (lf 1679501)) (node (lf 1925227) (lf 120959433146436) (lf 1925227) (lf 1925227))) (node (node (lf 14429642899) (lf 3539301) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361316282518) (lf 9150422815860589019164) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 52232641372183) (lf 8559982879317617229832) (lf 52232641372183) (lf 52232641372183)) (lf 2023651)) (node (node (lf 121506572181645) (lf 878300893853155356) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557073053) (lf 9297933724652820332584) (lf 106115557073053) (lf 106115557073053)) (node (lf 139103322218709) (lf 8707854071681992327180) (lf 139103322218709) (lf 139103322218709)) (lf 16846119099))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 3154452519) (lf 963880284506996808) (lf 3154452519) (lf 3154452519)) (node (lf 57729259986953) (lf 9372081002112122585152) (lf 57729259986953) (lf 57729259986953)) (node (lf 9003074085041039229124) (lf 8560172037099036901396) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 122893) (lf 3326269) (lf 122893) (lf 122893)) (node (lf 12819226767) (lf 6346391615862070296604) (lf 12819226767) (lf 12819226767)) (node (lf 1958095) (lf 14898937907) (lf 1958095) (lf 1958095)) (node (lf 13429788191944845590604) (lf 140752253354076) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 12416393353) (lf 3309935) (lf 12416393353) (lf 12416393353)) (node (lf 12953526441) (lf 9298059818845317169180) (lf 12953526441) (lf 12953526441)) (node (lf 16711868617) (lf 8781496930589865377800) (lf 16711868617) (lf 16711868617)) (lf 8389566517)) (node (node (lf 122606218076311) (lf 1008913529518686238) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523358271) (lf 9371954888128416448552) (lf 8523358271) (lf 8523358271)) (node (lf 105784551419033653416149022) (lf 90169483231246) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 139105067180221))) (node (node (node (lf 9597689991) (lf 3178773) (lf 9597689991) (lf 9597689991)) (node (lf 89464347826474012186542088) (lf 1008923977362178134) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 13490495625) (lf 8412724220483030745172) (lf 13490495625) (lf 13490495625)) (node (lf 131407143297191) (lf 130852219371546) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 46732801187861) (lf 3162443) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593337380) (lf 7822176177757792567324) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698586323) (lf 882808885621522483) (lf 14698586323) (lf 14698586323)) (node (lf 13503584176538450182222) (lf 8560181070686570725444) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 981871590655615122) (lf 3375485) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16845856923) (lf 9371972895929856196636) (lf 16845856923) (lf 16845856923)) (node (lf 1117010369560772760) (lf 6936642381429482881036) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 1040503)) (node (node (lf 4362330137) (lf 1135014319756378152) (lf 4362330137) (lf 4362330137)) (node (lf 17114325151) (lf 9371810775139363586092) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 130851414065166) (lf 1843297) (lf 1843297)) (lf 9335178535360133824700))) (node (node (node (lf 92919001325703) (lf 3244321) (lf 92919001325703) (lf 92919001325703)) (node (lf 15772016813) (lf 1135033563021803622) (lf 15772016813) (lf 15772016813)) (node (lf 1695939) (lf 12013600776) (lf 1695939) (lf 1695939)) (node (lf 66527500509225) (lf 140748495257636) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 6641530511650192507012) (lf 3178845) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 466983) (lf 9297933718055750565916) (lf 466983) (lf 466983)) (node (lf 14832804051) (lf 78074452492296) (lf 14832804051) (lf 14832804051)) (lf 17248919785)) (node (node (lf 4093878293) (lf 878297595049787416) (lf 4093878293) (lf 4093878293)) (node (lf 68723839311901) (lf 9150449838557864919070) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846119067) (lf 103363488743436) (lf 16846119067) (lf 16846119067)) (lf 17249018089)) (node (node (lf 6644080675) (lf 1026927929101942830) (lf 6644080675) (lf 6644080675)) (node (lf 1614019) (lf 9371954890327439704108) (lf 1614019) (lf 1614019)) (node (lf 6778806307) (lf 8781641049076476379150) (lf 6778806307) (lf 6778806307)) (lf 9408965512754617893054))))))
set_option maxRecDepth 524288 in
private def p31512 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40e605a80b9004240e2838c7af165d41be1688360a0db0b0c3578288a0d7179c61a50698a1a169a439c87301c6256c42f50678d661cba832c29d20c7080c146505d802a417280ac5e92029404e80986c4a0c31abc7fe4947928e1c4282fc01f0469417600f8230a0b7059482cc01d0169411616186af20892ab65c081dd1559415e826872ea0ab0b0c78550078386401a430c84912ba2182829c31507d5414621c84d690c7252c431504f90e6256c46348f992a623e2826c4050d62122a825c6b30d621cba440c8c11101412624590478d5a1aac3975045851e007c05d48ed846e0ba418f486f90de23b2821c12d005e03240705041804a122a81fc57b02c140f6104828ea0771c5c39287dea0731b9c245503780960a740545035880a1cba819c6af205d40c6357848aa05f0a747aa502d840608c2815c49f014540a62308706a04f017c05b502588c60232811c34107d540862f08596a03f017c785501d85d2041280dc29d1e9140660258203202122f649e88bc90af230442b5017803e02da80ac50d0b5124064ae8900a02724c47968596a0230a74118500f858640363578f54a017017c05a50098d5e0a3a803c0cf0af6057a2eec76b0ece1772802c47b08ee400e3b587670ba54006187872d0cc53dbe3b387811edd24a6494840e90f324f443c4fff84060aba7fec203051d3fee023808e8f771eec3e3872e9ff31e042b04ff78536080c11a4ff58d8a3fce49989069fe30b5416980289fdf3c3c3624fed895602a228ac0510942145420b4feb894e1aa42454fe984823bca7f3c497006a027c78786c29267244c49945db894a02a22ebc5db0902175a376c483091217522e1c79b0ece20942e187f68dcb1bb4372848a9a2f1d9c1ec8d168ff71d9c3fd4fe5808e117c20d4fe3868e09da7cbc2cf01ea0cec17c48e791ce11d2425c94b109525a67cb8968925b25744964fe18c063d3a7efc74b1fbb1a647e84fdb87a6209c1f94fd9830a395a1a8c2cd028a0d427ebc2cd06a13f56184830503953f4e4b589689fa31d941a387849f9f15b40dd81489f9b0c541f948c992ba23227e5c1491e26213a7e4c857118223427e3c0bf1bc13f1609d808a9143254c4504fc381ba0b8245ac96b11693f060bc8e149efb1a4c7be4fbf8d1a3ef612586649f770c540a04fb99ac205ac70a4fb7821e13642914f678eca0d1c7b34fb58eca1a543c24fb38eca3d9a7d8c46309ad3ebe27f872e9f5b1d3c36887d69f570f441f94f818eba0ca47c04fa98eca0d1c3a386990f093e9e34c89449f0b1d3c7c24fa581f616a27d1c75d0e6e3c143ba88f59f2e23d27d0c75305f5229e0c68d6e9087210c45342e185960b827cfc7670f221fda7cec96311d93e6e03c8f8c9f1f3e3c0984f998ed21a147b64f9792d625327c6c3330eba3e32447c943111d3e5636a864892a3254c4a84f9386f23e0a7c8c74f0fb53e3e420895685fb0b3c17e4f8d84c21dd47c5c88f128625527c4c2cf066e0be27c3c6d50fb13e1636887d89f070ccc3ae82cb0e7208347c0c77505be3dfe44f894e83a30f7c0e541cd839a0c540e84f7d8e9e1b4431f87250fad3dee70981791c6d3de63a987da9187210c4614f778be616a27bac5f30b4d3dce301863e924b250c49249458eca1d3419e878490df258c4374845908a2514388486d9eb621b27b8c89f10dd3dbe18383050ff21c943314d0981ba08446844f6d8c0619927b5c6770842351a44fc963113d345e3ce87fa915321144548300924325ac4904d0f80f6345c687843b1a213da612986eb0ccd3d9e3a3878490e31d5c17d4841908221c27b2c2d10ece1e7439742f7859e0bda17dc2cf05f53d8e75287ab1d3d3d861e08f5f8f1a0d3e166834e9a8310846a04f5d841e096a7adc96b11e93d663c887f89eaf1aa47aac2030511219607187e1919a1f7649e886485eb0b3c17a46498fc21c543ee46438e4a1902304c7510fbd093e3b4824f0c12198a1fac6430e2e19221f8c3f5060a0fc27a9c0cf02bd3d4602680a29e9f1d5431f4f4d97aa202c5ff4f4b868a09da7a4c04b1e193d1e02480a29e8b14ac2194f439e66185c494c8cf0d0220fe41f89289e830aac255804b01493cfe49788cb9296232a79ec31307d914963b185249e7712a4024819f01453bee0268efa91330c0444c8953115910d620084349e73013425280a49137250c44d42798496199a13ac275060e09e279bc2530c06198a79ac49f0976100403584330052135c0518f0b016a04740a783db0b9317240e74f3387f2123c30b8033081d3cc624786170d853cbe4298f2d927a2412795c3f9091e187401f840e9e5300fc1fc840f04323c9e46788879226221a792c57b09153c8e00c8f21854a3c3278fc34504e53c76290871111ee3c6e4b1894691a7256c4694f19803e00640464f17860222744b588a89e23009c00c8f109e2b09b40464f0387be1e44781485992b62162789c95b10e53c4624c84189e1f24cc48988549e1b127c0524f0b898202da784c47d0906135a783c5870e7a1eda782c4d90a413c0e3b385cb103e1fea780c76904960c7a77fc3d90f3a0d8277ec4cd01753bee25284188de71d9c3798ef984a619a277bc24b0cc5046e298811b0ac53bd619182cb04260de416f4c638ec21d8c6314c0f87720eec60743e586460d941f24ef38bf619523b7c75d0edd) (ReplayFast.packedGroup 6 0x169a80ec13d203942260338069063d3d0e2588f4283830704844511ba1fa122a477c91311dd446626c852109f23e7447b51179152222c13051158d0a1bd2889c13d026a0c7a888c06f063d443e06480e29e4b149c27446a38d463c92886c2090c15442e144828d048e44261ea82c892eb13144ba51078bc21642882c62d12750aae25582ab009602a2881c21f0051440607f87590201108e2588651084543fe7e4840ea1fb1a9c352872ea1f703fc080875905ed43e63ab82fca1ef082432250f5846208d431c82f8a1e7215c47350f1a10e1cbc353848aa1df19e457350ed85860a3a875c8b1121943a61ff84a30915430e25890c2a12f128c84b50e781a213a284bc63b1db5042684b82f88207042400b8102a1cb15cc2ba906ea1c7129c31c862921c541de2be872e8f7b1f3c3de908720ee1cba871d0870b5a16a43de8faea1c312ac02082a50149435e24690d6a1bf131c05b50dd89e6038a86dc45f0115436630d840ea1af13cc20650d587b21e743ff50d38c06198a868c0410149433e43c8474a19b15b4473887d0291432e35386a521931404287872ea18f159c2c950c38c3610ec86150c591a6231a861c40f0ca2231c4698426a1830f5483750bf82aa15f42bf828d04121cba85ec4a30c6e1b5c3a8841ca177011c288909ea1731d443ed484791a6211a854d0a921693ffe01e8ffea16f019404550b5819205d40a450b38f3e0d82858c31f215f04740908028a15b03240a450ab89261eac36446b789e600f424986b90d6e166448284eea153413c27750a7803a022a32ec65d08613c962648f24a14b105c851c7550c81427e22f8416a08b019401450398a5610c27f4c04b1fd1404647f85929fff1b0c79f84ee9fd30a740504fe790d224d27a8c4a51ea13f3e2b388e69f97062c01a809e9f6f014420e4f818c5618f439744ef89e6104226dc4ef0a3a032c26d46e1927e1b827b7cf130ad6052400888ac9e8b15ac0a6c0c902993d0e32884269e0b1b8449f88d89de7133405c4e6d8d5e40247ff828a92eb197421a496b898e01ac05a496380ca100484f4961899a41124aec04b202124a61fc892892b702547f3411b8ed6046a4a9c0351f95252e266903892931ce47c0494788823d0a4a1c7831edd24de3b18fb6923b02647e7491b8ec23fa248cc4c31e89245e3b08ef28caf1d8432b46598ec2196232ac7610ca910361fc840c88230fe4208440b87f2102a207c3f9081d0d4e16683528a431d8c29048c58ec63c123b9c75d0ee51dde3ae87768ee31d743b847758eba1dd2291c7630a451fc63af87f08fdb1d7c3f647ef8ebe1fba214c3fb0851053604c814c829702640a5442387f6108a213c3fb084d052604c814885bb0b2c16e42df85960b7a171c2cb05c502be04b80ae884b0fec21243e587720f9204fc095013d23062658e6c91272314449483d92a620f245fc8c1117d2226460888890fb230443e4869918221a242ec8c110b922c64ae88b091f7245c47d48f1922e23c2489c943123923764a188dc9217258c4a348e992c62582472c963123522de4b188b6912b25ac44a48e3922625d2089c94b0225004e4a5801291af252c46b48ad92b622b241dc95b107523864ad893691bf256c485471192921c42300c9190c01136e47484da88eb238c23a48b191c211d2457c8e508e922b646f8474860322c4180486b915e0c0241ec8ad0601044e4358112802720f4009483b9076004a850c3f90882185c0199093891e424a847c04708313f961ff8fe49f7b1da47de4fbf8ed23efa7acc7671eb13ed61a38fb49ed31da47b44f6d8ed23db279bc7691e6d09e63b482789e6711047994437880210da218c40108611fde3b387f68fff1d9c3ff47f98ece1fe2274c40309d11e163b28784882f0ffc20b47fd8ece1ff206ac2d501a90be616782f88ccb1da43324ef98ed23be2334c7690cd119863b486609deb1d0c77a4ef78ed23bda331c7690cc5199e3b4866688671004219460b880a182a20ac3ff082910761ff841c88370ffc20d441987fe1062298c76b0a614006266908e9f531c8c800451587fe14527abc4c120153bee4148fa898c70a7c7ab493d8eba318a49dc3ff1df51b8e37185c11276243e49e890e9f9702540b880c91f96027a140c0230502058a843c573210d427e0228203005124fe489893ea13b188c318872ea1371f943715099808e12841ff850908be105a84bc04f046942560308063063d424e20790919e7e1b0a426c0410145024e460884c8123024400a80929e370ffc250850900a6105a455c7b30b2d08ee18087111e3622aa119c23b003208ca847c069058a02da846c33901fd422e26f8580a11306f418f50878ae21cba842cff30d8d420e137831e91670c0446288b2a1031dfc2b1487592ba21d283fc023020940f6358903ca0fb0ffc24c84169cdb15ec0e18e6ca0f741ec6b5816f1b2541ee0b581851cc941e61138274a0ef100c2455059893e1b9437780211e153b6e1ff805308313b5e76b87ab1db53bfe1688efe9dd328c451d8809146d2416482893d119939b682c815e9b3739b46cd817b1ae139b60bb818f1cd92f263cd87fa978f2f1c5de88091791392e72584f31dd141d615f831ea0270d04829814086c30b441eb83609dfb060c0b681871add11c61618efc88d311c423784690f66404a839c5e70b2d)) (q (ReplayFast.packedGroup 6 0x49ce34883f4a4e3121c014526f82760242936c74d1f2d417e00a905ea4d7007c1278434a4d312c42134f0589623c1421352678cc2199c392903d209a0c4c2bd906ea4cb12ec22780650869498e30186608e1712ec385486180fa21840704847908e01f2930c02302c5497e68b86f4a4bb15ac0d9814aa4b7010478651578952455a92cc33905e9495e1778230a4ab0a6c7aa525384ca0804118525185521aa491c524f8c7218a439746e3816a02dc0d782b10dc5493619482e2a4971ecc3508feea4930b341e188b2a48f090432bc5fb0cad49161ab828aa08315fc1ad9040a4870a7c8314edb89323b6a8fdc4ab055a029a8dec5ed23f546562318041097646548de52418ad605bc0a4509f8082129484f523f830e178c2b38493115548f602082a11e1948ee2488039081948e6101923786ae0a3291ac4a709121b342d75233897617cc385442780b2109a918c5eb09ad48be1018286a45b233c49986bea4571c5c28c52299e2e465a913c6851e6d489624c8445082d46f624f91bca4471cac38b922309321462911c72b0e2e180c20c8518a44311ec26b470b8896135a27ec56f1fd513de27e870b09ed487e08788c4a43b161c39e84fca4370ca43b9484d893e213290cd1e103a544460369110a42f129420b521587c63a5a8c2c1992309484e4ac8774a42315bc26185d2883b013420e520f88ae1052901c44b2405483608d8558a417008c00c8104a0ff013c83f8238a413096c903cf8b0ee948161018238a40714ac2ac52018cf21dd28ffc4d909f147f62fd823a964f01ac26384328cbb131432e4b25964a2c9c2048b2aa08341040b151fb897a135a7ddc3411f760fba7bfcf7f05c547e634d82749077016441d51f7819224728fac1a10205479639b87729bdb167c3a887d69bd7172c6e6c3df0ff9372e6f58dc31b96185c6e64deb9bd6186c30e8e069bd737b430c8deaa23336a46c54e6b8b6e44626fac25919511b2607d91e48d8337d40dd8e6a822b046408a802888db1b0423686c8a3e71bac21a51f1857a0b0418f51ef8f9a16aa8f6c61d0c32365a793cf27043515763b587650ab947ae08f8028a3d30b4c1049086a3cf1da43b386f4a3cb1d6417d51d7a3ae35fa8f1c299052e39ba6d4ce97052639ea6bdcd7b0c3a36a28f0c3db07ae40228efc50b210d47764218710a3b7016c25980ae80af016c02b8d2aa3b3006414651d7852a35da8bac04f020604041679174a3ab425404751d383863d5a8e8c06b123116c646490d68b5716ac23d85b0a04f12240ad828e8243048408b808aa017130402f90272016118c8e7c08b011a091c09b51cd9e5a166a8e5c4c109ad47263f285c09fdf125c7f7809ea38f3d1407383710b3147163d98598a16b15ac85a51c38d520a328e0c2a51e7146fe4828598a37b113c26b48bf917e24228ddc87d121146e620689050b2546de15080a6a36b127c7a3413982720b9c07f51b388fa11ec1ab81632363008c14651af80b210928d6c015003a15d40cc848b02c60a0c05451ab8be6135a8d4c0cf234f0d5c0b14f7185c63dc409851a5848219c412f51a3846208d43478944a3431cd43b74f8d8dd61fbe12986628f2b01ec33f8f8c8d2b1a54139424d80523fc4126831e8f271e4c3ca848a87930f243f749758cda245a22ac45500ca25d2250c3ff0942122a40fc791103e1f5a8cfc7390ee946763c78fd6a3370e6c1f750df80d6437a8ccc7890fdd465e39e832d06fa3f0a8cac065086614f40455193903a0f743778f58a3231ba43fe4c4d8dca1fe2625c499211d2eb61d48f9686c305441b04bab98962eb45d5866d1751312e626867b0cea312a626cc530ce231328c7c7910ff540862b3902091b315bc264848a8d031a0441f88d8a31b1e5c146518b87be1ffa8c4c5a90b6215943d19187915a24ac36246ed8dda174c1ef87f8a27f223c4514f53a27e3d4a8c2c5750b51460e24485a8a30301240cf80a8a2ff11d42c8cf2d0b2145f60298635083945ee26585d4a2f315ac45850cd81924332824c4012091424e1fc8617212545de2bd81d2a2b71d5c8ad50ed8d5e43b28bac0cd063d22be37088aea2e743ac2df51718f461b5a8b7c79720dd45b6862840e838f071c05a516b803e0a228b4c5790d66122a8b3c5790aee44e28b2c933115d458e26580b4a2c300fc30e8410a2bf14bc219515d8092064405150158ade067c80a515b845a0bda805d00b07b6409a824c4c52091454e246915308194566032840108a624628abc0410332028a8aac48d09e6435c8a9c905218d45463d585e70b35453e05782b10515453609f9074a297181c21b514991be23fa8a3c5ad0b521d443c9872ea28b11444ba51438802114448c511f8192447a8a0c79d07b21fe289fc3d702c5435e01e90d6a27b01bc3318430a27715fc2be91398c4e18dc39751379e5a11d289ac635046d44ce2f485a6a263215c04f51258d421b0a841c04707fe128c84784170c4e432c89290c884cf099c8414137827e04dc18f512f8ad6447c2f18f13202144b625a88aca1ff0cec17c4869a1fe027a163c86912110b1616282c7063d44ae28290fca253080c14f8234a0eb0aec83a5127838e072418f50c78bc6431a892c57f0915448e0ca80cf02c50bb6176831e8c47105c20c86232191088e1118028a2430c140e7511f836a15b40a4511d8bea) (ReplayFast.packedGroup 6 0xa549b0539d8ad613cc0ba8592a7370ba408153999d723aac3288ebca30f02642b59186a72f1dac3b385d6a6c31ecc9b046e18dc224429cac7b302f6165a9c9d2b705f21d4c2d55391848e09ca9c7c3cf07d94e163b285609e5300cc09682db02fe4e14794538d891e103c9c5cf3f0d8d4e26350912ca70f0d040a05385801e038278ec6a1096222b2278c6a1096222c2276c4f109da3c723f0d0d70fc243729c1c83707e1461e3d99186a7030f4c3fe4f258a063c9245fc8bf07094dfe03381cea6fb068c053537b85423bfa9bcc049033a0a8405051cda1ae13cc0c091cd11994dde293872ea6eb06d42b685c0a6e744343974f2581a23c929b8d24911f94dbe102860aa6db1f142d3536b8d421b129b4c90b1246246a172c20305360b9411c5367899a1d9c3b4936585861abc37a5363874a08da9b0c8cf26bf24cc23650cd813243329aec3d1073e0faa9adc2cf05a608da86cd04f223d09a62a9854d0b4d04ce01f90d88257010c09980cd0201044e1348265063d0176063805d0256147c08953598326058a9abc117063d495e1019256a6ab234c7a153538052033483a5351826603340934157816e11fc24184cb00520a3c059811d823a055a92bc29b24ad4d3e14d900ea69b1a8497f534b804608c2902c29b24094d261ee83cf107143760b78033025a032486e505b8996070c82d50ad82d242b28c3c6a1230d1fce00780e68bdf1fcc2f785d8a68f23fc91f5011a5ae159c2f1818109e64042439c12d223e05a40648872a68b24cc3635343813215b4867911e9feb48fc3d98ff4a5030a849405341830213cc86351738ace178c8b9532381324c8a985c57b26154cfe16190dea67b47840e7415787ae055c0e7533ba3be16a43e99086a3bf16b48ef85aaa24715d4891533982fa05ac0c28e16844708bc1115337859e0b4c11c45cd8b9a10da99ac1ad261606aa998c491007205e499893339e5e027a0e3c067038d4cc62b581790b2d4cbe00e8164a46b129c91a86d6a65b027c7e4840ca657435c82790b4a6531da421b50f1894e43c2993c185218d4c9625891aea64715b4456532180b24bea98fc56d036a052a98ec2d505a2058a98dc4cb038602d298cc20326254c5e0678193009e0bbc08353158afe41da989c28d21820a228d8c6a92361481602782ef24094c4623d84890dad4c3e3288f04a61b006c0138230a617033c0b253098eae0bda983c7150e4a1912982c76b02460c7a981c3ad02a20ed287bc6a9051a490c87b509b896a426a95cc43b081d492e14c924a9ee30c9c7b8462388ba188a85fc489217d42a601e90a89fff124c7ff4f6f81323dba95ac745257146b625491aca18700fc861512f82de44ba35bc4730d6d136e1fd84daa4bb1cec95a520382de4972900c7352401466e2f692028273010c09c4601866e466a1fec3fd0c0113be01e84ee92930b2c4a452eb85464baa974c4ab25d14a9e19492a6a4a70114929529b878a4a6a923c671248d493639c924ca4730a6c91c5301893e029a8b0c48f22c1467e194919ea33b0f148ce4f258aee3c9280ac4a920293f2e24a8fca9e8b05d47a2491b8ce2246a97fc48f2122103a8c0c4a923013e261cd8f88a4871aa49215217809a485a20ec4a508394436358910c8d930cec3644bad8ea62eb27dac7491f694bf635486d68213042411952fb88763d0a97cc3cf05914bde19b83f28b7f159c2df51b186ae46c40ae52f58bc24722979c7570c7d246620089189def180c3438ef6a4af013c92b45db809a176a978c12d01c1312e22d8c4aa5df126c2f991caa26715bc89952ed8aea066c2d7515583024552975c6a906aa0a2a974c2ad014948ce24d9232a5cf177c8e54f15808a3c52972c137011d24a63288928a5c712ec21952e192a222e296fc4c309154b7607680288cbb14ac228865ca5b7159c2cb5035880640d279ac49f014a112c86f827b1e690a0e0cc8575093e130481580a7002e006c0b182830915447e0b4911ea2e3165c34f9170a21f04b40b4910ea5b30ffc245904d0d66432231ac4590c6a3b6a96bc3fb0ace12bc45652d58b961fea969c45712754b463068414a59f1aa4144518589524612859c15b21654b360268509242d4b2e02480a8a25b159c89652c9887e3d0a963c05f1eae473c80f52c5898202e2961c0cf02b94b0632284a30c814afe29685d4a57b1e343db507b8e860b823dac73b0f693bf677e907aa57716dc90f52b981be16248ff52b78eb203ec87f47718e6a19ec1998770a56b0e0410982de8f6b1af43c683750f694ace19a91e4a563143417c5299878a4a62957c54f01fd4ab603d8260a55708fc12d52a98e7e0b82953c73905bd4a963a982f6a54703d40d2521b8e72486a950c78d1fad4a7e1ee87fca53b1e243f848e991d2253a94dc78f0fe14a663c785b90fe14a5e1e883eea52b0cf417c5293867a1d3417b4f898eb203f47c45291892e027a8e7c3db239d3f160218fc4a51f1f8c28d85d2a51b094c164528b873e0fc2944c04505ca09a411852878fa61cba942c31f20ea0d5414351a9832646a2941c2e504d608c2940c1972366029a92fd25f201149fe025927e854f012c15380a4a4ff0a9c05451d18802474293ec04b053a029293dc4c700d625ac21981af0a3616fa93cc49f23790bd619d82f4a073130c81c52778a56484293ac47d0519))) (q (q (ReplayFast.packedGroup 6 0x128624d85f30aea14242d38457082a1d3c78d83ff09421e4c36886050fb21c1432054898a6610c286dc04721b5161630b86a1091e0fe449688c9116216149f050a7802e429a831c29b20c5521e3d59330a90b0e2c1465363a6c608d2a41c6ef07ba1fe2775c3b504fa0eba360c6c11dd5478e00b801d011936a68f18da8a90318747e4547f87aa0a32a3ec3db059151ee1ed9304a8f3200c4048c349e4f18647384d7d80723c9a6bdcd7d1af53c9e793809ea8ef0a5c7384d7d8c2e186c6be547588ae144483e5341891a4d02303c401033215d42f980d3091646b48a386070869065628685f30aea06542d446f18de2094c9aa53598afe4d62a39c0c9225d51b6023908f082e1d54a3652df8af6100496f5471802a01bc8698418a8df1aa4a36c6b10c8151ae0ce8f46a46312f4918546983861762a33c34d1e89519605280192625518e02092e8a8c3065c93f535384064d4a909c10b2492484aa2fc8330d1e1e12a2ec2df227e097a171c32701ba0b8a9b4c7610bf64da2a2dce8d052639c208cc117023202d26b5cd931abe05d46b54d9d816e0f6c05a4d659aca36740be8e469acb06040c28d648bdf1e3c1a744e5899217ba08fc4e5023e0352a2cc2d12485515e03584c70869515630d8ca6a8a70a44a2554518d524fe2a27c2d305a243b2a26c2a328970b4c16891c2a8930a74a15544785423ce2a15c30f061a0b4c1688287051a1abc1644b298d5250aa546ca8d03c207545944a8d9556076c546542b85a60b44152828ca7670ffc0268ff085ab0b4416a93b2a2ef00eca15504580824112882c30d06220b4416a815d22ee4c7222ec45d220944d616982cf2269411616982d508024112a13c199284d416e2bd905aa863017ca1854458336509a9ddc04302764eeaa1bc0651f893fb61568feca84f15d498e4d3d85a20b3c69e942718460d9460d542785a20b3c1b5837d182534f616882cf182a307c1b88c349a7734f469d5359819e0d6c9ac5417830e50da9aac6070cc54c7e0c08d9481a714a406942eb85d618cc11948198f5e0f8c40c4001a1263cc40009355125509e613c9263049e08d2867c56d219e4c7a9f6d3ed0819034e0699416a7270cec9c946ed890617a429386ec9e4f3c9c428517b8af6070c8bd52c980b24b22990c1b5223e15b4a1350e98d5243a280bc357248a0a1c24190168d0310f430d865104b21a0499054438e0a3a6a1fec0cf26b107fe0ff83fca26344c449a53f189264fc2862cf33218a4c82a20c7ab27c149a6328843f04b218643409268908f10fc02c8259108e3d0aa1fd0cf216950f61ab81aca8770ccc12d5439831a50de3d9859a9e533cac46687dd0c3a123c14a8f28a86b23fc96d5433a1fa4722a01c035280550c61ff80471fe150be2318fc4a85b011c22d92c6a827118ca094b9b8c322e6a4f5c9e5042227aa070c03b02fe0b6c070542b85b60862a14d4291ac200ec6bc5429806e00d471045858b0a102a0e3c4cb038d322638f8644990f3224643831ea84f21d448685c0a84b12d49a14f2791961042600c54901212e6e6008b9b0cea300a099c1330c363c9a732c1711cc9508e23193cc9ef7118c9774e179ef605dc0c78e16a84321c41d6541f822e073aa0ec7d5279d4a1e3e693ce8f831f0494353eb8eca1da4389871f27d5506e8bb8162a8330e940824ab180ea2ac2a0bc4ff09d150562b785d49eef14347bb52e380ca113c9715413826e0242126c24d04a20c7a8c6d18d262550463a387da8257010c095810705aa0c7aa07c49100724cce0c79333281b1ebc810540b8bda1752a04c1b32481501e2bd91a8a3931f5425386d6837712e42b681bb239148d63ea9234a80b05f40c18daea4df119493753bb85aa4eeaa01c17d013d5006231926ea7ff118c8de53cb89d64f2a9fec183030a34ea930c357248a0a1c244926091db013c9ad801f00ce23b29d3c2cf274d4fee08b8140a7f30b44169828ea1271a848494a8f95ba01d454753f7889610d29b5c7ad26d548261999208a71b18749c64fc989223f2c7e484eea7eb18747ff53f3896e22b2896c4b522594fc63d5936aa7df251411b53ed919a1f74074535fa6be21529f5c6470d394fa600f8019011545fe23a8f2d0b31426e158909aa25b1eac3508491012a0fe42f08567225a45fc495840927c14f9639387d68c4b18949f253e787220a329f2c65b22194f8e24d85aca7c31a8435f53df8c3a185c73c4d3d8ace34f29a6c61d26994f760c4809ea7b7444448c53d98d4242829ebd31502c9492e0c7924a8bab14ac26185d4a7ab187436353d38b4e3ebe2858faea7a30614839c7ab20e54f3e2ba819b0b5942062fc9080a79b010c96342f38ef60bcc289875aa0d3126c2f99068a0cf0a3c81e9066a797126c89953c9803e415296dc5e325b54f1e0d085aaa2470d5c89151ef834247ba798c6a11e6124a630b8928a78b124401c92b98c2e4ae2494c491007210ec49451c589e6159c8e253c383161eac7f7501d809e40729e0c4af26454efe02f8f14a77b10141028028a7770b3c08253b986ae0aba9dbc2530ccd4ed62988558a76715d40b253b18e9e191a9d7c51b0abd4eb626e8530a75704ec2868562a7531acc14453a7866e0c7a854c56b21514e9625a9322915f1a8445753a3a73a46ec85a53a19fe611b29cfd0d7120a4e729b0cf2b0c3a) (ReplayFast.packedGroup 6 0x1be402c8e7f21863b4a212c83f093e10949ff8ec6928f20fc24f84251d8e251c9ff8d36928f109476385ed107e127c25e941309ad1a0e341883f907e37846c780131c66336c66e9423295d20fe05f8d8e884b109475a844b002638cc41f94371a6d20fe0098e33084a3ad40608de1107e24760248f348d07004ca584425802638cc2128d8f16de24740098e33084a363c24f86831da60124786915d28d6398474d8099128e2dce2b394a1268d2dbe79d8ebe923b10946c780131c663cec75f848d10f351d47544683884a363c2d980131c66127c3418de10372030479d915d28d634dc75f81cd1d36118c85d86f90df63aa476886491d9a1ecc21d8b868d07004c71984251b1e127ca359494884b004c7198cdb19ba030c05f8d37284637820a4c57b0ba904ce22b91bc802704cc6c780131d52336c66e80bf1bc2030ca168d368267004c75480d7009a12947a8948b08ae46f475f92171d8e13ac0998e6103520324974912f09263b42099c0131d52522c75f84a508ae46f476385670bc624ec30692170a02143c2758f5102ce3ce4945829101ae336c66e81971d36406c73f82fd00760b6c0998129025a34dca1691950122378475a8257096606e410d8883110a237c79685c1247e16540f987e31da21e8c5b99139210605445b7413380760b6c0748863120648fc4a340138266378400980c11a6d04ce7e380131a6e04b40998ebf292248cc7668eb50d063d0437c8e7f108e3b4a009c0131d8e04cca338ebe8027004c0b3884d1f8d004e0998ebf002639848ab8fc6802703242b68013084a0522009cfc710f2216c43b88d7019202640998ebf093600f41fc9195036a3ad425784631ef617cc6f08f0909ae476c02d84bf0562004c76981fd25f63b34380828f1da20d3424786a1219d109648e81af1eae3782099d1bb084a3b1c09994b31b1e01042b3848d19b6337496391952682178c8aa8de11d6a23fc04b81b9096e10ec808885911be17048ed8ecd0db61bec76951bb9a6e109476384f3091a00f41fc81812682455409688ff120611044318ecd01c6003438086fb23763b42212cfc7084a49e62319278884b52dc93c41338266118c69b41339f8e04cc0ba818d1cc24a0474d41339f8e159c21c90d7118e234c279848d007a46e4230844b1d9a3ad40998059095e109473085b7265552dea5b94131a6d52de69b843921ae231c46986f90e023b4c76692c908963ad2a59c09b1f8d504e34184611d9946ee9c48ed29afb0a5c6be414d829a46ec9ce4fc79b1e00f40be94131d7e13cca598ec71f8e454aa59d4131d7e363c7e380bf0186378469b8f5723a606bc9958e60a8cf118c9184fc79f8e3afca09d46729653f1ea098d8f295e3b1c8ac8eb508763b343808ed1296e39848e98fc6a96f02fc6f08f57277e06bc73f861d2151519ea338d8ea827363ca098eb5018610ec69b8ecd296e519c75f54b782fa124404a93412022242442b87011f961adc76854138872363c66d8cdd097648cc75f9341017e23fc4818de11e26232c03594570186447c2778f0b12d6367469b8e6104a6473c0e09413008a09bc73f861b1d9952d62859132a967363ca57c0c31a6d519e05f8f7b1bc14b2e0118164826f02440468063026d49f625582ad25952e6e0608de0907f030c6c74133a95e127c099927d1cfd04ce8ae8e330066110441f80a705420a4474d82db0266123c4a3c2a51da120fe01981670332065c75f8e9b091a13cc16d812d27d91a0e41f8683018652bc6c7483f9da219ac3838291107e363c14b8e7f201e02f46f0483f85223b4479988c71e2619ac383849f1e9202940538e7f0032012414a8e331d364a040d186af051a3984a338ebe8d07110476886171e66233c41f86830eda221c49989470c9600cc203807308da030c6c794b320363b44335827507ea2e6c73f54b39da20a741508e7f1d36086c3d982db1d7e52c679d8e32a95f096480d8e7e9ebb08fc7ae54ad847e01e4130547b848e51ea958c33d25612fd61678339063d2fce1e881d296e3089494948219042520a5b7c48109061e825b6cb6d17e62dbc2de8bfe96db2fd45b685b516e12fd62db85b917e952ae6d48d7ea95312ac8595465854a5192224c047089201940474e37830a05f471b53a3891a4e8aa47c499291d51e640594789afb12446be544189265102000c43b00014206230908085e718cc17953c187f64f029cec48d27394e7e246939e80bb06dc02e4873805e21ca8d8c2a323614c9e24a9326a35b00848d650a9891a42a226dc56709b5527625f949ca8bf0d0ca2f4f53819e3d4a89ac05322690b8e3a282e28bdf0f142f75231893648c2175c26b05d5034e2be80d2a94f50c4a1653bf88ca4efa9a8c06126a113be24684ee8dc712d43714861805e21828a3c489228d52963cc848aa94737ac94f80b89e37115c78d509d8f3e1cba423c031108d141e283909ca1f7024485390fb044a03fa98dd31b03511b8686f82b1098e01ac21a927b0c961b82a50c3fb1e39527e22591d0a93b0ffc24c9030a61707141ae930aa1670a9435480a509160064859828ca31b463436b549b89261a848b29124a9331cac320547580a251d2a4bc49b292b130482a86af0586007c010848b017242cc804549380a24892a48c46125dd523e22d84d6a91b168490b548b88ae4b32913c6eb244d)) (q (ReplayFast.packedGroup 6 0x2512779cb3f162a0dd45794bc587a22f1274cc5d716963a4a74ace950ce619fc5724e9595ba19d459d4e9189d21e843974e8f87fe39be368863e9b371d9c1e993a698ef20244078c7698e3020421680711de6199a5e2ce5103952d8659e8ae70cee2d825d1c0f502812db67f28140914f03d40d641898312229c6ad817b1ac5229e0b988a68313062470b438390062efa1b9c37315b62ba41ba8ad686e7175c6cd8b6d07060dcc5d14bc195ba19ec59e4bab97822eaa5e1c2f90e32035215cc6dd05712f065e0866f0cfa19e45e24bc1978219cc33b8bc297832f0433f8c7098eb2d843388ae698e72c6458f88091645319663a8c73100a3192728d41b02b9388e5ae8b1b06ea2be26e8c487004e0a3a6bfc58f0b16294a0abc20700d2055a693d43b0e663e2c3b74cb1879a2d3619d83ea969732c45a68b4b0b7a2d5a5a6c5b90b6e2d32658cacb159216d456a4b71806a492a4a9caf715fe161c57a494b84464c2244bc0f925b9091612482448dc322d42f742b987820ae41a788b7112d1a561a386948bd70244853908d21f5119e233927c88eb17ac23a8e9125de37448dd85eb08ea3a4424d85f309ae12fc74c86e11d1e4bbc6e8894b1a4e416474b86a116e23a3424792311d2612bc1fd8f3b22ae388c9a18e50929711d474889530bd71b8474784751d2210e42318d27018617ac0608d7f12963a4a5b8c45708ea3a4484c8d2712a74bbc89746e1a0f611d623a84630dc2460c6e8490f8926454242dc493109a496c0b382912742166a23ac4751d2646f437092111ba111d63708dd12422254c69386e11ba2416474b84932376254c693884d0b0611d474694750352485c27583ff02ce1b846e891f31d1e06e42f18567096e025c2c988ff10b2237c96b91db0b821a7c36d8e99097e1bf437c84d709163a6c1f88e970c9215240a987ab153111d637091f31d1e0fec6e881b90bc6159c25b8097091a243c42d847523b62dc47119155268210ec47f8e9511be1bec2e086db1d312dc637091f31d1e37440dc890f10b6476c1588567091a254c693884d02ce496c02085e30b6632c4657915d28023f1409d8e51003a007c0308b7109d6144c281859311fe3c4c901834d20cd2dc60828339044a4a4c17b855f0e3214c2487c48d12a6349c426816724b601043708dd10372178c25b8f2d121e4d0486385bf1c4613ac28d94011f8a04ec2af801d16e204124a9d12f0dc3254c7e386e11afe4c6c4a98fc70dc235fc0c284951d2632c4657942d258e4f34746802b008a388c73784f3268235f44818e9711961c04208861b1d293f1e74990bb08c6349a370c9531d26127ca4a8e99096a178c2b384c11f8e3a3c200896b0dc242cc3508e969f8f254c74985670bc6127ca4a8e9923a63a349a3925b1e1a349c024843d1f8d4d1e80d8e6f007e127ca4a8e99196232bc14882a51d2e187435092ff1ffe10f471193cd1a4d474e7a88f39242e24ec0b38291054a13ac3068e9709261a842c98ff30d854246356848a92a742446bf89530ad639448e9931a92a74d1c24c8e8d093a42446bf8495196232bca4f8e8f271a10f421d8d271d2a3d5c8e99423277e06bc7288e232956254a9c6d34709323a348488d7f196232bc0618d271eae474ca1181af1ca24cac7115347a12235fc9ff931b8186349a848c583093e406ca4a8e6f1d324d1c746848d007e4c6c14882a51d2e1874848840f087246f2848c6a121214c6e24f80a71e1a0054024931aa68f127c09952f18be21c1a93ec267026d475613391d4a46b1eac8105211893e46ea8f9cdd10182349c8ca91bb817e35fa8c1c0c11a4d459e03584bb23e6437a85dc439018635fc060894b9296374282cc0bf21c235fa4a5c4631a4e112c74784571d1a118474a849f21763a448aa8e2300923c344a58e9b0e061bf474b90c51d31252e8aa8e231e8e059c8ae8e51036a159c2f1848d095e252c2e0890d120241cc1528e9692971f94a4a8e988bd7126c2f581331d1917ae2f5856f0936030c06092311afe37441418f3b1ca2118471181691d2a03244a58e970df23d0474c86811cdd252e09684611d2a00cc02c84bd196232bc79990c5119a234474c87dd01261bf44a5900120b24bc403e83f1224e174c16b82570a7e15041a55139893a4ffa88dc2910d6e059c05350bba236349c85d8e970936431474c9495225f03046e850bb854a42ea88dd48b1d1942ee85d91811c46126c46a8875014e066488f8e50a1774b2437c8e98a1071244207507ba4663a427e3d1551c453cd604383450d3609da122c24500513cc61b780d920f53b4e14e906508fa0292766c7990fed3b1e0d092349d7f09b49374d7d8c3a35f275ac065285d3aa616d80069133091c16445d591320ada0e8c039092e44c4798406d8bd215bc29589190baa484403681d0843711f48c142178d520a2a003c21b000e085a73fc79f262539862fc870a9c67116449d46438e2a190a60dcc1b06ca30d26f0c72b0e4a1602691cd230182370a69bc03f27192ab638a87250c8d2a6655681e303e62a6266ec1170b96073a5cdc40117352dce2498b7299b71c143244b9b8976122a5c3c67d16df084473c4947833a49f243cc313060a09c2341c3ff22ce446a212c49f09ad004e0098e3310f21a0c75f848d128e109469b8b9b0e023b3441f80131c66012479a8eb51e82) (ReplayFast.packedGroup 6 0x417c78a442f893a3ec21e1c081073a0e641e1442b99da0f2e6c482591aed0f0e24e92fc86e706046b0435188f2121c36b421f906e0fca0d8cb5d168a161c5a740818676020418983ea8313050c8ce416187860d4208dc5b907964a72059c377257902060d8866b1f8e06c408d816125462f0c0c48b4d07a247cc6cd92b7067606dc059808108ee11e410f894b01764e0c2d58c610bb20dcc2158ad915d22af456f8af70b0e02b46fd421f86764adc6588d9b169a0c5c0c4811b1786058495181b1036e02cc040847908f611f410f866b07a247cc217821718e22f02217c33b256e32c46cd8b4d062e062408d8bc302c24a8c0d881b70166020423c847b08fa087c8ad84d11de611d210fc66b059e10e48778b610eae252c7b68603085d02ce335833b04e63d2c041807f010e08a410f80b3085a19e44d68028885b26ac01440b3934a00a2040c1b7036219ac08d8161254606245a683d123e64adc9c185ab010243bc6308bc1042e31c405983730856079455e442b8cf62d745868acd168a161c0568dd686e72d1c5b291b50b0e375a10bc21718ea2d6a10bc21715c619b457242178cea19ec5ac40818236058495181b7256e4e0c2d581b10cd62f0c0c48b4d07a20c5c8f98d9b19620cec8ad8217085a20bc04084cf017201c42158e9915da0dcc33a8b1d16c60dd457d482f86761d5c984822f256e0b3c4a593bd090a121c2a08e90885b3db4200842d1295085e19d8757261208bc0d8866b023605849518189256e105c5b08f730df2434a0d8c1b1036f20bc1f841b1823605849518189169a0f446cd8cb1256e0cec10b915b27062b040d88b1b159a2d7c5a28b5b169e16e4453896883632b049c1811b02c24a8c0c48b4d07a2366c65892b7036e06c46398ad7171e36845a946ff9686203c5a341b1a56e062408d816125462b040d881b78e6a1d045a341b1a56e32c46cd8b4d076e0f440c4811b02c24a8c10b938323e60cec8ad8abf15822bbc1f881b1044a09cc37f82ae836306dc0d881e515a21dbc4b4894d16423f4c94e41b196ce2c8c5b48ad515d61d743b78333059a1e3411f894d116a22a40d88352836f3a545a5854115ee08fc56385b916ce2c8c3ae876f06660b344a681b711512b1e95b8ac715a22b142c3876f081225544a789131f3a487427a80d70e1e0bd4105862095ef2bac2dc8abc95df0cec5a18b5316aa2d5c3a0876f18ce25344aa8b4b1fa6223c2a09199166e1b745a88aef15c20ccca564aef844a1a341394ad796d23a545aa896916c92b069c1833b023605849518189169a0f446cd874d05f2352c1f84abf960e2b045818b1316222c3458587410b72201494e896912de2c3c47c92bb0a862c2210bc11b02c24a8c0c48b4d07a247cc6cd8cb115ae2bdc9c192b7211a1d042d58b191d36161c10b8abf16022bbc2dc89691c462bf210bc6bd042e3aea74dcb2116d23a544b48e2316c925a6404896895ef4adc711911d15fe2bd45808aef15fa1e344018e9b0dc2257c7838af6a23b085c91794aa95af2b5c23a4e23a45e4a4a56bc11b02c24a8c0c48cb11c460cec984875705f208a40c4811b02c24a8c5a683d11b360fc456b88351a9704ec3bf85430bae2d2c6a54ad787e2082c95b8cb10312046c0b092a3211a47cc4538ad695db2c7c5b2837515f92b5e5768ad716ca44bc5744ad790022b5a57bc83715ed2bb65818b1106ea2bb2453c7370e7a2d920b0c11b17864adc0b084a9114e2eb47cb80f517460fc438c874d05ea01142fa9133223a12148f291d3044202927c5cf8b24230ccc11f825ea3cb019404093b4914f05842548f3b114d454619991e4971f203c4028b6682c32e3c08d80f902c240aa74acb5515a616e45b44b19963245445aa4b619d2a2d82903c49f015146d656880ad161d43be8da867d21dd46d65ad867f15c52e3e08d8161067621340a048a7a06e0bd20b0c0f50351046e5a683d119624adc5c7847d091205840b28bad01ea2e8c00b83f105ea4474453921123c6154c08d4b8f969a0f448f98cb1171e11ec9038164971f2d341e88cb1171e46d45d15211844a02928dac3f10bf2046e07a82f5008a3e5c3a68719175a4adc8da88a7014a0894231855923c602340b280650af6046a904c66b0cca2eaa8dac5750b4d319e5a98b1916ae25a63b7896925352f065e08b3898c32d4c5a7867b15c12e3e8f98cb1169a0f449618ffd05e906269c18167169a0f448f98cb1256e0cec0c492c3171e3bf42d5821b1ffa4a9262fcc5f0b12162c6304c5f98be163c6334b8f82ce46d40c44b8b83ae07c45c5858f171d06260b38b4d07a247cc658833b028221340b3818902ba0584244920780460a3a5d9cbb30b1e2ef22ecc47708f617628f9c33b079e0faa8e9c33b112e00a417a91bb808a05028c1c3d1039d2f0e19d80ed178545461ba8af69ccb20245b44e1796a62d546d0c80316ad352e6a580c31b412e8e19d8ba28313059c9c981888403080411a4d6b88f212142d44189831235ac70b818b1cc935ae0c48d6aa25f08fc90450fb847e42eea1d83330e6e481a859cae900f22cfa846caf5162e0dd45a4507b8b7a487a59ecb4110062cf256bcad706ea2c7c581907b15b52b5e56b8aed15fa41ee11f8d269dcb3b9476b8e969dcb1ebc3d68ee4a0b32ccc59f8587166d10be2178e909fcb3e2ca1d4fc79066)))) (q (q (q (ReplayFast.packedGroup 6 0x23409b806302ba0d3a438c07f067604ec438487f8dfe3f6c38384bf0de91756a37828a899f1e8481a43c386260fca07dc33b00fe17e407d8229076f1a4c1f9831304e505760b5817d193503ee19d855301f603e404085490bf21bfc177807f0eae0e1c1f9907d25d60f0a07dc33b0bf203ec040839907360e1c0a08adf0aa617cc0ae434f990e05a4642415d82ba06c215cc789057105767d591e302b903ee2fc833b0dfe02041cd84cf15b203ec2a98b0481f702041ce839b16220e1c581878d01f62c3c39985f906c60cec364894d116a0fcc1db834e899f03ec040839b070e0e741b1833b099e2d9458f8ae707823d8411f88bb11360adc05591b5178a005c00e80ed0aa602340a044cf81020e741c3839b01f615242ea88e90aa6229c1b1887f047e133c270894d167e2c5445a8f6091d31754040839d073617e45748aeb1006004a2eac081073a0e6c07d8549114e0cec1c385f906c6366c29e8fab047a154c2ea8ae915b62af41e08f61015a22ec44d82b68bab1d7419984e10ba9229e45387331691175658a8ac5166a0b341e080ad021e175243fc87f16422d2459f8b69114e2afc364487f967a1ccc4018b230d924b847b046ff879e0fca364c3330cfe1dd2270c67f1f35133e19985530ee61ddc39b87330cfe310220dc6452582105a1e1d03d0c8d0dce1e987fa8493257c98f8d6083634ce44748d6f02d2358a07dc07f0eae517a042cd6d1b2a05d46b0407f810a03ec19d807f028102ce6c787ab1b1501fe0408399010a1b2405980fb0eb201fc1e185490a9a092426781b1274e0f9c07d87590d92312c28c870709c212fc4a584d683631c84625851881ab0f3c91740b3808a0352042c08107360e641e1808501660dcc17780f9083602840d88d811b1618746bb41b186e603e404083990736028437f80b307860e1c1ce833b036217b42fc8fab258621fc6b98d750f562e4c0eb8b5c90ff05bc5ae8acd036a368c3d58da68dff0dcc07c8081016601fc1cc839b014236121b9c08107360e6419d814115be01fc0598d85010a0cec0a0808107360e6456f8b6d0dfe02cc1ce887f12a62b543d58aff17d22fc4602840906e52b560a08adf15da087a43fc33b0dfe02041cd839d10fe0f4456a86bd043e06c256ac33b028202041cd839915be2db40598ad690ff0cec040808501661bfc0a08b6d15aa21fc1cd839915be2b843d58ae515db0f9c41f4ae58676087a570c39b07322b7c56bc39d1b0235742798181169123a60c0816f1ab521fe1cd839915be0e1c1ce81b11b022e2c47446ff8166021403f83c301020e641cd8387073a0f8419d812905ae05045b68ad515be367c6cc8d6715ae00f42798181168a2ccc07486ff10c6177c43f890303f64d049ce81af1b4640fc6b94adf8082028256bcd9f1b32359c279818115e92b460b48e56957f1b844a6495f830a05f471e48e9a0b2102437f40b392be02cc19d8abf16da0cec0a083c301020e641c388e9106e0fcc1e7922f017e374c6df8ddd1b5a0a5ca404abf92be02cc04280f9083604ec04082ef0bbe0f0c1cd8387067617e41f983d1079e4b0c96280bf018633f46808d051a0e33ec14b948692bf02cc03f833b12be25960618d2c92bf1ed4474c05f0982367410f47b5817e375a059c08107360e643da80b317ee07c457c40b381020e6c1cc839d0f6a254c5688085070e0d8c19d82cf01662f8c5798bcd17c22fa45f3878d0e82203c3db896512be254445a876f22a205843368b9716d62f941e88f00816702041cd8399073a1ed44a98ad1070e23a4059840900fe2afc74f40b392a62fb45f88bcf17de203c39d91a112a22bd44b280b2957f021420ac499082923a633c8afd03e22fea3dacad1010a0f0c040839907360e1c1ce833b059e2afc0d8809d20b22b7c04e86ff0812106c56b8ae08dff2d2458b8b470dfe19e43da88e923412b5e65a9063245e2b5c7fb4ae195c20274572840928ee3a1a572cb49168e1af437f86791d161c1473c4ae1813a0a5c75284090c362d2476486ff0e0a3b4256fc081010a0e641c380191e120a3255fc07f07860cec55f80f915be46ec73a4abf80fe0f0c55f8adf852e3aea55fc07f078602041cc838706760b3c73a8cbd157e418c9178ad78d5e0f3c123907505911c3e4aa894f12263e74310870f09e92b5619d874d02760bec3b2808107320b3c12484cf128a0f9c0894ad19f8e02142aa808107320e1c3bf89ab079e3c2414549ab86760fca124c33b027611dc17d40858aa601fc040839907360e7404280a1158e06c41248463067605041778d7701863482124c08107360e641ce8953010a0e1c19d820b041e26ac043824901da0502563cd850186118c6964085867603e40428140958318647514abf9d760a5c7fb8e748363317c0d849a5957e081c1288286849309c41248abe92a7254c56089a517f92b062c7858b17d926ae56089ab0b16161c56f4ac1976a2ef42c48ae887fb0ff49ac9076957f081c938828c93572ecc57049a58b122fc24b4c485005109960be8e3e80ff17cc03f420190f20fca03fc08107360e7419d85ab01f601fc0a040d584ca080203fc08107360e742d586c901f60e6427f854d12d212142ba80d500fe133a4b4c08107360e749f1494b88f201fe022807f220520be24690108b7302fc6ed44cf808a417c046447784da) (ReplayFast.packedGroup 6 0x25c231bc74d2529188e3a6833d05f5175639a8774824b04948f5439b81ea0e6c3a690fe8263043409845bf821a136406e852310da04c228ac39722dd13e639e82e1114a210c478896709f21c343db4483834647ea181c43d084d0b4e35084b911cd08ce3f29320806300c42418cc70b7e33341198ca7052e0a546458475093e0c0a119c483198e00c414882d3059e1754119823904da14522eac483198e00c414882d3059e1a4c11880450a2b012c63f80c319150c0e01882910e521c6c186830305a20b3c38280a703461f5c1f983ac890700c4148944b0a2a19ac01882910e5a1c6c1878303199a0a5c653848304ee011499b942b286218fa28ac51505a2322c653804b1da516fea2980308a2b00c4148944b199a00c414882d305a20a5423a8c8b051a4a0423e8ca3247a3ce4a3580a718fe32cc64e81a308821f8465d44838e5a1c6c16982cf046208cc029863e869f19c45b741718bc616fa095c7e50bca2e42018c1710c461cb438d84830256322c24f8031286243448228cb316520a741508ccd157e329c3238caf0e0a187434180128063188c241812b19162ca43118171090604ac645834f18fe333480d8ca70062145465992ff087210f465b891d25de26ac64e45158c4605c4241812b1916406c6538ccd093e3354260872d061e4ecc7a8806b02ce19a43208cc70e0a1164009921709ae13ac2ef85a11976124c3d593f11fe6166a1a7c60d0a2a33341a7893b1966187480d8ca6869f0d3c306869b08b217544a545158e360c3c18187010e063d047d48cc704ee1e1431b8ca689073354394871b061e0c3418182d10d42333438087032486512ca268fa9198e1fe4009878504e6329c36986d5195e0fb45d584d51a7a18dc63b8c64825705c4311872d0e360c3c18182d10a2a120ca188cb3092204ac3618ccd0e021c0c9218fa9198e1e14139864512bd04aea188cb300721244187830d06061c8c167892f126a232c42b8411013e13ac0b3812b02fa327241fc44b28ad19068509269196632dc2ddc44528ad14560b886230e360c3c18182d10a2a333438087031f52331c3c285bb04ee18dc9218ca68c6f18345d5861b08ae32ca2ddd43128b25154659451582e20d3c2419431277e252a241c0c318fd0d3e306830f0606331c30c8617194e32cc62582770c6d05c6311834f19aa325c56a8ccd0d4205c463f84830a2a02f464545158c1a33342ea8ca70a2a18747198cb28907325c56a8ccd0c463354350817118fe02f4645830f061a0b24396871b05a60c44168942b051e120c23e9449054232bc28a870500261a0c34286470d224ecc026841700e25224784451598fe3334396871b061e0c4466390a119664ecc0388641107d05c63118cd515aa33343508c97012e12e4187830d05920b4c168828f090612240b887051f52331c9328cb7157a2afc1fd805b189623a43068c8b092e1b0c49588d311c23c7421486df0a3616ec3f185f90ba633020b8c2d105a60c3c186862305920a3c23e84832856335456a8ccd0d42325c1a780130e0e11944ae8cb31896011c89a84170c1a13ac0b88cbb0f56179c05f885b191505c6625860d199a145444d8c9d19160abc4ad944502e2328a4aecccd12ca33342478cd50d4211f424182d3059e1b0c49a885715ae329c4ae829b191632bc01c8183013d2b5e666848f0d8624bc46584070416458427593bb193a229c4d549658c1a18744b28ca695ab188c187830d0592514255eccd50ca232da1a7c303061e0d3c13982d124862af255fcabf198d2af61a78303061e09cc55e822728552af6311834f06060c3c13b8abd24ca331c6258abf99aa32cc6668001196d0d3e34987050e020d3c1368abe959b127c1534abf992e31fc05e901b19150d3e1a78c97017e322a1a7cca7061e0c0c138925b1896004c6598ccd0c3a0d3a55ec68d1f5126ae6538cb327ea32ea4b2c04526b5252e653861d196520fe222893a8c6f014c9ad46238df2333437c86370c461bec4b2883e917710ec8aa483f998e1c6c37e84bf0e5a252c6538045053620fc31f82270932116c20b8c0109ad20fe625883f196622ec23a49658df60c0c38d86fd0f0a1be4311872d061e0b4c168820b04e6190480486eb198e257e2318baa9297513ca1546378df218da474d48f08c6496c396871b1896427c3208227180122ee30b8682914f118c8d5489b909a523c22d948c90e319cc53b46378dfa188c37d872d0e36004c6638ccd097e496c31b8cb30c7e185c1a7c34f0d071ca438d830d06060b4416783630f5a0fb43ec8c39183a0d946124637893e2134666872d0e36523c625845b0bbe18343209217054e13ac2d08caf19761eb442d462398fe513c0608c968bab012c9ad434f854211d207cc2b1201103b62e883df02461fec393853081ab0f1c08588a8810318dc341407f81020e641cd80d50676050407c80a105de03b403f834f1902030c64643e792ca36121a7c75707320e1c16789a5274e0f3c975903d05161754323847d0d66188a117d2e10ee905766968ced0316342a07dc06301190356231807f10e2035411782290119035619d808110e20bbc03f822f04520d3c06a83e701f60e6c1c3839d059e0074031805f212a366c5e28e510ed64e5c0ae8b4b19890d3e040839907362b7a06ac08110e20e641c380d5135505760d885ab0a9a)) (q (ReplayFast.packedGroup 6 0x1f622c6c0dd1691156e19f8fda8a47080c14d928889f71e5c3ef44f99aba06046c2441f9406204450043ef903a3d621cece371666364a1cdc57b099651a21ccc3d1079e02e216ec7370ee908b626c813110de13ea115c733101e1dca0edc3431066076c37f8c1083b708b411588330f0a076c5598343083e2ec4198945f0d12314462b83f107e64a2c1c4839907a22d046108c1917120b347988b43113908b611582f7068608b441983f117d608ac3c2866b03b62acc5d8833128be1bfc3448c511822315c1078f5d05ba17ec4468c5d11ca1cec35e861e85b31cfc10682d905bd0b7619883a3073a2d0460c80d9041a0b7416cd13f255508b61b181db15660d0c0fa81dd18922e2441a929683b71554624822d18320e6c03f8b41022e076c5c4422d906608b420f8bb1064a0b642aa8c490686153c1f7854318860d8c622874505c2229447892b523fe2d042c383a318b908b620f8bb1064a155462483cf07a20f346088b89184208fc2a78543045a310c62292bb0ec64dc216cc54f1886037c5a082d910560e8c1f842d998ba0b641928bb1083f08ac17bc8331fb90b6616c8c510456517a16ccc4304560b64419878485b30b6434c8bb085b319ac3a280d704220bdc03982d904821a2462b42f78e8a0d0c2a181410aaa1dfc622811718923eec5c4836325760b7c42188fc85b30844a2e836306e230841e69022856f43ac2e0422b8e9a30643a58c430e8e31743bc877d04560b6461682b706c60dc461083cd07dd0b663a68c1904562acc193874b18860374165874918a21d1c62e81df06fa465c44e88a510863d6c47882f70a7631242c3881309f108ae2aa8c490a462e2411581e7185908ae3a58c430e9a30642918b890e8e31743bc85551892161c2a18c450e6208b473580df16824aec47b88b7113e16dc2eb874918a208ac60882d924ba4a2c5f542d985b2107c74945238ef21df42918fab1859148e2aa8b68883f0e2c5b342b7845630443a68c1918ba1cf41a18ab301ba0c9c170889d056e3eac5c442f795661cf42758a4b149a31142ad876309b20434462852323fe177c2fe84af0ace17042c690ea856f3d6c3a68c19064e1dec16587171686078462b8c490a7631143b1893701aa107c11e8664845b042c0878ab30a863112115c3cf06860fca110c3ab044103d662d822d183208ac07a82b7072630841d58c5d185a20441dc921b129a22d47af42b781ea11d2116c22b01ea0e9423a422b985a07bc5a040f596d630b462d836301ea31741158b4106d20dec6108c190f2e1d4c4168f868457316c6168b6b01ea31741b182218b4620b47ca40f586c60cbc408837f06fa0dac5a08c19184203d4559822b17620ce4112822084570d8c1158c510eae08b48ad82fd06120c1407e8c432566253444a82b684571dc44a6889504560c2418282b796b60eec11f81df171205440e580ab056d08ae3b88955111e19ec1b1832f04fa3044955820b0443077c17b8b890e2a0d8207ac2cf149e0cec07a82f522b62d8c105822b044231445d881150ee219ec0a0895500e6223c8d2921118ae30441ea8b3496d730b45b4c1f9189114560a883d70a292d9e7b08c2096c7089492c45eb808617aa5b0c36307e12d7619b839907d52d6e13e8c1096b31d24a2f4b55848219dc12f4437a22210da5a9c763060223ec2924b4da94a31325a5d08901752d2619392a881b7037c06d8980968b3ee40be8b44968f1d0c108945c968b05a46b64b438ec2090c06a4b3d8216492259bc33707320fb259ac76904a60c7a599c181030e357a594d16920ad2c8e1dd823f0656445a590c5630ab61dec9bb4b1f88ae12648e54b1d822e460a58dc49b1eed2c661138f54962f02fc6e9460b8c161cba58ac04720f92c4e2c3939895ef2be457b4b118ab63f7c2b04b0f8ed64e12586c481244105ee2b5817b052a4e842cb4b0b848e1c6a584c2a9286515ce2b987930b5d199e24d88a684ab199c7b482551e1513fe8ef933b09fe1f02583c29b20192c163b5876908612c0e6368c6f102230da57fc309060a074a57ec0df05c12bee1a283470ac12be657c8bdd10062f6a57cc80b100e302257bcc0d17be20446054af5a8320402579c19d24fd2bbe19b833f046d0d4657682a906a12bb63df87d120692bae4668f2d119e24cc0c687b30b3211cc35f4ae98ace1eac8834ae7834646da572c20705764b3a570c75305f12b7e064856b09e6435c46388cd1e261f7479691c695b70c4c182827695b3090c36e891685eb03d417a478b87264bf22fec73b0f1617f4388406d80da450c26191ac90db159c4364ad7891e4d0a56ac4930f564e8491a4abf8d42509255ec4eb25a126ae35484ab0915208e41187f8925f091c497827692e30a24145820906b243224b3cf45209e13ba4b2d257019a044a4afc6b306b2418a282c0d1009e06841778505020d15de25e85770915257679b92ce9297115c84b462f86ae0a3410483fc85571aa49218c6309560aac31783d50a2a1b5a49acd9d039d24be18282c88cbf01bc32f843491d30a9496745918ace124c85587ab0bc2164449848e780b2430a470c49908b2106244dc03902f215ac8dc486d812e4fca42dc04f26a51ede39b907b11ea1dca3c2c3430f091cb639b84d912151c8e1ed90b08e370f6c9ab470d8e7e0df416f4683808e09147fd464191f6) (ReplayFast.packedGroup 6 0x35c07e89950656296c3a0822d03ee29c2116c9950aa214ec5b1822d14cd0de6013801b06f2208411c8fa7046920863478b8a86f31b843be840507fe20841bc89a18e92191a410c487004e4a4c1d6c38f05190de64cc8a7913e2325c009848707fe009c50b874306f23bd410988a31d02244c1d6828906b20bfc4108a7f150e17ec406862114e215445c949998dc21df424380270c921d1c3eb8797103f0eac14646e1992e1df400989a3196626644d686e1102620344d789b10e8e1e443eb46e18dc2267c4cc89ad13521554012801b0a8e040431b8765059e1d3481a895f0c451b864d48999135a32cc64b89a30efa0ffc00d8403004a0b5c1918cbb12ee03fc66389af0c921d1c1b185190fae207c4d3879713621d147e189a10dc22272663c2d7133226b46598c9713461df4009840507fe100c3d188071dca26c41d78ea51eca1eac3a58e3d01ba269a65dc9990aaa26b24cccc971346004c4088815101626bc4d489b11e06078c4cc4cb3992e268c0098485080a0ffc201802108fe009465d8cc7135a205440589a913621d9c8c98f030f2200c405d899d02be26643e090351dfe1d4c4d0899f06ca32ca663cc97134632ec3be8013080a100c3b285f3135220344d88cc180621f042db4cbb8026121423c85ad135e16bc4088547135932de64f87c0996702b46f149e5804e006c3a789e4871b121c013838c996311e400d80a2995f1354556869c994f1bbc1474ca3935e26b440789a8993b022c13b4c97992e00c41ff801b196a02fc0618dd3201634a264dc3411fb5325e1f88b3307fe3602645c5cb1a2d09961ff8264990f121c013828c84cb09946cb4c8587fe2d1263fc3ff168a2f1600d802501fe15240834b5b880a10045e2482b93be292453c8b87142d0216415808484cb0ffc6718ce504ca05ac0c28e691dc64d645ad8517206931de63b8c7f14e6200c5384c7f9012203c5434c7795062a144028a6e98eb1d4428c4c73936e03b451742ff880a10043758ef884c70514731425d84c60bfc12e49eb93d608341078a1098e3108429d8a2e98df1a443478b6896c72d8c5244c6d98ce2a1c4068a7098cf204c4038a7298cb204c40a8a8294c7298c541881514e1317e1d393e698a3037471a4c4d884229922eac3350ba931262108a2e988b2a144038a828efb1c043be4c438eca121c23c840508fe1e5c3de941098830f7c7ac4c218026298c40888071bd62a12600c013147228dc401880f147637ac51840bd817a34a25e6c3e31d190e361c683a105191df63be83ff1d452bb64078a3094c720444098a6e93db1e8492783508efb1014200866b179a1df453186d50da22bb460089ed0cf619e45228fbd13a12bb620283ff004e006c2008a7d14ee27bc7de89dd046a083c73849ed94c61b4436a8031179a19ac2438479080a009c00d847f0802300433d8c210ece1e443de8aed1ef208e44f68bc58dd219824f6c47907fe006c5e289ec984300c40098c39101620246128c21080a10043b4866515da0c1c79e4c39880a10045408fbd13c130962028401146a3ef44e74c018da200c40098405080229d43b486610cca1ba45768307062629ec1f6880b1465298e3be8bcd0cd610142008c0114c6004c53e8a7f0cfe203c5228c2189aa29b2600c77d179a19ac0098c0114fa2db453f89db10060cfc7ed8a80980310142008c010cc13076202840114ea3ef44ec4c01880a10047de86e913ba277c40189e08efb19ac20284010efa298e37c86609047277c40389e08efb19ac4a2876500622f341ff80270036284c41186d50da23d9c3a38aed046a27b44ed877d041a300451a48238cd625145e68a1300260ffc00d8025080229fc39f88231502201453685550a8e154429d8991020a295c5228a63064e037471d843f0459208e5e68a7f0cd6307451a878507a61c5437c8822983b2514509801307fe006c012881314da15542a38991020a295c608c0dd1c49302e3b387912069302651b866d14651c36191870c972729e43378a488deb121c23f855b067e1bfc37a4871972621c45214b938cde2e4a602ca3d0cde29525f2ca1114aa263c530832717c930061bc8e8097e303747104be581ba08b25e7c6750cee291a5e6c6f917692f16052945b1b012f0e5238a491006293a5e0c41f13ed2ed61ff84011d4e194474e4bb39712277a5cbc40507fe009c00d91a30e9219125c9c66d148d2e2e013801b128a3ed41184b6d96da29fa5c4c9cf102227725b6ca7d102228d25b5c4211dbd2da65158a47102229225b3ca0f101a28625b1c07b13292d6e23c840508061f0497649e58ea608da1bac4790036029494580a284030cfc100436786ea0d9c1b589f086eb279c1ba8a3886db27944f3836d141127961b3836513c92cce23c801b014a0e7c0514215801e0852585c6a115eb4f7c97f4a4d82e6293256fc47908fe4142526c48d007a2b7a478c74f0c7d0dde4d18a1b06ee28e2452c4cb0af24242040c4a3010122561848fcc911b11f4a36486f8d520d5c15192cb051920d602d92fa905705f47e08e3c903712348e6439d873a060c0c3817f1ac51dfe24691bf09dd1df641587848ab31d942ac4771820a2bd494945998926485c49d84eb0c1a4e842cc461f85821abc147828906aa0aba22fc04708be04da2fec6d5105219222ebc345161516de3c887471036))) (q (q (ReplayFast.packedGroup 6 0xffc1f78257044a201c00d80210aa20ea45058a4f04220de40468d2287530ffc12b801b00420ea212ec73b07fe0fdc20082111d063a0438681a10336068c4518e211c9e50a46bc8913111e0264064809f0c42097442785ff107513d61f7873b044a004c409822d0b061b843be83ff1d4a1e9427b89cd13ae0b2c2d0853b13a627543b184d909ea23ac47988451086184c38644f7890a11e427b43ef844a08b43708c970efa004c20283ff00360094200870f07de21e44d08a79142227644098a6b1f7e16842a8853b14ea155452a8a4314c2263c0828b6a90f30ffc5d987a914f2204453b47a98d260fd2387c40507fe168c38793b10e8329ac40a8a768e1f10142018765134229ac4068cc114f50fbe112822d0dc2004c1f78a7914222044409873f14ee29ac2d0853b0aa2290c03c855517c90fbe12b8c970efa004c1ff801b00420fd463792730753023403c8d28872720444cc4225992e1df4009840507fe08941c98647155a0fd44d0874f0eae19ac6378a371472282440186930652467c51d89cf12aa520c44794ad13ed0e4e112822d0b061b8464b877d002610142018401146600c41c98a390b4616945188a2d0e820ea44e78fbf1df628d451b8c09101228ec3b391930f8227dc45382431412467c4a6870f1242084c48b89e70db20fbc7cf82af24f221e21d4cc9714660e4c51c877d07fe3a940188225045a1b8420284030f520eac1d487c113d632b23d4cc970dc208b41c98a390b4a28b43a085a3146208942c188a7141208444778a370cf61ea2477c225192e0e4c51c86e1045a168c51888a7141208443be848708f2009c23f87470fb21e5c14782ff146a19c473c869709ad229e64b877d00261d4c94987d9146e1e44319c80914750e4e3be83ff1d4a089411686e1192e004c200873b0f5a1e9435e89e7114e28dc3ae8803101e28ec51885a1145a0e4c4e7877b0cf60ccc4fb823f0c663a0466f86130422282417a89850eea25344a780d50e5a31ca1c9c6e1090e009c4778393051e0de4638c3dd0dde2262477c3ff1d19229e64b877d07fe3a9400987ad044a08b4370847908fe23bc4e78699114e09d2477c63307fe3a049498211141118ce1ff8ea519ca39c2112c6e1004e18cc00d822526c60d8c64b8a33045a1df4242847907fe3a941d48a0904721d0c1d58c65146e13de7ee874b1ee90ea61d483a514721af44f34225992e18cc519820b045a160c370877d00260ffc27b8a390e763a943d686bd13ce23bc51b880f146216845168c65044a273c33d8ed918e228d43458a2b0e1e1b22638c64b09aa1a72632ca3304161014013801b0802282411b92a71f7e228c51a89130cda31462fd862091df13dc319822d090a11e4013801b11de169c3a592b11fba08da477c3ff0802004c64b84f714721df475287ad1daa08b4370801b004a168451688ef128a15545048985020a3142477c6890d2e28d46388a2a89ef18cc11685830dc2325c2d185a5146228b464b8a330416009c00d84f711de28dc7b393ee91df1d0464b877d0026202451d879116b61f6451a87530cda28243d4c70f233d13de64b8a330e82082c3be80130cd613dc51b880914761c3c3c8919f0fb21d4c50444f78cd628cc3a0820b004e006c77d8689046e28d431b85fb01ae188447784f68c6708b43708c970efa004c20283ff18ca18cc2d1874f0fb228c431f8791147620243478a368c67325c51c877d002610141ff840308023a943d687a91daa338467d866b0c6631bc349868f0d0a273c51b8a351006203c1998241084228ec5188a2f1eca03b429e8ce3143533ee1ff848508f210147a78f7498cb082c11686e1192e1df4009848508f210141ff836318ca0eac1d28227147228244e7873f064a0b7c44f894f19f618fc7a787490b4e135451b86c9145533ee6378ccd0d9228da632c6e1192e121c6328cfb071e418a67dca390026121c013801b04623ed451b880314762e2c58c4c65890e0e5c831422d8dc208b42438c97198e319451c481f804e207a672c6bd0422279c1d28a0899c726dc909898499ab13545154ccd804e006c347869926c50eb61d283ac845b08b4663c3ff00261df47b14cbb87fe100477087ab1db932ce210853b14c132be03d8d40845b121c11686e118cb1df43248c118756009c1cb828c845b08b44cc4b9380262a0c4058a87090e009c5c94bf19bd627125c9cb8b0511083e20283ff041a083c50b8a790eae191a5c5c487004e520c3ce828c9333004c541880b150e319453881f3132a0de40f189c507be045c2e581d28ef70ffc17f86ef290632bc3834379804211fc05a80b70dde37aa116c6e113320de4116877b074a4a4a3bdc22d142e2e4c3bd8fdc96d703742108e3a8ef71df44d08a7907fe006c012874b14b62dac4ca8b8b0ee2037472086190ef638fa5b5c40507fe10043bd85570a863ef45248a6714fe19bc5b54b93942e1df44d08a790e860ffc4ef82111d0a2e4c00985550bce29c25c9c3ff080626545c585350e96146453380d7021a152c5b18f70971726541ff801b004a296c3b88bf0934310141ff89a0845b1df420283ff045a20863a4868f0c7d08b6013801b14f208b411b840507fe100434c8fdd1f7e1d2c53f88210aae150c5248b9316d6299a410ca5b142e0ffc00d8025132a0414608422d874a089431b926d13be) (ReplayFast.packedGroup 6 0x28e2124c22502ce1df4242847907fe006c01286130ea2041c2d48649072a02a41244263880610147b2879d044a059c3be847907fe006c01288451dfe098c1c88ded0fa60e5408380a90109098e1128167108a3bfc24380270f3a096c64b877d00260ffc5ad948316da495414484d507ea4dec438826484b7325c009825b04c628dc51c8803147621e41ec879d0df61fe243cc22502ce325c131801304b628e451b880f1462200c51d88450efa0ffc75287ab090e009c3bd89b7194e30023bdca1b02ce121423c83ff028a399c2d781d50a922612131c22502ce11e400d80a3044a059c009825b14c620ec4228c7f044a059c009825b14c620ec422877d190a21e413182ef05ce228c6f588a70ef60f7412382c91eae09c2453c83b190a21e46e848a3890e009c6534263844a059c009825b14c620ec42282630df637aa131c3ff1146204451282631385228e1ff8a2704c6271243cc40508063bfc1788f64908b121401281631916057a41dcc451022202c543425b8cd608940b3877d090a0ffc012825b0e52184c0b185b7168a20860b38cb08e8700941128167090a1df43098163190916de3be8613044a00940b3848502c6121c01383a702ce11e47a383ff0b6e060c0b68d6c8b6f0ffc2db8e628e5308940b3801b004a1ca4083850d0c651d063b38791006240d2319c22502ce006c01281070ea2325c3be80130fae2f143c8825d0c6628c2394c225192e1df41ff84030d762824194873906de19241b1919f129e227c57e8c7514590dbe0098c97044a00c40b3847907fe006c1b78a3b101228c42cf8a2d01be13dc71a8183014635821b7c7910ece059c2428479080a0ffc20180250f8240d43a88a2d0b52037c7818e3502be0dbc77f8a1a8d77004c20283ff0806202c35d87510a32167c12e87670f2200c47d746bb8d7608940b3847907fe006c1c9877d0c9208940b3870f890a00948d346e187fe059c23c801b07251aee11281670026121423c83ff0b521aec37083e31c691b860b3848507fe00943108f0302be3bfc3708263140e037c50f426386d2098a370c9b501be26ea35dc405080613dc31087670751188652e80df143113de20283ff0806328465b425b844a059c64b8013080a0ffc00d8403004a28dc12d84f70b3e29642ff8a15020e0dec06f8ca1193e18822ffc013192e28dc3be86130bfd18863e08e348c271d4c3cb83910fb117fe1ff85a3179916de0b58d908b47121c01383a689ef004c1128c97146e096c0b3877d090e0ffc01384030c9213dc3a88ded0a321e5c1d38bc489ef1df43248225090e009c27a8797075a0e9e1d3828c875b059c00d8025020e0eb227aca590efa1924112816707fe009c00d80250fae3eb43a98a77142a041c06f83ad072a08e44f7841f842638821d6c3ff02ce121423c801b004a058c1c9c0a30109096e0b3848508f20ffc00d802504ba29bc3b38791006240d43a887530b52041c52c8a150b1208b606f8e3c844b325c3be8013080a0ffc20186e1045a089412d8393075a107c27a85a304ba1d9c27b44f58cd6082c1ff80270036298c75285a109ea2ecc11b832b18de1a145b682410b6e204485d8a5a8b6f285452c8a830e7a1eb403c945c89eb19ac20284010d263efc5b684f5123e2394421894f0b6e28543868a828b6f20448cf8a1689eb13d44088a5b14f217ec39b862089eb29dc541873b18a1107e1d6839304b6082c1128c970efa004c243840507fe13d431f87150e9e298c2db8a1515063114191870d16b6520c4518b6d083e223c2ff8b19176517fe95584d5179d16de3be83ff00260e4c64b84f5080a18fc3a782250e2a1cc412d820b1022202c5c98a87044e2d6ca418bb316da107c33a912e89eb0eb41c9825b044a08b43708c97002610141ff80270036100411b8fbd09ea20442ff8b6d0b6e29e22ffc815080a10047de83ff0b461d0453685b78cda3a8a27ac3ad04b6009c00d8239044a1b8400983ff09ea0eac5e644f5880a100412d801b075a009c11b8fbd072629f453b85fb142a1d0c10582250026298c541870d1146135448988710c410fde20283ff25e50fbe20283ff10410e4e1c983ef0dc2096c3be840507fe009c00d93630e92333431f43ef89ea0fda12dc25b075b1b841c98487004e0eb21c9c013044a0ffc5e6425b844a08b43708c970efa004c20283ff08060fbc306825b0b6e298c75285a10eb60e4c5418a15188a1eb47b283790c263a0410885ff1765184e1ff81a30bfe2e241088d79017e370a2ffc487004e17fa1c9c25b0b6e004c1c982248bff31c414745b78026089412d86e1045a168c12e8767080a0ffc20184f780621f045e6425d84ba29cc4058a6e84bb20544068a8484b7089411686e10efa004c12d85a30e8e097427a85b71fba275c40689e089eb1d94116840508060ea601887c084bb096c3a386e1045a168c1f7860d044a1df400983ff04ba1ca465587d9075627aa12ec7470eca10141ff84030f8240d42db879716ce0844740836514422034514425b87de1834112825d142e0c8c3a183a914920fdc4ef882b042219f43448a7f048217ec310891f1126096a1fbc4f704590ea6116848508f2152c2a885a684bb0fbc112822d0dc21df4009848508f20ffc40984f51d4a1af435d87ad0752319c2d38a0f04ba19ac338867d16b6152c52243a98026)) (q (ReplayFast.packedGroup 6 0x43421082cd16a50da64e88a3d1486261c51f8a1d148a0cac120873d021a1d8c26c82cd077247f2085c263010a042c1b4854707520eb42a88391074d0eb6042853b191637ac12487870aaa15441c886d9075a274451e8a43147e2874374873d09b20b349b48a44875b1ba41dd840913fe276453a898f14c2288c3b0867707590eee4fd89d314ae26246028a51143e1d841d6c07b021a0eb21d4c0851f6a15441d382490e2a3f721d3ca4f14f6102452e43698026204c0428405080231b44fe80ed0776297c3b183691f6a3e9c34c8fd11f7e29ac507874b14da0b2c1918a53048610245208557131a04349144369802631b44eb8393065608fc33586890d1e1a5c5368a6b14820894210854f0cae263449388932559042e131801310260da463689fd137e0e9c4eb810b07270ea4535839187220e4a085c01318da1014201866b0d121a5c5368a410ec208942a7874b131a3d94085807b14420eb61668b22875318344eb8027003625145ad8237141e0d3c53643a78776004c4098085080a10047da8fa70d323f447df8a6b141e1d2c53682cb0646294c3b08243081229042ab898d232e042c78b43939f6a1a3c5cb436986d2098a1c8c6d307dd0da62aa836886ff078c1bdc9c1081226ea1b7c1e313710da60f181f312f1098e13180131022078c4e14263802620ec53183e1102210041ef8c211916172c07691910dde28945328b6d127a2f0460782cd06d6090c1318993065a043441e88b92542050c1adc3790399098e0098a631076172c1ef811706f2074a12dc3df19b909261ef92d4845b13545b44225810a294c347840914d505de3ac851881b7036c50680d91311021600983ff0efa325c112816704920214116825b02ee0dbc1328ea504c62a1c3d58e3d0a8e1882131c01302ee0d6c112880704c60924009808502ee325c2aa826486b708940b3824902ee096c1b7822d192e1df400983ff1472282475287ab1c7a036406f89850a9e28b2132cc6d147628e44028a3082ef09941248765080a100c1d482490e8e096c11281670efa121423c83ff003600943ec879702c6028c0bb817d1b2205cc6b641779c6a38540bb8d6084cb09243a3825b044a059c3be848708f20ffc00d847f0c921f5c820839284b708b4124822502ce006c012837a845b1df42438027045a184c12d83a70c91096e11682490e9a0b3c3b2822502ce121423c84050036100c01287c10c6e4ac408085550b5108b61248085044a059c009848508f208b41328c6706d2096a132c013010a08b41248fa710462514344869707fe006c0108401150e292453f880d14e2155429d808f16c63504533425b8efa0ffc0098085045a3a94243848504921d94167874d206a1e84112837f18ce3b5c1ad825a845b09243b282cf0e9a40d4042822502ce325c3be8013090e121423c83ff08fe28ec51c88051462096c2a38ea5208216bc3d68ed6810b09241128167192e1df4009848508f210141ff8403004a10041328085147208b43a689451eca058c50d825b146216b42c58cbb1cce051434b8689136e28ac51a80ed189108b6124822502ce006c012822d06f74abc083422d992e09940428a091472092411281670efa004c20283ff08060dbc77283af1eca1d2c516858f0459099612487470e810216124822502ce121423c82650a9e16bc663822502ce006c0428025049209942a7810708f212142d783ff142e296c06f8e3d0b1229c442286e084cb099411281670492331c1b7c48508f216b41b4c5470b5d0996112826383d62652042c249044a059c3be8013090a11e420283ff0036100c010802508021d344a28f6502c6096c2d68fa70d121a5c1b48265011e0214080853504c626545338a4913be32bc53f4369844a059c24284790b5a09243be801307fe10042a7854304c6299c52d8a4914e229fc21085891db9098e4098cbb14be29042108a6c84b70924112816708f2006c01285550a8e0404311863724fe3212124c22503de098c012822502ce1214124816304b6325c3be8013080a0ffc2008a3714361d74166836914723a945ad87330f4a1eac4078b6d14621dec4db8c0107be03b42e586d90dde28bc3fd8bc10e2a090c31f8a33181217ec48b8edf1dce248c28e890a86d3325c51b826304b600c4605874f0ea628cc394867b0cda3092131c025044a059c242824902c6325c00983ff04c628dc51d8803147209941b4836f0c6602121b7cc9704c60da45048a37002628ec4018a3904ba08940b3801b004a167c083836e86d3004c64b826304ca28dc51d8803147216dc3a1426590420892131c013192e097441d82630be6099431986ba84cb00941128167090a09240b183ff104216dc0424263802620ec64b825d044a092451283690062098c13285a302ce0ffc20183ad0ea22f1428c4265844a059c20283ff0036100c01285ff0b3e1f0450a810714b2037c6504263844a059c3be83ff0036009432485ff0b3e28540838a5901be38d2124c22502ce325c3be801307fe006c012824904ba098c41d87970c2637b408386bb14b2285406f837b09ea13dc71a42638026325c124825d044a059c3be83ff0036009451b8a3b100628e43cb86131bda28240838a2d0e720dbc06f86491f5a0d8c1ca8c651466107c4f3425d84ba3ba2124cc97002610142018f6504c609245318a3715da) (q (ReplayFast.packedGroup 6 0x2b6437f8a028203036c54180130fc6101420082651f7e29fc63b810114b615145e18673017628e419f8a170e720ca4165801b00421524131823d193909960808a5b01b62a0c50b87390652004c3f18c770036008420089df04ca15145e1867f0a9214cc3ba8b63011e299c4aa8f6b111e29fc17f94ad140509964ef810114b6036c50b80130fc631dc132854513be29e43358a8306522f0c34e920105fe2554501888f29590996335810114b6036c5418a170e720ca416580130fc631dc342869114fe2f0c12082638ebe15242998775132a299c4a6810d0842248445487e70cb1040606d8a1700261f8c63b826514fe040416689df05ee1a4413142f793be2a0c19487390cd61dd44a7889f14f21a74108855305c62652166c01301b61f8c04286930d3629e42048bc28203099405d8a3902020b3417b410184ca29fc50b80db15060ffc4ef833d0cea0404105820d07ea1b4c4f84101942e0ca439c8775129e227c73c924d02024c3217bc0bb14721f8c0188487090a100c19f827310fe0fcc1f88317079a27b2166c3070785099606d8a83142e1ce400987e318ee10142008fbf05fe277c501823f09c213545244263978601e406d8a830e721b244a7889f12aa223c19480bb14722d5410689f102022d841704101817628e406f928b135d036e3f18013090a11e400d847f004a040406d85570aa21a5c2a589950a7e29c44a28a5b0b4e299c2e98a17020a16d406e85e71c89036e1c8810114f21f8c04284850036008423f8401149210241318a5b01b61a2434c854f0a6a29c453f89df011e2d8c53385d30b6a10846a24101872200c413287e3002620141668a6b0a8e04042aa839114221544521854714aa006c01080250802263c08280dd05ee1a2434c8a75011e276403d8cb31a210bde2a38a55131e03741938a43010a100429d8a6105ee307421085bf0882390a17bc3ff003600842008257011e343a166c789002620141c8826506861f8c3af8085090e121423c83ff003611fc012873b059a155c2a886970a96263429f894514a6169c52f85d3141e041426c80dd065e392472385bd1afe1eac72589bf13524d7436b42cd8026201413287e30ebe121400d802108fe1004166834f01b6294c2a7874b0a6a26343c282f714be174c34489d7011e0434536807b0662108412092471906351449387e91165036e01882650fc6151c08085550a8e283400d802101b6082c10889d30d32022c13a40db8a8e14ec528801b004a04141c88405004e10041a889d30d323efc52b866f084239e4721823901b64a2c4d3435193122834013801b0042100412b807b046e023c6928b8708421a2452b434f9482151c51e42cd8f12004c402803104ca0d0c3f1875f010a13ac2048a41069e19ac3448699148a27440808a0b059a14ec51f42cd84220c940098805010a1024520873b0f121364166884305be0d8c9c141018eca121c242801b004a15543a690350f420f341c38601020218da166c5fb0ebe249c3888ad905960b344fc8a0b143a0e1c9c7434f810a1024275873b072200c43b2801307fe006c0128555128a14ec4c38a0b020a28fc16580dd09b20cbc1a788f30e2247fc30a86110f5e392c73c83511c710d3e4218b610b190cbe165861b0c1e477417142658fc602ec042801304ca151c51682dd87221544519810b881228aa05dc08500260f8405d87e3100e099441d85510a8e0e445248a5b081229e205dc10b150e004c1a78a6307c22a0c19780bb14f208b45418085002619e42048a5b240225344ac89211eb60b746f589c52282289c1d4853314cd0ea63ae810f24920da60098405080208f43348b6d048610845e085250b664a7a16ec6d90dde1ba45e08b6d0486245a05dc0bb00260f841a7810b150e0e4c5b68a6315060cbc1b482dd17660d9c5b483dd0dde520c3fe8deb0f3a16cc2e389c5144e299c1de82cd0842043c5a940bb80260f841a7810b150e0e4c5b68a6315060cbc1b482dd17660d9c5b4867f004211fc5e0807904c20eb436c8deb138a02ec1d443ad9126256444589210caa1c243ba43a9803600840468079015a33fa1c9c68516b50d9e120823f16da0bfc5e042dd8026101420086931f7e2db416e824317821bbc5c586d30e0d0b76541801316d210142008fbf16da19cc16e839306ce296a1c9c6730e6e1dd44a689211eb614f453384210cb224dc36c8bf085bb2a0c0098b69080a10047df8b6d0ce61d744ca836714b60b744ac855f0802171c0768d17138a2cf451343678d2610141ff84030eaa3d3c7b286450da6289c105822906ce252450b4369869e004c26a8a62869f0e440858a79010a0d3c5388551149210242a38a5a869f042c53c808506d21a5c524840914b6153c1a743698216098c5248557069f07dc4ca433d942e29e4013801b13be08dc1a74263928a29e40428027003610e42048a5b0e963f7411b882a844b1d2c19e89448217004c2028401102607bc131810b06d226a463686f329060e4453687150f3a29ac7ee8a2113ae0e4c1b5832b048219c434b8a41044a153c4c6807b168e283c19ec33d01fa0be466682fa86d3042c13180850a8e0e442a882ff074e14ec1ee86ef290637ac3fe87150f0e1e742d985551fba0da41bd83bd075a274c52b898914a20ea450f43ad8812276453a898f14c2288c1d4c32b0482) (ReplayFast.packedGroup 6 0xccc3998fdb07e20cdc1b1816113ea25fc3ba8f83129e278c44f839f169203644ce41619fb60c1c377837925f1043e03d80dd01da02740098a851786278439983330cfe058450c810f140a1bfc1f8834106c6265c3ba8f83129e27cc44f839f169203644d8410f813a004c06e8bc313c22a1439980ed047e076c1a083f306661d741e883cd138e28a429e8a690d92043c924895883b7278411f808e82c300c407683370eae076a047c795132d01ee01880dd01da02740428013011e2a141d38a7b178627840b086ff140a01ec50c875903b709941f9407b842201ec0eac549132d01ee33c85d500f63e2a0b0ca7b150a19e44f0802700360d0419b8aef132e28642ea807b170e08444aa869d111e0bfc9088a04811f03b406e83f106c6006c0108fdb0682023c2028401060e48240138aef066e0dd40b089dd13b227344e8897b0baa01dc4a78d21113e084c5a489c901b20e7c4cd416187e2006c01281771a4205844f5839f108a03fc4cf85f3036105de03a8079130d0586013801b0042009469089eb04220e7c4c781e908590376076809d010a0d0c06e8547072215447ed83a6820327ac4ec89cd0426272206ec0ed013a004c2428479003611fc0128adf02020b5c0b08a7303b6155c2a589970a7e169c52e810501ba174c2c385e51c8905861a18fda820303b41a18fdb013a28640808697128904061c880310eca03b404e8085090e12141d38a190e96040426740ed817603b40b08a31041a07d44c2416181da02ec07ec547145a0b7404240ed817603f4504873f0596027451d80130806100451b880f065228c40b08d1714360dc40bb8a2f01da14c429e89b70a660c544c28a2d0ffa46447e186ef16da22745a18bc082ef004c05d809d147603f4504873f146e0ca44078a3102c2345c50d837109aa2da43c6817703aa300412d86ef0dd2050c5e08b6d078219cc1178fd683ab05dc05d8a370026027451d80fd14121cfc194880f146213545b48085136e1524516840914660e4c5b684210ce624dc47a877482ef004c05d809d147628dc4078a3102c213545b4801b004226141bc808b00ee05dc0ee89b682ef004c04e80bb1476100460083df15fe074c37486fb06322db413b8f6b1765058605d8013146e203c51880fd14120ca439f82cb013a28ec2d985c70b9628bc4db810f02ee286c3c6837102c226140ea8b69043e23140f6421f817628dc19488f7113e3f0c0f6c5451459075605d8a3705960ca40bb8a1b021e1d7400981d511fa23ec924895706ce467c33586731849075605d8a37021e1d7404e8a3b010a1494210843b146a484c374836882ef043c05d8a370eba004c04e8a3b080a100c3ce8f652282520c36c86e917822db41e3824310d60c0449288fb12ea231451987551459058605d809d1476004c51b880f1462171c51785cb136e043c2d980fd14120ca43ae82cb0a9228b44628fa311ee23f4335872d24922d6c3278b6c81fb027405d8a3b0ece004c2028403059e07b451b8733101e28c407e89a302ee40d47b2878714360ddc10f8a2f044a16cc2e589b702c2043c0ea88b9130a23e42a488c51459089605d809d147607b451b87330026203c51880fd108a08941ad89b6844b02ec0f68a370e66004c4078a3101fa075c4d1421f813a02ec51d81ed146e1ccc009880f146203f44d1840101da14f44db81d5130905de05d81ed146e004c4078a31010a1d643ab8a2d1466102411640fd802608b405d80fd145a28dc009809d14760214202801b0872102410f8a3316b61d5c20d8b6d041608a43398bb3225e27dc1ee86ef0bda1ff207ec3ff080603f42d08176843f02ec51b8013059e027451d8767010a121c20280270806102451987570d2640d47b28bb314361b244aa888f043e26147cb83a50519087e009869317660d9c05d8a37066619ac3ae83ff00f6484c12f89b70416300437b8aac83db02ec0f6810b928a02141c88697044a042c51941ed8176251434b8a2b0176268c0428391041a28cc4c28409145a151c0f68a308217042c516420d872228cc042854f145a10242ab8a2a828b1a4c369822707e902b60a280ad1aae05f46d540db890e009c3ce838929060a2204ec0bb00261f8c06d8c77013a200c51b821f0026200c13183cd142a009c00d802507e20fcc1c4838b067e0d044f789ad13ba08c44c980ff041a036470f42638026200c50a87890ebe121c2428027004a28941e283f1190e0e7c4d6816304c6277419f86ff051d098e44a83710e7e0b2c19282cd140208fc13183f307a2270c0b088b9114220f40ea8afd021e264c52c853714c9098e16583050682264c06c92a9113a035413188a8859b0c941b882cb079e0bfc37f8a7d068209044c980d92552227445a88a902c2098e08689c30b92299210fc0db0176004c04e8803146e121c01383370dfe0a3c080c33704c5027600980db0fc631dc26a809d14b602ec51c8101066e004c06d87e3006231dc0428bc3081229e43ab8265043d02763f1801301b600c405d8a3902021d641328c770a8a2f0c2a489951f1226bc19b8487090a11e400d802107da2cdc1c389f1014a022c3d0809d00ee31f481a4265890e121418b83cd099d098e1e6838707d9040606d8a83017628e400987e3080a100450b832904ca0cfc7df8a7f020219ac349869b14f22f0c900894d1242)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7e44d443278e0a1c043244269945e16d451d420f841e06dc03d40f781ee1d4413443159816297216fca59150a1d44605426987fe100c2d2851884571b44323420f871a01ea04eca6b14de283c39a836680f7027400d8021204a01ea05dc32709ad01ee04e84050802083c38186f90e0201ec05d83150cc2277c1e98a7f0ff21c543c28a830cea0b7a107c09d041e09a4107822b041611e420283ff0036100438286fd07ea19841958a75069e00fc1b98ec91a623b2c03c8b0b05220a5c052842a86e7096469586511a690d3e1ff8bb51d450cae1718ac11d490b8e30d861d1d91083e115820b013a11e41ff807b01760c544ef820f07a627c459b8a17042229e49398aad237a0dca115c09d045601ec18a89df05c619ac5ad8a7f0ce219d453c839115050b8e11583150176027423c82e30df611848de938085c702ec18a807b13be0b7e698807519362652115c09d045609a616f83ff08021c1437e8eaf1d4634c421e89d109aa275c134854d03ea25ea16fc09d08f211fc37e82df0bf2135a16fc401080a19ac33089db07fe1354134854b1e9e277433689d884d3275c20084050cc2276c4ef848508f2169c58989d2845709a437e832b09aa08ac419832684571004202866b0cc2121423c83ff045619c433a8a8314ee29bc7a78a590b4e2c4a115c66b080a0ffc53e8a7f14da0ccc399867b045629d44a783f71e9e227c5098a57249a0b8c16f870d01ae26441b1901314690cae20084050cd61bf4330847908fe135c4188bcf148a19fc53e4269900210141ff84010e0a1bf47648eaf1d4634c43308ecb0d4210f403a826914fe26445228f05047e155c6938a7c84d31c1469880750dfa200423c847f04820cac41b883309ae09a45418333069d0cae2fc82410e0a34c403a86fd100211e423f84d7064e09a451c8a8306560d3e7f2877684d3090424284790802349c4c98a6f04d215349cc858714b10c9e2ab832e85ef26240f98a2c857300e4434411b817e363204ec32702360ae404e834f132a0d14043855315b629c417b83f301750bde41382f6869f046c1a781f314710d6e15381a8869f156c04ec11b069e299c15c8031080a100c543809d10020d6c51c83bf06ea2a0c3b285510a96155c3bc8a7114b6265439785b5021a1e1c46286410fe10dd6543809d0eda135441c435b82362a1c04e834f14ce0ae420284011f7e29fc242847f106e29c42e985b503ea265411886fd14061b74762434f8572046c2a08539132a07d453842b988f211fc26b811b080a10047df85f90bda027405d86f527022a1a08dc07b0bf2046a114c309063209da08dc22900f60c9c20284011f7e00c4010847f065e0cfc419882706b62b6c13b83eb047a091c1b180b702360d3c0fa838b14da29cc4fe82b914410d6e23c847f1f610d3e0fa81e9135108a623c847f09ae01ec3818801064e12141a28557010e0d3c56d82751e96082c134854d0632050406b822903f20d6c1b38a6e86b707bc0fc8a0f174626a2114c07b100208a41b3835b00fe2e8c1b4ca3103e307c44d14229946e29bc1148a5886cf0ca47bf921a86b728245078a0d045308a42c383e686a3100c20081230a610d3e20283ff0e621ccc39d863f14ed0cd654285b514dd046e4c88997131a046c4c9432d866a0cb451b433d87aa490a198c871183a291433c8a7c84532ccc811411b8e6601ec400840507fe046c4b789510ede486c3368981131e08a43ab864482371e2403d8801023625e4198897f064251ec36c898b0b6a1fb2198c6dd07910cbe19781f303ea28c2197c98503f22632193c327067e1c1403d809d1fb62a1a193c70501750c86123947c817702ec03d8a38862b01ec04e8a868603045c5f942f783f228e2107c20b041d076e2b881da81ff063407f42dd904a0de216cc49315d10b5e201857685570a7415542cd864e3f0a0abc2bb02ad0b2e249923484cb19e42ea42638072420a08dc805023509862548ae684bf12ec9fb42498e6e1b22118c2471e6908be2f4941482671264099422d88b62c52112c4c50cbd01ee3d1807a843f112c30341ed8132433a0edc7270dd9075601e93ec82ef12348dc4161806a4f0a087c06911d903fe24991c481db124c7fa40dd88fa451a06dc493282d036624993d081ab124c83940ad87f613c203dc0ed07e202b42438027290a004c06e807b01da02b463b8fdb066e0fc406d83b2815b03b400980dd00f631dc1e9848508f2006c012928b166e3f6c1f88ca30b5a0dd41a0838901fe058c0d8407b89aa0374076809d010a004c2438405080200c403d833f0ab63efc37f83f3150a2f0c5408a0507a20f34132875d0e6619cc12189c7145202b41d3875914320ca490981d4815b0cfc1db86930c7221fa03dc0dd01da01ec0878393015a27744e889db0ce61ccc3ae83d307fe100c7ed889507e205841908341066e0d8c4e5897b139a090c1658775129a253c06a889f13662d247e185cb0492035c06c89d3039e1c544cd819b0a3102b61c980ad148e29143998bcf0726291412083330eea25544478fdb068205dc13040ad99360e4c0568a7d132619dc1988487004e3f6c1f88161066e0d8c5008a1505b227bc1c4828e815b1ccc199867f03b608fc7ed83f10f2a0d8c19b801b004a260416c897d07120e7c4c1884501fe25dc1ba83791faa02b44bc41db8cfe) (ReplayFast.packedGroup 6 0x1cd47cd40bb804e17cc08080f70062021c009807b07fe100c010874f0da202ec1c880df1efa302c324820b1e2a19ac3428363021a202c4a48a5d14320bbc28c410d8202009c2008a4713ba29f452c80790a663134695410181ee021c0428013004e01ec23c83ff004213542f685f302021d3c36880bb0722037c7be86491e2a1bec153810d1016291c4ee83e700f234cc6978d35225a33b2086c03100f61d3c605808707220432080c02709aa13ac07b8087010a01ec08083a71e060dfc1b74101810e021401384d501ee004c40581170aaa07cc0804117948e102453b410d949e01ec3a780df0d0a1a4c0188c0b150a2784540873704821382080c9870812263a07ec087002603dc40581f3132d03de0438085004e083c03d80f70ea21d3c5168a330812335207bc20f010e009c07e8a370202045c3488a330e6a1a6c4e783330d1628d4018807b181628ec07b80130a8a14e42a98775145a28bc4c2894d021a24847d187e51235045e080820f010e009c07e8a37010a01ec1ff84031456045c4e7869314661024516859f0a3214cc2a480d7145e2614086832d04ca01dc7c74117841e04045158117146a021c01380fd146e01ec1ff840304ae0ccc03c869d0176082c5aa8891112621044ac8249145a167c28c85330a92035c51781311309045e1078087004e03f451b840508020bfc7df868513ee273c519823f02171cd42704101841e03dc202801b004210040858a2b020228d46128fbf00f20234698410b89aa009a080c20f01be28cc07b8087010a009c03d83ff080600842008a2b081228b42cf85190a6615247e28a2f130a108403b8d4681ef083c043802701fa01ec20283ff0cd603dc3a78e6e81ef19ac51b8c09146619ec61240df80f6101474740878bf2009e107807b0312009c0098829146e083c0c480270026037c5048739065201ec04387b90f8a28c42428405080611fc2008031103a1cbc51d876b0ed2400c5178269146a339c0bc8773084225345158fd30a9a04046b581431435009e1078189010e01ec20284031002045c01887c1004e097451b87911816464c7c287510ea627dc5198a2d141203dc4e7867b042243ea07bc189041e200403d8031004e09746058405010e045c20187c10f223e145198753141228dc8c989f7146210047df8a351812090c8cf894d124225d436c8c4101ed009e4008027041e06241b44027841e062403d8efb139e08344c280750036008404481f107de28cc0438027004a16940858a2d141208dc0828d0883e3021c107807b090e11e4202847f0f92004c08b80310f7906260c483e30312083c08b808700f6101420180310f8211d20c4c08700f6101420180130f8a1ee4018872f031216940f7832a8313021c6b5801301be01ec242847f0ed60c7418b87650ece400c0fc8a0f14a629cc52f8a6f0646486c3db894d137e22d428a8a21039e0d940c44179841e0cba06fc07b010e1ee43e287cd080a100c167872f06162b8406f850d0ab9037e2428479175a3e92043c20f00f611e400d80870146037c5d6832e81bf006c0438f21041e037c03d801b08f2021c05280a3075605e451d881d0c9105e600d8479010e029403d86d5041e037c0bc8a1b141228c403d801b08f2021c05280a307561924400810112de254403d801b08f2021c05280a30756486c2fe8a3682031e3c1e287e325321fc408089b682f3083c518807b003611e404380a30287145407bc1e5136d037e03d801b08f2021c05280a3075607e4507832301ee004c2fe881d14de29cc39c8773129a22d40a18a210a2a037a0a1c3650bdd03de03d801b08f2021c05280a31002027206fc1e3137d02ee20283ff045502761d58f94810f083c03d847908fe02740438031181602ec12e4087810e037c0f8807a81bf004c04e807b02f2021c0d581430026037c107807b090a4cd4414881d146e289454283b90f1e0d4c45b896d0fe216cc19a835114c9037e04e80f701be004a0f8c487182105e638184fa820316cc1a8826881ef1db40bc40df80f6021c107832f01ee2eb4400810103f228b450481e50e6e0ca490d89b7129e145444f8a1b03e206b406b836705c2082c06f836c83e301ec243881e820301ec107832f175a28c450781e3243626fc4ac851511860f9451040df8daa0aba04ec087041e01ec398874f0e8e1d4c08080df10021f1c3e181ad01ae07c40fc8a6b141e02741058213055e27a20f8ca3314120d9c1058213055e279a080c20f146e07e453740df80f61d1c107801304ba02143a78751010e121c01380df14620f8c23a83ab23260a2206fc20f102a179c5168a3308122b1c5154087841e0cbc107807b0202021c3a887c70e8e1d4c009823103e2006c0128107102a29644d68a150b12037c7144231841e28c40f789a8810f11e423f8087002605e42ab84d682f3083c03d874104b9045e3b2876704b9021e080807b08f210141ff840308fe1f2c01887bb0636135c382863f0e1e045c0438f4a822f1d943b48ca5197a32346648179042d04060128485069e058c98e807b041e121c0138101002619247ca8c430512464c12e410188f211fc26b807b103a1214012834f02be045c0b1835d004211fc2a0854d0ba6074c05b82ff046209f4414801b004a118438184fb0e9e1d4c4f28101020e39e41ce8216869f083c77e89a30657)) (q (ReplayFast.packedGroup 6 0x15063d9848d0c3a45842a088cf08e64d122a0c48d237e458208fc96306ba047a29fc7ad0f5e3aea29dc7130e4214642ae45398d520a8c8854535a3e22c1a298c48f245a13ba292c61707b113b663a875127c911e6631833d2519108e06490b503c2038a1e0c43324d611e2088c43b25f6108c1e0811109d90c3e9408474806b00d49ee422582260892145c311061e01c414544dd8ac613742b0452384060cb2242d0330582121226ec4dd08a5147618382c88a2f48e40d641d98e32526207dcf6d03b203ea266c4cd05b90b1e30190a2826f0d7409b4293892a0a4a118c16f04620b1c86e45159d9a1fdc3cd824889fb062c7e58f2f04610a4e01b82932665121e19e889885df15a41774231891a08c2228c5e71031079e24981e680db1144036447f85a2121a216c48908fd0f06248842c874b12541d243a189260f02115c48904550d3e359834e86d3129c1b441b7874206da166c74505990ef631483bc89f714349e34241893e092c37e84cd0dde090405c44f78aba2c8227ad3f912e1087e25d821e89db1d8c27644f1a76e499a0afc49302bd13a62498aea87230e44837406da3a201b2195c06306550b4e04b82d289cf125444d44e18e2e1c943ed44d986160c6c13b44cf92d213a2245cbff17aa201c5fe44878f3e139c3974453824a14c2112c4c500ca0dc4229822525c912162628225160a44448af831e88ff1e7c98c40ef81de005c9a54479823e00a2224cb31165e200c5964383978e0e0c5dd443187be04c2216c039265910ae70b8b8f1cca2d921becb0328f231ac4038c3286e31dac994436b86d6306c611436b86d60df41b88c1e86d7304c1b58c14883f080c14f823888370d344b344058c360f82201c4ab28c90ffe1ff8ba4880311d416d8dac87ff2ef44038bbe87ef443498a43ef8032105a1f6c93501690f8624683e087d7010c11b4121808604849a843e5854648da1f0c4ef120a08c21ecc4f30efd0f4e6df83d1852611d21e7c4f3007a05da1e6c71319110ae624882b8869f0a8c1a74245848a09ca10ac4f305b6085407343c9a81e004a177c5e70f4e165a083d1a90c5e4d642bd8513020d0aa615482ef20fd0e2e39387150a310bc69838de10b021c6432241078e320bc42c080cf0326041a191cde1049108de0678028840b44ec124410f84b239ea078c205009e043c9de8237064603bc078838a878f0a6423a43c58a02105a093c51722550456177804f04061abc14d90630a464954929835523e20ca484a8965022a049409343c3819e40721e0c56b27290efe2d888d487131a9c1c443bd8d4a4dba1ddc16f0ad603521dcc6a9054649121dbcd85213236021d6d10d21910ea62ba82dc874f144c1fe43a5831e50321cbc6ab09fd09a6357826887274ba40d44391872e1e2a1c6c2a50d523c8c8c6438ba73645d21c4c57904910e1e357923886ff0d5c82d437b863a0c5c0e585dc86f310a494786de86ef1aa415191c886eb004c1f1847486e707345bd436f8ade132c124436d863a0c5c0e5939686d31f3ca5a436788e603521b2d2811d2505fe3d9804d094a485c20c84eb0c1a421406d40e9852a05fc0744353830e22fc96d4351813245e21a7c35905190cd614085808037006c4524333803615ca198c01b16510cbe00d8b4c865b006c857432b80361a0a194c01b0e45093600d824c824b006c0924325803626aa122c01b0489045600d81148647006c44b4315803652a217fc01b0d450bde00d885a8447006c11142e1803643c216fc01b09f90b7600d90308517006c7f8428180361e4a134c01b11b1099600d916884bb006c7f5424b80361b92124c01b091500a600d802884870d5415f828a84830f7c2e78130847f0bf494982f50a16158a118c4f30b2508ae73f828c84230a341ed82070591083e1509494841b0b0c79188e883e3449c5a541e7831e22aa0efc75906720bea0ecc24b0d0e3db20ced0a5211d06265bb8b7d08122de20bdca8d03ce077c0ec8a9082f315fc8244165a5c64994625822d1dee14dc224415f8f6605ea074c2db0fe645da072c01b019e01240af8f5303a60a04857400581d2001407241438d7a2ad2098c01b179252943fd411782d63f62086c4972249042e03284c508a610ca080c4bb093211142199471086103f606f8ec081ef112c59340df84b239da05dcbf917ee19c45cc408f9ce2021e14a8474810b1dac2ac407b9bce06746d940278612414a012c1971fd900861928b46803703dc0438013004e01ec080801b0aa2151452c880b14ba3c0c0f189ba8037040407b80870026009c00d880b004229642a481f313250086013820f0a8e155417b401b820200c4013807b0036151c3a3831480370404018807b05be02ec01385ed0202021c042807b090a101400d8021004a100404782571f7e03f419880df0116152429e8a57147a29745288f0305ba345c21081650d820dea07ec0bb004e17b4043808500f61bec7cf83a70a9203f206fc40508023efc12b808700f6100c1148adb066214c48c78a69149e2a042108eae811f02ec01385ed020200c403d80df0216023c60587510ea627944e98a55141a2e1c51e408f810e021401383a714f6293c4f08a810a921cd4120808e82171014200864b16b6199461c8a7b149e08f408540df810e01ec20284010cd61bec34e8f9f0cd229ec52789e1047a) (ReplayFast.packedGroup 6 0x2b5480d8f2686e323fc06a42eb87e2192459742c1817e053416082eb1c5e213492d86fb1c520a440b392790dfa38b40098e2b0c2e2b52175c065058205341758ebb0df649e47648eb111763b0a175c0650582053401e837109e6496c148884d02ce1bec37e80130f56243c483893320360baa1b8c6fb0dfa3aac247925b05223ae430b843b081e233c499901b247a130c17542c19aba362c37d814d1b0a1bf40c084f31b12185c27788cd1e5a243c009428b8f02158a125c61707c105760fb819b072d053625f8666823f025c2b581b3287d019605f811f1a52047c699811f1a16019437d93df023e48cc37e8d2d00260ff40c087ab08e60f6208fd1951b0246546c5919508aa48cc8ac838f1b0902f60dc917280cb053403280bd1a66112c685811f0cba40e4698861702ba34b47e483c70dd62c1a0aec49b0a9a15bc125411f9a16026c69792331a5a057408f82398df634c208fc56709220fe430b85251f9213bc35c886d118d0196971852f098a01941b880450062047a0a6c38707d634a41458d330896127c37e804b098a2c140188d0b00260ff40c086af2066419481b848505ba179c3d5847305820d34184879f02aa1494837814d0472347a1fec48d07f2342c009818109e6243c47f890310da232c69784ef0cba185c698428b99d233d414586fb19e50a2e2798617051613ba1f5c387246617f21c3c38707d646546c043eb87d646546c543eb88aa45648ca838f8b0636246c38d5d09f2185c2b385e307c10e1e262806506e24b8c02291950a5e48cc648811e844b2414487411f844a1abc160811f1ff90d2e40e85d2857b0d2c18f429b8e324f920f3cf2f03cd0a2e357861709d233bc1c39063083633aa11cc20305364a0c29a42298d5e0134145829d2066080c8329037057a1e7c0aa842d071e406411c822909b218ac31e8f8100e211fc26f84e3099d0cd662c8c550cea2eba188caf30c250c363d586be83ef15d4124417b82f62a240fb8ac285ab0cd412441d386220c340e982d487b703041fe4317889e42da09cc0cf032604e48828357062e4b0c38f8209207a0f6c1f541f7825207dc3034577893615da309c29d040640dc16e819104551846357906305a20452303ca9716f607ac5654603818234ba300c0c11a150ea624d84bf075117fe16d8b748bfb030469645fb9fe6243a2fac0c11a6503f607e8d2e8bdf030469a450780a2126422c88e10a0e105a2adc0c11a350e4e0208393109913c62c1818509f10ee605f8d86849f0a8c35492650e02093c967947f251908460c986a905460d5c1dc821123610fae84a83ea87fb02fc6764329897a12741c486a909e20b5c2e59372863b12743548b9a851f0ca41474317819e064c1ab910507fa0c7418b8e5086ef12f41bb418d892611d404387b3031a0b6c2ad86c68b4712f42d1410d9e1e043214cc18305321eb47f745e9a62a2e6a093d1c9024e3b1a20ec28d0de20a1a17ed0f905fa1d6420e45dd9f023b6a2eac4bd04c9172e24c84bd05ae0202109c1810d421eac4878907120624cc43193f10d7e084c00245c7a60e0c621e2c6a9053e490c631820322160f541e245bf8c3a458414a938a88071aa4201442382ea108a10ac18d0429008e928802281cb0644072403f807e4d322dec4932871150614a8540829b15ac0a642318ad608c22dbc3d11ced087ea13821e886f17d421b42ff893a0bfa10ac03d0429041e8918106840b128c10240f18e3e03c20f8c4cb03e1087e254821e8b630a043eb45af9f3e1fdc3cd85a68b5b124c16945a3a5e2135a2cdcff328810b1e24c84bb088a489426b8419058e52222cac48d218511ae2cd846b0b2900d624b80348b2f0a64948458f85224df4043458d818234a22c5c0c11a6116260608d208b0f0304678440b8c2e123c49688c908164f822bbc5f7250d15760dc855c8ae7080c81692f30469102e20585618f464f2a2aec1b31ae114fe25e82de86e70dd41b9451d8a5a06fc9a8450b82724752223c4a9088d130e23a853f0025111e2ba8446837715b40dd44a7852a13cc0c6854083c313cc0f044a58c3a14c2134c4a904d1111e0cc85ac886f142c9b642e58406055c14d82e52509107e357925e86ef15ec124410984060a7c35484a706ee1b5c3e78108878b147487a4351854a0d421c6c16b1a350dee35482a324a2041c01143518d52007c037828d22124b3a18cc4ab071909769218c6304ba0f5487242f7853e490c6319129083e2b941ea8bf48377025c35090eb03750286024819122ba028423d80e4820f041c1ab91d885d3013c631841f05d20bda175d3df08d908de480856b22e20d42117c04f046d05e6101895f05360bac94240d385224daa036c0d300d900d614c803481bb013425284c5088e0f1449d8b0502f1034e0cc857501a612a4261852b0bd24b7c8d6900322960372036c4a9098614ac2b7837b045e153403682491faa0f7c21b81cb06324d522adcfe7000905ce12c81728ab315bc16e45518a662c9a2a6c5e924ed05ce064817305b621821d0c3a108e905e67c0863d02f1150e1048288878b111c1e244c7898e01ac297852b07d90bae175872e8a7b14f45934207891246a2011d44d05461aa41dc8357051a008c103820905924be418b830507b621bc9eb847b0fa2508436b41e1819200f42b5816f07c213bc85481e110c9))) (q (q (ReplayFast.packedGroup 6 0x11fe30b93e088ab1874277444fa096150c3974433891a10f42074147869a051c8a7442d852a4f5211cd0d7119a1f744638f13007a13cc11c44239a62015c1148d2a884310ec41a83698b0a2352037c72500de0da2209c461246101be225891900de12f4582852b0bda502c2e983df0ff24f6c8898ff887df45241df43c583723b1219ec045067a080c1e2853923c50faea0084630be614349d58b0d1df60c421d6c5f30759081e24e85f32839041e1038106867b318c101833d0052094416443bf8ace4bd212fd28d04bd0ede3828012875b1f5427d4195893606521c3c49d23790da62258919002a40e429584bb160a3ea419693db2446250c8cd43599d4213cc75b432da27a10ca194c5e706f908ce2f2823285af115c16b432389e613bc482846a8623126c2d3430d88ae48c20ecc605219103ee2fb849b01f6142422b8f1b090210542d387051052076490642f786d243f2144c0310512020216bc0530bba140483e408188ae1aa424e84bd05ae0ca4040850f08290ba600c8413069e0eb2144c2a30d52128c96784f507dd08a697d843b077d043601b810c83cf063c0f3410d852e1864086809e83cf079c2cb41d38ca22ee20b6c04f05d2019c17b4065a93a01940b6815c8397527431a8499097e014c357944920ca08a43cf8445160a489426f85dc82bb1abc0ae419d852e34820b6cf110412428a0aec28920120abc1ac83572115045635791e7213a3ff2032d49d0d5e41f420a80190c860764144900927721602030c06502660182085c679102d018605f806081f7115c24c91aa80c3019437e947508ae12fc03080fb02ce042ca45804d242e24ec0ae85db09d618341488115030205bc0c38e191c3a384c2c88fed1c3504560608d1302d23472085d47508ae12648d581b081f7018408a80fb00ca51d42c1816d1ea103ee032947500c204542c180ab039a15740d383db1b0e178c565806508ae2b14625822d008e14cc0858ac90df603ec6c18421159d0456030806528ea115c25f8115291617f40aec04d093212fc42686f90df606a4153888d0646067208ac457093204548d58586822b101c1db4061815601840b3806502ba51d40e5818109f22134300406180ca1bf422b81cb00c2180c03283db009a24ec30686f901823c340098d3305222b52030c0ab00ca057437e8457097e08b437c81d31b0e523c426925b037e152486d93e92516027403092190229074e03286fd18961be4116850f0a02183402381cb0156057422b8499097e1bec26b8549214e436c04893e900c20c34426925b037e4a2c04e82270986074c54c430d802600c40dc80ab191a02cc6c5904715aa0924148857f217e48643eb8ad283a72bfc12241cb815601940ae81cb0bf9057622b8499097e17cc28481d3094202140ae41cb80ca426475b8065045a143c28086f921321bf424c84bf080e06e401883b7197a213492d81bf208e4a2c04e8375098609240a98b80837f065c426416da88e06a206ac0d508e60c32032c0bf00c9044e38b851309ed03e60c99104815f475c88c40658df202bc03280f9011f49e42c64065815e03e475283eb0846127c25f80651ca63a8423a816d02263a7c188808f0dfa1bec1c341139e76019207ccd81015f1be405780f90182044a0bdc64907e2004c1ba906a822749e46998065202a49e408986fb084617b424f8d2d1a62348423a817b0e1634aa0bdc43b26c1044e24f84c9062103e606080af0df603e41fa85ed1af60e3c67691590dfa118c6c28d83002636242f3843b188d03e6057811300ca17b4055804f071e33b409d80f903563bf437e83f1040605ec8f0832d039503e607c80648227362c03280af0af61bec0898d7b07ea46a48eb82af0dfa0fc41ba8bd6822702bc03283db006213242bd85ed200606fca00930b0225108e9bc806488371eb45c043fd921a2404a0640af818202ba1ecc3f9091a3f3a09ccd8b1e663622057c6f907b202bc09c8d3307d604e4032849f097e34b46978d1b0bc64de423a83110b1218740af4139893e0194055813b109a496c37e80a128d6027494581cd022b130c54c40af87b233b46c58d8700ca0ff409c855d015607340578d8481f3184490292570e261c7c349863e815f178c25b80650276118c0188c8d1ad204546bb840d10b23c4ca04920300160d349f480f9015d103630e88c711fe45841dd84eb002642042fc83f5171904e66c58d8700ca04e41fecd85037212dc09d8463015611d4357923f0f6623fc42c88df02e2146c0858d8323b60ac49f481210512486437e8f950bd64a2c54c4139819e04ec02180ab0326440409c43eb80ca02ac05043d980ca12fc3338f3b19d9019637c8064872f127c25f85f302e90896247822508190b063d5830d223611b20dfc1bf257d09a69198d8280cb030416080651a5108e6211939e80cb01941608d3282eb07dc8c286ad0d563eba032c0bf0582019469582c10c0208e41cb849f058209a469686fb1a6210ec30b86fd21ae004c46787ab126614c4236869f0d6e0ddc0ba8d1a84d30e5c13482398582019469582c10c020b041ec8d2f1a5a455421d823887b30b0437d803d091e34bc698843b0c2e103c4638f13223e0ea468d4397858233b21c7c4bf09361562160c2c11d4a0b0405f814d0df6360493c86fd1d3e3a8492d8291109a059c1c3cea30026) (ReplayFast.packedGroup 6 0x162a097c0ad24f217d2089c0c11a55015e056811324f2015c38185f48227018c02b806f1d8502a63828ec080df018c05690e10c05015e0318057015221f40378e5900ba1a8424984b9015a127c04b80c10e0a39846978ec11d5a496c23181bf00b603bc148847502fe3a82037c05d0d42124c03184b9015a127c2b5816f03663dbc85688ff00de38aa02bc0a910fa01743508493097202b424f92790e0a015c2b5816f03663dbc85688ff0c0201bea3583a080af030405692790062017425c80610b06025c6988d1b00de015c69580ef01cb04cc69440a980ba1a842fc803109720184056858311a2250446d80a9097a49e438280e5022615ec0378057018234ac698865106f1044e72d8d1b25923ccc72a84a31ca5039602e80ad093e15ac2d680c107f6036e7308d2a8153018c02e80ab0152073472c856b036626f42d640a99212018c056849f015238ac0728ea108ae485c27580db06c9039648488d109e6115406d8e7728c23a4a054c06300ba02b424f80ab28ea01240c88ea101520fe407285650b5903469408d1a80c702b424f806308ea48f4a359281288e163430081b90bc603049d18d1a80c706e402e80ad012e05ec068812f04ae05c41b1901b0062178c2c1925b232a118c426804121c2023478c809128020a44031813f05ea044c0a48ea519a238bc84f845f05b61404287854906ba412c1478b748293178c0a4417b815a406c02e8097018234848ca90e11ce62dcc73d412f815a0344097817182e217d4790804d0b1905c602e86a1052a03b2097c5e300ba02b404b925b232a118c8708291025e052624986a116e605fc74e412f815a496c1489195030e06e42f1856700ba12e47528eb1199e332ca3a909f189638bc275860d05b6001c44188851112216446f87dd1e5a136c8ed85c102e2001423582b3056a1b6c36e87eb0a3e04bc3d881ff047503460c381b90ace017425c80ad012e123405e80d1232a4384758805b0b2a3b24382801307fa0efa068c05d00c202b405585f51e421c04791804901a203042118d0a817b123435087b30859017603080ad093e02ac02e80c1029234d41e28ec524b6118c4268041096e178c0b3817b1d4e0714718813b28d6457485384751cbe073405e8e7d054a3b3c206854111be13ac0b88771275d07160308097015a01740608d3502923b140bd8ea7232a3acc92d82910bc60f149d19341105e397c48388ff12061a7c0df888710b2218c23a91db042a0ac48178e7c82f721340b3925b052251d484f8c4b1c6213ac306817b23823b3a0bdc493218e241c47f88871e26447c72f9281203611d47548e7c829349e469a4125893e115c0924147898605ea02ec0c100ba01840568149028e3a9ca3a8e30829349e40998d42828f060406b805d00c202b42c18ea71a6a3b1422b925b0ace47041488ecf0b321ecc187811280bb095c0308cd3015a030466b8d35232a49e4231884d0122500475983c51d8a059c0948e310bc64d040a388ff1206242442c805d1102476c59181fa828f06042b385e322aa19f41f04125809a10640ec92168227213491e81a881f315e43cc824881df10ec1b492fa81a30a9435488e906a251fc12f40bda03602b2038c2ab0406127c81b829d2892012c5798cdb05e601c4817910b28fe406411a80ef059209441114071a0961acc115850301a2439c93881250a5201c4189906f134902b6030811b02261a8425c814701f20fe424983db017e025c056915925c6146c05e8d86815b02b405f8d82828f02b41ed8061017e05946c140f9817e3602056c0bf015a360409084b3022603e404b84208243018408d40ad80c2046c05f81331b0e03e432881130d420f6c11684eb18961834a3a805b09660fec2498583012e159c96b80ad115e24ac47f88d512720ac436184290dbe0a442da859302ce06c4930839c822702fc0a38d8a81f302fc6c4870501f202fc6c08113028e02fc6c58061017e361c08d84b907b6126423181b90026128446f83be822703e405f81331b0103e6030811b038a052405f832d0e0a361c01883db08c617b409d8b0f022603e4296812082270c841ed8463027617b408980ab059e2c3c7928407028e0184937826d06aa0b42190c3db08c604ec9f442d1a096419c1ee83210bb21a343d485d50c15044e38a811281f3119c1ed40cf82762c3c02180cf0a3a4c2c07c81930a150b3e2f683db028e160c05f864907e20ee428e84c9059e0b446498c8f0bce0daa264c5ed2616118c09d8b0f08cf010c23343b986ea051c2c180bf1dfa06ac05982ea865b05241dc8147017e362c05f8d5d038a0cb427788cf126651041db432d817e18746bb81c50c1a1c142f683db038a09b402281470b0602fc0598ff702f5071605f8d888293018408d8147017e362c0dc8567096e12341fc80bf012e1a844588d89121a0efc1db406f8af617b425e844b0a56052419685d3038a01ba23fc47f1e7e3cca262c0c119ed128e2958100894323fc4959441157a0b62242d3590a0d093e249856b226e0eea0a3c061017e051c6c380bf070e118c0608cec828f046c25c81b9028e052c3f283bf1222238c228847482971c0c00941478e06004ca2682a303721aa42b3811b0972160c05f80ab077e0304486891510ea21746468ced06f6093c6b48d8302de50240a5805b028d10b61fc91650859)) (q (ReplayFast.packedGroup 6 0x2fc67683eb000d003e28682912311001e07d80070192455c08d948b1a5203ec003800f2916046c0648199093e018c0928e9d018a3a8c93490371ce1031638280c4801f003c08dc007019203ec8ab80610bde03ec00380c90332127c81b806301f6001c06480c50bee15dc23a86a10236123c22387a322ae0664690847f093e1c1481b8e788193031400380fb0192522c095884d232a059c38281370ada47dc43b887d119605c401e812100c6123c0308eb325723b2a0b8c0fb025621340b380c9000e522c23180ab0b6607340dc81a3018a1c1409b91f710ee235c43d893f232a17dc25b806300c211d47538e9d1d461a8402d86510dbe10a42da901b047e17fc73841379ca6018472f925b232a0a440318e5b00023952095c55b01f6001ca4580c9096e018c03080c11a6a34a435083f915ad048603183f9091e0b4a062c0070be603ec090884d0026179409b87e50372001c2d98061015603142238f9f02562d5c57f8fab27f630dc0f58aba818b03ec090884d00c6031424784b7019204dc35083f92686156a090c137000e03ec0d183f10be6048209bc00701f616cc05581b9002617cc2f2813724b621348ab928b03460dca09bc0610bdd04862d9806300c20dd400984750fca1eb42f28c371f3e30d2062c00f01f60314426800701cf522c2c640c581f6001ca4580c9096e066400982331ca5003e0308ea7000e522c07d4007837203ec03180610d6a0094003800f018217f40b88e9f24b646541488eab00023ae43828013098619241f883750bca1f945c08c3f1bd630d2007c061004a3af2003c0fb009a06e406485b308ae4b4c90b84eb0a1e1404090818d24b621348ca829102ce06a40d2860d08ae018c35a8025006232f473a84751d5600ec16d8007000a039c09481f3018a003c04893e90656086434a888509ba22f42fc84c30709001e16d886710be221c42c9177000e476c0fe8257056204dc83341a5a03603ea0c6c0250bf9048601281210bf905c609080251a59048691e80fa8237123c8c2844709d61e8c2df40fb8192048407d81a5031a17cc24d85b300c2004c0dc87e50bca05c41ba83f10235069625b80bf1ad208cc00940fb834a063403186b50b6603ec38280c9034a048403180bf1b0636046c4817b80b6123c01e817a834b48cc0c6c025017e36120bdd2fb0c2e10ec8b641718bca1f940dc85b300c202ac0cd93cf1f3e04ac5ab81e903de2aec1808c368193032405f8d5c81930094714826108ea02fc6ae80c92036387a064c0bf01923572070c5e5185d032606480251c510326a458e25019248cc7138063091e0fe414a84b7000203047168d0b0e0a455c0098e110bca06ea064c0611c6102b624486a50d4e1b349e9406381c20324056849f00c6082ca45870109060a943548f23014e23a414681990b8e4302070c0250bfa032487080ac8193009475d85f3015a018c10580ab018234cc426927908c6455c79d8167034608fc7618e5d039a06e471791f71d2e032443b82db10c62dd40fa80e08293067c58d410983324c02056c0bf1b16018424e8025017e02b425e8c8d006236142b782490e060422056c121015a018401280bf1b0a361c2f981b90e060fc41ba80130bca1f9408dcb7b1b9a30da056c0610236009405f8d85075a081c6ae8d69015a14fc6c340ad897208cc0a54063815a018a097c203025e15cc4978adb050e4ea4837412f8e4a1ac49894125843e047e25d844b160902b680d80bf1b16009405f80ad1b0904260ed82f681df1cac38b86291611038e7d78310815b17cc03080ab0d520a7c7aa924328960f5423c848705920ef418d8307021218e487190870da241a41888faf12be0d7c0d2406380c602fc6bb40639cf643842c4405d8fca179461b4057893e018a012c061015a127c02b802500ba018e81491bc80bb02b401292790bda12f402b80130bce018424f85830e020e2402e894708ea0dd41f887af186a42e43ed8f9109c21d1c617919b18661984618866d0b1501760318025015a127c2c1805d0352034e354837680bb018c01284bd015a127c1c485ed006202ac0cb836d00ba115c49d81250b9501760128701015a49e42f6805d093e0304300870b084634a2037ce251c4e165470f406380ae004c056849f014e47ec36a847506ea0fc40c39070804b01bc03180251d4212341fc80570026179c02e84b9015a160c04b8ec30d42093c72c80e3032e064423a8e2b094e0d642de8e77120e012c786893301a5038e03180ad01b7213430140a9825a038a012c063198a015c009803100ba0184056947508ae24ec90b8e2b0c1a1d542758181011e3b0c4a590cb0152117401240a980c6017402b8013015a115c49d860d242e13aca3a8e2b0302023c761858301820e4c69740259d8239dc3138e2b009a3314018849f004a0bf42f4847506ea0fc416d8ead24c6194460b408f8b36243a02bc063015a023c02b8ead232a036a02bc08f00c6015c75080a900b6018c02e84b9015a025c07785951d863d0473b405787f6023c02b85f900c6017425c80ad28ea115c49d92171c56183427581e503ea470479c8f511e123b0c14884930d42449408f892b1cb221640cb91db031a0ac48178e76811f04bc099808f015904be0569279025e036e056849f0182036a097c0ad0e0a49e402e84b9012e016c381812f01de) (ReplayFast.packedGroup 6 0x12ec18e8351088a489485f85110781030692d825f108e04b47868049047501ee25a81ec8097012c10580a100f61ad436c825f018204b40978275040e186493482590256052402692250202128c29b85330312178c54e4149840e06541fa8148825f01ec12f80c1025a0284025849302fe0654279812e82ff01ec12f80c1025a0284025849308b2485c275812f84260eda060c23b0182039ea3a8194818308ec0608189009601ec12f80a126f2160c35a808727b2081c2f68705028d030624f946b0142012c3508475010e03b2025c1fb01ce01ec12f80c10142127c0ca821900962bcc11d87e1046211042f38071876e081a025c0c10142039c03d825f04a2160c36c80710095039e0fd80a10182065424f946108ea1ecc03d825f092611fc10380a1093e518423a818722ba3d24382823b05220b840094071893e40dc03881a88183030424f82a703f5030605086a1203607ac79c8291026603b406040a1814204bc80d80e6825f127c350948b02fe06640cf812f08c2065410c823b07f2123ca1291bd031104be050948b037205fc0cc81a3009701ec35086b50db2065410381fb2142012c148812e82ff028424f903703f50286050826900f6097c335820b0d6a522c1fa807b04ea186412c9269032a04ac0a4c44108962ea2050c0a104d2522c0ca40a184d2081c2f9861d091e0fe424f86a102fe12b424084bd097605240dc812b031208ec21e93431e563ca410c88cf08ea4f3c49980a0837301ec12f417f88c217cc212407b82fe48f417a82f324f2496c148884d0d4201ec0c8823f01da08ca03dc19507f20bcc93c925b0522465403d8493031a3a4c10a84b1230d01ee1799195096a01ec095821901322dca03dc19507f20bd4179925b052221348ca86a10372087c000809900f6093ca2142f5832a496c14882f30d421ad417a870505563ffa17ac2f309e6496c148884d02ce049c00942aba0360aaa179c07308c6018a170c4f3024d05fe22d921709d6496c14880730d42426493c947500c2124c170847502fe0bc62f1818885c306fc10c823b28e60622169cc6b09aa3162168c7510b61040e395922a8023064c081400d892600440069388859f0b3c279823a859f431c0c442c990a63cb499341278bf64fc2077c0ef024e141431c82e0847310ec11c42b589265282003c00708010ace00383d280f7001c03d42ab800e372a14ac0071bf90a3e0038df6850f001c6ee4269800e375a12fc00719fd09460038c98847f001c6d8423b800e36b2119c0071b5d088e0038de8843f001c6dc4219800e36da10ac0071b75081e0038dda83ff001c68141fd800e37c20fdc0071b7d07ae0038dc083d3001c6ac41db800e36f20ecc0071b6907460038dde838b001c70741bb800e37fa0dcc0071bc906ce0038de6834b001c6f74195800e374a0c6c0071be506260038dd882f7001c7004171800e380a09bc0071c0904ae0038dd4824b001c6fc4121800e382a08dc0071c11044e0038dce81f7001c6e240e7800e371a06dc0071c1903260038e068183001c6e440bf800e3252055c517034d02a63f284b50bca4c8204bc02f0151018e0308f7b2462018c00980071bb2025c6db80072132374c1fc84b50e063774350848f26860fac6d64097800e455c2bb8d59213206546e994050e0a376c3818ddd00db0f1c0e84063800e376425a849b0db220043f285f30bca018c0e68db7036a08cc5c88dad0a1a16ba031c0070be6126c0ca91571b5a35640be80631f3e1ff486a87f727024f3c182871508ea0be41b5406396ae066c1f88375186d018669680071bae32f4a538e9f0062118c80593cd008201147148d851cea05f40308ebb0d420a5c30e895a80c3001c6eb8031197a118c9e68e291eae130436c8701093a1c0c8de851500263adc25a87e50466395c03081530d520922030c0071bae00c465e900b008a39d4a538e9f1d72186c0208d8508c64f34714817d203e2d045af843b1e6e4994755405b87e20dd40d68b30804b257c16b400f80d636744b590df1e421aa415283251e460aec18a804d051a029c0a9834f0722434c2e682f0800f001c05f805b001e496c301400f800e016c05f80db00c2003c02d8007017e009403180ab0332068c2d281cd1cb23a4c38281b300264a2c1ba841a80c30a4402d8007001e118405f802529163a842f984a900c202ac8c28e5900da068c0e687050366004c2d7928b06ea2e0c0c48b7b10121a3c5bf406d80c6016c00380bf004a0324a458ea1091e0fe42f984a90d4212e404b9188801f018c02d8007017e0094064948b1d42123c1fc85f309521a8425c809700da38ac0cf800f230101b6003805b1d8202fc01280c929163a8403180c11a5e46540bd8eac80b7030401280bf00c60324036805b01ce03ec93c84131a61039e01280bf24f2039a036c0310156018401280bf00da49e408940bf804a02fc13480bf004a001c6c3830d1b02018c064805b01f6104c6c440fb88763d0c20588d48193009406480bf00c2001c6d2849b27fe1312064c00700c23b1493c85ee804b009405f8d85031a001c01292791d6d031623284d681431e8c9f04007818203140038f3b018a001ca3a849f009216cc0318061004a02ac75e8e9f1a5a3c3475a80a128d61a8424782911d56395c23a93c1000224ac75c936b076d031601280bf1b0a)))) (q (q (q (ReplayFast.packedGroup 6 0xa440188c81009e055c942826b1a62095c8078d3512be527c16b8d2b125234a2000c0e508c20002072c0010e0a000437d8117002634d43509231033206143d581271fde13ac015907d005900060728d2928ea0002072c001022e097ca4f8d311a56185c21d82b902ce401c1c640018002045c24b8d3104be342ca4f817d280634ac428885311963cb49e28d2908ae48c437e8d2d00260d9c0b04001822e34c469a825f293e34ac00080e4822f016c69940a3897a09942f6856f086e413419880a30a4e0d2a085c49b06de12f40e182f120b5040622b92ee81db437c24c8101088a16ec3858533244e1052071c099049d038625a83be81a3130412440818fca0bd202dc08719da016c694849107f20204697849d04be1304354824901c6346c1c680d101c21be438193111a6a004c07687d5096a1f942f28d2d046e24349ba40e1810e33b402d8d29010234bc070810b1a5903fe3828d3081c30a7c69082a301a2016c69480811a5e17cc38087031a62004c1ba83f10c360382068c60d010234bc0718d1b010e33b402d8d29092200e435a87030026179437c8d35096a1f949ba890d1192034420740ed802617940438ced08ea08ac1ba83f1040634841e8829317aa17cc69640e380b634a40408d2f093a097c26086a9049200c4640808719da07dc2bf857d1a5a038c68580ff249e348408580ec81ff038c68580811a5e1274354825f098207dc696808719da016c6948031190205b469080ff02170a441518475281e052a07fc03101db041c381847507a20f22071c0811a5e1274354825f098207dc69685e3010e33b40c2824900b634a42b29155268213f41f089070522183437c870311c61c049888d35002634c43d187e50215016e0408d2f0d52097c260849d006232040438ced0df234d422b94750e06342c009851502fa02a43f28d1b03ee081402d8f1107c9034621c812e81031274354825f06ee346c0438ced09820b7c08b8d2d00623204380949f0bda34c469580811a5210ec38181c70df2004c69a82550bce08e432884e716a2342c27581ab05462b941219113063e2adc17381f32416521461840818e021be404040a38be6038a043c08703da34ca043c0d11a5e0c4c69a86a1014606640438f390522013481580ff1a36065c076847481ff028c189819901a234bc69a84b50d42124c043825f1e720a44026902b02ce06d47b7892b27e20a2400940d18266021a051d48b010f028c0528439010e098423a40a5a5de097a043c0a306c634a479d8d0b007a0c4c69a86a1014a348430e808725fd0296694825f01463cec685803d062634d47a482912126524469840a3862634d4350849f1a5234b40af80a31a164de40248475014a1ecc1488d3720363482051c15f1a5a097c69490d7119a3cb4051847501fe293469782f31a35028e12f84c1093e34a41538d210c3a028c00a80b5035e42a4068415f9a5a0c4c69a86a104be127c69484392396406c690815f1a1612943d585f90025057e694825f2036348430e849f0872472c2ef937922ba11d40af8d1a8627097c174c49f041d028e24f946b0146068c0cb8d2d1a16078468d420f85864154357820f22d50a262fc8b1e8103115c018849d0d520a2404085cb276e1054174841883ff0c5424e93ff062607fa18ac0c104b50c4e2258386805b00e40168d2886231d1c3eb430f898210ba186c01303a21f940c4430781823a5c0c38294860b11043f0425b818607a2097c12f0e0234ca097c12f04be34c469984c10876127426b83051a5504be1838d1b04be33b46988d33098205ac24e87030df2135c0098d35060a34ac12a8651167604bc23a830d185207cc0f18aaf170a096c2aa8c571016314a186c6f907320fcc1a1833f07462eac62983350d96200c12485c318ad04be1b183e3025d0c1e20381491a650c16035896b164e367409185c886030b8426642fd871a33ac0b48ce885f3416c8a0839a85ef1f942f282f58ca231a2069c49d01a50bce24f84c10386416c1bb82f1850a02e2170c2c320aa02e400f806723c2409c0e7417f8ff207240bf42ad8982528a152c4c1097a0bc2119c48b17ba20346064229891e125c6c0403f9d863a84762803f1ced087e25784b51d6508566a68e891dde3bb44238ef083db47040a4413187ba04c20a4c0c1095605243538215098209242bf831903da052210ac6a709560ab43df86d703db3d0438093068293052406084830506100a0f5d18b0ffe05fe1ee80b882931aa406084ab098209240a487190e5615f40f580c11e8212ac15691fb25d2005400c84c11b3a1c0432283910519052625580c1098209240a4817f03d712ac06084c104920a94791828d08060554053417f8aca03047a084c10956251ca3191fb25d2059c0cb80150b0202d40d785c5239610e4381870102fe004c0cf81b9041a179c0f681ea841b389c72a932b1d3907b60378d0b1a5208e468d41eb9d4e0f3c71841b99c5a3a8c9958e5a80df01640378229025a211c738419f9d7a3aac73a8e9f1d721a04696419980c235220bfc0c11e821304255800e82930834060c6f901820742097c3f1185103060608f4103f50306380812f032a1b6410582a524b6097c13a820704b2030430d8441025612ec1a8844b24d610d44ae8ba8825f1b64354825100620a9422e804d0bb642f410380c10256) (ReplayFast.packedGroup 6 0x1bf428780c10b62013422b884d24b6523c37d816705224a2c2a48091214e089c4468643048a09248458aff037e004c56a8e970f5e2a6201bc063006200da01dc5df054a135a01bc4eb006e07a4029925b053a01740508053109a059c969860d018201440ec8113024200ec24990c7120e240c443886301d2511c11140a1818206ec0508294806f13ac02e803701fe0fec0e8932711fe125404a9389050d00de24c8457014a106402e863b01fe07ec24a863b09d6017401b8185264e23fc4848f1310ae027c11d911f022f0acc10c825106f503fe0618086814b011c0044063845a115c90b805a80bb017484c948b00b5017611d80ff032a018c0008031014a017437d80c303d209441438189040e0e5c79990d9043101760e8805b0b060172031c4630b06053403140ff8b061be407f846300c701cc03181d081ff030402d40e5962e07a2052d467071e014a051c5b9092a06140fd8287021a0742043c061037501ee039800880bb0284143405b801207a2012d4750476094401880351f9611d414b802503f5008e10c82110045014e000825b03a20146060804f80960a1a016cf3b03d1002606180018002097a001c49908b2014420b40018146000c004800100b6021c016802b033100b60c28117092e014c016804f033a027c42888cb109e34a41fc8095000234bc690938908aa342c00184c1000234d4161905505c202e400f806723524cf2027c0531a52045c0018009009e4d3c0cc80a500ba4c5c902860d1a3634d40008d2f0d420fe424b8095271212d403d88c701c60d34131801320c610e42fc8f0880bb000c9a780a5001206640298d29022e017407284f31a15039600081271a5d0176001934f1a69014e08b80030012014c02e40a58012029202ec4971a6a017469880e51a42029408640e580623204012405d9a6a1a8424c804f22fa11646908415082e0a5c3068051014a256c685405389321304072402ba69e0b0c26090550172007c03390ed0c3e0d5c0e740038012013c000805b010e00ac69680ff1a521264051849500ba000c6a68e97031e51d468c8fcb10a6115c79681ad082e0e9496d80531aa61e8c15785f912a5000e02e8095093234b436c804f00021a840018d3b1d2612d40978fb72926183469c83fb293504be02e8499009e0294686895b0c1a483a001c05d1a5a51d409787b30d42125492586c5000624aa097c00116e2345207fc08719da00240158d2d0db2025402e8039022e03fc052929081ff12341fc8001109e4e24697402b80b634cc004804f0002021c07f8d29093204bc0cc8d4f1a7e33dc2b38457082e00ac97381e6825f1264a4a40ff9a6a021c6768009010e016c9fe82c31cda13040278001292a4cfc82a90010172007c03391e1039e054426886fd06ea0fc420f8f991649017602d83c71a65002609780090202021c02e8ced0bee00b469a805b1a6611d400986a10531017609780090202126c000813501a234bc359869f0002016c07f837507e21fdc09e802d00ba34fc6a882991aa9017602e8012827b021c67b805d19f103fe24d804f0b52059c694808719da016c69a8d3300da03fa09ac12f001204042b285751a36057404c8d2907f2016c0438ced1a6611d41148d35005a05ac35084b521e6165a097d497001317cc00481011a52126c260804f010e320409a85ab043616a43e981f723d2057409e8d351a360bf4097413da0da0e548764135800234bc0cd8d1b02ce0404694800909361304000812f060234d2097c3f900b6021c0978cf519d2123c55f412f80b604bc3508d32825f124425a81b507f243346854009809e021c0978c7d18f6126c26081a1066617cc58d84fb09fe086c2b887d30412317c8fa813d026a41d40048395089d04be2f9812f02bb0004697412f8342013c09791231a3616ac01887d3093616a410d816b000206d4640801323d2179462f8acb23ea04f409a80f1001104be2fb91ee801315c48f4907520cd000e249800300124e22052c1850331013e02784eb0002016c0438d2f19da34cc69a86a1096a02940cc812f1a520614093412f800234bc2b3808719da016c6998497012a097c22b93270bc623fc46f92d724f634aa093c567096a1a8424b809507f200e41ec938922fe215c463809f0d7a1042052c12708720292093c4eb00b634cc0278d350d42000469785091a520fe40438ced092e48ec46788c711a224fc9d288571a36049c2868d0a824f016c69986a1010e33b424b825f000234bca018291078e15dc80b909b0025013e37e804e822b0c249d68afa809f097c25f804f09360396266800105c1013e000805b010e013c9e480e481e30f5c0ad81ce81cb0b0c25f861f20da43b4157835720aa4dfc05c404f810e016c0008065058612fc10186fb083e3f8402784bf0586080c20f86fb20c24d9c01884d309a2400499f90550172199400a83d70e56040c22980f122262c42032c2c3006212fc22b85010a1e52740328edb0c560452032d49d09320b0c35784bf02ba019400f8f1108e210c488a40a3810e33b2027d34f292900060438ced022e016c04a849700020a441e3829704be32040188d2112be403c69a86a1009e342c0be949f05ae34ac69483fb09620dfc68d80a31a5a13cc2b581e10d7a45fa051c49b2922028c383404f822e000414b8d21078e495c101825f038e)) (q (ReplayFast.packedGroup 6 0x35dc6c591ed15c500e6002801b118204cc3828013007200041f380c30bce36046ae82311ad100e600285ed08c246f48028031038e132c02f901f1b3a099c017d14d0121006e002802f034e127c8de846124f200dc099949f0036083c0cf401b800a00bc0d39279000200dc2f6849f237a47e40d481ed026649cc2308439038e00f40b3949f0062132c00d839f07463c3400a9163016e06bc7b481b900721bf412082c500260d041a185e7070602ec03a810f0286014a00dc005005e069c93c8001006e17b424f91bd23f207b4099927308c210e40b3949f038e013c80086fd0482006c00985e700a21f5c18887a3013a1c5c7868665002a458c0d781b900a62edc5dd866d1771014e08782591ce2387c9ef832280a3179c194855707fe01d455d8ab9100e2aaa027c0050002095401c81dd03ca078c5d28aab186230bc5d1867116de305201cc1b9041a01bc72f8ea7265638c2017c02f005900de01b8005007200040618133293e23047f48d6907ce36046ae8d83009710f43f0403d8616050429d4037807a00dc002403d805a069a01cc0050bda00c402f8f57203e4ffc0228463200a473a01bc2f3159a06a2017c2f3000900b6002905b287a2302012cda9015d008e7bd8004800f0ba4002c007005e00143d5804b050d0016003802d03d206140258005007a008c017880108c2001c2c18039031217b401280cf028d00960258287007a00b40f48037000a008c01780070432179c9988ebf004900e6025802d03d200dc01c8005004600f40178007092a408448488571d7e027c012828680971c04011402f805e004a01ec0530df6008a016c023018200b401780db00961bec0e2402f8e0a008a016c00526f2008c0288007005e001440083f10182160c32481711d2e0c1c90a87af05d6064401681da805f001c3d5800510020fc406085830c92008c028849f0df6014c8ae813b005d008e0118206805b07340da8b80804700b401e80230d6a1c1a011c03d005a008c0f480c10e0d008e143804f0522001c24a803d00a6118c002813b008600b4a3a819503a200e40c2805b0312008c031812b087619448a9840f09d60172031c0531d6a0012011c8cf118e238c011405d800a183430d81fb055209e41f883751851016e01e913900a5013e0038495007a00b40029475032a02fc00981d10072061404f8855109e214442988e311a6232c79682ef004616cc0ff81110876183c207402391be004c2f381d1061a062422884b508ea4dd4011403d8df20a1c0278037007a07a401c80070f56185c02d8475078e063c9af859680b7094430b80070f5600e424681850186000402d913108d9016e00286110049013e0168012807b00dc37c802d00260a1c0028049000e12343d58617007a000479988cf119a24cc796846d0522481c0b380d4807b185c00387ab0b060014a3a813b08c648f40489279232a213492d864902ce0a440a28c4f15aa10ec0c6403781ce0012017c1cd153100b60168703050d00b601681e900961bf40e8402d800a51d400480430276118c2dc83170dfa024412b8b17025624a40e84025852e07ea003c269000e00141f58008800f00b4002c02500b608ec0028001005e014c37c86fd006e06040ca8287040e004c27984410449001600391390009001e11d804f000a17c425e948f000a00dc02786fd00ba49e423181e901460a1c37e81d1006e001c01e924b00c601b40d94063800a17c401b85b90c2e078410c8f092471013e02d823b006e001402782870f56004a027c06300e201742f3881b009e032421d9159051d013e30b9279009d01c608d80db0c2e0692031c00700c6179c08d80db034a14c4239852480c7001c191805da4f2039202dc133000900de01b8701050d00de11d8037000e016c382822d189613ac30686fb0026023c0e8405b8cd601c40ca805b03d208ec01b8465000e13cc6be890f12062424465885709de3f2c306829108ee07ea02dc03724f20012028c5ed097a127c06280378df6014a003c167031621340f4400580b6001c37c8287000a07a40128007006e12340c4823b03161bf42b3809500260b3c2f088ff09fa04ac35b92d6800b00dc0128007000a014411f818d0df605ec21d90d7119e24cc06081710c2e127c24686fd058204da028c23b00a2030414784f30dfa049416c89031196115480d80fa80a3159c24f80c100a2118c42686fb0076059c15583e080a3000421e9154806f001c37c8037004a01440f491950002016c220823b22aa062202dc0050329014601b8025000e001411d86fd0026062458b818b0ace0a1c2f0824a809f16e40f44037800e1bec103402580ba09a2003c05d000e021c050825a800f062400280070476065402984630ace00940f4849f109a00ec0b383e1009e048430e901b02250096279818b050e049c0e8400783120014018823b018207a458b805308c603040f4818b092a12742b3805d09e600ec2c984fd11fe3c4c88f833d022d00160c4803100ba001c00281fd006e009402e87b4806f07f4050816500b50016003800500a60594095402583d2030402686fb09323d4416380dd06b5001e02e8269006e001637e806309d6017401281e901820a1c009823b00a206044878001120604b44398863043200140e59281000e07ea012c6f9050e0b240124051897e07a4969860d0932) (ReplayFast.packedGroup 6 0x4c3828ea30bf205f4753813d1b02127c73081431d3a118c0008189a03649a4738413d8926036400987051d4605f47538cb50062030c0c28001021a062c0228e7081b305f447f8801027a3a941dd8e5300a63a842b3923f0596036423a81811b024de4712413d893a04f475093ff0002030c0f68d80827b05f475380630bce25cc4278cb50062159c3f2845108ea05246c080c30002017c0d2818b027a389400c869f1f9602a414892371ca505f609a80010186001c6c0413580be0542099c2810c1103ce24e80eb8d52034203fc341028200040318031089611840c39023026604d41cf80f3032603ac1a08063030e0fcc37e8703204601fc0be80b9024a2c74034905d01f6063a0bec24d24ae03ea09ac44b08c20d04031818707e61bf407f870320464de400185570236085c92b83f48267039413b411b81863622076c5f9107101960728fe2809f0194758804f1d9d01968508e9d009e3a9a026c60511e1011e5588bae8007126403280470002000c07691c11e723d4483c8457259a06240d9804d04424a2c153805c81db03b408d86fd0266000c032849900c604d406d8f6d0221046e0238001038251d46ae812d01da360c0018d8900ca36344238d77036618ec38340ed888a05f400180ec809b013400184990236105a0e0c047001106fe88f8e5a800b0ab400241bd83d600120ddc2f90009042e085800482ff05fc002402b805600120dcc37f000903b6076800483670a2400241ab907e0012068c0d1000906a61b78004834b508c002400f801e00120b6c16d000906861728004833b4cfc002417982f200120cdc4c7000906668768004832b0fb40024191a0da001207bc0f70009063e0f88004831b083c002418ba01600120c4cb1f0009061e1cc800482af055c002417da2ce00120bdc91d000905c6a48800482d752540024165a2f600120b0d49f0009046608c800482bf3674002415d838e00120acd01700090556593800482a34154002414d838200120a2c2830009050e8e58004827b1b8c0024137a0ea001209ad001000904c67ab8004816f02dc002406980d20012097c2bb000902c6058800482570b0c0024127857e001202fc05f000902e605c8004816b02d400241259e160012089c1c3000904060e4800480d7132c00240638982001200dc06b0009000e002811300ca18b43188459008e000430684990982030c37d91cb1b16363438286930bbe1a84009810107ce02cc2499441126204942d880631e5a42cc27592db0006006c6c34125800a011c00080c302261bec6c6845900ca1a14a2b8d8309620fec3168d8b0d421c14009810107ce038c6b48c8d006213e424280dc820304040024113800a0194316863108b2011c000849909823ce47a892172396168408987050d264a2c150805d86ea130c02e41218bf21c1a08dc0050932472c0328755098251bc068859d09be47047a890a30c86045c05c811b0b020b0c2d1411b800a3d448e0849900ca1d54a3780d102aa25841448706822f17140a98de0822720b42cf85b0808f116c02340bb81763172088d3650009043e1489303004903fe12a800481f732e46648cd9195249a466840ef821e3b22074c3490e35039e0028399269220e41ef80b881cb001403482471e1503766c2818708e9036e0028431026202e2060cb99173e203c5ce406588ae51d420a8509005e001422b84150a12030437e80db25a60192067c37d019e203c4048815187d033e067880d102631e2067cc3b100a30f2062c3b125ee0eca060c00508ae105428492d328ea0a2406d8707019e030427c80c48183001422b8499237a130420c8015016a3c2c20a8edb0062312c346824704e20c2c06080a2818b001422b8415163e15242a38c4b00021a74062806c81b7001422b8415163e027c2a485470982126420c8015016a3c2c2848edb25a651d462580010e0209d47b48bab1aca01b40d3815321d1033e6258008819305f40c28e28818b00143b48457082a142424c8419002a4b4ca3a80310982069c05a815325b1030628783f725b1011e002804700be126411691cb0a92022a05fc29f01de097205dc2d3101630aa057c005098e03da052c0050aa614f2051c309224102864b58004813f00142a28550813b416c0024095a1be0012047cc2703de2ce2043cbe900ee2a9a008c2e7002101b6547807700f22a2a033c1ad073a2cfc03b8a9480c7124c2358ff30d7d01765d380791855014e00285ed05f101460ac8968809f10fc987404b800a019c0de80b4807312d424683ef204100be0028037026617b4a4f81c70996006c4608039009e00bc000827500964c1c1fa86f9093a1c0c8de80131f5a05fc215819f16b20142025c03900a6012c02e806300da01c470f83051c9901c630d825915c501b67388e2504b204b456e85571515018e220843f1d39012e7168ea31cb6012c757402f800a17b41879279005d0176002821718c209542f3805b8dfa004a029ce751d563a7c75c843b0c362d3c59c81f503f2118c54993871655013e38087050df6015c017403980722b44714403982de0604708402f800a006c4608037026617b401881c7036200e401e8f57203e4ffc2319005005e175c123827306720cfc57d83470a4e17442b18c751dd620e4261837505d500be0028463203e00c4017403d87ea000413a80c30796))) (q (q (ReplayFast.packedGroup 6 0x1f943508a4b056e4b5c0eb9434806b030c6c6803b1b0a00242468c8d1b0600340198031006a362202cc0090076030c6c2848d191a360c0068033006201646c4805b1b1a00d604092c911ce235401a8d7680b701640618d8300760034004805b1ad20bfca0380150271016e06180591b12002401d8d85091a05bc37c8d8b0272185c46788cd12663cb406a805a80b31bec06180590e02362a02cc0c31b1a01646b4870500a5016635080c31b0612c401d8d8500120fe407183b68017002c1bb403b82e200ec061800d1e76360c24d80630012016437c8139118e234c1c78d8701b612bc037830280b3002403180c3001a3cec6c48d83191a00c46c680810d0202fc6bb403b8186003479d8d830e0a1bf43818080801b00340618d5d093e0024713843d00c60fe402c801300d638b40b8870108c21bec7148e2f00ae00ec718848d0d4238ac06d84b10fca159c52582b7115a075c1b8406b801a030c6ae849f1c4e01ac0c68e3080d7002486286811c5e3d0470f4059801a389c00487050dfa38b47188703218a38ba01ac8c902da183421940159b1611d46c288c7119a234c796923f1b0e17b400a81471ad202642b582b50dfa363200ac5ed001210f46c2857b280e044c0b280d3028e139428d93251b1900360068015006a035c0178eb6806b005401a806b00b2002421e8073080e04b4061816900fa024c29f81711b163b2480d82751cf60fd40b98071034611d2049c015001200d421e805900d604b4061807d0d6a126c0d4869f00c615bc00480c3087a05c404982dd0101024e0b88009091e05a424d803320364f7c57a840f0522233c46680a712661f740d186bf20860e0423a407d801200cc2038d8702e23b0480d80df00fa21240a488c91e663b0a035c009087a030c035849b001200cc08581a91ad21a7c29f81712036397457a858f1c9901ae72c81451b0d00d60068eab002a3ab40858e55093615bc068869f001200cc29f81711d623abc2478f330c2e233c46689330fba1afc2b0910e802b003400a8eab02e200540068eab0be6005401a8d83001a3aac24d806b03da06343834035801a0054755849b00c601ac0098cb9006200d437c80ad1d6607dc0548e54806b026c004800d002a3aac757806b0b663ac438380351e6501ae24d800900660fe42fb87050dfa1c0c0a18eaf043e3acc75884391e661a84849848f118e4c8c1488e55021215dc1e38d82802b01ac00980150e0a1bf438180c3010300246c48d8d218a362a035c06b100200542d9800d00c600240618d850bca126c2f980db01021be409c88c71e26447c1d48d688103362407f80811b1901be3258110806b234442b8035005611d2035c015001a05c40618d848047373494f80b8802b002421e800d093e005433585b301ae01cc031817108c21c1437d81430026036c75e812d0fca2acc08c85550282316c1a0833b068a30b407a8c1917623e4c5f54015893e003400a8eb9025a406c73a8847031a3af200ac009080e01cc21e85f3203609d400a80230dfa1be400983f500d63ccc0778e7b0bca186c5db406b801239e47958ec88047005480d8009087a05140118e791d96396c79580a902963b22011c009004639343408e5e80470164004843d006604b488f88771096235c03e92c904b239f200ac8c71e26234c00a8145037e4b2488f8e5e802b231c789849f203617cc03180090062008c00a911f199205d472d4023887a01644688093006604b403e40158be6127c031803104b237d488f81751c99003600484f30b06035c0178015087a3ab42208eaf0e0a004c3808eb105b2240c43188ff0302025c00686fb1d6500562c180d7005e0024279803321ae234404980151d5a030c096818100b2361c03e802302ee11bc2c180d7005e00540c08009091a13cc09681d521ae23440618d870066024c756805900fa008c40d873f02ee15a446687dd012e031c06588c711a646bc2138cc3197e148447b890b0c9a194c76086fb1d89008e24f8583005e01cc01d8461203603f200ad1550013000c004400b822601ac04e8285017100260be806f1d4a005474e8ea7004600040048d8100160624751400b801605c474f40098012008e00580231d3d01be00a8e9d00163a7c24d806300de3a842f987011d461c0c37c80ff0026036c17b8ea680df002c29f8e9e802b002c9198e9e8017005400581611d39002e00a80d900de044c72980990ad605f475382b51d4a127400585c501d5002e06c801500de044c72980990ad605f475382b51d4a127478981af2482002c469814308721c047a18ea280df018c05c812b002a17b4098800107f603644698ea7259212c475187010e0a3a9400981bb0d42038c72940159d4204346c08cb5006201bc00a8041031501be0868d81093e159c06c946b02f6457474e8e53013207b40b58ea5056a3a9a00ac001021a360424f8015002639840374015800200540868d81093e036446f80e1031a3a9a00ac10d1b02127c03181af036a028405a8e53002a45748158f0d1c4a065c148847500de004c1ba87af026a406c7384135821a360416d8353092607b4752406f9d3a1c1437e8ea3203601bc753410d801204c40d78185092a036446f8cb50062062c0228e71021a004c07081351d4d043638287030dfa3a8c752810d1d4d036606c8013027a1c0c752413d81b2) (ReplayFast.packedGroup 6 0x22408c87e3006220045ca8bd100f2009c02f800f02be00ec01a802115f22f6c4048f4d09a60a040208fad166a3e845eb869d170e2f2a010c08100c62f4403c8027016a017c3f180310006200400d8623047a094c5e58bd90cee15545ea8143100a127411983110c922ab41b1802117ad0226002804e803b036c031801d0fea0cbc37785cf0171021e0c8801f02a1020e0a8801f0331020600285f30936019203fc0350a4501f6027804d0e0d01cea0f80a30002013c01a939080e3061c1f9406f8062018c0af93050169001e0c3800680db3e343838103051501a6034812f02490166072805880d70114007406780c6009c02f8045006a016c05a4065808a050a024c0d101e61b9c383403f806a012401f800e80bf018c01380b680bb009c01d80b5016e016e00785d700010156039805480b301cc13b405780e609c2008c07304e900060088000801f003c000400d801a0002027c091000101361378000809309b4000404781060002022c4630001010e09d8000808304fc000403f88ca000201ec041000100ee0218000806b0114000402780be000200ec0350a29006e3b280e8802b1b3c026401180be022a007c05f0119003602f8088800f0cfc1f94005800a067400780050356112c91980af000e127c940870b1cc20484346864907e20172003c005015e06ac04a82530062006c031815f023e03dc297831f001a0d5c013865b000e444c1d38010800f001c0029233001e005401f801d0522002401d8ebb1cea361471486a10c3a03244ad403b800a0584278803c804f00540078706802b00140d58095003a09ec00680af001e094c018801b00c6057c08f80f70a5e0c7c2258007014201cc00484071cc21c141f4847b1e6e46a402a80150052053c04793df05c639ea00ec005035602bc00683570896018c013870500c600140d5844b015e00341ab8027023e00c4083800f24660584003801d007600fc01e8ebb1cea0a5c6c2403d8026001c00280a1035e0024246803d1c5639dc761812d09e6084a01fc0c31b1900f600980090072030c059403b800a48cc019c0c909f1009e935841c803b001405081611b9a02bc08f81ab001a00c4083800f012a094c00d806302be03dc297831f089648cc0038783003a027c052801300e6002420383e7004e00fc5f58be10fca13cc718402780e601e403b8aa915362a94100880b153d007600280950356094c018801b00c6057c08f80f70a5e0c7c3c180a102c23734009800d015e003c2259233000e01cc38591b30d1a00741d183e7004e01e45ca8b99101a2e82013c009080e00fc2f08be2803b2bdc0608075068201e4550400d801e001404a81ab04a600c400d806302be047c07b852f063e48cc0b0800701420094157800d0e0a0c9c013400d801e001c01282af003a11f40029233001a06ac2258095014201cc0318009080e49ac3f7828d0e4a0d8401e402780261c1c6e683f10f062bda00ec005089648cc3858e61014a19242618086801f00140d5809501ee14bc225923302c2001c050807300c6127438080f3001e1c2c13a926b0fde03c40528117083a01b4151800d81ba060c23a4007800a02540508007093a1c040d586f1015e2e6c0ad9242800f001c002801b00c6057c04a9145025e00c4050844d02aa4c140918625023e058491987050a521e0c0098dcd02f2192400683f1019d00360029233000e1c140188095003604bc050844d02aa048c312811f0a5205e4324806302be4c143c1901b013e029400683c3015d001e002819d000d005600484410235001e0028161000a03dc0cd80050142025409781ab0cc61c948c586f1089648cc101901b003601cc0048407045e48e40558103073a40ec003800d014a404c41c8706801b001422592330ac6019c2fc84c2800f001404a80a1023e01cc018806501d201b2002c005000e005424f800d28d611d48ae803b0012406c02b801d1cb63b2c75c8e79013215ac25880bd03da3b2200ec073000a005424f800d203609d400380ff00923c34a35803b00c60024203803103da055c07d83f5221a01640908147003a057479282650e5e144c3bc802700661d4c0238101024e02e2023d113057900ce031803101ce0bb43ad4027830e06dc5ae875a803b00ec00a849f001a51ac8ae8063000a406c0f68009080e001c0248f0d052201cc02c8121028e050c0238f4702ce00cc00e805b00d601bc07680e7004e01fc5ae9183020a02e427582b122a6013c76186a11d8901be031800d002a127c8ae801d00e600ec003800503da016400480491e1a0a4402b8275008e03fca35803302660a043ef87190ea60b54082869f02522bd410a80ef1d9e178c0e9406b80c606f4359879b01a1016e2a585570ee1007600e80cd032901660048407033d015e0028007002a00340248f0d052200247578eb327b207b47584047800a002421e84411d5d00160038015001a01247868291093e3d1c0b3946b08ea457401d800907f21c14380846100260fc402b84c30c92050c00285df008e10f47558eb11d663954350846901c5011e2ef84610176155434c8046806b03e40bf4007800e005601a86f900b600d4061803b0012360c02c800d027200ac00a405b8df600d6061803b1b0a00246c180591b0e159c257848d087a018c1fc8d8d006a1c143808461002602cc0118d8b0bc2)) (q (ReplayFast.packedGroup 6 0xc409b40038102000c28c400d80c602d2005c081008a017c001805927220d1c036856303560452004c0810062000c2fc804500ce1c4c3908519010900060098017052201d40028001007600840408017002a009400081a7005e018c003800900ae02d2004c1271002005c148808700c601a400480150162028ca0f807100de0ed431182fb0eb21c1c230855e800f001402f400180d2005c1488087001200540318801000200940ac83570372049c01180c50326002c1468489000e4cbc05a4007802e0054000802506ae0a440348159024e200404380630372008c00480c50326002c00180b1029e001c014805500d5002e00b80150012018c400801f003202d4003800b00e20d04006400b802e002400a810f0c46003a003c04b000e043c19c8bf50e260bea000c06300ae02d40af8009002e0a4424e86a90e021b5c0058801003a03cc031804b00d2005400180f102a60a3487b80c500321d241f8800f019e004478f84d50001005600a802d0056005c148800900c620040438203004e08d400380cf09a6001401f92fd0e0d00b601880328057005400b8291005a00ac4008203004e00c400780338eca0014033400f8012033c26a8005001d00b60158801002e0a441018027010e00240318fb5019e1a4c383924301e6015c05a80290b8a0472015c0631002005400380631002005c148902d066e01c2013c087003a450493a4015800a00d2004c0810012080c00b82910062000c031880100ae001405a803f006a01fc0148015023a017401b40158102080c921828d0c92019400a81a08013005c1488075005a01ec040802d002e0a4404387a300c6009c00d80b5035e00240158033036200ec00b85e7007200f414b8e1f2746393201ec081005e3b0a01dc063004e057c05a804500be127438091bd00e500ce04080170522021c016801b1002018c0228027016a06bc004802b00be1e8c01880530066179c01c8e77198a16dc14b805b06ae3b0c00c91c28073005c2b380391c6239f420282971d961c04767402d802e0a4404380810f46018c00480051b1a3614013801b0bce02d40198d5d035e00e49d18d87005a35a2015c08100c23af200ec0630039005e00b8021800a006e022803a802f00840188063100200f400b8043000a009c02f8045016a057c015804f0036019c01f80350eca003c00080cf043a011c2698048803702044008063004200f41508005008a013c021802b004e02d402f801700620a8c034815104fa09ec13f804d0eca188c00d83af00b2069c1a3814c809b20040318045009e0134067404f80e2001c1a0804e809b0204031802702be02d40228003100201ac003870709a60134124806f008e157c1c581df2116054c1d74047804e011c028941e80d7018c01380b5008a017c01880031002013c020871b27d61c1a015c2a100c6022a00bc081005e0204400800300561274276806508f6018c01e8021072a0eac0188005004e017c02280b502be016c00b8163032a507c091804f0112157a015c80100c600f401082a100621b54032800500be011403c804b005601f201ec081004220047ca803d1002018c02180231a2e020a01ec0430102008401e880107e20e740d6806b01120dd4224406b80c60014013815f008a017c0188003001e013c01a811900820abc59a81370e0201a40d5871f0eca33241e69208807b20041f8802100c601ac06784d5000a009c01e80b502be0004815941f02a601da035c089000a00f4035408b81b6008c24e802a80f3020436a829b04fe0b5203bc05f09a609fc068406581021c4c38e87d6801b00140064043810200ba010c063100200140108071000e0d0402c40218102018c02b8801004200140928045007600bc3778022804300840218b0103de2f7a02ec03100c617b40328045200a0172021c005008a01dc01dc0430076000203bc081100201d4002806300ae02d40d681a70096054c03c80770e261c7407987d680ef0014400802100ee2ffc0228057024a00c426980d10d9a1b9c03ec137008201f203cc03115ee4c0c3b280670c4501de0fc8bde80eb3c34002803c80430084031880100e20d04003800500b301140274057800a009a010c801004201e40448af900ae202c03a8be70116023402c8077068a2a92046c0810116134c0018f7d0112300c5f3803100c6009c02f80b50092171404685d70ed233243378c06811b009c072805f0092122403180b50002006401a8273061203c4146408b8102134c0018f7d0112300c5f380630e020b445f784090011015e0408021000620040448af91efa01e407287e300c62f445ed880917ae3d3433c84d301161c0419382d10b620d8c5e9875308122f2c4a4919f041625544a788dd113e110c1668057068a2a7a045c4d30bda0014040803100c6009c02f80b502be01240398153014e2bc4664805d1ac9022607280310eca1a641a3805900ce09ca03cc8010d36135403a8bd5101220145ed8f6717b901d6403880d10162ff477d8bfa8043008426a8079011220345cc80751545022603c8a9f172a01d603a804480f301e45ea88090aae2f6a03cc80d1016155c5fd4021804220344038089100201e42a783490aaa2ff45f18bed1f661a3c004840917ed01e6040880b101a018c4008be715f22fec2698009050215247d68bef0812300a010c08100c6) (q (ReplayFast.packedGroup 2 0x40028040800300040028017001a006c00c80130042002a000c021000a0024000401b8dfa000200cc7050001004e2fc80008023004c008400d8022044c006401180021c140088005000e0034022801b008601ca00bc7030001005600280448023015c008400d80ae0032009c06300950046031815e801f) (ReplayFast.packedGroup 1 0x240038003000a0002004c7210001001e3898000800b004c00a80848003001c0088001001d000e01080028003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31512 : (runProg 6 (evenMask 217) (s31512,get4 s31512 0) p31512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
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
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h24 h80 h85 h88 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s31512 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3264,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z859 65),Z4412,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5494,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2511,Z7163,Z2511,Z2511⟩⟩,⟨⟨Z176,Z3475,Z176,Z176⟩,⟨(R u85 Z1073 85),Z4708,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1895 101),(R (R Z5984 u24 24) u88 88),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2670 u56 56),Z7512,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z507,Z3743,Z507,Z507⟩,⟨(R u27 Z1377 27),Z5101,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2145 108),Z6738,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u120 (R u104 Z2897 104) 120)⟩,⟨⟨(R u16 Z684 16),Z4072,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1518,Z5266,Z1518,Z1518⟩,⟨Z2325,(R (R Z6972 u24 24) u88 88),Z2325,Z2325⟩,(R u108 Z3097 108)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u120 Z3295 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z914,Z4488,Z914,Z914⟩,⟨Z1773,Z5671,Z1773,Z1773⟩,⟨Z2565,Z7205,Z2565,Z2565⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3566,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u85 Z1129 85),Z4956,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1936 101),Z6196,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u37 Z2703 37),(R (R Z7647 u24 24) u88 88),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z555 91),Z3784,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1394,Z5136,Z1394,Z1394⟩,⟨(R Z2193 u44 44),(R (R Z6794 u24 24) u88 88),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z2937 121)⟩,⟨⟨Z716,Z4144,Z716,Z716⟩,⟨Z1541,Z5326,Z1541,Z1541⟩,⟨Z2368,Z7027,Z2368,Z2368⟩,Z3155⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3337,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z945 27),Z4564,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1834,Z5759,Z1834,Z1834⟩,⟨Z2589,Z7254,Z2589,Z2589⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3613,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u85 Z1189 85),Z5059,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R Z6474 u24 24) u88 88),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R Z2775 u56 56),(R (R Z7678 u24 24) u88 88),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R Z612 u80 80),Z3825,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1426 91),Z5156,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2258 108),Z6839,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u57 Z2954 57)⟩,⟨⟨Z764,Z4232,Z764,Z764⟩,⟨(R u27 Z1564 27),Z5403,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2406,Z7084,Z2406,Z2406⟩,Z3194⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3413,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1014 u24 24),Z4628,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u108 (R u104 Z1861 104) 108),Z5805,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨Z2641,(R (R Z7342 u24 24) u88 88),Z2641,Z2641⟩⟩,⟨⟨Z480,Z3663,Z480,Z480⟩,⟨Z1330,Z5081,Z1330,Z1330⟩,⟨(R u121 Z2100 121),Z6495,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2829 u56 56),Z7738,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z668 u69 69),Z3874,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1496,Z5184,Z1496,Z1496⟩,⟨(R u108 Z2274 108),Z6907,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u16 Z784 16),Z4312,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1606,Z5464,Z1606,Z1606⟩,⟨Z2438,(R (R Z7117 u24 24) u88 88),Z2438,Z2438⟩,Z3210⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3270,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4428,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1726,Z5506,Z1726,Z1726⟩,⟨(R u121 Z2529 121),Z7169,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z188 u72 72),Z3496,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4904,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1901 101),Z6040,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2678 120),Z7558,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z511,Z3749,Z511,Z511⟩,⟨(R u91 Z1381 91),Z5107,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2154 108),Z6750,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 Z2916 57)⟩,⟨⟨Z688,Z4088,Z688,Z688⟩,⟨Z1528,Z5276,Z1528,Z1528⟩,⟨Z2342,(R (R Z6978 u24 24) u88 88),Z2342,Z2342⟩,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z3301 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z924,Z4512,Z924,Z924⟩,⟨Z1791,Z5712,Z1791,Z1791⟩,⟨Z2574,(R (R Z7232 u24 24) u88 88),Z2574,Z2574⟩⟩,⟨⟨(R Z298 u69 69),Z3572,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1139,Z4965,Z1139,Z1139⟩,⟨(R u101 Z1940 101),(R (R Z6356 u24 24) u88 88),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7651 u24 24) u88 88),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z565,Z3799,Z565,Z565⟩,⟨(R u27 Z1398 27),Z5141,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2198 108),(R (R Z6819 u24 24) u88 88),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z720 u80 80),Z4164,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1545,Z5376,Z1545,Z1545⟩,⟨Z2377,Z7031,Z2377,Z2377⟩,Z3169⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3352,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z970 91),Z4584,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1848,Z5773,Z1848,Z1848⟩,⟨Z2593,Z7283,Z2593,Z2593⟩⟩,⟨⟨(R u1 Z411 1),Z3633,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1199 u88 88),Z5065,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z1998 101),(R (R Z6480 u24 24) u88 88),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2779 u56 56),(R (R Z7682 u24 24) u88 88),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z640,Z3841,Z640,Z640⟩,⟨(R u91 Z1430 91),Z5163,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2262 108),Z6872,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u121 Z2974 121)⟩,⟨⟨Z770,Z4256,Z770,Z770⟩,⟨(R u27 Z1571 27),Z5417,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2415,Z7090,Z2415,Z2415⟩,Z3198⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3420,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1029,Z4648,Z1029,Z1029⟩,⟨(R u37 Z1873 37),Z5846,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2646,Z7358,Z2646,Z2646⟩⟩,⟨⟨Z485,Z3706,Z485,Z485⟩,⟨Z1347,Z5086,Z1347,Z1347⟩,⟨Z2112,Z6714,Z2112,Z2112⟩,⟨(R u120 Z2837 120),Z7763,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u16 Z672 16),Z3880,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1503,Z5192,Z1503,Z1503⟩,⟨(R u37 Z2284 37),(R (R Z6920 u24 24) u88 88),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4344,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1645,Z5471,Z1645,Z1645⟩,⟨(R u108 Z2462 108),Z7126,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3221⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3277,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z898,Z4448,Z898,Z898⟩,⟨Z1737,Z5550,Z1737,Z1737⟩,⟨Z2547,(R (R Z7176 u24 24) u88 88),Z2547,Z2547⟩⟩,⟨⟨(R Z192 u72 72),Z3514,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1095,Z4914,Z1095,Z1095⟩,⟨(R u37 Z1912 37),Z6078,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u120 Z2685 120),(R (R Z7637 u24 24) u88 88),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R u27 Z532 27),Z3755,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u91 Z1385 91),Z5113,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2158 108),Z6755,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u57 Z2929 57)⟩,⟨⟨Z702,Z4104,Z702,Z702⟩,⟨Z1533,Z5297,Z1533,Z1533⟩,⟨Z2350,Z6982,Z2350,Z2350⟩,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 Z3307 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z930,Z4528,Z930,Z930⟩,⟨Z1812,Z5733,Z1812,Z1812⟩,⟨Z2581,(R (R Z7236 u24 24) u88 88),Z2581,Z2581⟩⟩,⟨⟨Z343,Z3578,Z343,Z343⟩,⟨Z1148,Z5019,Z1148,Z1148⟩,⟨(R u37 Z1970 37),(R (R Z6452 u24 24) u88 88),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7657 u24 24) u88 88),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z589 u44 44),Z3814,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1402 27),Z5147,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2222,(R (R Z6825 u24 24) u88 88),Z2222,Z2222⟩,Z2946⟩,⟨⟨(R u16 Z725 16),Z4188,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1550,Z5381,Z1550,Z1550⟩,⟨Z2381,Z7048,Z2381,Z2381⟩,Z3177⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3375,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z979 91),Z4592,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u108 Z1852 108),Z5778,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2600,(R (R Z7332 u24 24) u88 88),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z441 65),Z3641,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5070,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u120 (R u104 Z2049 104) 120),(R (R Z6484 u24 24) u88 88),(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R u120 Z2790 120),(R (R Z7686 u24 24) u88 88),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z647,Z3860,Z647,Z647⟩,⟨Z1470,Z5173,Z1470,Z1470⟩,⟨(R u108 Z2266 108),Z6881,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z774 u80 80),Z4276,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1585 91),Z5454,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2427,(R (R Z7107 u24 24) u88 88),Z2427,Z2427⟩,Z3202⟩⟩,⟨⟨⟨Z139,Z3437,Z139,Z139⟩,⟨(R Z1036 u88 88),Z4668,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1880 37),Z5854,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2651,(R (R Z7502 u24 24) u88 88),Z2651,Z2651⟩⟩,⟨⟨Z495,Z3713,Z495,Z495⟩,⟨Z1352,Z5091,Z1352,Z1352⟩,⟨Z2134,Z6725,Z2134,Z2134⟩,⟨Z2845,Z7846,Z2845,Z2845⟩⟩,⟨⟨Z676,Z3885,Z676,Z676⟩,⟨Z1507,Z5221,Z1507,Z1507⟩,⟨(R u101 Z2307 101),Z6927,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3074⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4364,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5479,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u104 Z2469 104),Z7139,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3288 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z908,Z4468,Z908,Z908⟩,⟨Z1761,Z5616,Z1761,Z1761⟩,⟨Z2554,Z7183,Z2554,Z2554⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3539,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1115,Z4935,Z1115,Z1115⟩,⟨(R u104 (R u101 Z1932 101) 104),(R (R Z6124 u24 24) u88 88),(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨(R u120 Z2691 120),(R (R Z7641 u24 24) u88 88),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3774,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1390 91),Z5131,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2168,Z6761,Z2168,Z2168⟩,(R u121 Z2933 121)⟩,⟨⟨Z706,Z4124,Z706,Z706⟩,⟨Z1537,Z5320,Z1537,Z1537⟩,⟨Z2354,Z6998,Z2354,Z2354⟩,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3313,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z934,Z4548,Z934,Z934⟩,⟨Z1818,Z5741,Z1818,Z1818⟩,⟨Z2585,Z7244,Z2585,Z2585⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3593,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R (R Z1170 u21 21) u24 24),Z5040,(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,⟨(R u37 Z1974 37),(R (R Z6460 u24 24) u88 88),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2762,(R (R Z7674 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨Z605,Z3820,Z605,Z605⟩,⟨(R u91 Z1422 91),Z5151,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2254 108),Z6830,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u16 Z733 16),Z4216,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u27 Z1554 27),Z5398,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2392,Z7057,Z2392,Z2392⟩,Z3187⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3382,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1005,Z4612,Z1005,Z1005⟩,⟨(R u104 Z1856 104),Z5786,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2619,(R (R Z7338 u24 24) u88 88),Z2619,Z2619⟩⟩,⟨⟨Z471,Z3649,Z471,Z471⟩,⟨Z1319,Z5074,Z1319,Z1319⟩,⟨(R u57 Z2067 57),(R (R Z6488 u24 24) u88 88),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2806,Z7693,Z2806,Z2806⟩⟩,⟨⟨Z657,Z3864,Z657,Z657⟩,⟨(R u85 Z1482 85),Z5178,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u108 Z2270 108),(R (R Z6889 u24 24) u88 88),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u16 Z780 16),Z4292,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u91 Z1592 91),Z5459,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2432,(R (R Z7113 u24 24) u88 88),Z2432,Z2432⟩,Z3206⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3446,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1041 u88 88),Z4688,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u101 Z1890 101),Z5872,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2661,(R (R Z7508 u24 24) u88 88),Z2661,Z2661⟩⟩,⟨⟨Z499,Z3719,Z499,Z499⟩,⟨Z1356,Z5096,Z1356,Z1356⟩,⟨(R Z2140 u44 44),Z6730,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u120 (R u104 Z2888 104) 120)⟩,⟨⟨Z680,Z4056,Z680,Z680⟩,⟨Z1511,Z5259,Z1511,Z1511⟩,⟨(R u101 Z2316 101),Z6949,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u108 Z3090 108)⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4384,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5489,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u108 (R u104 Z2478 104) 108),Z7144,(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3265,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4416,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5496,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2516 121),Z7164,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z181,Z3488,Z181,Z181⟩,⟨(R u85 Z1077 85),Z4724,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1896 101),Z5993,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2673 u56 56),Z7522,(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z508,Z3745,Z508,Z508⟩,⟨(R u91 Z1378 91),Z5103,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2147 108),Z6739,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u120 (R u104 Z2899 104) 120)⟩,⟨⟨(R u16 Z685 16),Z4076,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1520,Z5267,Z1520,Z1520⟩,⟨Z2329,(R (R Z6973 u24 24) u88 88),Z2329,Z2329⟩,(R u108 Z3098 108)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3297,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z918,Z4492,Z918,Z918⟩,⟨Z1786,Z5691,Z1786,Z1786⟩,⟨Z2570,(R (R Z7227 u24 24) u88 88),Z2570,Z2570⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3568,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u85 Z1130 85),Z4959,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1937 101),(R (R Z6246 u24 24) u88 88),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u101 Z2729 101),(R (R Z7648 u24 24) u88 88),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3786,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1395 27),Z5137,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2194 u44 44),Z6796,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z2938 121)⟩,⟨⟨Z717,Z4148,Z717,Z717⟩,⟨Z1542,Z5361,Z1542,Z1542⟩,⟨Z2371,Z7028,Z2371,Z2371⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3339,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u27 Z954 27),Z4568,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5760,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2590,Z7261,Z2590,Z2590⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3619,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨(R u85 Z1190 85),Z5062,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1995 101),(R (R Z6475 u24 24) u88 88),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2776 u56 56),(R (R Z7679 u24 24) u88 88),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z618,Z3830,Z618,Z618⟩,⟨(R u91 Z1427 91),Z5158,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2259 108),Z6846,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u57 Z2955 57)⟩,⟨⟨Z765,Z4244,Z765,Z765⟩,⟨(R u27 Z1565 27),Z5405,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2411,Z7085,Z2411,Z2411⟩,Z3195⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3415,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1015 u24 24),Z4632,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5829,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z2642,Z7343,Z2642,Z2642⟩⟩,⟨⟨Z481,Z3666,Z481,Z481⟩,⟨Z1331,Z5082,Z1331,Z1331⟩,⟨(R u121 Z2102 121),Z6554,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2830 u56 56),Z7755,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z669 u69 69),Z3875,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1500,Z5185,Z1500,Z1500⟩,⟨(R u108 Z2275 108),Z6911,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4316,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u16 Z1622 16),Z5466,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u16 Z2439 16),Z7118,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3271,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z883,Z4432,Z883,Z883⟩,⟨Z1733,Z5507,Z1733,Z1733⟩,⟨Z2537,Z7170,Z2537,Z2537⟩⟩,⟨⟨(R Z189 u72 72),Z3508,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4905,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6054 u24 24) u88 88),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u120 Z2679 120),Z7565,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3750,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1382 91),Z5108,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2155 108),(R (R Z6752 u24 24) u88 88),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 Z2917 57)⟩,⟨⟨Z689,Z4092,Z689,Z689⟩,⟨Z1529,Z5278,Z1529,Z1529⟩,⟨Z2345,(R (R Z6979 u24 24) u88 88),Z2345,Z2345⟩,(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z35,Z3303,Z35,Z35⟩,⟨Z926,Z4516,Z926,Z926⟩,⟨Z1800,Z5715,Z1800,Z1800⟩,⟨Z2577,(R (R Z7233 u24 24) u88 88),Z2577,Z2577⟩⟩,⟨⟨Z300,Z3574,Z300,Z300⟩,⟨Z1140,Z5005,Z1140,Z1140⟩,⟨(R u101 Z1941 101),Z6362,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u101 Z2738 101),(R (R Z7654 u24 24) u88 88),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u16 Z566 16),Z3810,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u27 Z1399 27),Z5142,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2201 108),(R (R Z6820 u24 24) u88 88),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z721 u80 80),Z4168,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1546,Z5377,Z1546,Z1546⟩,⟨Z2378,Z7037,Z2378,Z2378⟩,Z3172⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3353,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z971 91),Z4585,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5774,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2594,Z7287,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z415 1),Z3635,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5066,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z1999 101),(R (R Z6481 u24 24) u88 88),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 Z2780 120),(R (R Z7683 u24 24) u88 88),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z642,Z3854,Z642,Z642⟩,⟨Z1446,Z5165,Z1446,Z1446⟩,⟨(R u108 Z2263 108),Z6874,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z771 u80 80),Z4260,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1572 27),Z5432,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2418,Z7091,Z2418,Z2418⟩,Z3199⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3425,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1030,Z4652,Z1030,Z1030⟩,⟨(R u37 Z1875 37),Z5850,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2647,Z7366,Z2647,Z2647⟩⟩,⟨⟨Z486,Z3707,Z486,Z486⟩,⟨Z1348,Z5087,Z1348,Z1348⟩,⟨Z2117,Z6715,Z2117,Z2117⟩,⟨(R u120 Z2839 120),Z7787,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u16 Z673 16),Z3881,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1504,Z5212,Z1504,Z1504⟩,⟨(R u37 Z2285 37),Z6921,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u16 Z789 16),Z4348,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5472,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u104 Z2463 104),Z7133,(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3225⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3280,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z901,Z4452,Z901,Z901⟩,⟨Z1758,Z5591,Z1758,Z1758⟩,⟨Z2548,Z7177,Z2548,Z2548⟩⟩,⟨⟨(R Z193 u72 72),Z3515,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1112,Z4915,Z1112,Z1112⟩,⟨(R u37 Z1913 37),Z6098,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u120 Z2686 120),(R (R Z7638 u24 24) u88 88),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z534,Z3756,Z534,Z534⟩,⟨(R u91 Z1387 91),Z5114,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2159 108),Z6758,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 Z2930 121)⟩,⟨⟨Z703,Z4112,Z703,Z703⟩,⟨Z1534,Z5301,Z1534,Z1534⟩,⟨Z2351,Z6986,Z2351,Z2351⟩,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u120 Z3308 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z931,Z4532,Z931,Z931⟩,⟨Z1813,Z5735,Z1813,Z1813⟩,⟨Z2582,(R (R Z7237 u24 24) u88 88),Z2582,Z2582⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3579,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1167,Z5020,Z1167,Z1167⟩,⟨(R u37 Z1971 37),(R (R Z6454 u24 24) u88 88),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7658 u24 24) u88 88),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z593,Z3816,Z593,Z593⟩,⟨(R u27 Z1403 27),Z5148,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2250 108),(R (R Z6826 u24 24) u88 88),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u16 Z726 16),Z4192,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1551,Z5383,Z1551,Z1551⟩,⟨Z2382,Z7049,Z2382,Z2382⟩,Z3178⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3376,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z980 91),Z4596,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u108 Z1853 108),Z5780,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2606,(R (R Z7333 u24 24) u88 88),Z2606,Z2606⟩⟩,⟨⟨(R u65 Z450 65),Z3642,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5071,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u120 (R u104 Z2051 104) 120),(R (R Z6485 u24 24) u88 88),(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u120 Z2792 120),(R (R Z7687 u24 24) u88 88),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z648,Z3861,Z648,Z648⟩,⟨(R Z1473 u21 21),Z5175,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u108 Z2267 108),Z6882,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z775 u80 80),Z4280,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1586 91),Z5455,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2429,(R (R Z7108 u24 24) u88 88),Z2429,Z2429⟩,Z3203⟩⟩,⟨⟨⟨Z141,Z3441,Z141,Z141⟩,⟨(R Z1037 u88 88),Z4672,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1885 37),Z5860,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2655,(R (R Z7503 u24 24) u88 88),Z2655,Z2655⟩⟩,⟨⟨Z496,Z3715,Z496,Z496⟩,⟨Z1353,Z5092,Z1353,Z1353⟩,⟨Z2135,Z6727,Z2135,Z2135⟩,Z2850⟩,⟨⟨Z677,Z3887,Z677,Z677⟩,⟨Z1508,Z5236,Z1508,Z1508⟩,⟨(R u101 Z2310 101),Z6929,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3075 u44 44)⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4368,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5481,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u108 (R u104 Z2472 104) 108),Z7140,(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3291,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z909,Z4472,Z909,Z909⟩,⟨Z1762,Z5636,Z1762,Z1762⟩,⟨Z2557,Z7185,Z2557,Z2557⟩⟩,⟨⟨Z247,Z3540,Z247,Z247⟩,⟨(R u85 Z1126 85),Z4937,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z6172,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u120 Z2692 120),(R (R Z7642 u24 24) u88 88),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3776,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1391 91),Z5132,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2170,(R (R Z6767 u24 24) u88 88),Z2170,Z2170⟩,(R u121 Z2934 121)⟩,⟨⟨Z707,Z4128,Z707,Z707⟩,⟨Z1538,Z5321,Z1538,Z1538⟩,⟨Z2355,Z7022,Z2355,Z2355⟩,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3317,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z935,Z4552,Z935,Z935⟩,⟨Z1821,Z5750,Z1821,Z1821⟩,⟨Z2586,Z7248,Z2586,Z2586⟩⟩,⟨⟨(R Z352 u69 69),Z3594,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1186 85),Z5041,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R Z6470 u24 24) u88 88),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2770,(R (R Z7675 u24 24) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u108 Z606 108),Z3822,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1423 91),Z5152,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2255 108),Z6833,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u57 Z2951 57)⟩,⟨⟨Z739,Z4220,Z739,Z739⟩,⟨(R u27 Z1558 27),Z5400,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2394,Z7063,Z2394,Z2394⟩,Z3188⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3386,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1011 u24 24),Z4616,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u104 Z1857 104),Z5787,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2623,(R (R Z7339 u24 24) u88 88),Z2623,Z2623⟩⟩,⟨⟨Z472,Z3651,Z472,Z472⟩,⟨Z1324,Z5076,Z1324,Z1324⟩,⟨Z2086,(R (R Z6490 u24 24) u88 88),Z2086,Z2086⟩,⟨Z2821,Z7696,Z2821,Z2821⟩⟩,⟨⟨Z660,Z3866,Z660,Z660⟩,⟨Z1483,Z5180,Z1483,Z1483⟩,⟨(R u108 Z2271 108),Z6901,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z2998⟩,⟨⟨(R u16 Z781 16),Z4296,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u91 Z1596 91),Z5461,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2433,(R (R Z7114 u24 24) u88 88),Z2433,Z2433⟩,Z3207⟩⟩,⟨⟨⟨Z161,Z3447,Z161,Z161⟩,⟨(R u85 Z1069 85),Z4692,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 Z1891 101),Z5954,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2662,(R (R Z7509 u24 24) u88 88),Z2662,Z2662⟩⟩,⟨⟨Z501,Z3722,Z501,Z501⟩,⟨Z1357,Z5097,Z1357,Z1357⟩,⟨(R Z2141 u44 44),Z6732,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u120 (R u104 Z2891 104) 120)⟩,⟨⟨Z681,Z4060,Z681,Z681⟩,⟨Z1512,Z5261,Z1512,Z1512⟩,⟨(R u101 Z2317 101),Z6955,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u108 Z3092 108)⟩,⟨⟨(R u16 Z800 16),Z4388,(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5491,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u57 Z2490 57),Z7158,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3267,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z866 65),Z4420,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5497,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2519 121),Z7166,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z182,Z3493,Z182,Z182⟩,⟨(R u85 Z1083 85),Z4728,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 Z1898 101),Z6036,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2674 120),Z7525,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨Z509,Z3746,Z509,Z509⟩,⟨(R u91 Z1379 91),Z5105,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2150,Z6745,Z2150,Z2150⟩,(R u120 (R u104 Z2902 104) 120)⟩,⟨⟨(R u16 Z686 16),Z4080,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1526,Z5272,Z1526,Z1526⟩,⟨Z2335,(R (R Z6976 u24 24) u88 88),Z2335,Z2335⟩,Z3100⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z3298 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z920,Z4504,Z920,Z920⟩,⟨Z1787,Z5696,Z1787,Z1787⟩,⟨Z2571,(R (R Z7228 u24 24) u88 88),Z2571,Z2571⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3569,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u85 Z1131 85),Z4963,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1938 101),(R (R Z6248 u24 24) u88 88),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u101 Z2732 101),(R (R Z7649 u24 24) u88 88),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3789,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1396 27),Z5138,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2195 u44 44),Z6797,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z718 u80 80),Z4152,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1543,Z5366,Z1543,Z1543⟩,⟨Z2374,Z7029,Z2374,Z2374⟩,Z3160⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3341,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z964 91),Z4572,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u104 Z1845 104),Z5767,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2591,Z7278,Z2591,Z2591⟩⟩,⟨⟨Z406,Z3620,Z406,Z406⟩,⟨Z1193,Z5063,Z1193,Z1193⟩,⟨(R u101 Z1996 101),(R (R Z6476 u24 24) u88 88),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2777 u56 56),(R (R Z7680 u24 24) u88 88),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z621,Z3833,Z621,Z621⟩,⟨(R u91 Z1428 91),Z5159,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2260 108),Z6851,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u57 Z2956 57)⟩,⟨⟨Z766,Z4248,Z766,Z766⟩,⟨(R u27 Z1566 27),Z5409,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2412,Z7086,Z2412,Z2412⟩,Z3196⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3417,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1018,Z4640,Z1018,Z1018⟩,⟨(R u104 Z1863 104),Z5840,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2644,Z7347,Z2644,Z2644⟩⟩,⟨⟨Z482,Z3668,Z482,Z482⟩,⟨Z1344,Z5083,Z1344,Z1344⟩,⟨(R u121 Z2106 121),Z6556,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2834 120),Z7756,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R Z670 u69 69),Z3876,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1501,Z5190,Z1501,Z1501⟩,⟨Z2276,Z6913,Z2276,Z2276⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4320,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R Z1628 u24 24),Z5468,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u16 Z2445 16),Z7119,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3219⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3274,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z894,Z4436,Z894,Z894⟩,⟨Z1734,Z5508,Z1734,Z1734⟩,⟨Z2541,Z7171,Z2541,Z2541⟩⟩,⟨⟨(R Z190 u72 72),Z3509,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4910,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1910 37),(R (R Z6056 u24 24) u88 88),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u120 Z2680 120),(R (R Z7633 u24 24) u88 88),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3752,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1383 91),Z5109,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2156 108),Z6753,(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u57 Z2924 57)⟩,⟨⟨Z690,Z4096,Z690,Z690⟩,⟨Z1530,Z5292,Z1530,Z1530⟩,⟨Z2346,(R (R Z6980 u24 24) u88 88),Z2346,Z2346⟩,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u120 Z3304 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z927,Z4520,Z927,Z927⟩,⟨Z1801,Z5716,Z1801,Z1801⟩,⟨Z2579,(R (R Z7234 u24 24) u88 88),Z2579,Z2579⟩⟩,⟨⟨(R u8 Z308 8),Z3575,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1141,Z5010,Z1141,Z1141⟩,⟨Z1958,Z6364,Z1958,Z1958⟩,⟨(R u101 Z2740 101),(R (R Z7655 u24 24) u88 88),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u16 Z576 16),Z3811,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u27 Z1400 27),Z5145,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2203 108),(R (R Z6823 u24 24) u88 88),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z723 u80 80),Z4180,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1548,Z5379,Z1548,Z1548⟩,⟨Z2379,(R (R Z7041 u24 24) u88 88),Z2379,Z2379⟩,Z3173⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3359,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z973 91),Z4587,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u104 Z1850 104),Z5776,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2597,(R (R Z7308 u24 24) u88 88),Z2597,Z2597⟩⟩,⟨⟨(R u65 Z434 65),Z3637,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5067,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2000 101),(R (R Z6482 u24 24) u88 88),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 Z2781 120),(R (R Z7684 u24 24) u88 88),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z643,Z3858,Z643,Z643⟩,⟨Z1447,Z5171,Z1447,Z1447⟩,⟨(R u108 Z2264 108),Z6875,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z772 u80 80),Z4264,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1580 91),Z5444,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2421,Z7092,Z2421,Z2421⟩,Z3200⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3432,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1031,Z4656,Z1031,Z1031⟩,⟨(R u37 Z1876 37),Z5851,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2649,Z7383,Z2649,Z2649⟩⟩,⟨⟨Z488,Z3708,Z488,Z488⟩,⟨Z1349,Z5088,Z1349,Z1349⟩,⟨Z2122,(R (R Z6719 u24 24) u88 88),Z2122,Z2122⟩,⟨(R u120 Z2840 120),Z7788,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R u16 Z674 16),Z3882,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1505,Z5214,Z1505,Z1505⟩,⟨(R u37 Z2291 37),Z6922,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3052⟩,⟨⟨(R u16 Z790 16),Z4352,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1654 u88 88),Z5474,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u108 (R u104 Z2466 104) 108),Z7134,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3283,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z904,Z4460,Z904,Z904⟩,⟨Z1759,Z5601,Z1759,Z1759⟩,⟨Z2551,Z7178,Z2551,Z2551⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3536,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1113,Z4919,Z1113,Z1113⟩,⟨(R u37 Z1914 37),(R (R Z6121 u24 24) u88 88),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2688,(R (R Z7639 u24 24) u88 88),Z2688,Z2688⟩⟩,⟨⟨(R u91 Z541 91),Z3757,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1388 91),Z5128,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2161,Z6759,Z2161,Z2161⟩,(R u121 Z2931 121)⟩,⟨⟨Z704,Z4116,Z704,Z704⟩,⟨Z1535,Z5316,Z1535,Z1535⟩,⟨Z2352,Z6995,Z2352,Z2352⟩,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3309,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z932,Z4536,Z932,Z932⟩,⟨Z1814,Z5736,Z1814,Z1814⟩,⟨Z2583,Z7238,Z2583,Z2583⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3589,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1168,Z5036,Z1168,Z1168⟩,⟨(R u37 Z1972 37),(R (R Z6456 u24 24) u88 88),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2753,(R (R Z7659 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u108 Z595 108),Z3817,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1404 27),Z5149,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2252 108),(R (R Z6827 u24 24) u88 88),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u16 Z728 16),Z4204,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1552,Z5388,Z1552,Z1552⟩,⟨Z2388,Z7051,Z2388,Z2388⟩,Z3180⟩⟩,⟨⟨⟨Z87,Z3378,Z87,Z87⟩,⟨(R u91 Z982 91),Z4600,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1854,Z5781,Z1854,Z1854⟩,⟨Z2616,(R (R Z7334 u24 24) u88 88),Z2616,Z2616⟩⟩,⟨⟨Z455,Z3644,Z455,Z455⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5072,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u120 (R u104 Z2054 104) 120),(R (R Z6486 u24 24) u88 88),(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u120 Z2794 120),Z7688,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z654,Z3862,Z654,Z654⟩,⟨(R u85 Z1475 85),Z5176,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u108 Z2268 108),Z6883,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u16 Z778 16),Z4284,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u91 Z1590 91),Z5457,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2430,(R (R Z7109 u24 24) u88 88),Z2430,Z2430⟩,Z3204⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3443,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1038 u88 88),Z4676,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z1888 37),Z5861,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2656,(R (R Z7506 u24 24) u88 88),Z2656,Z2656⟩⟩,⟨⟨Z497,Z3716,Z497,Z497⟩,⟨Z1354,Z5093,Z1354,Z1354⟩,⟨(R Z2138 u44 44),Z6728,(R Z2138 u44 44),(R Z2138 u44 44)⟩,Z2858⟩,⟨⟨Z678,Z3891,Z678,Z678⟩,⟨Z1509,Z5240,Z1509,Z1509⟩,⟨(R u101 Z2311 101),Z6931,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3076 u44 44)⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4372,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5487,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u108 Z2473 108),Z7141,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z3292 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z910,Z4476,Z910,Z910⟩,⟨Z1763,Z5641,Z1763,Z1763⟩,⟨Z2560,Z7187,Z2560,Z2560⟩⟩,⟨⟨(R u8 Z261 8),Z3563,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u85 Z1127 85),Z4945,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u104 (R u101 Z1934 101) 104),(R (R Z6186 u24 24) u88 88),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨Z2697,(R (R Z7643 u24 24) u88 88),Z2697,Z2697⟩⟩,⟨⟨(R u91 Z550 91),Z3780,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1392 91),Z5133,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2181,Z6773,Z2181,Z2181⟩,(R u121 Z2935 121)⟩,⟨⟨Z714,Z4136,Z714,Z714⟩,⟨Z1539,Z5324,Z1539,Z1539⟩,⟨Z2356,Z7023,Z2356,Z2356⟩,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3321,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z936,Z4556,Z936,Z936⟩,⟨Z1822,Z5751,Z1822,Z1822⟩,⟨Z2587,Z7251,Z2587,Z2587⟩⟩,⟨⟨(R u8 Z354 8),Z3602,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u85 Z1187 85),Z5057,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R Z6472 u24 24) u88 88),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2771,(R (R Z7676 u24 24) u88 88),Z2771,Z2771⟩⟩,⟨⟨(R u108 Z607 108),Z3823,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1424 91),Z5154,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2256 108),Z6834,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u57 Z2952 57)⟩,⟨⟨Z761,Z4227,Z761,Z761⟩,⟨(R u27 Z1559 27),Z5401,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2401,Z7065,Z2401,Z2401⟩,Z3192⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3390,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1012 u24 24),Z4620,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u108 Z1858 108),Z5788,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2626,(R (R Z7340 u24 24) u88 88),Z2626,Z2626⟩⟩,⟨⟨Z475,Z3656,Z475,Z475⟩,⟨Z1328,Z5078,Z1328,Z1328⟩,⟨(R u121 Z2093 121),(R (R Z6492 u24 24) u88 88),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2824,Z7735,Z2824,Z2824⟩⟩,⟨⟨(R Z665 u69 69),Z3868,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1487 85),Z5181,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u108 Z2272 108),(R (R Z6905 u24 24) u88 88),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4304,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u91 Z1597 91),Z5462,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2434,(R (R Z7115 u24 24) u88 88),Z2434,Z2434⟩,Z3208⟩⟩,⟨⟨⟨Z165,Z3449,Z165,Z165⟩,⟨(R u85 Z1070 85),Z4700,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1892 101),Z5956,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2663,(R (R Z7510 u24 24) u88 88),Z2663,Z2663⟩⟩,⟨⟨Z504,Z3724,Z504,Z504⟩,⟨Z1358,Z5099,Z1358,Z1358⟩,⟨(R Z2143 u44 44),Z6734,(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u120 (R u104 Z2893 104) 120)⟩,⟨⟨(R u16 Z682 16),Z4064,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1513,Z5262,Z1513,Z1513⟩,⟨(R u101 Z2320 101),Z6956,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u108 Z3094 108)⟩,⟨⟨Z830,Z4396,Z830,Z830⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5492,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u57 Z2493 57),Z7160,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3268,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4424,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1712,Z5500,Z1712,Z1712⟩,⟨(R u121 Z2525 121),Z7167,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z187,Z3495,Z187,Z187⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4732,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1899 101),Z6038,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2677,Z7528,Z2677,Z2677⟩⟩,⟨⟨Z510,Z3747,Z510,Z510⟩,⟨(R u91 Z1380 91),Z5106,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2152,Z6747,Z2152,Z2152⟩,(R u120 (R Z2907 u88 88) 120)⟩,⟨⟨(R u16 Z687 16),Z4084,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1527,Z5275,Z1527,Z1527⟩,⟨Z2341,(R (R Z6977 u24 24) u88 88),Z2341,Z2341⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u120 Z3299 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z922,Z4508,Z922,Z922⟩,⟨Z1788,Z5711,Z1788,Z1788⟩,⟨Z2573,(R (R Z7229 u24 24) u88 88),Z2573,Z2573⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3570,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1138,Z4964,Z1138,Z1138⟩,⟨(R u101 Z1939 101),(R (R Z6354 u24 24) u88 88),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 Z2734 101),(R (R Z7650 u24 24) u88 88),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z560,Z3792,Z560,Z560⟩,⟨(R u27 Z1397 27),Z5139,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2197 108),(R (R Z6818 u24 24) u88 88),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z719 u80 80),Z4156,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1544,Z5371,Z1544,Z1544⟩,⟨Z2376,Z7030,Z2376,Z2376⟩,Z3161⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3351,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z967 91),Z4580,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z1846 108),Z5768,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2592,Z7279,Z2592,Z2592⟩⟩,⟨⟨(R u1 Z408 1),Z3632,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1194,Z5064,Z1194,Z1194⟩,⟨(R u101 Z1997 101),(R (R Z6478 u24 24) u88 88),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2778,(R (R Z7681 u24 24) u88 88),Z2778,Z2778⟩⟩,⟨⟨Z630,Z3835,Z630,Z630⟩,⟨(R u91 Z1429 91),Z5162,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2261 108),Z6852,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z768,Z4252,Z768,Z768⟩,⟨(R u27 Z1570 27),Z5415,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2414,Z7089,Z2414,Z2414⟩,Z3197⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3418,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1025,Z4644,Z1025,Z1025⟩,⟨(R u108 Z1864 108),Z5841,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2645,Z7356,Z2645,Z2645⟩⟩,⟨⟨Z484,Z3670,Z484,Z484⟩,⟨Z1345,Z5085,Z1345,Z1345⟩,⟨(R u121 Z2109 121),Z6584,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u120 Z2836 120),Z7759,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z671,Z3879,Z671,Z671⟩,⟨Z1502,Z5191,Z1502,Z1502⟩,⟨(R u37 Z2278 37),Z6914,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u16 Z787 16),Z4328,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1636,Z5470,Z1636,Z1636⟩,⟨(R u16 Z2451 16),Z7124,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3276,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z896,Z4444,Z896,Z896⟩,⟨Z1735,Z5529,Z1735,Z1735⟩,⟨Z2544,Z7172,Z2544,Z2544⟩⟩,⟨⟨Z191,Z3512,Z191,Z191⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4911,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1911 37),Z6058,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u120 Z2684 120),(R (R Z7634 u24 24) u88 88),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3754,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1384 91),Z5112,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2157 108),Z6754,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z2926 57)⟩,⟨⟨Z691,Z4100,Z691,Z691⟩,⟨Z1532,Z5296,Z1532,Z1532⟩,⟨Z2348,(R (R Z6981 u24 24) u88 88),Z2348,Z2348⟩,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u120 Z3305 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z929,Z4524,Z929,Z929⟩,⟨Z1811,Z5732,Z1811,Z1811⟩,⟨Z2580,(R (R Z7235 u24 24) u88 88),Z2580,Z2580⟩⟩,⟨⟨Z326,Z3577,Z326,Z326⟩,⟨(R Z1147 u88 88),Z5016,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u37 Z1969 37),(R (R Z6450 u24 24) u88 88),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7656 u24 24) u88 88),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u16 Z577 16),Z3813,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u27 Z1401 27),Z5146,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2205 108),(R (R Z6824 u24 24) u88 88),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z2945 121)⟩,⟨⟨Z724,Z4184,Z724,Z724⟩,⟨Z1549,Z5380,Z1549,Z1549⟩,⟨Z2380,Z7042,Z2380,Z2380⟩,Z3174⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3372,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z977 91),Z4588,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u104 Z1851 104),Z5777,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2598,Z7310,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z437 65),Z3639,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5068,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u120 (R u104 Z2043 104) 120),(R (R Z6483 u24 24) u88 88),(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨Z2784,(R (R Z7685 u24 24) u88 88),Z2784,Z2784⟩⟩,⟨⟨Z645,Z3859,Z645,Z645⟩,⟨(R Z1469 u21 21),Z5172,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u108 Z2265 108),Z6876,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z773 u80 80),Z4272,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1584 91),Z5445,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2424,Z7093,Z2424,Z2424⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3433,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1035,Z4664,Z1035,Z1035⟩,⟨(R u37 Z1879 37),Z5852,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2650,(R (R Z7501 u24 24) u88 88),Z2650,Z2650⟩⟩,⟨⟨Z491,Z3712,Z491,Z491⟩,⟨Z1350,Z5090,Z1350,Z1350⟩,⟨Z2124,Z6720,Z2124,Z2124⟩,⟨(R u120 Z2841 120),Z7843,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u16 Z675 16),Z3883,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1506,Z5215,Z1506,Z1506⟩,⟨(R u101 Z2304 101),Z6926,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3073 u44 44)⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4360,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R Z1655 u80 80),Z5478,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u108 Z2467 108),Z7136,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3233⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3285 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,Z4464,Z905,Z905⟩,⟨Z1760,Z5603,Z1760,Z1760⟩,⟨Z2553,Z7182,Z2553,Z2553⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3538,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1114,Z4930,Z1114,Z1114⟩,⟨(R u37 Z1915 37),(R (R Z6122 u24 24) u88 88),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u120 Z2690 120),(R (R Z7640 u24 24) u88 88),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3763,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1389 91),Z5129,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2162,Z6760,Z2162,Z2162⟩,(R u121 Z2932 121)⟩,⟨⟨Z705,Z4120,Z705,Z705⟩,⟨Z1536,Z5317,Z1536,Z1536⟩,⟨Z2353,Z6997,Z2353,Z2353⟩,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u120 Z3310 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z933,Z4544,Z933,Z933⟩,⟨Z1817,Z5737,Z1817,Z1817⟩,⟨Z2584,Z7242,Z2584,Z2584⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3591,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R (R Z1169 u21 21) u24 24),Z5037,(R (R Z1169 u21 21) u24 24),(R (R Z1169 u21 21) u24 24)⟩,⟨(R u37 Z1973 37),(R (R Z6458 u24 24) u88 88),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2760,(R (R Z7673 u24 24) u88 88),Z2760,Z2760⟩⟩,⟨⟨(R u108 Z600 108),Z3818,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1421 91),Z5150,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2253 108),(R (R Z6828 u24 24) u88 88),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u16 Z731 16),Z4212,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1553,Z5397,Z1553,Z1553⟩,⟨Z2389,(R (R Z7056 u24 24) u88 88),Z2389,Z2389⟩,Z3181⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3380,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z989,Z4604,Z989,Z989⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5782,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2618,(R (R Z7337 u24 24) u88 88),Z2618,Z2618⟩⟩,⟨⟨Z459,Z3645,Z459,Z459⟩,⟨Z1307,Z5073,Z1307,Z1307⟩,⟨(R u104 (R Z2059 u72 72) 104),(R (R Z6487 u24 24) u88 88),(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨Z2804,Z7691,Z2804,Z2804⟩⟩,⟨⟨Z656,Z3863,Z656,Z656⟩,⟨(R u85 Z1481 85),Z5177,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u108 Z2269 108),Z6885,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4288,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u91 Z1591 91),Z5458,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2431,(R (R Z7112 u24 24) u88 88),Z2431,Z2431⟩,Z3205⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3445,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1040 u88 88),Z4684,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1889 101),Z5862,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2657,(R (R Z7507 u24 24) u88 88),Z2657,Z2657⟩⟩,⟨⟨Z498,Z3718,Z498,Z498⟩,⟨Z1355,Z5095,Z1355,Z1355⟩,⟨(R Z2139 u44 44),Z6729,(R Z2139 u44 44),(R Z2139 u44 44)⟩,(R u120 Z2886 120)⟩,⟨⟨Z679,Z4052,Z679,Z679⟩,⟨Z1510,Z5258,Z1510,Z1510⟩,⟨(R u101 Z2313 101),(R (R Z6947 u24 24) u88 88),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3077 u44 44)⟩,⟨⟨(R u16 Z796 16),Z4380,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1659,Z5488,Z1659,Z1659⟩,⟨(R u104 Z2475 104),Z7142,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3293,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z911,Z4480,Z911,Z911⟩,⟨Z1765,Z5656,Z1765,Z1765⟩,⟨Z2563,(R (R Z7203 u24 24) u88 88),Z2563,Z2563⟩⟩,⟨⟨Z272,Z3564,Z272,Z272⟩,⟨(R u85 Z1128 85),Z4955,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u104 (R u101 Z1935 101) 104),Z6194,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨Z2700,(R (R Z7646 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u91 Z554 91),Z3783,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1393 91),Z5135,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2188,Z6775,Z2188,Z2188⟩,(R u121 Z2936 121)⟩,⟨⟨Z715,Z4140,Z715,Z715⟩,⟨Z1540,Z5325,Z1540,Z1540⟩,⟨Z2367,Z7024,Z2367,Z2367⟩,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3326,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z941 27),Z4560,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1828,Z5752,Z1828,Z1828⟩,⟨Z2588,Z7253,Z2588,Z2588⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3604,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R u85 Z1188 85),Z5058,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R Z6473 u24 24) u88 88),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R Z2774 u56 56),(R (R Z7677 u24 24) u88 88),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u108 Z611 108),Z3824,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1425 91),Z5155,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2257 108),Z6837,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u57 Z2953 57)⟩,⟨⟨Z763,Z4228,Z763,Z763⟩,⟨(R u27 Z1560 27),Z5402,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2404,(R (R Z7083 u24 24) u88 88),Z2404,Z2404⟩,Z3193⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3412,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1013,Z4624,Z1013,Z1013⟩,⟨(R u108 Z1859 108),Z5796,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2639,(R (R Z7341 u24 24) u88 88),Z2639,Z2639⟩⟩,⟨⟨Z478,Z3661,Z478,Z478⟩,⟨Z1329,Z5079,Z1329,Z1329⟩,⟨(R u121 Z2096 121),Z6493,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2827 u56 56),Z7737,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z666 u69 69),Z3873,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u85 Z1493 85),Z5182,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u108 Z2273 108),Z6906,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u16 Z783 16),Z4308,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u91 Z1598 91),Z5463,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2435,(R (R Z7116 u24 24) u88 88),Z2435,Z2435⟩,Z3209⟩⟩,⟨⟨⟨Z175,Z3471,Z175,Z175⟩,⟨(R u85 Z1072 85),Z4704,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1894 101),(R (R Z5982 u24 24) u88 88),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2667,(R (R Z7511 u24 24) u88 88),Z2667,Z2667⟩⟩,⟨⟨Z506,Z3742,Z506,Z506⟩,⟨(R u27 Z1364 27),Z5100,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2144 108),(R (R Z6736 u24 24) u88 88),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u120 Z2896 120)⟩,⟨⟨(R u16 Z683 16),Z4068,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1516,Z5265,Z1516,Z1516⟩,⟨(R u101 Z2322 101),(R (R Z6971 u24 24) u88 88),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u108 Z3095 108)⟩,⟨⟨(R u1 Z840 1),Z4400,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5493,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u57 Z2497 57),Z7161,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3263⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31512 ok31512)

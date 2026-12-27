import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s40799 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023808625) (lf 8707556835206096961550) (lf 57349)) (node (lf 123708011454623) (lf 98966650126366) (lf 140752253354076) (lf 123708011454623)) (node (lf 1126004373065261234) (lf 7084387486198430908456) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1153045214564941984) (lf 16577101844) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 11544002701) (lf 3326223) (lf 846758101188575252) (lf 11544002701)) (node (lf 31338833158153) (lf 139650460008506) (lf 31338833158153) (lf 31338833158153)) (node (lf 12819325103) (lf 9150611975841031946284) (lf 12819325103) (lf 12819325103)) (node (lf 136904835915945) (lf 13288128563) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2214797333) (lf 3162439) (lf 8560280126788628873242) (lf 2214797333)) (node (lf 130303739076749) (lf 9371720692151699734552) (lf 130303739076749) (lf 130303739076749)) (node (lf 181426532859970) (lf 9150548936441364922432) (lf 181426532859970) (lf 181426532859970)) (node (lf 62129722499121) (lf 666607519023661064) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 103914654638221) (lf 3408255) (lf 120957285662756) (lf 103914654638221)) (node (lf 1532083) (lf 9371900838335818137628) (lf 1532083) (lf 1532083)) (node (lf 68725718605853) (lf 846775145363636232) (lf 68725718605853) (lf 68725718605853)) (node (lf 2040055) (lf 8559955859918876213260) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1335443) (lf 116061638510497148122693696) (lf 7674638246268285353998) (lf 1335443)) (node (lf 15235063971) (lf 123156577386536) (lf 8707908146763358076998) (lf 15235063971)) (node (lf 35738221977629) (lf 9298113868637915480104) (lf 35738221977629) (lf 35738221977629)) (node (lf 128108474425509) (lf 1062947928685772826) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 14161191059) (lf 3178785) (lf 8191345242015231868948) (lf 14161191059)) (node (lf 101716168319113) (lf 139652204838996) (lf 101716168319113) (lf 101716168319113)) (node (lf 96718788228421268288241712) (lf 9150539919346505515054) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1007723) (lf 15570108467) (lf 1007723) (lf 1007723))) (node (node (lf 1269787) (lf 3277149) (lf 7674638256163890004000) (lf 1269787)) (node (lf 7449468943) (lf 7895918118056491204636) (lf 7449468943) (lf 7449468943)) (node (lf 1744981) (lf 9150593983432754987092) (lf 1744981) (lf 1744981)) (node (lf 141303419117745) (lf 6493992579054663139336) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 18144022421519) (lf 864776894858919964) (lf 108863462883376) (lf 18144022421519)) (node (lf 9002857885867424759956) (lf 9372062967922403770396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 138553297895580) (lf 806222408020246540) (lf 138553297895580) (lf 138553297895580)) (node (lf 8523849851) (lf 720652913575460876) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1006706695) (lf 141303956250849) (lf 9445624756539425865742) (lf 1006706695)) (node (lf 125905692598437) (lf 136350985551916) (lf 9445732885811436437596) (lf 125905692598437)) (node (lf 139100906021045) (lf 9372062974519473537064) (lf 139100906021045) (lf 139100906021045)) (node (lf 108203214782563847118569510) (lf 11006271524) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 117108257235091) (lf 3522863) (lf 7305649328194964455450) (lf 117108257235091)) (node (lf 1342130966965370924) (lf 131956831289446) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 106115288670369) (lf 8855274923874838855732) (lf 106115288670369) (lf 106115288670369)) (node (lf 139104127590573) (lf 1062963873282097232) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 33537319477275) (lf 3244397) (lf 10738319392) (lf 33537319477275)) (node (lf 62126769446959) (lf 6862963500321660567580) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108007568553951430) (lf 8855464099248444571744) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023635) (lf 846751504118808584) (lf 2023635) (lf 2023635))) (node (node (lf 105014166282383) (lf 1008922871206674499) (lf 999895881682239536) (lf 105014166282383)) (node (lf 1368215) (lf 8855392005370522796062) (lf 1368215) (lf 1368215)) (node (lf 6510338141) (lf 1112510063635562508) (lf 6510338141) (lf 6510338141)) (node (lf 141304224768237) (lf 8560136003903971360780) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 92919001325703) (lf 3416479) (lf 87970862596116) (lf 92919001325703)) (node (lf 6912598055) (lf 105565196386356) (lf 6912598055) (lf 6912598055)) (node (lf 9298023808193998979228) (lf 9150449846254446313516) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8121032807) (lf 936847140595564592) (lf 8121032807) (lf 8121032807))) (node (node (lf 1677910035) (lf 3522871) (lf 114359544709146) (lf 1677910035)) (node (lf 59926672416805) (lf 9150287705672744402968) (lf 59926672416805) (lf 59926672416805)) (node (lf 127008023044231) (lf 8412670162993851039802) (lf 127008023044231) (lf 127008023044231)) (node (lf 13503584177088541540398) (lf 140749501890670) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 51131384569877) (lf 3252619) (lf 8560289137286418513952) (lf 51131384569877)) (node (lf 132504104607919) (lf 9297942725255005323292) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510256153) (lf 9150666050922397696102) (lf 6510256153) (lf 6510256153)) (node (lf 8389566517) (lf 990866692194926600) (lf 8389566517) (lf 8389566517))) (node (node (lf 35736342749209) (lf 86871887822876) (lf 120959567364166) (lf 35736342749209)) (node (lf 16711622837) (lf 8486276985408123666472) (lf 16711622837) (lf 16711622837)) (node (lf 8657838161) (lf 891811142040076302) (lf 8657838161) (lf 8657838161)) (node (lf 9335178535360133824700) (lf 8560280119092047478796) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 155655) (lf 70927023743041) (lf 87970459942926) (lf 155655)) (node (lf 123708011454617) (lf 117658348077086) (lf 140752387571806) (lf 123708011454617)) (node (lf 1548349) (lf 9150422822457658785832) (lf 1548349) (lf 1548349)) (node (lf 6913040483) (lf 98416223698964) (lf 6913040483) (lf 6913040483))) (node (node (lf 148436083138566) (lf 3277077) (lf 122055723565076) (lf 148436083138566)) (node (lf 89464347826474012186542088) (lf 125357211287616) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 17114325167) (lf 9372026947921477763116) (lf 17114325167) (lf 17114325167)) (node (lf 1117024664621465828) (lf 13959299123) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 84122774184073) (lf 3195211) (lf 999883787054333978) (lf 84122774184073)) (node (lf 1062946280693858444) (lf 8855220865286147522584) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1827015) (lf 9371954901322555981888) (lf 1827015) (lf 1827015)) (node (lf 70926083956785) (lf 84671522357256) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 121506572181645) (lf 3178881) (lf 11006754852) (lf 121506572181645)) (node (lf 33538661720085) (lf 8855446047466539712540) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725718556701) (lf 891811141637423112) (lf 68725718556701) (lf 68725718556701)) (node (lf 2039929) (lf 6936669403027247153164) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1409359877) (lf 141304359002305) (lf 7305757407988951777294) (lf 1409359877)) (node (lf 29140078370853) (lf 136350717116456) (lf 8191345275000580702288) (lf 29140078370853)) (node (lf 68723839311901) (lf 9150593959243499175976) (lf 68723839311901) (lf 68723839311901)) (node (lf 134705812644005) (lf 10737836064) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7748434236364146507923) (lf 3195173) (lf 9445723839029763080212) (lf 7748434236364146507923)) (node (lf 128105521225897) (lf 139652339056726) (lf 128105521225897) (lf 128105521225897)) (node (lf 96718788228420168508112928) (lf 8486529190285791756334) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 68726792478765) (lf 15839158380) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10404368998033204142098) (lf 3211615) (lf 103364830920736) (lf 10404368998033204142098)) (node (lf 105015240155279) (lf 6420223628153316507676) (lf 105015240155279) (lf 105015240155279)) (node (lf 7852433429) (lf 9298194957620464107604) (lf 7852433429) (lf 7852433429)) (node (lf 1153054011597390000) (lf 8191093033839028895752) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 17044242358287) (lf 1008893184392585246) (lf 127555160834096) (lf 17044242358287)) (node (lf 93696104730989123072213014) (lf 7822176178857304195102) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332690001951) (lf 1112477078286237708) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114833147) (lf 7305649320498383061004) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 9597689991) (lf 9482770506747171700960) (lf 8191345238716696985614) (lf 9597689991)) (node (lf 125906229502117) (lf 102266258800686) (lf 1153042459476738140) (lf 125906229502117)) (node (lf 106115557138589) (lf 8412499018511429255212) (lf 106115557138589) (lf 106115557138589)) (node (lf 1108013067185963174) (lf 891811143516471332) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 117108525703317) (lf 3309873) (lf 6936768489915630878746) (lf 117108525703317)) (node (lf 3288703013) (lf 136355548954736) (lf 3288703013) (lf 3288703013)) (node (lf 7121298999747529801888) (lf 9298023803242437673012) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 138554573168812) (lf 1112511168515915868) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 51129237069845) (lf 3162479) (lf 8191246169420499304480) (lf 51129237069845)) (node (lf 62126769446953) (lf 8264916049926136627228) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798001593970114710) (lf 9298240000213807661152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056371) (lf 122054918258696) (lf 2056371) (lf 2056371))) (node (node (lf 105014032031887) (lf 1144046255204073539) (lf 120958896275516) (lf 105014032031887)) (node (lf 1515577) (lf 8855446048566051340318) (lf 1515577) (lf 1515577)) (node (lf 6510338129) (lf 1062947927746248716) (lf 6510338129) (lf 6510338129)) (node (lf 141304224719069) (lf 120955675049996) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 92368171745412) (lf 3227913) (lf 8560009907512451268628) (lf 92368171745412)) (node (lf 15503532199) (lf 131953475846196) (lf 15503532199) (lf 15503532199)) (node (lf 4362592287) (lf 8855392013067104190508) (lf 4362592287) (lf 4362592287)) (node (lf 7584161893) (lf 1062947930162167856) (lf 7584161893) (lf 7584161893))) (node (node (lf 10671562903) (lf 3506491) (lf 129752707727386) (lf 10671562903)) (node (lf 33538124849165) (lf 6641584554839210524696) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436399625) (lf 9298113878533520130106) (lf 5436399625) (lf 5436399625)) (node (lf 62129856946257) (lf 6051171642093026263048) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 88521223397517) (lf 3449251) (lf 7305703376888051138596) (lf 88521223397517)) (node (lf 132504104607913) (lf 7822257242551085383708) (lf 132504104607913) (lf 132504104607913)) (node (lf 794649) (lf 9372063014101892137072) (lf 794649) (lf 794649)) (node (lf 16712114405) (lf 9445777875628221857800) (lf 16712114405) (lf 16712114405))) (node (node (lf 53330676293657) (lf 98966515908636) (lf 13288456262) (lf 53330676293657)) (node (lf 12416524441) (lf 7084333443002902364200) (lf 12416524441) (lf 12416524441)) (node (lf 123710025212113) (lf 1062947927880466446) (lf 123710025212113) (lf 123710025212113)) (node (lf 115457138711704186634747966) (lf 9445732841830971326476) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 548883) (lf 70926889590849) (lf 720654013087088654) (lf 548883)) (node (lf 1008911880453079196) (lf 136350046027806) (lf 15838593132) (lf 1008911880453079196)) (node (lf 68723839311931) (lf 9150449844055423057960) (lf 68723839311931) (lf 68723839311931)) (node (lf 126459139874978) (lf 846775146571595802) (lf 126459139874978) (lf 126459139874978))) (node (node (lf 96217938911367) (lf 3195163) (lf 140747421515796) (lf 96217938911367)) (node (lf 92919941079177) (lf 138551351017536) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738356162593) (lf 8265006131814288850990) (lf 35738356162593) (lf 35738356162593)) (node (lf 1117024664621465768) (lf 14764703795) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 101715094446217) (lf 3178833) (lf 1153006175593021466) (lf 101715094446217)) (node (lf 1433647) (lf 8265105198911463276568) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 9298276011418640646208) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 693629116787933192) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8117288054694580748428) (lf 10603749406) (lf 936838889829171236) (lf 8117288054694580748428)) (node (lf 93091568007182266614972436) (lf 8486529180390187106332) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12839492372788973043740) (lf 999873892053663752) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 136905641238713) (lf 8191048000041778364428) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 2483200005) (lf 141304358904001) (lf 120955809267726) (lf 2483200005)) (node (lf 88253503491431971867082756) (lf 98967589650476) (lf 8560289163674697580624) (lf 88253503491431971867082756)) (node (lf 95507501207548606221221916) (lf 9150611973642008690728) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1062977070778040484) (lf 936847139521822752) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 46732801187861) (lf 3424553) (lf 6936696432321592819738) (lf 46732801187861)) (node (lf 8560118009301034123428) (lf 136354475212896) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115691323553) (lf 9371981913024715604014) (lf 106115691323553) (lf 106115691323553)) (node (lf 13429788193594314408036) (lf 974958) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 837756402579759250) (lf 3514795) (lf 8560136014899087638560) (lf 837756402579759250)) (node (lf 104465417232526) (lf 7822176177757792567324) (lf 104465417232526) (lf 104465417232526)) (node (lf 120960574963860) (lf 9298276022413756923988) (lf 120960574963860) (lf 120960574963860)) (node (lf 111830139851395718072385586) (lf 7674638242969750470664) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 52228882882575) (lf 1134999473396146216) (lf 7674737344151785357360) (lf 52228882882575)) (node (lf 1515671) (lf 6420241643651337650206) (lf 1515671) (lf 1515671)) (node (lf 12913288357932669026390) (lf 846775145632071692) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 2072701) (lf 96766418878476) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134610055) (lf 9482770504547611443392) (lf 9445777878926756741134) (lf 10134610055)) (node (lf 8412526040113757855906) (lf 123156980039726) (lf 1153049056546504808) (lf 8412526040113757855906)) (node (lf 139100905971885) (lf 8264952087519248678956) (lf 139100905971885) (lf 139100905971885)) (node (lf 1908841) (lf 1044933530847346724) (lf 1908841) (lf 1908841))) (node (node (lf 117110136348821) (lf 3424565) (lf 8191147086930162090010) (lf 117110136348821)) (node (lf 4094009381) (lf 139654620758136) (lf 4094009381) (lf 4094009381)) (node (lf 9445602264933327044768) (lf 9298167918430513791028) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 69826572574823) (lf 1112516666208354398) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 18143888187405) (lf 3342703) (lf 8560226086891635212320) (lf 18143888187405)) (node (lf 11216124835161333678124) (lf 9297933718055750565916) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5839167513) (lf 8855473108646722584676) (lf 5839167513) (lf 5839167513)) (node (lf 9224480056518695862450) (lf 140746616209416) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8191075032088930599054) (lf 95667712540696) (lf 12617367612) (lf 8191075032088930599054)) (node (lf 8120639541) (lf 9372080983420424912926) (lf 8120639541) (lf 8120639541)) (node (lf 53332689952801) (lf 806225706689396750) (lf 53332689952801) (lf 53332689952801)) (node (lf 139104664527069) (lf 9396142092) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1155085) (lf 3260685) (lf 90169885884436) (lf 1155085)) (node (lf 15503581351) (lf 105565599039546) (lf 15503581351) (lf 15503581351)) (node (lf 8523341883) (lf 8265105209906579554348) (lf 8523341883) (lf 8523341883)) (node (lf 7047258153) (lf 12617441340) (lf 7047258153) (lf 7047258153))) (node (node (lf 14429642899) (lf 3309885) (lf 8117459189826991996954) (lf 14429642899)) (node (lf 103915728511141) (lf 8486258962213521129496) (lf 103915728511141) (lf 103915728511141)) (node (lf 860241) (lf 9298194943326812946490) (lf 860241) (lf 860241)) (node (lf 62129856913457) (lf 8190993954647226564616) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 103914386186389) (lf 3219847) (lf 8707655926492527198244) (lf 103914386186389)) (node (lf 1080969475564880044) (lf 9297996768450533867548) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6241869851) (lf 806221308240166920) (lf 6241869851) (lf 6241869851)) (node (lf 16980549845) (lf 7305550241306580729868) (lf 16980549845) (lf 16980549845))) (node (node (lf 10625756967207516225564) (lf 125354795368476) (lf 127557308317776) (lf 10625756967207516225564)) (node (lf 4094124059) (lf 9297942731852075089960) (lf 4094124059) (lf 4094124059)) (node (lf 123710025113761) (lf 1112477078823108628) (lf 123710025113761) (lf 123710025113761)) (node (lf 9445881521099733975230) (lf 7305577264003856629774) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1204357) (lf 70926621089889) (lf 8191093037137563779086) (lf 1204357)) (node (lf 303139) (lf 95668786282536) (lf 936857581526843462) (lf 303139)) (node (lf 33539064438813) (lf 8265096200508301541416) (lf 33539064438813) (lf 33539064438813)) (node (lf 64328745918501) (lf 1112503467505221658) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 1812111379) (lf 3326235) (lf 8117504222524730900500) (lf 1812111379)) (node (lf 128104447402121) (lf 125358553464916) (lf 128104447402121) (lf 128104447402121)) (node (lf 70922862567457) (lf 9298023799943902789678) (lf 70922862567457) (lf 70922862567457)) (node (lf 8255283307) (lf 14898937907) (lf 8255283307) (lf 8255283307))) (node (node (lf 828750302635278484) (lf 3342673) (lf 8117306070738196004896) (lf 828750302635278484)) (node (lf 61026184060943) (lf 6346391615862070296604) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430150867) (lf 8855401042256591503444) (lf 14430150867) (lf 14430150867)) (node (lf 132507057660081) (lf 87970057289736) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8117414157133615890572) (lf 783709902542848024) (lf 999889284612472868) (lf 8117414157133615890572)) (node (lf 103915996881045) (lf 9150666010240467468316) (lf 103915996881045) (lf 103915996881045)) (node (lf 138553499295956) (lf 1112516660436992008) (lf 138553499295956) (lf 138553499295956)) (node (lf 1153058410315284664) (lf 6936696424625011425292) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 10000375941) (lf 141304224751809) (lf 9530359822) (lf 10000375941)) (node (lf 125905424130211) (lf 117659287601196) (lf 1062963868651585616) (lf 125905424130211)) (node (lf 106115557187757) (lf 9371981909726180720680) (lf 106115557187757) (lf 106115557187757)) (node (lf 1892455) (lf 1112518861070893088) (lf 1892455) (lf 1892455))) (node (node (lf 83418980840614172431630340) (lf 3244331) (lf 8560009910810986151962) (lf 83418980840614172431630340)) (node (lf 8560118009301034107016) (lf 131956697071716) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115557171361) (lf 9298276001523035996206) (lf 106115557171361) (lf 106115557171361)) (node (lf 13429788193594314358828) (lf 990900781685899334) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 102265185853586) (lf 3457383) (lf 120957017227296) (lf 102265185853586)) (node (lf 26941189365801) (lf 9150341751067296202780) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761367) (lf 9150593984532266614870) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 103363220307976) (lf 2007251) (lf 2007251))) (node (node (lf 105014166282395) (lf 954858784151855150) (lf 8191345257408394657840) (lf 105014166282395)) (node (lf 1466519) (lf 7084333437505344225310) (lf 1466519) (lf 1466519)) (node (lf 15101321375) (lf 9396215820) (lf 15101321375) (lf 15101321375)) (node (lf 68726792364093) (lf 8707655913298387664908) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 7305658333200028598407) (lf 3227907) (lf 8117261028144852451348) (lf 7305658333200028598407)) (node (lf 8412526040113757855876) (lf 136351119769646) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9298023808194401697964) (lf 9150422824656682041388) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 57731273498665) (lf 846775148047990832) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7822230218758660702340) (lf 3359031) (lf 8117414153830718210074) (lf 7822230218758660702340)) (node (lf 7315365933) (lf 7084252369413516525592) (lf 7315365933) (lf 7315365933)) (node (lf 811075) (lf 8265006138411358617658) (lf 811075) (lf 811075)) (node (lf 69826438291503) (lf 1153049059969204328) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 51129505521677) (lf 3482023) (lf 8560280130087163756576) (lf 51129505521677)) (node (lf 106114751783085) (lf 8264925057125391384604) (lf 106114751783085) (lf 106114751783085)) (node (lf 712729) (lf 9150666049822886068324) (lf 712729) (lf 712729)) (node (lf 8121131093) (lf 8191291192222633558024) (lf 8121131093) (lf 8121131093))) (node (node (lf 8191210140077751713934) (lf 125354526933016) (lf 8560280145480326545468) (lf 8191210140077751713934)) (node (lf 8120639513) (lf 7084324435803647606824) (lf 8120639513) (lf 8120639513)) (node (lf 6510321697) (lf 9529876494) (lf 6510321697) (lf 6510321697)) (node (lf 9445872513900345131228) (lf 9445624755439914237964) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1206988891270258692) (lf 3211535) (lf 8117360107336654782484) (lf 1206988891270258692)) (node (lf 22542605918217) (lf 126456320278586) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575611) (lf 9150593961442522431532) (lf 12953575611) (lf 12953575611)) (node (lf 8121032745) (lf 990895284127760444) (lf 8121032745) (lf 8121032745))) (node (node (lf 7895918115861830975622) (lf 3408193) (lf 8117504225823265783834) (lf 7895918115861830975622)) (node (lf 130304812916909) (lf 6641602569237720039448) (lf 130304812916909) (lf 130304812916909)) (node (lf 1477237857751449608) (lf 8855392024062220468288) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 62129722695761) (lf 81372987424776) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 121508719730843) (lf 3441021) (lf 8560136017098110894116) (lf 121508719730843)) (node (lf 434227) (lf 8412670146501176623132) (lf 434227) (lf 434227)) (node (lf 8255135771) (lf 738665109102297096) (lf 8255135771) (lf 8255135771)) (node (lf 16443416757) (lf 6936642381429482881036) (lf 16443416757) (lf 16443416757))) (node (node (lf 106113677910173) (lf 139648446742556) (lf 122060555403356) (lf 106113677910173)) (node (lf 138001528627387) (lf 8264952085320225423400) (lf 138001528627387) (lf 138001528627387)) (node (lf 141302345474209) (lf 846775146168942612) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023841401) (lf 84671925010446) (lf 70927023841401) (lf 70927023841401)))))) (node (node (node (node (node (lf 155653) (lf 70927023808609) (lf 693632415322816526) (lf 155653)) (node (lf 106113677893785) (lf 102265185058846) (lf 127558247841886) (lf 106113677893785)) (node (lf 9224227824150620029082) (lf 7822257249148155150376) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9445746397716005126304) (lf 936847138716516372) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 94568470126724) (lf 3178773) (lf 108861583835156) (lf 94568470126724)) (node (lf 57727112224777) (lf 116561118134336) (lf 57727112224777) (lf 57727112224777)) (node (lf 12819325087) (lf 9371972904725949218860) (lf 12819325087) (lf 12819325087)) (node (lf 136905372803301) (lf 13289021510) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1677893641) (lf 3227975) (lf 990876587799576602) (lf 1677893641)) (node (lf 130304812884109) (lf 7084333434206809341976) (lf 130304812884109) (lf 130304812884109)) (node (lf 1712327) (lf 8855446067257749012544) (lf 1712327) (lf 1712327)) (node (lf 70926084153425) (lf 6051225685288554807304) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 121506840682637) (lf 3441023) (lf 122056797306916) (lf 121506840682637)) (node (lf 1466531) (lf 8265105201110486532124) (lf 1466531) (lf 1466531)) (node (lf 68725987057749) (lf 9127223304) (lf 68725987057749) (lf 68725987057749)) (node (lf 2089207) (lf 9445399575458545303564) (lf 2089207) (lf 2089207)))) (node (node (node (lf 89070240841860) (lf 141304359002361) (lf 8191147080333092323342) (lf 89070240841860)) (node (lf 15235080355) (lf 125355600674856) (lf 9445777909713082318918) (lf 15235080355)) (node (lf 68723839311925) (lf 9371900844932887904296) (lf 68723839311925) (lf 68723839311925)) (node (lf 130307497681061) (lf 806234503990509600) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 10403111059) (lf 3211553) (lf 8560280123490093989908) (lf 10403111059)) (node (lf 128105521160357) (lf 123159664394326) (lf 128105521160357) (lf 128105521160357)) (node (lf 96718788228421268288241696) (lf 9298113871936450363438) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1941613) (lf 15570722920) (lf 1941613) (lf 1941613))) (node (node (lf 32437673631771) (lf 3293533) (lf 8117360113933724549152) (lf 32437673631771)) (node (lf 61026049777679) (lf 8264852999531353325596) (lf 61026049777679) (lf 61026049777679)) (node (lf 6241820755) (lf 8855464092651374805076) (lf 6241820755) (lf 6241820755)) (node (lf 1153054011597586640) (lf 6936714436824497684488) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 52229017165847) (lf 954848888547205148) (lf 114361021104176) (lf 52229017165847)) (node (lf 9002839869819446395028) (lf 9372080982320913285148) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1826911) (lf 806225706555179020) (lf 1826911) (lf 1826911)) (node (lf 8389615675) (lf 6493992581253686394892) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1543626759) (lf 141303956250817) (lf 8117504219226196017166) (lf 1543626759)) (node (lf 125906229469349) (lf 138550008840236) (lf 1044956067211837532) (lf 125906229469349)) (node (lf 103916399599773) (lf 9372080988917983051816) (lf 103916399599773) (lf 103916399599773)) (node (lf 128108608643271) (lf 12013830180) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 99516339626131) (lf 3178801) (lf 7674584209669826576410) (lf 99516339626131)) (node (lf 1342130966965354530) (lf 136354877866086) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 141300197695665) (lf 9297996781644673400884) (lf 141300197695665) (lf 141300197695665)) (node (lf 138554573168868) (lf 114361222676560) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 51129505521691) (lf 3260781) (lf 140748226822176) (lf 51129505521691)) (node (lf 35737416605737) (lf 7084324429206577840156) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108007568553951382) (lf 9150612004428334268512) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023603) (lf 108860778528776) (lf 2023603) (lf 2023603))) (node (node (lf 122608365609119) (lf 1080980466318344259) (lf 1044931877956026416) (lf 122608365609119)) (node (lf 2023591) (lf 9150539910550412492830) (lf 2023591) (lf 2023591)) (node (lf 53332690051153) (lf 1112511163147206668) (lf 53332690051153) (lf 53332690051153)) (node (lf 139105067180253) (lf 846753703142064140) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 92919001325701) (lf 3547567) (lf 7305631310497920057364) (lf 92919001325701)) (node (lf 11342766243) (lf 123157382692916) (lf 11342766243) (lf 11342766243)) (node (lf 1564735) (lf 9298023798844391161900) (lf 1564735) (lf 1564735)) (node (lf 66527500754985) (lf 990890336124108848) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2080579607) (lf 3359035) (lf 120956614574106) (lf 2080579607)) (node (lf 33538393350157) (lf 6346391613663047041048) (lf 33538393350157) (lf 33538393350157)) (node (lf 126458200121478) (lf 8486457139288823463994) (lf 126458200121478) (lf 126458200121478)) (node (lf 1974385) (lf 76974940848136) (lf 1974385) (lf 1974385))) (node (node (lf 51131384569869) (lf 3375481) (lf 999887085589217312) (lf 51131384569869)) (node (lf 106114751766697) (lf 9371729701549977747484) (lf 106114751766697) (lf 106114751766697)) (node (lf 991317) (lf 9372026979807314968678) (lf 991317) (lf 991317)) (node (lf 7852564565) (lf 8560289124092278980616) (lf 7852564565) (lf 7852564565))) (node (node (lf 53330676293663) (lf 92369446043676) (lf 122059079008326) (lf 53330676293663)) (node (lf 12953526441) (lf 9371720700947792756776) (lf 12953526441) (lf 12953526441)) (node (lf 6510223393) (lf 990890333842407438) (lf 6510223393) (lf 6510223393)) (node (lf 9445872510601273245884) (lf 990868891218182156) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 286727) (lf 70927023611969) (lf 7305631307199385174030) (lf 286727)) (node (lf 864779649745649816) (lf 123155906297886) (lf 129757942218856) (lf 864779649745649816)) (node (lf 35738222026805) (lf 9297996775047603634216) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504023779) (lf 806234503587856410) (lf 15504023779) (lf 15504023779))) (node (node (lf 148437156880390) (lf 3293461) (lf 127553281785876) (lf 148437156880390)) (node (lf 89464347826477860678582280) (lf 126456722931776) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 17114325151) (lf 9298276000423524368428) (lf 17114325151) (lf 17114325151)) (node (lf 9150666052579048063144) (lf 13960110160) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 88520954929289) (lf 3260747) (lf 1044919783328120858) (lf 88520954929289)) (node (lf 1062952877965025420) (lf 7822284261949826400280) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1630351) (lf 9150666030031676768320) (lf 1630351) (lf 1630351)) (node (lf 111225898279995991999184944) (lf 7674539163777948139528) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 121508719730837) (lf 3277185) (lf 140748495257636) (lf 121508719730837)) (node (lf 93089501971846011145191444) (lf 9150593952646429409308) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12839492374438441861204) (lf 936847137911209992) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8658034793) (lf 84671790792716) (lf 8658034793) (lf 8658034793)))) (node (node (node (lf 2483101701) (lf 141304358969585) (lf 846754802653691918) (lf 2483101701)) (node (lf 55528357437477) (lf 138549740404776) (lf 8560280156475442823248) (lf 55528357437477)) (node (lf 68723570810925) (lf 9298167911833444024360) (lf 68723570810925) (lf 68723570810925)) (node (lf 134706081079461) (lf 12013797408) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1220629) (lf 3227941) (lf 999880488519450644) (lf 1220629)) (node (lf 128104984289417) (lf 125359358771296) (lf 128104984289417) (lf 128104984289417)) (node (lf 106115691421873) (lf 9150611976940543574062) (lf 106115691421873) (lf 106115691421873)) (node (lf 68727060930661) (lf 16577822828) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10404369013426501156891) (lf 3277151) (lf 7305757417884556427296) (lf 10404369013426501156891)) (node (lf 855780697969049742) (lf 6641584557038233780252) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121510330785941) (lf 9150666041026793046100) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153054011328954544) (lf 8707601867903835865096) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 52228882915351) (lf 1080950779504255006) (lf 129754184122416) (lf 52228882915351)) (node (lf 1515699) (lf 8264898036627138740254) (lf 1515699) (lf 1515699)) (node (lf 69825498701855) (lf 806234502648332300) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980598971) (lf 8117306059743079727116) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 10134560903) (lf 9482770506747171700928) (lf 8560280120191559106574) (lf 10134560903)) (node (lf 125905692565637) (lf 105564793733166) (lf 1044957166723465310) (lf 125905692565637)) (node (lf 139101174472885) (lf 6862999537914772619308) (lf 139101174472885) (lf 139101174472885)) (node (lf 9076843046387410583718) (lf 936847139790258212) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 99516071190661) (lf 3326257) (lf 96767358402586) (lf 99516071190661)) (node (lf 4094042157) (lf 138554572243056) (lf 4094042157) (lf 4094042157)) (node (lf 9445602264933595545776) (lf 8265096207105371308084) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 138554371768492) (lf 1112516666074136668) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 33537051025421) (lf 3211631) (lf 8560181050895361425440) (lf 33537051025421)) (node (lf 11215908654132681343016) (lf 8412490002516081475612) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6510272597) (lf 9372026976508780085344) (lf 6510272597) (lf 6510272597)) (node (lf 1859795) (lf 127552476479496) (lf 1859795) (lf 1859795))) (node (node (lf 122606218076303) (lf 86871619387416) (lf 122058407919676) (lf 122606218076303)) (node (lf 4362543157) (lf 8855473070163815612446) (lf 4362543157) (lf 4362543157)) (node (lf 8657838175) (lf 1112518859728715788) (lf 8657838175) (lf 8657838175)) (node (lf 141304224653533) (lf 122055186694156) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 756688309476966532) (lf 3178765) (lf 8707583860102396117012) (lf 756688309476966532)) (node (lf 11745419427) (lf 136351522422836) (lf 11745419427) (lf 11745419427)) (node (lf 8523358271) (lf 9150539918246993887276) (lf 8523358271) (lf 8523358271)) (node (lf 62129454227497) (lf 98418102747184) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10268893319) (lf 3522875) (lf 10335666202) (lf 10268893319)) (node (lf 59927477723173) (lf 7084306412609045069848) (lf 59927477723173) (lf 59927477723173)) (node (lf 860231) (lf 9298167921729048674362) (lf 860231) (lf 860231)) (node (lf 62129856946225) (lf 6936615357632695353352) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 103914654638235) (lf 3473785) (lf 7674638258362913259556) (lf 103914654638235)) (node (lf 864788446912544936) (lf 8264979100320919928860) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8120967193) (lf 9372081028500401651824) (lf 8120967193) (lf 8120967193)) (node (lf 16712114389) (lf 1062924286232985608) (lf 16712114389) (lf 16712114389))) (node (node (lf 10625612834976808796184) (lf 105563585773596) (lf 140750776959046) (lf 10625612834976808796184)) (node (lf 16711622825) (lf 7822203205952626606120) (lf 16711622825) (lf 16711622825)) (node (lf 141302345490653) (lf 98415821045774) (lf 141302345490653) (lf 141302345490653)) (node (lf 115457138711704186634616894) (lf 1062926485256241164) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 548899) (lf 70926889525345) (lf 6936714440123032567822) (lf 548899)) (node (lf 1008911880453079192) (lf 138549069316126) (lf 140753327095916) (lf 1008911880453079192)) (node (lf 33539064504365) (lf 9298023796645367906344) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876069) (lf 12013748250) (lf 1876069) (lf 1876069))) (node (node (lf 95668115988614) (lf 3244315) (lf 7674737328758622568468) (lf 95668115988614)) (node (lf 128104447402149) (lf 139650862661696) (lf 128104447402149) (lf 128104447402149)) (node (lf 35738222010401) (lf 8412580084404233699374) (lf 35738222010401) (lf 35738222010401)) (node (lf 1117024664621449384) (lf 14765416540) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 101715631349897) (lf 3211601) (lf 6936714450018637217824) (lf 101715631349897)) (node (lf 4228259887) (lf 9150548914451132366872) (lf 4228259887) (lf 4228259887)) (node (lf 184725470445649) (lf 9372062987713613070400) (lf 184725470445649) (lf 184725470445649)) (node (lf 132507057856689) (lf 6051252706886319079432) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8117414157133615939732) (lf 11677491246) (lf 8191345250811324891172) (lf 8117414157133615939732)) (node (lf 103916265447589) (lf 9150611967044938924060) (lf 103916265447589) (lf 103916265447589)) (node (lf 12839492374438441811996) (lf 1044909887320383496) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141303956185273) (lf 8559982881516640485388) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 9463472261) (lf 141304358772929) (lf 122055320911886) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 102266124582956) (lf 999913473868283984) (lf 88255274378863047984037892)) (node (lf 95509714830349899919622172) (lf 8855473075661373751336) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1099005867797004452) (lf 1112510064977739808) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 83417800140907063963435012) (lf 3457321) (lf 87971265249306) (lf 83417800140907063963435012)) (node (lf 8560081976655523119240) (lf 138553498501216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 141300197744817) (lf 9150666020136072118318) (lf 141300197744817) (lf 141300197744817)) (node (lf 13429734148749317144620) (lf 2023534) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 86871888846994) (lf 3391845) (lf 846764698258341920) (lf 86871888846994)) (node (lf 855780697969049742) (lf 8264898035527627112476) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1098999269653364884) (lf 9372062998708729348180) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023669) (lf 8191147077034557440008) (lf 2023669) (lf 2023669))) (node (node (lf 86441664369572614550798358) (lf 864785690951942188) (lf 8117504237917893689392) (lf 86441664369572614550798358)) (node (lf 2023609) (lf 7895981169550786134046) (lf 2023609) (lf 2023609)) (node (lf 12913153249393756520478) (lf 1112492471449255948) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 70926889492573) (lf 7674638245168773726220) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 13355835527) (lf 9482761497348356702400) (lf 6936669407425293664276) (lf 13355835527)) (node (lf 8412490009117514285188) (lf 125356003328046) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139100905971869) (lf 9297969755648862617644) (lf 139100905971869) (lf 139100905971869)) (node (lf 62129454243941) (lf 1062947929356861476) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 6641530511650192507012) (lf 3473717) (lf 792718204194914330) (lf 6641530511650192507012)) (node (lf 3020201997) (lf 139654889193596) (lf 3020201997) (lf 3020201997)) (node (lf 9445602263833815416992) (lf 9371954894725486215220) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 62129856897071) (lf 122057804071006) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 33537319477269) (lf 3375473) (lf 936836690805915680) (lf 33537319477269)) (node (lf 11216124835161333678120) (lf 9371720694350722990108) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 794711) (lf 9150621013826612281444) (lf 794711) (lf 794711)) (node (lf 2007157) (lf 7674737322161552801800) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140627843104918) (lf 105563317338136) (lf 140750105870396) (lf 8191210140627843104918)) (node (lf 4362543145) (lf 6420241649148895789096) (lf 4362543145) (lf 4362543145)) (node (lf 70925010329633) (lf 806232303759261710) (lf 70925010329633) (lf 70925010329633)) (node (lf 139104664527037) (lf 140746884644876) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 147336437276676) (lf 3293453) (lf 7674584206371291693076) (lf 147336437276676)) (node (lf 15503515783) (lf 116560715481146) (lf 15503515783) (lf 15503515783)) (node (lf 4228243487) (lf 9371909854331165917228) (lf 4228243487) (lf 4228243487)) (node (lf 8121098345) (lf 16577429564) (lf 8121098345) (lf 8121098345))) (node (node (lf 10671546503) (lf 3326269) (lf 8560181047596826542106) (lf 10671546503)) (node (lf 97318390243469) (lf 9150341748868272947224) (lf 97318390243469) (lf 97318390243469)) (node (lf 663561) (lf 9298239979323086733370) (lf 663561) (lf 663561)) (node (lf 70926084202577) (lf 8559928836122088685576) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 121506572230805) (lf 3375485) (lf 103365099356196) (lf 121506572230805)) (node (lf 1080969475564880040) (lf 7822284264148849655836) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6376087635) (lf 806222407751811080) (lf 6376087635) (lf 6376087635)) (node (lf 16980549813) (lf 7674485122781442850828) (lf 16980549813) (lf 16980549813))) (node (node (lf 10625756967207516225560) (lf 131951865233436) (lf 129756331606096) (lf 10625756967207516225560)) (node (lf 8254890043) (lf 9371729708147047514152) (lf 8254890043) (lf 8254890043)) (node (lf 141302345490593) (lf 806234503185203220) (lf 141302345490593) (lf 141302345490593)) (node (lf 1153061708849987774) (lf 8191020979543525720078) (lf 1153061708849987774) (lf 1153061708849987774))))) (node (node (node (node (lf 1335429) (lf 70926621089857) (lf 8707601871202370748430) (lf 1335429)) (node (lf 319523) (lf 98967321215016) (lf 8191345269503022563398) (lf 319523)) (node (lf 68723570860077) (lf 8486457129393218813992) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678076773038304280612) (lf 1112510064575086618) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5570207763) (lf 3490077) (lf 8191291198819703324692) (lf 5570207763)) (node (lf 101716705222821) (lf 126458065109076) (lf 101716705222821) (lf 101716705222821)) (node (lf 35737953509409) (lf 9371810776238875213870) (lf 35737953509409) (lf 35737953509409)) (node (lf 893035) (lf 14899634270) (lf 893035) (lf 893035))) (node (node (lf 828746454143238280) (lf 3178845) (lf 8560027928508030550048) (lf 828746454143238280)) (node (lf 3154436111) (lf 6420178592157042720796) (lf 3154436111) (lf 3154436111)) (node (lf 14295916691) (lf 9150548947436481200212) (lf 14295916691) (lf 14295916691)) (node (lf 141303419314385) (lf 8117288043145546956808) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1302559) (lf 954846689523949592) (lf 1062939679395774500) (lf 1302559)) (node (lf 134702322458773) (lf 9298239962830412316700) (lf 134702322458773) (lf 134702322458773)) (node (lf 123160135106716) (lf 1062947927477813256) (lf 123160135106716) (lf 123160135106716)) (node (lf 1121531563521933496) (lf 87970325725196) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 11074117765) (lf 141304224686305) (lf 140747018862606) (lf 11074117765)) (node (lf 99517413499043) (lf 123156845821996) (lf 8560289170271767347292) (lf 99517413499043)) (node (lf 106115557187741) (lf 9150666016837537234984) (lf 106115557187741) (lf 106115557187741)) (node (lf 61029942616135) (lf 806241101328810020) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 83418980840616371454885892) (lf 3260715) (lf 8707583863400931000346) (lf 83418980840616371454885892)) (node (lf 3959808045) (lf 136354743648356) (lf 3959808045) (lf 3959808045)) (node (lf 106115557105825) (lf 9372080992216517935150) (lf 106115557105825) (lf 106115557105825)) (node (lf 139104396091621) (lf 1112516664597741638) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1286173) (lf 3539303) (lf 122056528871456) (lf 1286173)) (node (lf 62125695688749) (lf 9297915703657241051164) (lf 62125695688749) (lf 62125695688749)) (node (lf 6376054855) (lf 9371954913417183887446) (lf 6376054855) (lf 6376054855)) (node (lf 2007219) (lf 7305757404690416893960) (lf 2007219) (lf 2007219))) (node (node (lf 122606352326811) (lf 1080959575597277230) (lf 8560280138883256778800) (lf 122606352326811)) (node (lf 1564839) (lf 8855220868584682405918) (lf 1564839) (lf 1564839)) (node (lf 140202833862815) (lf 16577036300) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852675792889672658419804) (lf 103363488743436) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1122313) (lf 3260675) (lf 6051252713483388846100) (lf 1122313)) (node (lf 1368103) (lf 138550143057966) (lf 1368103) (lf 1368103)) (node (lf 9298023808194401697948) (lf 9297996777246626889772) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 66528037642343) (lf 12013928496) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7822230220957683957892) (lf 3408183) (lf 8560136011600552755226) (lf 7822230220957683957892)) (node (lf 7315234829) (lf 7822122132363240767512) (lf 7315234829) (lf 7315234829)) (node (lf 1630279) (lf 8855301948771138011194) (lf 1630279) (lf 1630279)) (node (lf 13503584177088541573222) (lf 1153057309863182440) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 51131384602653) (lf 3359091) (lf 8707854082677108604960) (lf 51131384602653)) (node (lf 132503030849709) (lf 8412499009715336232988) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120885273) (lf 9372026978707803340900) (lf 8120885273) (lf 8120885273)) (node (lf 8121131061) (lf 8560226073697495678984) (lf 8121131061) (lf 8121131061))) (node (node (lf 1318945) (lf 131951596797976) (lf 990895279497248828) (lf 1318945)) (node (lf 12953526453) (lf 7822194198753371848744) (lf 12953526453) (lf 12953526453)) (node (lf 70925010313297) (lf 12013649934) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445872513900345131196) (lf 8117504218126684389388) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 94568470126724) (lf 3244303) (lf 103364025614356) (lf 94568470126724)) (node (lf 31339370061861) (lf 131953878499386) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953575599) (lf 9298167914032467279916) (lf 12953575599) (lf 12953575599)) (node (lf 132506789404901) (lf 1112510066856788028) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1253401) (lf 3440961) (lf 8191291202118238208026) (lf 1253401)) (node (lf 130304007577741) (lf 7822194189957278826520) (lf 130304007577741) (lf 130304007577741)) (node (lf 745539) (lf 9298113881832055013440) (lf 745539) (lf 745539)) (node (lf 62129722695729) (lf 7674512142180183867400) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 88521223348365) (lf 3539325) (lf 8707709969688055742500) (lf 88521223348365)) (node (lf 483379) (lf 8855392004271011168284) (lf 483379) (lf 483379)) (node (lf 1810525) (lf 806234502379896840) (lf 1810525) (lf 1810525)) (node (lf 991351) (lf 81373255860236) (lf 991351) (lf 991351))) (node (node (lf 123705863954589) (lf 92369580261406) (lf 127558113624156) (lf 123705863954589)) (node (lf 138001394393243) (lf 9150395800859894513704) (lf 138001394393243) (lf 138001394393243)) (node (lf 141302345375905) (lf 9932529684) (lf 141302345375905) (lf 141302345375905)) (node (lf 70927023841393) (lf 7674539167076483022862) (lf 70927023841393) (lf 70927023841393)))))) (node (node (node (node (node (lf 286725) (lf 70927023808577) (lf 6493974567954688507918) (lf 286725)) (node (lf 123705863938201) (lf 105563719991326) (lf 129757271130206) (lf 123705863938201)) (node (lf 1126003273486450842) (lf 7896044225443127574568) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1153045214564843680) (lf 990890334245060628) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1171471) (lf 3195157) (lf 114359142055956) (lf 1171471)) (node (lf 57727649128457) (lf 117660629778496) (lf 57727649128457) (lf 57727649128457)) (node (lf 17114325179) (lf 9150620983040286703660) (lf 17114325179) (lf 17114325179)) (node (lf 132506789388457) (lf 13288529990) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2214797321) (lf 3408201) (lf 8560289133987883630618) (lf 2214797321)) (node (lf 846773498580074636) (lf 7822203197156533583896) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1827025) (lf 9150593972437638709312) (lf 1827025) (lf 1827025)) (node (lf 70926084153393) (lf 6493947543058389352456) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 121508719763613) (lf 3473791) (lf 127554355527716) (lf 121508719763613)) (node (lf 1466515) (lf 8855401011470265925660) (lf 1466515) (lf 1466515)) (node (lf 53332555767837) (lf 12013600776) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023655) (lf 5903651734897633214476) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1089541) (lf 141304359002353) (lf 8707655914397899292686) (lf 1089541)) (node (lf 1017911383462019235) (lf 126455112319016) (lf 1062958371093446726) (lf 1017911383462019235)) (node (lf 35738221912093) (lf 8265105207707556298792) (lf 35738221912093) (lf 35738221912093)) (node (lf 134706081112293) (lf 1112485875721568288) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 14161207443) (lf 3277089) (lf 8707854076080038838292) (lf 14161207443)) (node (lf 128104447385737) (lf 131955757547606) (lf 128104447385737) (lf 128104447385737)) (node (lf 96718788228421268288176160) (lf 9371900848231422787630) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 68727060930667) (lf 15570231400) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 50031738724379) (lf 3342685) (lf 8191147090228696973344) (lf 50031738724379)) (node (lf 91277957943850287122137102) (lf 9371657643955939688476) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7852499029) (lf 9150611997831264501844) (lf 7852499029) (lf 7852499029)) (node (lf 1153054011597586608) (lf 90169080578056) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 34636831121423) (lf 1008892084880957468) (lf 120958090969136) (lf 34636831121423)) (node (lf 9002857884217955877012) (lf 6420223629252828135454) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332690034719) (lf 806229005090111500) (lf 53332690034719) (lf 53332690034719)) (node (lf 8523833435) (lf 6936714439023520940044) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 2617368583) (lf 141303956119745) (lf 8191291195521168441358) (lf 2617368583)) (node (lf 125905424130181) (lf 139649520484396) (lf 9445777921807710224476) (lf 125905424130181)) (node (lf 139100906021037) (lf 6641611587432091074604) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108608413863) (lf 11006828580) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 117108525670547) (lf 3211569) (lf 8117306067439661121562) (lf 117108525670547)) (node (lf 1342130966965370914) (lf 138553901154406) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 141300197695649) (lf 8265006135112823734324) (lf 141300197695649) (lf 141300197695649)) (node (lf 1135039063399366828) (lf 135803645575248) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 15944730714125) (lf 3309933) (lf 7674737335355692335136) (lf 15944730714125)) (node (lf 62125695672361) (lf 7822194192156302082076) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108003719927611542) (lf 8855473106447699329120) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056419) (lf 114358336749576) (lf 2056419) (lf 2056419))) (node (node (lf 87421577519247) (lf 1080987063388209219) (lf 108864268189756) (lf 87421577519247)) (node (lf 2023575) (lf 9298113863140357341214) (lf 2023575) (lf 2023575)) (node (lf 70925010329693) (lf 1044933529236733964) (lf 70925010329693) (lf 70925010329693)) (node (lf 139105067180221) (lf 108861046964236) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 756688309476966532) (lf 3383707) (lf 7674566191972782178324) (lf 756688309476966532)) (node (lf 11745435815) (lf 125356405981236) (lf 11745435815) (lf 11745435815)) (node (lf 4362592315) (lf 8265096202707324796972) (lf 4362592315) (lf 4362592315)) (node (lf 7047274537) (lf 999897535378866224) (lf 7047274537) (lf 7047274537))) (node (node (lf 5838725143) (lf 3391803) (lf 122056126218266) (lf 5838725143)) (node (lf 59927477755949) (lf 6420178589958019465240) (lf 59927477755949) (lf 59927477755949)) (node (lf 663623) (lf 8855392020763685584954) (lf 663623) (lf 663623)) (node (lf 62129856946281) (lf 630578722004631560) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 85837127663781805736280084) (lf 3408249) (lf 9445732852826087604256) (lf 85837127663781805736280084)) (node (lf 132503030833321) (lf 7896017197248293535772) (lf 132503030833321) (lf 132503030833321)) (node (lf 696345) (lf 9298276032309361573990) (lf 696345) (lf 696345)) (node (lf 7852564533) (lf 999873891449683976) (lf 7852564533) (lf 7852564533))) (node (node (lf 35736342732825) (lf 94568469331996) (lf 127556637229126) (lf 35736342732825)) (node (lf 12953526425) (lf 6641611585233067819048) (lf 12953526425) (lf 12953526425)) (node (lf 8657838113) (lf 1044933529370951694) (lf 8657838113) (lf 8657838113)) (node (lf 2089087) (lf 8560289126291302236172) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 548871) (lf 70926889590897) (lf 8117288046444081840142) (lf 548871)) (node (lf 1008894837821505688) (lf 125354929586206) (lf 15570157672) (lf 1008894837821505688)) (node (lf 35738222026797) (lf 9371783751342576058408) (lf 35738222026797) (lf 35738222026797)) (node (lf 15369789603) (lf 806241100657721370) (lf 15369789603) (lf 15369789603))) (node (node (lf 148437157003279) (lf 3326229) (lf 129752305074196) (lf 148437157003279)) (node (lf 89464347826477860678565896) (lf 131954281152576) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 9371810785588751483038) (lf 9372080991117006307372) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1080992019110461608) (lf 13959618640) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 88520954912905) (lf 3293515) (lf 9445777885523826507802) (lf 88520954912905)) (node (lf 1062952877763625100) (lf 8265096191712208519192) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1826959) (lf 9298239982621621616704) (lf 1826959) (lf 1826959)) (node (lf 111225898279995991730552880) (lf 8191047997842755108872) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 121508719730829) (lf 3309953) (lf 8707755005684329529380) (lf 121508719730829)) (node (lf 93091568025198314593337380) (lf 9298167905236374257692) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12839366271999406669852) (lf 990890333439754248) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 113643749955258445950943288) (lf 7674539165976971395084) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1409392645) (lf 141304358969569) (lf 108861181181966) (lf 1409392645)) (node (lf 55528894308389) (lf 139649252048936) (lf 990906274613526608) (lf 55528894308389)) (node (lf 68723570810909) (lf 8486529186987256873000) (lf 68723570810909) (lf 68723570810909)) (node (lf 1099008067021611234) (lf 10738393120) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 29138736029715) (lf 3309861) (lf 6051252716781923729434) (lf 29138736029715)) (node (lf 128105521160329) (lf 126458870415456) (lf 128105521160329) (lf 128105521160329)) (node (lf 106115691421857) (lf 9371972905825460846638) (lf 106115691421857) (lf 106115691421857)) (node (lf 68727060930605) (lf 901171) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10404369013426366930962) (lf 3318163) (lf 8117414157129253093408) (lf 10404369013426366930962)) (node (lf 104465417232550) (lf 6862945485923151052828) (lf 104465417232550) (lf 104465417232550)) (node (lf 134705007206549) (lf 9298239993616737894484) (lf 134705007206549) (lf 134705007206549)) (node (lf 1007733) (lf 9445471630853560107016) (lf 1007733) (lf 1007733))) (node (node (lf 34636696870927) (lf 864783491928686632) (lf 11812061232) (lf 34636696870927)) (node (lf 1564857) (lf 8855193846986918133790) (lf 1564857) (lf 1564857)) (node (lf 69825364451359) (lf 806241099718197260) (lf 69825364451359) (lf 69825364451359)) (node (lf 17114816699) (lf 8191093036038052151308) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 11208302727) (lf 9482770506747171569856) (lf 8707863079980758712334) (lf 11208302727)) (node (lf 125906229436549) (lf 116559910174766) (lf 1062971565232980062) (lf 125906229436549)) (node (lf 106115557073053) (lf 7084360466799689891884) (lf 106115557073053) (lf 106115557073053)) (node (lf 1108013067185733798) (lf 990890335318802468) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 117108257235077) (lf 3375413) (lf 7674638252865355120666) (lf 117108257235077)) (node (lf 3288702989) (lf 139654083887216) (lf 3288702989) (lf 3288702989)) (node (lf 9445602264933595545760) (lf 8855392017465150701620) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 69826572574827) (lf 120958292443228) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 51129237069837) (lf 3285391) (lf 8117504229121800667168) (lf 51129237069837)) (node (lf 91882494649641645491191848) (lf 8855211860285916020764) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 712789) (lf 9298276029010826690656) (lf 712789) (lf 712789)) (node (lf 1859763) (lf 129751499767816) (lf 1859763) (lf 1859763))) (node (node (lf 122608365592731) (lf 92369177608216) (lf 127555966140476) (lf 122608365592731)) (node (lf 3825639465) (lf 9298194927933650157598) (lf 3825639465) (lf 3825639465)) (node (lf 6510338081) (lf 98415686828044) (lf 6510338081) (lf 6510338081)) (node (lf 141304224653501) (lf 127552744914956) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 92369178402950) (lf 3195149) (lf 720657311621971988) (lf 92369178402950)) (node (lf 15503515811) (lf 138550545711156) (lf 15503515811) (lf 15503515811)) (node (lf 4228341807) (lf 9298113870836938735660) (lf 4228341807) (lf 4228341807)) (node (lf 8121032805) (lf 12616958003) (lf 8121032805) (lf 8121032805))) (node (node (lf 14429659287) (lf 3178813) (lf 140747824168986) (lf 14429659287)) (node (lf 59926403915789) (lf 7822176175558769311768) (lf 59926403915789) (lf 59926403915789)) (node (lf 581641) (lf 8486529196882861523002) (lf 581641) (lf 581641)) (node (lf 70926084202601) (lf 78074452492296) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 121506840682651) (lf 3539321) (lf 8117360116132747804708) (lf 121506840682651)) (node (lf 8855301943827497320616) (lf 8412553052910864777244) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 991257) (lf 9372081032898448162936) (lf 991257) (lf 991257)) (node (lf 16712114357) (lf 6051171644292049518604) (lf 16712114357) (lf 16712114357))) (node (node (lf 10625756950164884652056) (lf 116558702215196) (lf 120960238452816) (lf 10625756950164884652056)) (node (lf 16711622809) (lf 8412499016312405999656) (lf 16711622809) (lf 16711622809)) (node (lf 123710025212065) (lf 1153019920428040206) (lf 123710025212065) (lf 123710025212065)) (node (lf 1153061709118619870) (lf 1152998479011627020) (lf 1153061709118619870) (lf 1153061709118619870))))) (node (node (node (node (lf 9518817198302440767492) (lf 70926889525313) (lf 90169483231246) (lf 9518817198302440767492)) (node (lf 1008911880453062808) (lf 139648580960286) (lf 17180917870) (lf 1008911880453062808)) (node (lf 33539064504349) (lf 9371810772940340330536) (lf 33539064504349) (lf 33539064504349)) (node (lf 59930162520101) (lf 16577151002) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 1204243) (lf 3277083) (lf 8117459186528457113620) (lf 1204243)) (node (lf 97318121824393) (lf 117661971955796) (lf 97318121824393) (lf 97318121824393)) (node (lf 35738221944865) (lf 8486367060699206123566) (lf 35738221944865) (lf 35738221944865)) (node (lf 7449976939) (lf 14764925020) (lf 7449976939) (lf 7449976939))) (node (node (lf 6789122479188201341064) (lf 3260753) (lf 90170691190816) (lf 6789122479188201341064)) (node (lf 3288719375) (lf 9150593950447406153752) (lf 3288719375) (lf 3288719375)) (node (lf 16175079633) (lf 9372081002112122585152) (lf 16175079633) (lf 16175079633)) (node (lf 141303419347153) (lf 6493974564656153624584) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 8117414157133615939724) (lf 15033172035) (lf 8707854084876131860516) (lf 8117414157133615939724)) (node (lf 103916265447573) (lf 9298185919634883772444) (lf 103916265447573) (lf 103916265447573)) (node (lf 139103322218709) (lf 1044933528968298504) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153058410315284712) (lf 693631315811188748) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 10000343173) (lf 141304224751857) (lf 127552879132686) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 105564659515436) (lf 9445732879214366670928) (lf 88255274414894044026257412)) (node (lf 95509714830349899516968988) (lf 9150620980841263448104) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1099008066820260004) (lf 1112516662047604768) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 83418980732527781374738436) (lf 3162411) (lf 8117288053041151606810) (lf 83418980732527781374738436)) (node (lf 8560118005452542083208) (lf 139653010145376) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 141300197744801) (lf 9298239972726016966702) (lf 141300197744801) (lf 141300197744801)) (node (lf 13429788193594314407980) (lf 17181335680) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 102265185861787) (lf 3408231) (lf 108862389141536) (lf 102265185861787)) (node (lf 104465350049934) (lf 8486258964412544385052) (lf 104465350049934) (lf 104465350049934)) (node (lf 134154714497172) (lf 9372081013107238862932) (lf 134154714497172) (lf 134154714497172)) (node (lf 2056437) (lf 8560081958509419560968) (lf 2056437) (lf 2056437))) (node (node (lf 88521357615255) (lf 1080958476085649452) (lf 8191291214212866113584) (lf 88521357615255)) (node (lf 1564851) (lf 8264916051025648255006) (lf 1564851) (lf 1564851)) (node (lf 12913288357932669026334) (lf 9395658764) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 70926889492541) (lf 8117360102938608271372) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 13355901063) (lf 3162371) (lf 84672327663636) (lf 13355901063)) (node (lf 8412526037914533249156) (lf 126455514972206) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139100905906333) (lf 7084387488397454164012) (lf 139100905906333) (lf 139100905906333)) (node (lf 66527500755045) (lf 98417297440804) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7822122132367603810436) (lf 3506485) (lf 103364428267546) (lf 7822122132367603810436)) (node (lf 7315234853) (lf 6420169582758764707864) (lf 7315234853) (lf 7315234853)) (node (lf 581699) (lf 9298239976024551850036) (lf 581699) (lf 581699)) (node (lf 69826572574767) (lf 1153057309192093790) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 51129505521685) (lf 3441009) (lf 9445669802431304302624) (lf 51129505521685)) (node (lf 11216124835161333661736) (lf 6862972507520915324956) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8120967255) (lf 9298194966416557129828) (lf 8120967255) (lf 8120967255)) (node (lf 8389599349) (lf 8560181037701221892104) (lf 8389599349) (lf 8389599349))) (node (node (lf 8191210140627843104910) (lf 116558433779736) (lf 8117459208518689669180) (lf 8191210140627843104910)) (node (lf 8120705081) (lf 6641602578033813061672) (lf 8120705081) (lf 8120705081)) (node (lf 6510321745) (lf 806234502782550030) (lf 6510321745) (lf 6510321745)) (node (lf 139104664395965) (lf 8191246158425383026700) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 147337511018500) (lf 3326221) (lf 96766955749396) (lf 147337511018500)) (node (lf 8486285992611741450374) (lf 123157785346106) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8523341871) (lf 8412724198492798189612) (lf 8523341871) (lf 8523341871)) (node (lf 66528037642281) (lf 891816092325429308) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14429708439) (lf 3350935) (lf 8707755000186771390490) (lf 14429708439)) (node (lf 130304007577765) (lf 9371702677753190219800) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047094281) (lf 9298276008120105762874) (lf 7047094281) (lf 7047094281)) (node (lf 70926084202545) (lf 6051198663690790535176) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 103914386186381) (lf 3391869) (lf 7305757420083579682852) (lf 103914386186381)) (node (lf 1080969475564863656) (lf 7896161312436369653788) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8255168603) (lf 806225706286743560) (lf 8255168603) (lf 8255168603)) (node (lf 16443547861) (lf 5682263784414951669772) (lf 16443547861) (lf 16443547861))) (node (node (lf 10625756967207516209176) (lf 136349911810076) (lf 13959544912) (lf 10625756967207516209176)) (node (lf 94905178124558541550665754) (lf 6862999535715749363752) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345474257) (lf 806241100255068180) (lf 141302345474257) (lf 141302345474257)) (node (lf 1148555360443547838) (lf 666610817558544398) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1204359) (lf 70926084087873) (lf 96766553096206) (lf 1204359)) (node (lf 811043) (lf 102265856147496) (lf 8560280150977884684358) (lf 811043)) (node (lf 68723570860061) (lf 8855392010868080934952) (lf 68723570860061) (lf 68723570860061)) (node (lf 13134604255219359170596) (lf 1112511164086730778) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 10134659219) (lf 3522845) (lf 8560226080294565445652) (lf 10134659219)) (node (lf 97318121808009) (lf 131955623329876) (lf 97318121808009) (lf 97318121808009)) (node (lf 70922862469153) (lf 8265096203806836424750) (lf 70922862469153) (lf 70922862469153)) (node (lf 8255299691) (lf 14899142750) (lf 8255299691) (lf 8255299691))) (node (node (lf 828750302635278472) (lf 3195229) (lf 96767761055776) (lf 828750302635278472)) (node (lf 4228243471) (lf 6862900449926877265948) (lf 4228243471) (lf 4228243471)) (node (lf 14430134419) (lf 8486511196778003169364) (lf 14430134419) (lf 14430134419)) (node (lf 141303419314353) (lf 8560009900915381501960) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 18144022454287) (lf 756690503801831452) (lf 103365904662576) (lf 18144022454287)) (node (lf 6936804533563976614036) (lf 9372026939125384740892) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1135030266232471708) (lf 98415418392584) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1153058410315186360) (lf 8117288045344570212364) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 11074183301) (lf 141304224686273) (lf 8191246159524894654478) (lf 11074183301)) (node (lf 125906229436579) (lf 125355869110316) (lf 8707863122861712195676) (lf 125906229436579)) (node (lf 139101174472891) (lf 9372026945722454507560) (lf 139101174472891) (lf 139101174472891)) (node (lf 108203214782563847118798886) (lf 792723702357032996) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 83418980840616371656237060) (lf 3309867) (lf 6493992588950267789338) (lf 83418980840616371656237060)) (node (lf 1342104577880981538) (lf 138553766936676) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 141300197728433) (lf 7084387492795500675124) (lf 141300197728433) (lf 141300197728433)) (node (lf 132507057823917) (lf 1062958375723958342) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 18143888236565) (lf 3178861) (lf 127554087092256) (lf 18143888236565)) (node (lf 35737416622121) (lf 6420241642551826022428) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609976631495) (lf 9372026971011221946454) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056439) (lf 8117414143935113560072) (lf 2056439) (lf 2056439))) (node (node (lf 88521357582479) (lf 954862082686738484) (lf 990888682427482160) (lf 88521357582479)) (node (lf 1564823) (lf 9297942726354516951070) (lf 1564823) (lf 1564823)) (node (lf 1144037465621446814) (lf 936847138179645452) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 114852675792889672658419772) (lf 7305757406889440149516) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2751668233) (lf 3293443) (lf 6493974571253223391252) (lf 2751668233)) (node (lf 3154452519) (lf 139649654702126) (lf 3154452519) (lf 3154452519)) (node (lf 9298023808194401632412) (lf 7896071249239915102252) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7584161895) (lf 16577331248) (lf 7584161895) (lf 7584161895))) (node (node (lf 7822230220957885309060) (lf 3424567) (lf 846761399723458586) (lf 7822230220957885309060)) (node (lf 33538393350181) (lf 7895909108658213191704) (lf 33538393350181) (lf 33538393350181)) (node (lf 6912925767) (lf 9298023806540972556346) (lf 6912925767) (lf 6912925767)) (node (lf 13503521126143666995246) (lf 129754385465452) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 33537050976269) (lf 3391859) (lf 990879886334459936) (lf 33537050976269)) (node (lf 106114751783081) (lf 8855220867485170778140) (lf 106114751783081) (lf 106114751783081)) (node (lf 794709) (lf 9298276031209849946212) (lf 794709) (lf 794709)) (node (lf 8389566565) (lf 936823496666382344) (lf 8389566565) (lf 8389566565))) (node (node (lf 35736342749213) (lf 138548666662936) (lf 8707908141265799938108) (lf 35736342749213)) (node (lf 12416622761) (lf 8264916056523206393896) (lf 12416622761) (lf 12416622761)) (node (lf 53332555735073) (lf 9530433550) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445872513900345000124) (lf 8191291194421656813580) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10470137988) (lf 3260687) (lf 8117414150532183326740) (lf 10470137988)) (node (lf 26940786647049) (lf 136351925076026) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575583) (lf 9371954890327439704108) (lf 12953575583) (lf 12953575583)) (node (lf 136904835916005) (lf 1112516663926652988) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 18143619768329) (lf 3522881) (lf 936833392271032346) (lf 18143619768329)) (node (lf 103915460010125) (lf 9150359763266782461976) (lf 103915460010125) (lf 103915460010125)) (node (lf 876611) (lf 9371900858127027437632) (lf 876611) (lf 876611)) (node (lf 70926084186193) (lf 8191020976244990836744) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 103914654638229) (lf 3359103) (lf 108862657576996) (lf 103914654638229)) (node (lf 417827) (lf 9150539909450900865052) (lf 417827) (lf 417827)) (node (lf 68725987057755) (lf 738665113665699848) (lf 68725987057755) (lf 68725987057755)) (node (lf 1040503) (lf 7674512144379207122956) (lf 1040503) (lf 1040503))) (node (node (lf 106113677910169) (lf 94568603549726) (lf 129757136912476) (lf 106113677910169)) (node (lf 138001528610971) (lf 9297969753449839362088) (lf 138001528610971) (lf 138001528610971)) (node (lf 1153045214564942032) (lf 12013699092) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023841377) (lf 8117261024846317568014) (lf 70927023841377) (lf 70927023841377)))))) (node (node (node (node (node (lf 548869) (lf 70927023743073) (lf 6936696425724523053070) (lf 548869)) (node (lf 123708011454621) (lf 116558836432926) (lf 14899069022) (lf 123708011454621)) (node (lf 1126004372998078618) (lf 8264979106917989695528) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1153045214430625952) (lf 1062947928283119636) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 25840603750407) (lf 3227925) (lf 120956211920916) (lf 25840603750407)) (node (lf 89464347826477860678582308) (lf 123158187999296) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12819226783) (lf 9298239971626505338924) (lf 12819226783) (lf 12819226783)) (node (lf 136904835899561) (lf 16577511494) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 88520954929301) (lf 3162443) (lf 8707863086577828479002) (lf 88520954929301)) (node (lf 1062952877965025444) (lf 8264925054926368129048) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1712271) (lf 9298167925027583557696) (lf 1712271) (lf 1712271)) (node (lf 62129454063665) (lf 6936669400828223897608) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 103914386137229) (lf 3539327) (lf 129753378816036) (lf 103914386137229)) (node (lf 1482805) (lf 9371909845535072895004) (lf 1482805) (lf 1482805)) (node (lf 68725987057693) (lf 16577003528) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023639) (lf 6493947545257412608012) (lf 2023639) (lf 2023639)))) (node (node (node (lf 872488965) (lf 141304359002337) (lf 103363622961166) (lf 872488965)) (node (lf 1351717) (lf 131952670539816) (lf 1153030364848832582) (lf 1351717)) (node (lf 68723839311917) (lf 9150548923247225389096) (lf 68723839311917) (lf 68723839311917)) (node (lf 130307766132901) (lf 1112492472791433248) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 14161240211) (lf 3326241) (lf 990873289264693268) (lf 14161240211)) (node (lf 101716705222793) (lf 138552827412566) (lf 101716705222793) (lf 101716705222793)) (node (lf 96718788228421268019740704) (lf 8855446057362144362542) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 62129722712109) (lf 16577790056) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 10404224882845128286226) (lf 3162463) (lf 8707655924293503942688) (lf 10404224882845128286226)) (node (lf 97318524477583) (lf 6346436651858344083484) (lf 97318524477583) (lf 97318524477583)) (node (lf 6241820693) (lf 9150621005030519259220) (lf 6241820693) (lf 6241820693)) (node (lf 1085497268139327664) (lf 7674584199774221926408) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 52229017165839) (lf 1080949679992627228) (lf 122057602613296) (lf 52229017165839)) (node (lf 516153) (lf 7084306415907579953182) (lf 516153) (lf 516153)) (node (lf 69825498701911) (lf 806232303625043980) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523833403) (lf 90169349013516) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4764852231) (lf 141303419248833) (lf 936826795201265678) (lf 4764852231)) (node (lf 99517413499013) (lf 98967723868206) (lf 1062970465721352284) (lf 99517413499013)) (node (lf 106115557138605) (lf 7084333445201925619756) (lf 106115557138605) (lf 106115557138605)) (node (lf 1108013067185963206) (lf 16577232932) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 99516339658901) (lf 3260721) (lf 8707601877799440515098) (lf 99516339658901)) (node (lf 1417261) (lf 139653412798566) (lf 1417261) (lf 1417261)) (node (lf 141300197630113) (lf 8855301945472603127860) (lf 141300197630113) (lf 141300197630113)) (node (lf 131957302001836) (lf 1153035865829670992) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 33537051025429) (lf 3342701) (lf 8117459193125526880288) (lf 33537051025429)) (node (lf 62126769446957) (lf 7895981168451274506268) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568553853078) (lf 9150666047623862812768) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056403) (lf 120955406614536) (lf 2056403) (lf 2056403))) (node (node (lf 122606218076311) (lf 1144037459110920259) (lf 114361826410556) (lf 122606218076311)) (node (lf 9076653869361316282518) (lf 8412724190796216795166) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690051105) (lf 1112516660705427468) (lf 53332690051105) (lf 53332690051105)) (node (lf 139105067049149) (lf 114358605185036) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 83572078723204) (lf 3178761) (lf 8117288049742616723476) (lf 83572078723204)) (node (lf 11342766215) (lf 126455917625396) (lf 11342766215) (lf 11342766215)) (node (lf 4362592303) (lf 8486457131592242069548) (lf 4362592303) (lf 4362592303)) (node (lf 66528037642341) (lf 1044933531652653104) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10268893331) (lf 3440955) (lf 127553684439066) (lf 10268893331)) (node (lf 59926672416781) (lf 6420223625954293252120) (lf 59926672416781) (lf 59926672416781)) (node (lf 7047094343) (lf 9150539925943575281722) (lf 7047094343) (lf 7047094343)) (node (lf 70926084202605) (lf 5460875831733246869512) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 88521223397525) (lf 3424633) (lf 96768029491236) (lf 88521223397525)) (node (lf 132504104607917) (lf 9371756723147742019612) (lf 132504104607917) (lf 132504104607917)) (node (lf 991329) (lf 9298276037806919712880) (lf 991329) (lf 991329)) (node (lf 16980582645) (lf 8707908112678497615880) (lf 16980582645) (lf 16980582645))) (node (node (lf 53330676293661) (lf 95667980976156) (lf 129755660517446) (lf 53330676293661)) (node (lf 16711688377) (lf 6862972514117985091624) (lf 16711688377) (lf 16711688377)) (node (lf 70925010214945) (lf 1112516660839645198) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023726687) (lf 999876090472939532) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 286739) (lf 70926889590881) (lf 8560009904213916385294) (lf 286739)) (node (lf 8265006124671624773784) (lf 131951999451166) (lf 140753058660456) (lf 8265006124671624773784)) (node (lf 35738222026781) (lf 8265006128515753967656) (lf 35738222026781) (lf 35738222026781)) (node (lf 15504007331) (lf 1112485875318915098) (lf 15504007331) (lf 15504007331))) (node (node (lf 1215997190170861574) (lf 3162395) (lf 9933013012) (lf 1215997190170861574)) (node (lf 97318121824421) (lf 136352327729216) (lf 97318121824421) (lf 97318121824421)) (node (lf 1581121) (lf 8412526041208705155118) (lf 1581121) (lf 1581121)) (node (lf 1117020816129425576) (lf 16577593424) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 101715631349909) (lf 3342667) (lf 1062934181837635610) (lf 101715631349909)) (node (lf 8707709976289488437388) (lf 8855392002071987912728) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122059750949006) (lf 9372026958916594040896) (lf 122059750949006) (lf 122059750949006)) (node (lf 141303419347177) (lf 8559982879317617229832) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 6936696433977169445004) (lf 10201096216) (lf 8191291207615796346916) (lf 6936696433977169445004)) (node (lf 93091568025198314593337364) (lf 9371954881531346681884) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12839492374438441861148) (lf 999873890375589896) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141303956283625) (lf 8117261023746805940236) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 2483134469) (lf 141304358969537) (lf 114358739402766) (lf 2483134469)) (node (lf 55528894341157) (lf 95669054717996) (lf 9445723872015111913552) (lf 55528894341157)) (node (lf 68723570745373) (lf 8855464068462118993960) (lf 68723570745373) (lf 68723570745373)) (node (lf 9003074085041039229092) (lf 16577200160) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 46732801155093) (lf 3375401) (lf 6493974574551758274586) (lf 46732801155093)) (node (lf 6789194545579406164104) (lf 131956428636256) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 141300197744829) (lf 9150620984139798331438) (lf 141300197744829) (lf 141300197744829)) (node (lf 68726792429613) (lf 1466478) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10404369013426501148690) (lf 3342687) (lf 8191201133424225517600) (lf 10404369013426501148690)) (node (lf 96768768655502) (lf 7084306414808068325404) (lf 96768768655502) (lf 96768768655502)) (node (lf 134155184283858) (lf 9372026969911710318676) (lf 134155184283858) (lf 134155184283858)) (node (lf 958563) (lf 96766150443016) (lf 958563) (lf 958563))) (node (node (lf 52228882915343) (lf 1116985074618228776) (lf 140749300564016) (lf 52228882915343)) (node (lf 1515687) (lf 9297915704756752678942) (lf 1515687) (lf 1515687)) (node (lf 69825364418591) (lf 1112485874379390988) (lf 69825364418591) (lf 69825364418591)) (node (lf 139654890217658) (lf 8707601870102859120652) (lf 139654890217658) (lf 139654890217658)))) (node (node (node (lf 13355786375) (lf 9482770506746634698944) (lf 999877189984567310) (lf 13355786375)) (node (lf 6641602578041397330052) (lf 117659421818926) (lf 1153043558988365918) (lf 6641602578041397330052)) (node (lf 139101174472877) (lf 7822230229749414133804) (lf 139101174472877) (lf 139101174472877)) (node (lf 1108012517094375590) (lf 999897534573559844) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 117110136316053) (lf 3391797) (lf 8117360110635189665818) (lf 117110136316053)) (node (lf 7315267629) (lf 138555109113976) (lf 7315267629) (lf 7315267629)) (node (lf 9445602264933595480224) (lf 8855446060660679245876) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 62129856929839) (lf 1153042462899437660) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 51131384569883) (lf 3309935) (lf 8191291205416773091360) (lf 51131384569883)) (node (lf 11216124826914795126824) (lf 9150359765465805717532) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8120885333) (lf 9372063005305799114848) (lf 8120885333) (lf 8120885333)) (node (lf 1728691) (lf 9127706632) (lf 1728691) (lf 1728691))) (node (node (lf 7010483411371519295630) (lf 94568200896536) (lf 129754989428796) (lf 7010483411371519295630)) (node (lf 3825639449) (lf 9298239963929923944478) (lf 3825639449) (lf 3825639449)) (node (lf 70925010329681) (lf 1153019920293822476) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224522429) (lf 129751768203276) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 92369178402948) (lf 3244301) (lf 6936714443421567451156) (lf 92369178402948)) (node (lf 11745419399) (lf 139650057355316) (lf 11745419399) (lf 11745419399)) (node (lf 4228341791) (lf 9371900847131911159852) (lf 4228341791) (lf 4228341791)) (node (lf 66527500738601) (lf 12617932860) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10671546515) (lf 3277117) (lf 7674737332057157451802) (lf 10671546515)) (node (lf 59927477723149) (lf 8264898033328603856920) (lf 59927477723149) (lf 59927477723149)) (node (lf 7047012361) (lf 9298185936127558189114) (lf 7047012361) (lf 7047012361)) (node (lf 62129856913489) (lf 7305550239107557474312) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 86322065875085) (lf 3187075) (lf 8191147092427720228900) (lf 86322065875085)) (node (lf 1080961229026328744) (lf 9150422815860589019164) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6376104027) (lf 98418102820912) (lf 6376104027) (lf 6376104027)) (node (lf 16980549861) (lf 78074720927756) (lf 16980549861) (lf 16980549861))) (node (node (lf 87046201075363972919820312) (lf 123155772080156) (lf 122059750096976) (lf 87046201075363972919820312)) (node (lf 1531963) (lf 9150368779262130241576) (lf 1531963) (lf 1531963)) (node (lf 141302345490641) (lf 806229005626982420) (lf 141302345490641) (lf 141302345490641)) (node (lf 1153061709118619838) (lf 81373390077966) (lf 1153061709118619838) (lf 1153061709118619838))))) (node (node (node (node (lf 1106053) (lf 70926889394241) (lf 7305649321597894688782) (lf 1106053)) (node (lf 1335331) (lf 94569274638376) (lf 8191291226307494019142) (lf 1335331)) (node (lf 68723570860085) (lf 7896161319033439420456) (lf 68723570860085) (lf 68723570860085)) (node (lf 59930430971941) (lf 891811142845382682) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1543675923) (lf 3293467) (lf 8560181044298291658772) (lf 1543675923)) (node (lf 128104984289447) (lf 123159530176596) (lf 128104984289447) (lf 128104984289447)) (node (lf 70922862567473) (lf 8855301942174068244526) (lf 70922862567473) (lf 70922862567473)) (node (lf 7315742819) (lf 16577691740) (lf 7315742819) (lf 7315742819))) (node (node (lf 720660063086346376) (lf 3293521) (lf 7674584212968361459744) (lf 720660063086346376)) (node (lf 7449485359) (lf 9150666008041444212760) (lf 7449485359) (lf 7449485359)) (node (lf 16107962577) (lf 8265105231896812109908) (lf 16107962577) (lf 16107962577)) (node (lf 141303419347121) (lf 6936696422425988169736) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 8117414155484147122316) (lf 16107044931) (lf 8707863092075386617892) (lf 8117414155484147122316)) (node (lf 101716973625493) (lf 9150620974244193681436) (lf 101716973625493) (lf 101716973625493)) (node (lf 139103322218653) (lf 1044909888327450632) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445854497302812360888) (lf 6493974566855176880140) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 11074084997) (lf 141304224751841) (lf 129751902421006) (lf 11074084997)) (node (lf 99517145063587) (lf 116559775957036) (lf 9445777915210640457808) (lf 99517145063587)) (node (lf 106115557187765) (lf 9298194933431208296488) (lf 106115557187765) (lf 106115557187765)) (node (lf 1099008067021611172) (lf 1062947929088426016) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 83418980840616371656237074) (lf 3195179) (lf 8191075029336124031002) (lf 83418980840616371656237074)) (node (lf 8560118009301034123400) (lf 126459138850916) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 106115557171377) (lf 9372026949020989390894) (lf 106115557171377) (lf 106115557171377)) (node (lf 13429788191944845590572) (lf 17181892736) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 102265051635858) (lf 3424615) (lf 114359947362336) (lf 102265051635858)) (node (lf 1450033) (lf 8855193845887406506012) (lf 1450033) (lf 1450033)) (node (lf 134155184283796) (lf 8855446079352376918102) (lf 134155184283796) (lf 134155184283796)) (node (lf 2007267) (lf 8707655911099364409352) (lf 2007267) (lf 2007267))) (node (node (lf 88521357615247) (lf 1144008871808360492) (lf 936845486898937904) (lf 88521357615247)) (node (lf 1466535) (lf 9371720695450234617886) (lf 1466535) (lf 1466535)) (node (lf 12913288357932668993566) (lf 12013633548) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 70926889361469) (lf 8191147079233580695564) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 13356032135) (lf 3195139) (lf 7674539170375017906196) (lf 13356032135)) (node (lf 8412526040113556504708) (lf 131953073193006) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7084401006900703232156) (lf 7822257251347178405932) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7047274597) (lf 1153019921904435236) (lf 7047274597) (lf 7047274597))) (node (node (lf 7822230220957885309074) (lf 3522869) (lf 7305757414586021543962) (lf 7822230220957885309074)) (node (lf 4094009357) (lf 6641530511643681980440) (lf 4094009357) (lf 4094009357)) (node (lf 680003) (lf 9372026952319524274228) (lf 680003) (lf 680003)) (node (lf 69826438324271) (lf 1062977067421630568) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 33537319477261) (lf 3457393) (lf 8191345248612301635616) (lf 33537319477261)) (node (lf 97318524526761) (lf 7822203199355556839452) (lf 97318524526761) (lf 97318524526761)) (node (lf 991319) (lf 9371981942711529554020) (lf 991319) (lf 991319)) (node (lf 8121131109) (lf 8707754990291166740488) (lf 8121131109) (lf 8121131109))) (node (node (lf 8191210140627843072142) (lf 123155503644696) (lf 8560181066288524214332) (lf 8191210140627843072142)) (node (lf 8120639529) (lf 6862963506918730334248) (lf 8120639529) (lf 8120639529)) (node (lf 8657838173) (lf 806241099852414990) (lf 8657838173) (lf 8657838173)) (node (lf 139104127525053) (lf 891789699415851020) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 147337511141389) (lf 3162383) (lf 7674638249566820237332) (lf 147337511141389)) (node (lf 1384489) (lf 125356808634426) (lf 1384489) (lf 1384489)) (node (lf 8523341855) (lf 8855446056262632734764) (lf 8523341855) (lf 8523341855)) (node (lf 7584161833) (lf 1112497972228702268) (lf 7584161833) (lf 7584161833))) (node (node (lf 14429642887) (lf 3375425) (lf 891797395997245466) (lf 14429642887)) (node (lf 103915728511117) (lf 6420241640352802766872) (lf 103915728511117) (lf 103915728511117)) (node (lf 860169) (lf 8265096213702441074752) (lf 860169) (lf 860169)) (node (lf 62129856716849) (lf 6493920521460625080328) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 121506572230797) (lf 3416479) (lf 8117414159328276348964) (lf 121506572230797)) (node (lf 1466419) (lf 8265096193911231774748) (lf 1466419) (lf 1466419)) (node (lf 6376087579) (lf 1112473779482869768) (lf 6376087579) (lf 6376087579)) (node (lf 16443547829) (lf 5903624713299868942348) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521357631641) (lf 138548935098396) (lf 140751448047696) (lf 88521357631641)) (node (lf 105016045559963) (lf 7084360464600666636328) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709890896033) (lf 1112485874916261908) (lf 123709890896033) (lf 123709890896033)) (node (lf 2105473) (lf 6936669404126758780942) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1335431) (lf 116061638510497148659695712) (lf 7305703364793423233038) (lf 1335431)) (node (lf 11208532131) (lf 105564391079976) (lf 990900777055387718) (lf 11208532131)) (node (lf 35738221977645) (lf 9150539916047970631720) (lf 35738221977645) (lf 35738221977645)) (node (lf 130307766132963) (lf 1112516661644951578) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 10403094675) (lf 3440927) (lf 936830093736149012) (lf 10403094675)) (node (lf 128104984289445) (lf 138552693194836) (lf 128104984289445) (lf 128104984289445)) (node (lf 96716463925156082222497824) (lf 8855392014166615818286) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 909419) (lf 16577708126) (lf 909419) (lf 909419))) (node (node (lf 828750302635262088) (lf 3244381) (lf 7305703374689027883040) (lf 828750302635262088)) (node (lf 7449600047) (lf 7822131141761518780444) (lf 7449600047) (lf 7449600047)) (node (lf 117661972979858) (lf 8855446078252865290324) (lf 117661972979858) (lf 117661972979858)) (node (lf 132506789224625) (lf 8707583853505326350344) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 52229017165851) (lf 774704902311346204) (lf 8707709976285125509168) (lf 52229017165851)) (node (lf 9002857885867424759972) (lf 9298275991627431346204) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 138553499295900) (lf 1153019920025387016) (lf 138553499295900) (lf 138553499295900)) (node (lf 2056315) (lf 8560009903114404757516) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1105927) (lf 141304224555201) (lf 891790798927478798) (lf 1105927)) (node (lf 99517413531813) (lf 131952938975276) (lf 999920070938050652) (lf 99517413531813)) (node (lf 103916399665325) (lf 9298275998224501112872) (lf 103916399665325) (lf 103916399665325)) (node (lf 108203214755541699262988326) (lf 846775147242684452) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 99516071190675) (lf 3326251) (lf 90170288537626) (lf 99516071190675)) (node (lf 1342130966160048162) (lf 139653278580836) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 141300197728417) (lf 8264979113515059462196) (lf 141300197728417) (lf 141300197728417)) (node (lf 139104396091565) (lf 1044949474772582480) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 18143888236557) (lf 3195245) (lf 129753110380576) (lf 18143888236557)) (node (lf 62125695688745) (lf 6641602571436743295004) (lf 62125695688745) (lf 62125695688745)) (node (lf 118211661586583) (lf 9372081014206750490710) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023651) (lf 8560136001704948105224) (lf 2023651) (lf 2023651))) (node (node (lf 122606352326807) (lf 1008911876090257472) (lf 8560289146082511536176) (lf 122606352326807)) (node (lf 2023615) (lf 8855301933377975222302) (lf 2023615) (lf 2023615)) (node (lf 1843297) (lf 990890333708189708) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658288700) (lf 8117414146134136815628) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 9740061028098481635332) (lf 3318163) (lf 6936696429023057936404) (lf 9740061028098481635332)) (node (lf 6912548903) (lf 102266661453876) (lf 6912548903) (lf 6912548903)) (node (lf 9298010295745849426076) (lf 8412580083304722071596) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 62129454243881) (lf 891811144321777712) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1237015) (lf 3473719) (lf 108861986488346) (lf 1237015)) (node (lf 26941055082509) (lf 8264843990133075312664) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027736550504384708614) (lf 7896161328929044070458) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13503584177088541573166) (lf 1153051258992459884) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 51129237020685) (lf 3424627) (lf 9445723845626832846880) (lf 51129237020685)) (node (lf 132503030849705) (lf 9150368772665060474908) (lf 132503030849705) (lf 132503030849705)) (node (lf 8120967253) (lf 9372063007504822370404) (lf 8120967253) (lf 8120967253)) (node (lf 8389566549) (lf 9445669789237164769288) (lf 8389566549) (lf 8389566549))) (node (node (lf 53328528793629) (lf 139648178307096) (lf 114362497499206) (lf 53328528793629)) (node (lf 12416622745) (lf 8412490009113151242280) (lf 12416622745) (lf 12416622745)) (node (lf 70925010313249) (lf 16577052686) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445872513899808129212) (lf 8191345237617185357836) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11543879812) (lf 3293455) (lf 8560136008302017871892) (lf 11543879812)) (node (lf 57727649128485) (lf 138550948364346) (lf 57727649128485) (lf 57727649128485)) (node (lf 17114341567) (lf 8486529189186280128556) (lf 17114341567) (lf 17114341567)) (node (lf 132506789404841) (lf 103366106398780) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 18143619751945) (lf 3547567) (lf 8191345245313766752282) (lf 18143619751945)) (node (lf 130304812884133) (lf 9297933715856727310360) (lf 130304812884133) (lf 130304812884133)) (node (lf 876635) (lf 8265105220901695832128) (lf 876635) (lf 876635)) (node (lf 70926084186161) (lf 8559955857719852957704) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 121506840682645) (lf 3383707) (lf 114360215797796) (lf 121506840682645)) (node (lf 1482931) (lf 9298113862040845713436) (lf 1482931) (lf 1482931)) (node (lf 53332555816989) (lf 806241099449761800) (lf 53332555816989) (lf 53332555816989)) (node (lf 974951) (lf 8117234002149041668108) (lf 974951) (lf 974951))) (node (node (lf 123705863954585) (lf 95668115193886) (lf 14764851292) (lf 123705863954585)) (node (lf 855787295844221082) (lf 9371756729744811786280) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1013431976714698912) (lf 9933086740) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 70927023841345) (lf 8191048001141289992206) (lf 70927023841345) (lf 70927023841345)))))))
set_option maxRecDepth 524288 in
private def p40799 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e140ab814102b63e3a7c2d3cb02c6053c7c253cb9f3a052c85a53c995262a1c4018a8ea78f177c2c753c5876213229e1c8a503d5223e44780b512de220a9e0c49506a124de4b48936919723d4465534b85424d2a4aec95d0e614efe00f8252a77b007c12753bb908e2d329dcc6130d654d1e0749346a76f04fc0cf93b58b9a04140f653b3820200a405a53b1a6fe244a49fc93f12e2244a442c97111094ebe1de84c8a75b21c49d5c8a503e94ea608080b4a74f15a40f5488792c2221a9d2c04900cd10061c08400a747223c4b788a0a74301240198068914f23d4453539f892a07c29cec4c5078e1e4c429539b806a01aa9ccc09901654e5e0bf859aa707060c9c15395806e044c150806ea7271d9c3f053918f5610029c7c03300f94e36605840b17f94e2e1f284c8a71317142c75387a53a24f29c2c30b147d4e0e03e808100760c1a477c94d11dd21d647a8874914b25344525381918a0d4245ac8b512de230a9bfc971123915163c38544a6fb1dc43ed537b82b6163a9bcc09f02654dde0c1807ca6eb009c03a53739192245a9b8c3b70e9a19229b7c2a100d54db60c28214a6d70e1c12a4895929a22529b4c5e31f354d9e2f19138a6cb09fc9515363a6ae01d29b0c2f106d54d7e3dc82ef02c61ad49348076a6bb1ad49adc9451245131625a84c5078d4d661c2838300454d5e93486b4a6ab17542f19156a6a71ec435a48c9925a23229a8d35126a617242ea9240a6a74d4491785c124694d462e585e10bae48a29a7c01901054d36156934b822201aa9a4c02d02a201ca9a3c06900ce0fa408c5345837a07041e35343805a01e493486b2928b24b44a2534181e2150a970c783090a4b823f8c7830fe10ffe22287ab0fb50e7e1c0843f07420e7c1ff803d04764cfe04f8022a67b1e843be87fb0daa1fa299dc37f018e0f7c1d053398432499a43bc87712de219a99bc3b1075a076299ac5ed0b3d4cce13b806a921f243c280533190ea23d448c52f588fe132a3ccc7810f3121a64b0886892fb4bd44be532f90f24cb64b8893ea51f1e04947532ba5ca0e3a994c3ed251d4c9e23f883109a10fd61bd812307e94c961bd83f4a6470ec41d681cea64323dc4bfc97f12f94c7e3c083eb0f2d4c762bb81af02514c6e1de84d0a633081c267531782524c56937886aa6270f040e75311924e25bc48848d192d22342471c97f11c54c3e0a69054a61b09a432548cf8ede0f8c1bf844b04860e7a430c861119e0e3a985c61f0ea14c260ea838ea5bf1e041f592dea60f1e043438796a60b1e0496f53038ede1aec3ec530188fa1342979c76f25e54bfe0b1907e91af05847c7486390c6235a1c7c379071d4bf63c187a90fd94bee1bf844b07b61dcc1d052f592fe258a4acd2f5051522ce4ac88b2a5f323ec4b3c96912cd4bde3b787dc874b0dfc1d252f5916625644b552f38d761f6a0ead2e312c907460e883bd03a94bc60f692ef90da4bb64b888a2a0a7414c0a6907ca5d71dcc3ee48fd90c623f2974d1011fc204fc8ac493992b224e24adc7810eda0f843cb486590ca256c39852e78c16192a972c8f925c725dc46752e18f5a1fc246cc86511b20ea2458c8fb12d222c2326c2710c994b7e3b3879692af25644ab52dd8e920f1a96dc777074545c61c09170a5b30dfc1cf43a386fe0e8a96bd1ab0f66469292ec2d305aa3ee28b8c7ad24b93e8e8b882db1f454b5616d869b0d690cc63d487ee865f0cbc1dd8330a5a705fc10a52d181ce046a444c94d11114b3e28c85348fc706e40da81370702100439e83c6873b0dfc1ce47df8fc61cd43ef52cd965e2fdc20a8c00880b0e043d58404a5971e1c07685190a854b263c0876925514a0e3b787e10e8a18ba60cc38107fd18de1d4928311ed18c63c08c1889a71e14136860f0c91047e31887370c6d045e08f83b1022d133e26983ad099d4b1e6848d4b1036353a962c3ad07760ad2685cd0b1ace1ffc6b452c38eea18b2960c3e9056d4afe08e811b257b05ec95c52bb81924ae601c807ca56f130c25983c6a56b0c0401d807ea5670f8c15b92b18776132a957c039031201f23cec3e70f392bbe614878115de309c61445378f020fac3ce45318a621ce429b52ad8e6a1d1c29752ab85e601fa15cc2690c990ace15983af05714aa61f5879a984f0fb43ce4c1987da1e6a60bcc17184e30a42a58c1e982f305c612854f1831305e2aa855f182d4a9e138860b0c914a963b48794a54700bc16f807525430d3c94fc86d12e2231294ec96f1169248643888bd929a248242fc85f11794a6e08680d2915b24b445652998a0e0cd245bc971116d4a5e02392958632022a949c08b24d749ac45b5267805e499c03a52918d3e0c5c15f528f8ece1e62946c01f00364a2e1558068a51325dc4ae490192de2402943c6eb0d654a1634d86b2a50725fc46c528188f60cd293fc29d00d149f607f81eca4f722d44b7886aa4f3011c0455277854a01a293ac86b24e725bc43b527182160f1a937c96f111d49b6448926b92e221e2934c945125a21ca933c23324cb21bc455c9611155498e30b86b2a4c3160c3af87bea4bf1e1413483c6a4bb12142034403890a1eb4201423984720914011525b87ca080c08c525984e2193a335d2591ac219ac61a52598ca6196461d525781da150a92ac2a9052e0f1a250c3cb08161282929c6090c79) (ReplayFast.packedGroup 6 0x23d2a7dc3df023953e62e2858aa9ef0c5404554f5860253ce01d8082a9e30bec04054ef8c8a138aa76c2df00e953ae3e5928ea9931db4a6454e9835e2572a45c0372915539e0d7808ca9cb027c0698237846e008aa71c0d30ef20352a70c5f90b3d50463c59410a9bf034c06a94dd8ef24b62a6dc5f316ed536604c81452639535e12782530c560e82a6ac71729a71f2c36454d185a6513634f82192899533e34f8906a99b241c49454cba8ae21de43b805e8c2308843218610a9930f843cc53ff8042094a06ed3ff0741035e06e801901ad186e49a892d0c35531e24088f4a8ff0514a3f54c5835e0222a61c86b24e6529aa60c85f111552fe4368078837b01240fb81c1037a52f64b88064a9771f2c361496190e621ac42f927312c152e6005808aa96f00bc10c807924f64a42a5ad4a7296721e44368076a94300bc10c94a0a96321ac03c54af90a62144a56c7a90fe952ae24287ad0fe94c2e312930aa953182c32454a7862a49e2a52c3212835528e49c83a8a94301e4a4fd27b057d527628c8542a93700cc03f5499912a140293fc037009249faa4bc56f0b1949c60899270a8d715bca35549590ea01caa49c78b1a415246389948f8c4e1b1aa46c03b05e601eaa45c2a500c952260278066a90f001415f54858132052409440ef81de03cc0115483a4e60222a40c89510fa0222a3fc099025151f6371827706e551ee43c8088a8f306e409b9477880223d4a3ac74728e71cd429a85a0a8e3023c93582bea8df0074033546d84320afaa35c5c10b1951a6936808ea8cf013c01154658f661bfc35a5463862a518443c808aa8c322dc34d8315120e004c15f545f862a4a4c9c85459a8b20afaa2ec91b0b19516e9fd8064a8b322fc487545780824a52109c4c7042551569fe84dea8a7059c9bc545185560434036544f85560dcaa26c321057d512e4358076a8930124a045447843e008aa22c5710255261e4758986a887057c0168078a8831ad4a1fc4ff0b1d50660b39418a87b042c4b8543b8a4e1632a1cc97100d9504e01e9412a8530434a145437929e1b72a1ac04f00d150be9378571285e04a2a19c8db130550c69378571025a50be00888dca85b15c4a15c099025950a614e806ca84f00dc14e8064a80312c4a005425804e01ca9cdc10d2735508e2bb895ca8430104044541f85ce4dd2a0ec107021e0f1aa0dc0410115506604f80d4a7b301d49e5c00101154e4634d831505814c5e3d684850801494e0d7931d131b0024044498b8042034a4bbc69506321b7a4bac00b011d25c614a82a7078d25be020886b12d349cc04549618116002c15f495f87024f2a4aec02d262d2536164925c92631dfc929463f8efe18fa320c77f0c8118f63bf863c8f1b1dec3c647eb8efa1faa3f4c77d0fd1137e26a84de87170de41c5438d86f20e321c8c3790721128623284a091ff059c9ec48f587024e42475c8ff11d5230647f88c0913b23fc44e473192d21cc246dc96911b523ce47a88f2917f23d445f489991ea2262446c8f51119220647a8880920f25c4483485792e2215a454c9711151226e498889a929325dc4ae493392ee25d2496c977126523964bb88e4924f24b44c648f1925a23c2486c94d131521664b088589207258448148dd92de237242ac96f10a9242e4b78948921325bc493473192be1cc2280c90b0a01241e484850091bf243428048dd920e14021d4c8df0751236e46e83a890b7236c1d4401590b6005242bc8570029217642e801490b3216400a485590aa00529a0c16900f94ca63c09328a67b11d499e530d8f0a4c32983c51d26810cc63c1833087d70fac983464d8f0a1932973c78525cd309e3c08c26a54b1e04952479d8f021e72954c78125514a9e3c292a685731e1415c47ed8f061fb2203c381080d1fd63c187f48fdf1e0c3f7479b8f021e6a3cbc7810f2d1e563c087948fe71e0c3f940a9870a02a21d0c37f0741192e3c2864aa4b31e1492c464f8f0a193a323c7850c8d19263c28648844b0e0c11252578f0e495a2a0c7870a8115263c385488a871e1c2a145478f0e151a9b8c74326e14b2634392c8925725344955317828a026498b8078a82f013ca0ac03724fd504e1e3810f072e034aa08c7e71ad1503e3c58ac8a81b0a9c14a81b9036a0f1aa05c04f28130434a03c03500cd500e08693cd054e0a549a294030415253e496894ea80b1f9c36f5403a68a12c41ae83c700a2024a9fcc10d27f1500626093faa7ff00f412953fb80964fea9fec6390d194fee02683c6a7f34fd406a53f78d2a1b7a9fac01d00c94fce0c1938e80df0aac036c06d002e01ba9f8c7b90b1d4fbe08285d903e94d3601a934ca5130ea4398928911b5096615183c684a3096400d8250a7db0f7406953eb855a0f1a9f4c85f112d23861d488ff11c14e4e427939310a122464b88890a5db0f8c264491da5da24729f3c6930d22182c32753e5914607d23c7c78f10a54f8e01b82a504b14f869f08f991f12050c7df53e1a7c204fc0ac90d8a7c344b40a690b090db25c443653df9cf239ec1e353dda3921ecc8e953db8e36145a201c38108053e469ed8fdf029e3e429edc14b02c643fa9ecc1b726f14f5e3dc86b4a7ab30fc615880318854f4e94f8350a7a317c428b53cf87ca4ebc08e53cd80924e6a9e5d3910b3d4f1623e93c503ad3e3e9d781149f0b)) (q (ReplayFast.packedGroup 6 0x5a1e1738074acfb1274b3e56858c4e1b12a4ac58f292a249229ec53d014e147ab0ad31500e556762f5959caa1f585403b54ef80ae53ba02ac0552a1d5a0e0bb859aa513494c43543f387e64a22b40c71f0d2559fe0a59252acfb17940fa55c5ab8a0e42b3dc401026d59e67a6967789e647ca56bc38915ad59d60a9908cace70f94266567181da1512b37c3bd075a0472a91c0172a4559b64fa855f13dd541609b9505026559ae0108254acd3548c032566782022752b32c40d14c1598e0d79420acc30ba403c5653830602022ddc5bb09161fcab25d015206e185c81a51dd831a020a2a1c5450a12150a1ecc77b07b2038c46d40cd819a03040114c5b94d22a342058a7a98a70b6c16b91dc98970264016964b02592cfe1bf8c4b18b6314c20e8b3e98b7312c20b841516a1312e1c0837f18b6312c2168b4098c70e041bf96528f1f1f243c74c55830a1172626cc4d18c6314c2058c5a989b598462a84171899598620884231895597e8e282e52341597627984ed23bd5926067964881d713b48f240e781d6039c011565b9d4613d46c25659944619d455c5657830a59563e7859caca7061425f87cf08b5594630b8fcca4a749bc9399252ac9f0e247f7564da9ce58a443c8003297d58b6b16908d013243a2b25c89510e201e2b24c7790745591e51d96459472155452056438f42576c3df8b1592662602589c467067a09744584b11962a590c58885671625590e2b685691a712c562a985570ab22c52b20c047011d58fe8f781af205d556e3ad955aac7b259c4aa563b91c625ca32ec65d0ce619dc61a5639829601dab1bc03d01a558d604e80d2ac5b43a484691cf240a58b481b4f5389d613c427b8f52ac67185c7215631813258a2b17c0992c5b051cb14562b86a2563493c5629a9ce589e936931cac4b5894b1386770cd230c2b13d625187619c46ac56258ce619e43368c2eac47149cb0b56218d2a2372b0fc7010a25520e020948310d558764b08076ac370b9c37586b4ac332634094561782be57b4b0ac9210b19584e2b78906ac2314842df859cac1f0d4446288c310da49cc03a8001011d583609f82e700ed582e0a689eeabe321b493995f100e5582607980e900cd581e0199550ac0b1f9c2da5603831a0bdc0405357a6ae01e2b00c4bb06e157fe0b68132abfb49c4a5e54858ae25212afdc52728d523ce4798924821f043c2608214abf3043401a84b109761304a6f93fb013a52f2afbc093064e49c2afad3310a2551e6a3c8132872b04441ca80d2abe721cc43f80752be3000404455ef8d360b0aaf6c02d02be01caaf5c0ff027a026405a888324e65512458c3d3116157a63f987ed075a1cd43cc55e784e21922af2c02326b209ac1e348b1851622c425355e388ea1fa2af0c3170581577e428884f0ece4aa2acac02f0c2e5652aeec7a72649576e3d087e8abb31ffcaebc46b0945575639987410a69114e229933aaba7567c04553898ade4e22ae8c02f05da01d2ae7c7b10d9157361f782c0ab6705a4ad955cb82ee0202ae4c03b26ed571e46e893d0d694aae01d92aaab8b22cc4695557aaae4de2ae1c16d0b35570604a8132ab7f00e40c48082ab7b05bc9bc55bb804e56e60ac8072ab6f060ca7855b58f62167aad9c1bb0419559645b886d0d360b6c03a80052aca04daad8c8b710da1a6c16d890700ee01d40928005058556be28095ad917a162aad5c16703764de2345c7810d1556a614f82f506e94dae0b6936aaa9b51ac2b7954cab4f1f2ca70536b8376084205cd36b0171569693a94a490af086442b55a3820602d2ad0c4c706e9567e4408918a0df0b4c837533985a64ce2acec7cb0b31566e10c8232ab334cc40395597804e5656359926900e9564e2b88906ab2300b403a558f83ba0d42ac6d2731185562e18a9273253a4a54ac4c00b2ad5561e1ef8118ab0b49ccabb545f859e517aac1c881121d56060e59378aae71ddcab95437a86e237aabfd4cd0b6555f629d85b28187008c0618256aaf7251446f55798d362372abbc047011155d601c816f00f955ce12492d8aa830414aa055718d36241aab7c32f16ad55b618c808caad71a6c16782beaad30c54ab3c69b057d55961f782c2aac704dca7e8132aac3003c15f555f82ee01f2aaec7b30bbe164aaadc3d10f191eb604c952e890b1eb424287eeaab3123c1b95557890604daaaad2932899554e49987bcaaa30bec03f554f864251c2a8bc1a70b8e545aaa6c8bd0a01552ea4b950711022492aa4d44d24d649e29a3d34700cd551e1ab8068aa8b0674a105543aa260232aa0c0412a31183e136860f044954fe1e3811127994a1e34a9286aa7b01a40e281c912e14fae14c93eaa8bb15c4a9785c724de5172a9dc3df074122364468924aa73008404a8255070e02ca2a8c55103d9147628e8544a92f171ca4b553782e654d604f8136aa671b8c3485531847a008aa97c19f2a5b15dc094552b8d3e0afaa94c571033a04a4a93d3a303d952062b8819d290204a2a92c11127f5548e00f8254aa432364457828aaa3f1a6c16d82c32a3b49ec03b53a98a4e4ea2a8dd26b011954660d385cd2a2f541ca8ac1ed2a27229443e5511806e019aa87c057078d54360ce8088aa171484a84c0990169541e0d38088aa0b120c2005503808e067409f9501811249d403954ff8fa214b42d054fd8906) (q (ReplayFast.packedGroup 6 0x5c4616591ceadbf1b8cb6f41e9a69646ac285903706321b8cba1913f03d2144c284971083d307a47a693f31f9e4d2c8d5850b206e244c488886d24e60b349ec5743a69646ac285903706321b8c2f18513122249cc04681a72e831424902573d85ba4f02b9dc18d2c215cae0bb8082ae335ca48f956df8baa144ab3bc38914c553b610c929086a700bca7641e9acee4d2c8d581e9062a5b7a0f4d34b23565c64905828506a607a47e786e3059a0d3ab8ec7d50ea15c669a591ab0dc61c6c90892130a0e40dc02083190d3e5c243f39740ae1b176cb5555d38a1640da1a9c8c510da4d2c8d581e91f9e009cb4e41e9acee5cec89f95d321d25cac81b8041269646ac0f4918700764844a2b831910fe21ec43e88c910d22294b868083027605dc0b7817523fa42348e7802901fe125402f81f5050a177c905871b242507a6908802b269646ac13e973b227e5cac81b80410dc6515c18c887f10f621f44648869114a0d4c02f81e901fe0784b8c971cae77574c874934b23565cac81b86e302d201f4040803b058e461c13e92112e5f515c18c972eaba759dc9a591ab2e5640dcae991cf2e7642340a3973d013221e4448931d2e831414902573bae5640dc9a591ab2e765cfe02094f6ae77016cb3c973b23fa00e4ae991cf2e5640dcb9f913f02f601f2b9fc87d114a21fc464934b23561b8c0ce84952d7a177c909871b2422482c18c828506a55cee01c818901060b1cb959037269646acb9d973da8ae4842b9dd5d3239e4d2c8d58879116e0fc4af09210ae730c54b9ad4f72e5f56341a755d3aba64d2cb9590370082484c394934b23561b8c2829211240a0c543f3869f2e11584601d972eaba7574c8fe818d2e5640dc3e79735227e0674a10887d114a5844957908cac23067401480ff027a57acb0881ecae6b574c8fe87cf031a5382ae9d72b206e5cd4b9e972b206e4d2c8d5804129ee5ce489f95d3097e4d2c8d5972b206e5cd4020973b2e7e066c0d780fb240a17cc107573f82920264014887910f622144488869016650b402f838707de09f422b82fd230d574eb9590372e6a574c0a4973da5724232ae9d2132e7244fc9a591ab2e5640dcb9a86e32e7a06bc90285d72e7e574c8f9573f8be227bab9ed739227e4d2c8d5972b206e5cec0208315011d5cee43c8891290a4af48465739ae5640dcb9a81432e5640dc0ce80412842520443f809911925c7684680392e395cde2ee8512ae3b4d2c8d5972b206e020c90883192e395cd6020813b0302061c89f908d01325202b99c03b05fa01fab98c03b00f94fbe24a815b27dd5cbe17e8082a4fb055493e56d7892e5b5aaf0c69f2bc10fa61f492bf07820abab95c50b09da479ab93c655145121861ef839c90b7216c3b28860ae3b4d2c8d586e3058e5c341a7827d230d5c6609d81ed273e03fc8e7818721195c369a591ab0dc60b1c17e93c1239d5bd608081eca6975bd48f9934b2dcf1394b7356ed8d3e086416986dd2e060afa9a5d34b2dd95c26b84808aaddb5bd4b3c534ba06e5bb47548eab2e563f3cb8c8913122221b4939934b23fa57b4846971d227e056403980012e194d2e9a59719adea47cc37185132dea47cc27885e12e4e482a9a5d0372dea47ccb958fcf2dda3aa47558913122221b4939971926965c74846959105a613948c391e72e5b00dca1a5719922249cc489886d2e563f3cb7682c700ea56440368001211a0434b8c913eae575bd48f996ed006601a4027972989ca479a0fbc049271e07dc04957278e3a484ab92c3f10d3e50c2b91c0fb03e95c862938a4ca7634ec42c7571f8e8e1cd429a571d806a0434032803f01160224188819b28020dac10582c7027601dab86d349211a0224b8c819b033a47f48748159013e01dcb868132ae371f9c909534ba27e3f3c9a4908d2dc6461c01e90371d523aacb8c803f000254449a58073021204ec0ab813f239e43a41cc809f026e4de4b5a8483078d5c66044971783360674874971582e64de2b89c04303420222b88c5c924095c360b8970cae1f3f3cb86c2d7239d5c2ea71852f01a94efe00b93beae1321fc4a786deae0f19e451257058dba5c0e45f8950ae0318ecb7fc50323cd5bf63058646adf713dc7a656f9925e220404456f785a6534493d9442addb5bb48f996f58e3e5bce90585032de313ac8f356edadda3d3415596ef89e2482ab76c05b0a2259e2b75c38914d95ba64898512adcf142c8f356e58ae2067409556e3805e5b861698074adbf141c81b56dd80920a9c14a934501255b6e18c96d9a54201dab6bc7b708655b561668fcea6db12ec9b656d389f6004427e96cb07e25b4644b96cf90be0b0ab66c18105ee01eab65c3f1029e04b2b64c177271d5b1e2f99212ad8b0674aa181f0ad87028c0da8132ad830f741ce56bf830201eab5ec15b273d5aee1cc824ead7305c4ac056b782fa12fc23056b58522087c12756b3813a042406c56b1924201dab57c29d06e95ab631586230ea1574e02083152ba6144ab55d5f52bd95aa62e18512ad4f0f441c856a58f721a549ab56a387be033c08d56a184be18fe304863ead3f1ba4289569d859a01d2b4dc9830fd55a6634d82d907e2140446f889510be5a5e096800f2bdd5a561818080ad2715c40a18128ad23056c2e3968f8ade4fc2b46c15700f15a2e16787010d36144cb44c93f0d65) (ReplayFast.packedGroup 6 0x61961bf838304ad618e14d839704a1618655b8ab90cb62aeac2fc15702c645320cac19930560652c2ec571029a163ac2dc39902fa616625d8460a1bb06dc09a5067a0ce052c0b19102a0cf43740a691daa0bf419c0b1815f20bd419e896815d20cd615e899816322b9615628c852ea8e706dc47f816d026604d400e80a730a6100447a9472b0a70ca40e08092b0a312ec26391d2b09f13041548374a79b04349e6584d85f21f5c36251658b86176c8b2584ba2b2057c834584985f23e3aa95c2192a55525e0ac9496a2370b4c88d58478aee2372c22c56f0d3e2372c21c7132d0961062b8856f21f560fe2bb819f025560f601a928ab0770dfc1c0845eb0730e141c08136a15b44640a690aca48317442f39240b06f027c0b8803d0732036ac1ac5d10a2560ce2e895f4b06306e4a09d7af282560be3eb85a0b05b57d4039582b813e04e2c14c77725b1609e53386d114dd609639a87450c651a2e3c2868ab0471f5c0c29334b04318ec37687e71ac5607e08493ccb03b1bb4c0dc7e7159960660748118b02f0e64128453f81e214fa431c7fd10c55c960a79724ad4b0bbcb52548182865202a72c03d29c954a60a19528a8c30b3ca3057ada5fa5eb2a8dc3212a355d561659754a9d315dca744c4b828a312aacac2ed2b2951760a1945ca96f0b34a5b49778dd625dac01c2f5300507561e881d4ad9715c4b6556e582865b92bcdc80d2f355b4e00996d2ad1b009cb4640eb89ee03aaaf5c0292bd558e61779638872b00d41ca55a98e2656a2a48c2f529214e461679390af6711f4bd949318ca624c2b59c0352d655ad601b96b4aef711acbbd576d88e25db2b50c6592d415a9e3ad96a6acaf17e4b2b55dd88e25772a16c14928595e562259794b02b20dc994564987be5922229c77308a54c1e3c3930687d71da41f558138d3e0b0ac08c5bf0b3d603e3f3980d95a22a4c4088ad2b01712ec1ba5277806e49da06ec0dd04a1600e1558713006e189c12986c50f96007cc01806ab01303a40eb580782da167ac02c1ff2bfd600e9948692b00312741a857ff88f60ccabfec7d72fcd5fee37586dcaff30a9403657f7927a1adabfac56f0b655fae0cd8138a6231b542da46d78ade170c36786d72d524c442da570b807a5faa29fc0ed0a7e5c2abf9d4e30a5d506601a810d28315e2601b9788af0301bc38f82ab2f02145abf8c1b909620842bf7c5ed0b355aee01e96baafdb176c28957eb87325ebca0e9636802b222400a57e98df61acabf3c1790b4150f60b583f7037204c2a1cd43900ce50f40345439809a012c9389438afcb06ec0b58132afc70c0c03f57e18012228c44280b492bf17a44af557d8b9a55f2befc10d284d5f7618c92a2afb71e6439b87692fb3193c34657d787da1e62bead73726625d1a9fcc03527f15f4e2f196f4ac530c64b145589922249cc48988b7062a5624a7b57d1915622e2be7c0bf00455f360209506af9715bc2c757c98ae6219643289730f7d1eb609e87acaf8f03fca84c13d2a115f163b58794af871354bdd56f9834e171c2b796f8af8300e4041486790ce49cca7b57bf8e3e145abdec5190a815eee2b788dcaf731a5437286b2af6f0b7c03c57b586325d5abd9c1fd2ce55e5e284864683ab5e5c0ea955aad1f170cb10891b2d1d5ec604f8130af5f015ca2357ad8fe64b8423f845ca25f42c40d7912eaf571e8c3df57a98eba1e8c35587bcaf4f1d941c753e19f0a4f82bd2c779019e54ea498c2610da624c2bd1c7570cde5e861eb878caf3f121c19a576988e25da2bcec48106555e6e3aa86750f195e663b0838eaf2f1d6c1c6579587b65e4e3b992d8af2320e41f3928eaf1f031c08c418f818e063abc6c0e9039d5e2e0c29770af130a7412957878ece1e52bc2c97f2bb55e0e36a88090f4e578abc0c20906e95dfe3d19324aefb12243f9577b8ffe1fae3d087eaa97b120420341bf837e070ca5e5483a9065092466c1432d89218e3d0846b119a4b8c431897f11f225ec3f584a30b8e1efa160d29d24de0b0415e84ff001e04b2bbcc7bf12662592a8dd51b28995ddeacf94e6a4cb499411a57758a265dce489891110da49cc9ec57718f9e167abb7c3c106695db63d387eaaed70f743bb824307455da63d385ab0fd55d963b69764aecf010c02288da87c30f841d0576587c21e6abb1c3e10eda4b62b8dc31106e55c06ad29424a96b1f2c185534b8e8a18b297ac7170f9a1b227c7c7d70d912ab6006808a92070b6c03c482f859a52d2326c3e7105e4bd228ac3e504063e3a26fc351253e01e20f4c1e9269646ac37185070a0a140c28a9211206e48148f38319252e011c43f887b129e240cb8d871b24165c0437084df0b4e29443268aacae3707a428390370a06479c023934b2356484494b83190a0a481437192130fce5c2427f85cb2e355d863b58630aebf5bc4905575d984e14dc036575b89d6482ab8dc53b03d221f449585b109d6482c38d971b24215be6b7c85b2aeb322044975757835e4c749369640aeab15c41f896cb27d25782ba9c53b168d5d4622684ceae9f1724289574d811a56341a8574b892e1edc41057498ade55f2ba3c15900ed5d0e293908c872700dc1c982a1049d5b7e01996be83d347cc90897190a1640dc0f491fd2dbe244c48892732e865d02ba2c34f07a60d42ba1d34b23564a54006869f2c25)))) (q (q (ReplayFast.packedGroup 6 0x14d2cedd5e504de0f1a837c2d720dd619e389829f0c4e619cc2159d586da4ffe1d799d4888309449ff8440b3b3053492959d785f266d2994d3292f220852ceac3ad0669674e04f8167026d1f8e3f18132825b04b400782c2b3a30f0c19a59cf85561c4c17c980ab39b17dc28b57ef82fe5fbace5c3ef302567260be84bb0429671e3db9388b38b613447a86c2b38714ec2e58d3b8fce34eacbdc10d32f657e29fec61327f9670623c8372afb7145ccd485f52fb64f9a266c47b099966fe04f99bd82ce034a8bdc2d322f542ee8ad814d217546561699194b2bb189ccae59bb8f821d42cdcc7410a5d66de38986c6ac0b15dc0d79604b36b1f5c36559b3834e55daa92c03500d2549403659b187da0462cd7d4c90f321da412a5065a0ca471a06cc38501b166b60a88078b35717bc28b59a98f0a1e0434859a7897a0dd2cd2c37f0706093acc6c4bd3319668e0cd9576b28b6054ca25871873261c2cd0c5f5109d667e0538750b33b4a3c3cc876b0b4153f6b8a953729fa64f2c8dc37f3235666e38e9992b3334bbc039599785e25aeaccac3f12bde003c0935993897a0db29e4c7e5279220144058ab0b323131c38e944eb31f05ac10555df82c6052c87c52a9a95e577c95487350fe952c6c2281632961663614f871d06e9662e3da98d0a6c312ec9b059898f666342cc3c2f106d9661625d818508b5660e31a868eb30322f42c8597f8aee5264a6c572d853e5cb2cbec04f09c512360dc848c9b331f9cb844d959b3236541e3597ba802509acbcc6950dce1ac2cbbc5f70b3d65d60ae91d8a5ff4bfc8515973809e0192cb8c56f0b1565a61cc99688883110409b596f8dce65b63d98acab2d71b9c5655969b1de5aeacb3c3ef18a9659637396a4b2c71b9c34a87b502ba4d5acb0c8b7057d634637398d0b2bf057403c5831ad8660c2caec2f1302d60c60bf803d28a6027cc1859478976651acadc21501d20842cacc7213299616e178985ab2af108c51859558e3a6532ca9c6950dd21ad2ca8c6950dd21acaca7c32112c3258403a594d8bf6145aca5c07510e621ac42f9273297352e4ab35949875e0cd2969c10d25a5651e1788374ad4b058cb525945b28a1dbc34946298c521dcc12859458d261a443058634b2870fc40a582c1296165060ac93c78f664f1a36dc77d0efe1b6ac9fc1790b3d61f61cc987cb27b05cc2d0593b8bd21662c9cc14500e55ace1c3824e81f303e42a087390a3262dcb59817d25b164de0a29847296115462e698aa8a97152c2a840b9801e085c05c5935827e07b2be5c5c72f9561d63e79874b267012493b593187e20b02ac0c1732b0159560c59654b25f05b409a420f897e05ac10758dd813a6372c96c211325711e421e88f4b25305fc2ce592782da4372c92c15f0f664d5a877c19b036e43bca119216ac2b04fcb0a991eb24712740fa59218442008a06cc37f01b1600637f98008d3b1a742ba88dcb23f04fca9752a1a5425a1ac8ed33106a5646e1ed83c6ad7f00ecb5f5909b2124d02c8cc7b131b5645e081814901696456050852eb2270fc4af0591182f6034ac87c695286d643634a86dcb2174d6c35c5909803206dc0b48132ad7f0bf4b5f58e985ca15c4c7459078f0e1e0c2de5905847e035ac81c3170d3e0864a2c5901920e252ac7fc7b9029e163ac7ec829066163ee0db95feb1f35e941d087730b3963de2e48aaea6df00dc089936ea733050407f8389273163d634a97bab12f1ee4c4b58f383365c52c6fc14131be4e8cc5258f18dd6633ac77c0212c6d63b642384ceb10f0404c4358eb85ca63a63dc95c6b1cf229446358e5951a2b34c71c47f0fe54d4e0bb808326a61682c70c14131bf0fc4c1f58dd813e074a9a9c2c726a5636e34d82cf0d69636624a98ceb1af0c5cc3f58d584ee0952c62c03b3189634e3f3882088670fbc21958d18d2a1ad2a20c2e50f72056ca2058cf862e0b2c1a8553582de54d230dc6090c3618f21cbc111072d53362bb94cd0b6563362b89620b1974a74ab558c9862e295ab47c56f2d1d028e0518022b18f0dfc1c18254b18b0bf4c5d58c38bba46e2c60c0032d2562fe44380b2b17b00cc9c7807f031a0c1ac5dc18700f562e61bf83830e761d343168254b16f00d4084809d01a962d63849800b1670a8414883c6b1630fbc16258af8a5a1d42c56c171026d62ae29d85b2b1531a54c234397872e58da9e0c2e52781629e241845a81f3042404e80f8b14b067cc4e58a38d360b54a3656998ae2053cb4c58a18ba24d52c3fc2cb30fd61de34f9876b13f0084127589d82824e7ac4dc2e527ad4a161679284b133217c456959b067e51b2c48c5713121625e0fa891d0b25625618b86deab8f1a5437595c6b127003c05d589182861632c47c0e9014604cac46d7c30527246cb48425985260962c45c0a3027162260bb85a0b10f054c0fa488f81fe1eb409e8099111d6216165814107e257849f4983e8b67067c2bb85b2b10715dca4c87aca6bb5a443dc935cb1034cb4462587f892a05041f883510582230ac3ec09f02e258dac3dc177026955fe2b785c72afd61e61cc8118b0ef0c5c36e587582f21672c39c47d099161c61f7845ead135a24c1a586f82b6171cb48891d273d61b60ab81f0b0d712640f8506582ae05748325869809200dc9ac5531849a54c2c33c25125f60dd29ffc01927fd) (q (ReplayFast.packedGroup 6 0x47d2877c15f288616ded0f887081f303e42db850b1d0516de28384e51d150c9e0db813883df1f9c2e581c58a7616da07cc1c50a1600d428680f903de4abcb03850731760c9c89a91e322fa47848f391df238a0b5434a86e926b90c9e0e281ef0a0e581c07c850d21de139419350ef82de4e3a0f7c1c501f243bc286850b23c6071407c90ef0a163f140e280f921de07ba153c14b24c907be0f781c501f2142c89a917d21be00bc2e681bd0a0e477a0dec577033e04fcb0a8073002221ac4368909308e244c2da86cd306903e628680350a160124c2993cd280625c415381bd01f149960179660a1df141c8774327a3de47cc34a8326a1df14340f7869f21de13948f750ef89ca0c9e26a913721c207de2e694cc83df071402481ef012600d4a9e41ef806a012419383292a7e68144b841c580920714c2981ef006643bc0fb8064a1df0124c2996dd12e107be28381ef21de13c484250ef83de55640f781c5346e13c401880490a1a3f1c34f821905a6499403c887310be0afc188850b21de024a932c15d028a471c93290e0b46f13ac0f75a2d8a164792d12c5970d91551e35f859ea68f186430a886483df07bc2859a2523e107160e280332a8e4d1a0e2c50703de07147e684f11f8d064622c84570fae06422d9c5b33067226449741c583de60cc16981c4b3f750bc48d5833a30a5566278917e838b142cd1f81ef038a07267e684e71f890716d1f81ef33f614340e286ef09ce420c89a983323c50716024809303361434845913d346e480c0a893490dc61744a11887121ce22940e481c503e225c4aac59fb862267ec2739083226a68b493d9348ae0b1a7cb82952ab47f142c0f791df347b13ac8f85a3b8cd219dcacd5a3985aa0b6c7d359fb9f9a422c8c299fb227968de7e6908b227a480cc19d833269168d62789a2589ca4792d03c4eb226967fe7e699fd89d63f12cc7d08b2bef13ac84154558e8e1f6a9d0c61733f931d68e68c5189d647120fbd271064e07da0f7c2ab274207ba482cc5117ba08b463a40ed81da151a0f7c5070a1607bc27cc9011f8d07be0f782db03de13e4283850d0a161a54d14890524ca5154afb84e5210557de286850b009257dcc9fc4e523c557deafb83110126066ca119718abef57dcb8cc4e521bd57de0a2993700f21354439885f3459515684291ef23be6894870526589760124c2981b72bee663a482c4f90092614c0f786a3055601bc9388327061a681a27cc4f90a0e67fa480c4e51f8913e628381ef34525c648bf84f9210914a610c981289f3141c34a82ed226e054403c887310be14348f7886b0a16477cbe191ed10e222f493784f9238e14a4371871d26ae1ec489b91ef0c0a1eb4c9f90e08a53141c29484bd23ee1b9c286913723de17343d695fb21c247b40bc8605171114a61558373062254aa27cc10105da054403c886f110e21ac4808e891d1a0aac02d9963071247dc05980bd0e3a003c0048011013614a493286130c2a14348f7869d12922414328854d28aa13e2b8cc1ef34525c6483890610bc60bb4b8e571983de1ba4b8c9a338a1668aad07c6051a955c7603a93312d3d5c662f1971c83df07bc283850b341e5c62d18c577028e0fc4b68c2190d3e0b44b685a0f85561c4cd07806eada35b44a155a0f8092614c9388327341d5b9e16b82d322e507be28381ef2dce47cad17c389046907be28381ef33ff3f1ccf9c4e520df142c7e241ef8e2668a415581ef33e60c44193850b27ce67fc16382f9345641bc439885f09ca68b6a95917cb457139489a41ef8e26012428382ab226e45fc84282d302a2040403c887310e2217c452952b0622024c1b9850d0336123c8f785cd03dd41be03a934920dd68a6d138f7b00623e9ad13c02f005a41c2c41c4d53105689626a9936a4cb05741c4926500f162ee17b98bab44705ec9c756dd80660ee41e296dd06ae01faccac2d9332968869f48126b43f22f4afd554780660124aa3807ea68f01249a380929a7b1f9c69e5a1d806e6692d0dc891125216d2a66c53b2999110e2218199026567ce155871333e601b2d0cc86100d9685e7e081411f3d685663f8bdf0cc63202d09c14521b142b60ac90acb42304fc881539d8092614ccc8965718c61c743e785f9064e57549ce537da6fa5c7c2cd517985a60b5c8bc598f836e663ad07c049012607f41b95a0d898e17e410a5053a0a6052c0b19058b03f1f9c55a553fb03e54fad05c2d31ca538e671b8e39078d6826c1497930d89681e024809303fa0daad02c10900cd680e2418406b4031f5cc9f59ff86ea5e4436459fd85da1a543729342b3f74d2493d952ab3f31f3cc9f571dabea4d223e3c7c72e39110e09c81330876110c1ba59838f021e14399873f330549062ee9240b3ef177c91452dd8e7a4b72cfad5f500e94df62cd937d0b3d45ee16d917a968f2d2458c85a9168d67ce024809306e603a4cf8c3e5023167be0be839908ad67b629580a101a967ae71181591c9927ae4f989eb101227e2cf4c1270256003c27f82c2b06305fcc1852c3a5861d2c29a517b85ae45ea692c78b1a490a6e14d828f078d679e0dc83f7325d26360ce898d2d25679693d944cb3c7061425d82f90fae1184c26976b301567861e083af02315a0638986c3302a5a02cdbc71306de66dc364861f302a677e92c8690b0cf0bd4c3359dd814e) (ReplayFast.packedGroup 6 0x5a4cd4b8e12ad2700041da83b90702073cc1c9537027601cc43888a51ba35f4c6fe4a0187020e1409c8e2081b36a5475480af1d2669dc6fe99790dd23aba057c0d91b6e02bc500803328ce37440238e829ba349cc044819b352e374275cc2f3343928060578a011d7201046c24eb9a4e60e041c29a8a9403036470940af940236dc06c88a1015e3ae4c1c8e129d7369ec709816f34fa1774d46927d1b0902be5008db701b21d2439d803328ce3744c1c813b02de05d43f08eb91bfa3aa42ee891b11420dfcd468e6f03da1ee4a9e80af14d939e610c8e17806268ba6e8c03328ce385a500cdb701b269e470940d9833a374406c8dbf028615c4d4f9a7e81b30ed41dc8121039e067475480d9027a026474985dd0ae25204b49800d112a49bc48a850112366a74b9b49918066519a06ccea9033a1d2439d838307020dfc1c280d9006626445018a01004600fc044887924e62444d508e0531761f84d478e78b5434dfc2ee81430ae25cdc4839a9d8d4a163a06cc0d91c0a6a746ba40d9833a00e42798d8d0bba050c2b89a9f1142246c0f6858d01f6148406c5a9d833a5084939891110f24dfc02085dd028615c4a4097370b1e00443528906b53713cc6cd5a8f882e284a6e8c3b5077204840e78db72c0637441f88e6e9ba306741c08a029b3f2444b4f41919c566a0c72d9a8f1ba206446d0819d076a0ee41db8121039e0e0450183f11b620be44fe82bb066a27fa0c8cddb353604fc1da83b90242073c0ce81911b3e0b1c17c807710d649cc937808d01120024093832107e239fa6cfda1d033a04fc6cf886b24e649bc04680890012049cc1dc2bb13f9367e9a4807300ee00bc16b8df31c7e062cc1d4191827e0674a419a9b076a0ee409081cf07020dfc4f08a0307e2360417c818b032227f424784bd0576367c2f396c4b537376cd4e9a9ab53f49cc937898cb53b000400194811d256a6e0ce813f00e621ac939926f131a02341908ecc9ba36a3c72d8e2b35063744d4cce1303366a5e1c08385027136960cd8381070a04e46d24dd19b6e37440a8934910e22294be95a9589ca3a0ad49c2f534393746d498dd1070254dc7094dd187020e146d18dd11bde60e409d8179027237e40cd82d700ee21ac939808d06423822d49cddb1bfa6a4c6c28db71d266a340ac9482b52736dc7499a8d34ee6a4c7419585ab0a21aa70bc4e51c2d3ae62728eb8b5270564ba38073058e00bcd0e9a9189ca3922d47ce5b2c0e6a02d46c381070a066c0ce81391c256a2ebf58088b5130a7ccd25a1d853a6872c1dc7d730756a0ed418e5ab50f0e241f88a5e9b133624d42c4e91d056a0e07c9a8189e63612d3fc5dd1142246c0f685650b1936262728d88b4fb13cc6ba5a7b89e63632a33c383070a519ad3cc177307169de1c18385006a519a995c40b26561282d3ac179307169ce3b097aab4e329d4531840b150d69be1818082b4db0264a405a6b831a1f5c181983ab4d349bcb6554b185ae52c2d33c2f10fae610ad32c29f05ea189cc2182510d261f441f05a63863e142cd315269a4d26542d31c0f934c359747a15a5f89e6694204dc09b1f4d697627a9202b4b70034b105a59914207b2a97d26f308e0044a9758ad813e0fecc56553d82b654f2d2bd7bb10d569563d89362b4a70bbccc5522fa45e171c91a5a5189e23d2ad27c4f5211569360aa8fc8b49708b41149950b493142c8ef5a4781f269167a29a438a165972d20c19b081607aad1fc9210b2568de15c96fd09a6094ad0fc4f51f99686e09f90e2b40b0b6c03a498b93165aeacd6c90d1229657601c98bab07f0a7ccae5499b086189c349986329d551de2bb9499307d120e0bb955f003204cc09b848328ed598610c9660b31b24344a158f987be63e2c15c717305565e62ee96aab0a70bc4cc6582b8f961b12bf3c19f0f5a15dcd0d41bd8ba206f218fd7e709d20c7abf3c0f92dbb13947a2568f8bce1bcc289566181320fc442c88b90a513a7e1688e9e802b026400a5559839660aa9e3c09f31593a7e1f885288c3315c40a193c68c2b662490443f3959a16ec507431f81f23a7a140c7b332f109e600782c4846b0bdc0ba808081370bac7dd409787120864018888b110622b442f8855046a08c4c5198130136025c30a861904f20a0418f83f2aa7f0584a9ec7b90b2554ce2f78b0ca8e7611448d97caa867149c4ea539d8a4e2b6a93fc4ed1e313a7e2768f449c8f136c07584eb1e9503e693f80f88927124ca194e01b34a0bd4c5c4d3b805a66b207cc0f91d6603e42858e8709aa141c7478d3b0a1a3a7c7238dbb2c0e00ccd1193f32d9a64247558e011d2e39cc70a81492d1d391e07c8d3b0a0e3a3c2858e871c8e54fc017850d1d3e142c74384d50f061d0439983c50f0e0aac9e68e010a6a14ec34f82d3326e43bc70a8e97324e51ccce7939d2fce3adc1ff87e718e534ee07c85070e7e1ccc71795331b76581c31a953d1d1e142c7438d3b2a7f139c7534d3b9d1e38bc2e885a30a163a1c3c1878705561a2c38e853b0c0a34ec75b553381f254cca9ec50d1d3d54ce07c85071d1e142c7438e470f061cfc39987852a663a9c319863b0dde2adc5638ac10c2e1f9c0f487171d6d54ce01782ab2a66244c43696e0aa671e043c295333069500e2758ea681f3500c07c94cd8a1647a22d9c5b30f59500e28380f909ca))) (q (ReplayFast.packedGroup 6 0x384c6fe942303360cb4049432b864e36dcd408ddb062a0cac75184e7305e3a0c721803728cd0cae19b83b7076a0cac6ed8315070229241bf8a47064e36dcd4082cd1d263a0c41794a7082a21e4737886d06a61cc2749d4671d5e009434f8960864f021c1bf92b51ca24af47218e6f1bfa0c9c1c48e131c6e05a4749816113d162d6c5a838129e20bec0c08169146669ec73758b5b16a396c16482cb1c8639bcc5dc18129e962d6a7892b50302390c1688e6eb0d31cec3a7837f070a14bc06d5695800a4a4294dc0352535374e1c083851ba54f8e17a829f0c4e0942770c37f070a00e4c884ecf87060dfc01e82549ca30604b4a4e4f859a399a71bc16d307137861c0837f05ee3782715ca7514c6105c5594bb187020e145d84a258cb619d45124e0b866a0daa6f0c4bb08ad374e0dd81389b4b0e041c281b7176305ac0984b15a5220c5c35ec8b5069d0c9e1c0837f350d078e1c08385064d021e35e8ea903c6021c58a98691c852c560f1850b1b11021ed17808703c638ac380835310da244cc1a850d1d35078e0438deb03c5218e6d0819d1b49078e35e8bb1010e078c16781e7859a37220f1c0870d7a078c38086f71db9078e5d88087066e1af41db83b5065628bc1848227061610241bf8a4714ae218c6f087f703c629444208a5909e207520f1cdd30812021c19b8a2f070229241bf8a47075617742e881e31496113c9938a5b14ba69cc58a976c83c7374c4619273118a21b45d881e703c601dc0468da09bc3218c6e988c510da021c19b83b7076a0cac1d584d11496382c6f04dd3918649cc462886d1762369c9ec8dd29c172ec4043849d03ce01dc6e74de18d7a021c705849d1c6e37846e94e0b8d7a021c76f8ded1bc3562428948638a22021c19b86bd17620edc1da832b06fe291c517830b08120c241138a572e8a0d4439387290ca21fdc0ea8a59106a20ac4208a5b14ba29443b0886307191af6043837f27c63784c5d9a6d1c1621cc4648e4f1bd60d3c7678a57145e291c38786bd05fe4dc45298a55045a19647284deb862e37aa727ce0b10da244cd368e2b010e393c76785130bce0c5c7704ecf810e0cdc1da83ab09a2382c436891310e6217c4649a6d1bc24f8c715838106fe62d4770952b1d9e395c3eb8ed385fe1162727da6d1c1621b44898de10f9a38acc1a887311924f8c043838106fe393c22c848f06a21434cf54e4fb4da382c43689131c5660d4439885f1bc24f8c04382ff0a1a3b4c727952b33d70c5c7694e0bb45e37849f18e2b010e0cdc03b835333d604ec09f9a7534f20bfc7054ecf8a265cdc2f38eceb4db021c37b8eaeb3d768bc6f093e333d6021ad35d373316967ae19b807706a604eccf582ff34f168be5d88db6b1770edc0438337076a0cb2398c37f1b12311c72145238a461cc2c17c70726c95a4eac6834a9bc3021c19b83b5075613247158bb1076e60bc1828e6f092a62ec6f0850b06565a4c52586bf151a1bdc6f5c3151bd537860438e2b092a3784c348d889bc30cdc1db83b506565fac6f058bb810e38ac737849517620cdcc178305076a0eac26483b707060dfcc5d803730d20cacb498a4b0d821afc12a8a8d054a1c1c18a8de4b177136c6c4582f9cde021c71593e3066e0ed41d584c9092a28d29f1cbb11b6e0b340435359831660ba623c2ff0c4e4f8a5d8ce2b31764d644c8803334fa2ec4d17830334d6020c0c38e831bb6384c7498dfd008e69b25d8da7d010e0cdc1da98bb17624d641d584c9066e0edc1da832b1c8639bc6ed8301059612546235a7d810e62ec5d8935913226a44d3e8ea91cde376c38082e5092a0c54d46974cb4fb00cc3a6873b07060dfc17e8257049e0a943164bb1b176021cd3e82c9066e0edc1da83b91c564d646ed832b062a6a34d3f9a2f0606073c5d85a7f9c560cdc1da83ab099239bc24a8a4aa6b300cc9ac5a7db176264401980871c563aa4741869b34fa376c9acc04926b169f61648219062a6a34d3bc04728e162ee6c29a771c8669dc04383ab076e0cdc157827d1c560eac1dc811d317510862108bf4b4f30ed41d5838106fe115c22f87cd09a169de0438337076a0eacd3b84c90e921cec1c092b51c5639bc24a8a712d261f84d3c9a7b87e2384ad3bc03b06fe0e0c17e824f04ae0edc1d58087066e0adc31386870d0a0ee4c62811534ee1c04d4d5a77959215b44ed5a2f82ea60e2d05d26b314562ee08289cc988f0c5462357eb862a292ab49c38106fe57c65308a71082e2a42724cd9d04fa3952710d58d2781330621184111981374627f859083231d3439d838306fe0bcc01d80af0c5a095a043ce5b350638ac0c880871bb502be179803b3511021e057808735020b1cd0e8a0105b6394a500c2ed3415036648995f11221021e0578087027e01dcd40819d10d649cc044803f00ee21c445285e309e207b407d8dd11d4600d4155806a810f13947098087015e0e04c1c813b01b221c443688a5122628047109a97033639246c695372fa635d2724c5dd2d3e3672710c381070a5faca414a019b36520c0cd8a0081b304ec9a4942500ee35d46cd817105de3602043c0af010e21ac06c9839027601cc03b8025005e0b1ca339a1d1c91036671095d11c16687417882c71c22055c03b4087a4e64a7406c808735320222043c0af00165a4c0cd808714020b6cab35693815e) (q (ReplayFast.packedGroup 6 0x28ac1b2835725922b2c52d8abd0a0619a415c8ac50da6483202ec33700ba1c840d492ad157906a6338822d230901760558acb0cee0174d7641a1a5566574bb18a6d06f200e4aba807f255e0cdc95e85110156194438f85031596145c282850703a2284c0d08abd0d0e19f45158ac5079a097c0d48a5b06b22a4423486010fee20b456986d1050f1dfc386864112aa137446d8aa701be151a0d4c3110ed20dca0d0c5070a0a0744509871f159619441bc833700ba28ac1ab83630d02296c5488ac508ce0f2c3bf82610da624c449d88c111c20c940d481a1036242da02ec765079a08b41c888d311660a34143805b00ba096c12e89dd14b659bc94c5af1818e2772d77c03900fe01f41b28a2b0e3e15b6aa892ab0cf246142b68a6d045a6bb608f8abc8adb031c2b689dcb59b55d495e850735996bae28281d2b5d34b645365289830e4a22d73c3bb075a0abab85c12d12495886a1e970a9b3f58846cf42938ade6b2414958ab8b8e62aabe0c47d099549b6a6c926d2cc558f616a944ca95b069cb7a53098202542297cc51b026d4a2618197c0a4bb64440a692888c831c34320893712a93e8eb1e870c99871e8c3de8cbdac764c922a4c7450e8e15241e0864e98e70f74bc944a986fe0f741e344a5891252b21d3c4a9074e1292215c42b083632f2638c75b2612556a5f3d2f92ab52ede233846517cd2ed692e8fa297672ecc6388bb50b5e31f25d9cc731766169c5db4c738b5216ac639440d881a109c20f8cc2a2f7473c8bd82d51f496b961d783c102396b8ea83959f30696b8613e8285230941f60ac815120f9549e0cf9526a33f0b5c8cf5a73882e69cac9cc02d3271628626a9846911f00a4447584383b662828b2c5dd22c9533e26a94cea9db0b24a76468387ce1a0a6f0c1811bc1555e04f955683234ad40c8579b85ea610a28ec3d72f3503c6078851c9c63021c7184ec1864e3b02b85c17d2e15030e01e80c2aa730064a9c5463859e518ad6fc8c3069d543e2ec950eb5bb0c645265adb813e555c6895ad986425d5aa1dc5d5287562661649898b5af17248e55ad5a4ea56ead69d27311ba0034a835ad180da33eca6f823f01a5549e3d685d1027a03fca93590d8dd26432d67c50523956b3628281d0b59717bc8e557fb8d2a5fead64c4d52c4143260a6819d285e21acadc8001000652027fbd0c901f23fda8cfc2db059a467ad63c4e523896b16ad590d4b5870c44cc8498d809e49da44fc913131a24420d9c89f03656b060bd948c84670b841194b158de22c52d5fcac90a6e289ad5ec71b23a56aee24e91d2ac371a54b0d53658de20c649b253c3a78621f2d5cc2db329d6ade106821107ca046aa37c71b329933f6587856d1a5533ee00c946e99f333e467d8cfd102a34d267dc7fb101233ea67ccd2d19f21ffc6975ab5821a05f41055ab389d63f32d58c13329d2438ad57c16324c96ab62938a9cb55700bc03a5aa9a0ea149c8d25aa7a196469c0d7901c9a7315742a685631a716a96b288fa69a37478427591fa9a2f345c2a985671a35348600c801d00d1006e00f801b00d1345e68b85571a4134467e485271ef5342ec068d111a166a94d534d11900220243fd8d10b54b206c4029aa4b54f20043fc8d0cb54b20446b55aa39f8a011c7b75aa185da0b9c8b35a9f83d23ec4d4ec2e11f4d6a6e63f866119015a4e18a969329ed5bd62e696f4b5330554a8b554b835e521493695768b6f57b40af85b6a8ff525c0ac954b124a000443a95b8a62b00b4a3f931532716a5e24a974c922b054497893488b1b069c2e1856f0b1a246c49288bd24e6229c48a808d03e20d04b545a9182d24e3ad34da691235652e173831532956a3e0099290b51b022cd45c00102aa00249d44195832a04d2d44d26b05896a1e18191dcb50760943615a7f92225cda4c6c89124e626329e9c317059a226424e93d2b4fb23241a85a7b830e4ae2d3cc6950dd6626ad36c6eb278157fe0dd95feb2db1bfccb654418bba1c04b9b891326fe4cb4a20594180665f8aa32c2e72e8e21cc4388945117a519427f9940b45f0b3c18a946531026002cdcc6f70a25640e0138078acf705d4b08443187e20b044768430a87f0674abb46b780ee21cc4388945117a50fc35b48d58592640a1c7c38f02ca226c46a468390861a0c3cb54478cea556a3b4c3e70ed221143cc52ad8d064a92689c531013e0e5c6a78d13006e4fec9568109288e0f1a956c531013e4ab4c3e967a9a9f1ccccdc4d138e9e1cec2974b89973a2e644018b889a1334246898d051012353a689c807103a344a684c81b1032200468459eb807a0e6412b4f899f7e3de40a48f88b37b4d445518ab10a9e2a5ac91c7f91521612ec91984b1f3d648ec918fe102a2428ac91c15502b23e02c88c14d00e562d60a582e300f156c62ef9922917f289c50f8341143122661669746825b226445f812ca8cf021c7454e9389e23a8cd40972d352936264369a05000e56c22b0c0bb0ac202ca398c89102510cae01a832a89cf00e4957817b30d10cae1bf8385021a66f2193c0871d520c9c72d98b51b6e0cacd4980f91c86376c169802f00ea21cc42f944d1d5d0cae04383271cb662d46db837f1b0a596c6c4802727c6390c169807510d649cc75794a50a16376a193c337010e0edc1da83271b6e0b34d40832b009214340f194091d36) (ReplayFast.packedGroup 6 0x11a434d850323aa13540fb43d98a06657401c807d027655448e792af2aea01741ec84690ae21ecc8e985052396067c23991d709423cecaa0850720511286cae92ab22ea00e410c9551239e1a6c73b8e750e4201fc16382ab01f24a2ca929029007e12ccb8d947088e71354abe9571125111a619b90d90a061a6c86b84d50a0a472c29d957f09da069c7fb8f0687b365742818c50879344c430b911287170fc48734091812244f21abc60d04490c96668840b1a0d0aa6cc08942851b0fc485941e1979e2ef436a8bd08343197c61840fd864269da072c0e501fa30bc32a8c3281fb19bc3318d5081cb19d432d866718590246048913e81a344bc80340918c2e445202ed575007201fc957995d2aa24aac19b92bd015601743ef84050fee1c8404880e501fa1f843d480d115922b3441b85050a0e2abc53d81d1141e16acbb191cb081629a2068c3370fbe1fdc07e87e10e420b1c146835701a103f63b78767079229f455d83cb071503463ef87450f5203f4068850303c103463d4879f0e8a068428180d0834311942338a4881a31fdc28881a10552034456841a187b2068452c832514a90f665688ac7064b1a0498641e18fbe1fdc3289283261a0c943298a7914aa0784563432594ee294c55f81e189424c84bc140fd8f521e7c63987df0fee144452381e114de119caf180fd1306140c328893705724a0c533893114c90a3624787df0e420cdc1b9832501a20a3453543c98ece1dcc535438b8942102c97297a6864b0f2c18887df0fee0c94250840b11f6473c46897a707160864ab3869b253a5fda192c0d114f90aa636880fc81cb024424792af32ba00e4aa887df0e421fdcaba840525560cdc055878901ca0dcc154832501ee2874a23896525c65a9c1168a7725061dbc28187e10e8a677a192c0ab080a0aa41ea832508ca11ac52f8a810ee61ea43f043258fbe1fdc288828d143619d419287e10ea61cdc3c6896b12ae1c342828503094a4964c1343258a221d143cf87a914de140c07e92590da2299a154c7df0fee29ec07b8a69051b5e4c1d783ad253103de1ea80f681cb02441ea92af32ba00e4aa887df0e421fdcaba840525560cdc0558c7301ca29ec07b8a6881cb4aaccae8c7301220f5495780392aa21f7c3fb9575080a0cdc05580e50ca2199c9418a7714ca03de3ad932a81cb4aaccae8c73007201fc1ab8091255e55443ef87210fee55d420283370a2202ac07b83d501ca0784638840b15021b5452441e1948e1b5453740e58e1a25544a9896712fe1e34aad872d148e578c53740df81d63d2a048d2af32ba00e4aa887df0e421fdc03f92ab066e1444048835706c631cc5258a8d14c2037c54780e52ab625ac4ab870d0daa2a4c07bc8270a2d0396328866725062a2206fc7df01a320dc28b4091a55e657401c95510fbe1c84aba840500fe4aac28880d101220f241eb83cd2f2629ac41c8a6081a31f7c3fb8337143e289c50e882906b220e45168a19145211c43d386d501fa1944333928314450246957995d007255443ef87210fee55d4202807d25560cdc95e80df151a29c41b980e5151e19d4068896312fe024441384890a0a52ba048ca8d0fee1444549885108e21e9c2f780fd0da22a2c307976d01ee2a142d78a0503a2121c04898dd004503de983802309c203dc2a340d18cea511c3c68a610eb2034454140e5951a1f7c3fb8511104620dc5498505150e4e4c28385030e8a074492c8a0515165da432f86d101c9037e957995d007255443ef87210fee55d4202807f25564af44148359107e5e5441c84c30a0a141c0e880df159228445688a5915621b542d5904f221206748b140df8a0a55d495e850703a2037c5248a5713fe29445238a5d2ed225f4a2340df866e144406f8a8114f6297c36a86751f46511a06fc25d0a0a55d495e850703a20cdc288837b08da037c5578a0f159a5da44c183d90abe276c95d8a9c81bf11b41bd825d0cea037c3d381a18daa03f63f480e58e1a038e4ab898481bf19d43bd8a1514de511c4b1896b11b222cc06f80e30516277c02d811c80bb00e403f92af257a017456781a10e3e2b2c07e80e50fee20641c88ab281fb0f541eb8a9106c628aa072c1a10e3e2b2c281865100ba2b3c3bd803900fa55d403f995d066e4af4288846912c625ac4ab870d01fa2a441ac836314b628ac0d483250daa097453f8ac515a60dec236847f11b2037cd758a130a0a03943fa8549154d03f619b85110342194438f8acb007201f402e8acf08d225ac4ab870d12da23f445989630ef601fccae81e1158a1b4c3688a5b15a60d5c98b8a2b14fe097c1bd84a108ca23641458a6d094e03f4d7841e1866e14440d086510e3e2b2c01c807d00ba2b3c234896b12ae1c344b688fd0a0655d403f995d25560aa452d8357035229fc250846514da129c06389dd03c20a32154c48f15960cdc18886d506e62b4c14b82a9262e193c53f873709426ba2234c78d2ab61d6453680d1153d0c9613086d306490e462828600864b1c344aa893712ce18f4397878c851b6b345094287a3a60fc488641a998321204ce041a1807201fc03e805d159e6bbc56585050a0e140caba92bd03a2284c0d0856d1455068633983370a220d5c1b182b914b62a44562847307aa206c13086d31d5a0a1a02ec03900fe6574aa892ab257a5d8c53681a100ba))))) (q (q (q (ReplayFast.packedGroup 6 0x19562ce883d25e61aec9a5423d8cc219e459a422b8caa08ac328860b14b2505411e83c9896259ba11ec22b0ca219543c283df0eee0e84126823d07920d9c4c29a3694b31e14139991b0c9612c4027966e92771984b834655834208ac1e4836701ca19ac32a97a506fe4efc52c80cb018e094ca46821f14ba2afc49d8209108e59cca0a966e92772aac53b88031276157c5bc493b86ce24ec8e98419147924ee26392b7107a167449d4a5d8f0611fcc8d4a5987be046c1ef83a10e660f241b3822b2f12087cc8d84b102310f261e4822b0cd60dbc32a82492cb203921e4c0e50cd60d8413883c90cea28963318ac08793289451340e58cd60f241b0827114b20392138c47b0f0a09c4c8d4a5987920d843358651254e287a32fc65f1585287e32e8d610cca30ea1e4c1a114fa0f2450f8a4094a704dc0e74a2388fa12c4bd893e0943f0aec52c4a1b967219945cb43c98cd608ac12483c88cd708ac14e94fb0456090c1b4865507be0dfc258925f30c119561ef837f0caa0da450d84b124be19aa50dc6550456277614e94fa92ab031c92d48db85b23eea46bc8db11ae3dd40a78f7e91af051c46b48db82ba414a32ac6710cda28a2054c3a10e7202a2324c15d210d0f261b3962484570f7c96c87370e66218406397952ec660a432881a106fe08acc8d92b708fe0f2432a864911b627746768b911aa635546ab84190ff2474a46dc8db23a6255432c972692ab2b0c3378c370ff230e232bc9550cae19c43368c3492ab25544eec6610cca30c24aacc2d0cf2354a32ac3df10c25d8cc14865106d21954470d8610cd7195c334866d1ac10f261ef97633052218432883c906c61954d4d86570cda321232ac3df056a018432a43c987be5d8cc1483c92c49195630787a887930d9c1e48c810cf22f7a1e4c671142d08ae43080cb018e0f7cc149763017e0dfcbd281a12f2a4b6439984e1080203941b3807b07761cd4335822b0792255432a866f11c125566458b4f083a31621e4c36707920824afc84c723a625548e78719238e17845ee866f18f1255630b84f71e450f261b386512ce6211c38b859d239e185c1e491771f4a0564133422b91b645ec11587172ce508ae07d82093252131c8e987ef13ba08ac9ea866f0cb23592115d1d30ca208ac3c58aef0ffa3102115c659045625548bb49dd8cda2e5c32c8b3891b7236c20d842f165a19bc5b748db91b6106459d866f173d236e6788659181519ae072836711b608242639a1513ba19ac217841919dd27768e987ef1436277455b4a1b9abe35743fe8d4293bb198c51148db81ca0d9cb3988470e2e167409b88db22f628f246dcf850cd72e545b6841b16951006136896c83430f7c23c840111b64b62072c0e50cd635640d08d52930b0f7c1bf80550f5125b613987a892af16242c38a9692ab16242c38d1c8c371b6430d48e1966a2f842178c36880311e420088e10e6a1cf41ef83a106fe132414d95250239254e17787b916a11ade17787b90d6d24ee49d8da91b82056c6d9493b927639ec0ab8e32927705640b18e2691c307f410188e108f24de460c493788f21002498c931126e2e0c2d78b8e926f16ac2d48b8692632c8c59085a7164923f62ea8a2114a20cfc55789ef152e20f42c488c091c30f7c23c83a111b71cd420048d3918227bc2c189ec918327dc54f8585156520b641391ad0dd2468a413c7010dd647d2411c2cf2e21099e5a48b510b062d12131c26704c61ea606597ce89c3099c270479f8f4611c4aed8981059e554a3c6c7a712fe0c5caf147898052149cc8b47698b96607a397c57726291cb60368cfb27da6b42386c19d24a66962369d26f11425bd2343c1a70ade177443c89131252023498897368cfb1ecc9c44667834e5464bf096f48cb76954c9d46538f2a4a943b386c28c8356ec0ac93ac8c7b5624b0f4625916e55c418b80132ad5187e0d3956c8adb08fc639454993ea158c4f644e184c6008a261c60d0045030606092d0894f0e64b5a412b8e1e04aa252c6ef2e6d1286934807683ef0f9ccce412b8d8e1b24312861f337503f6015805e81a3185c8fd405da57a00e4aa892af00fe55d403e82c702760174068812b03ee1ee407e84a1094a01fc163850508e6140c90d44a5a5564602250c50701fa034402e81f70f724af401c9551255e55d403f82c700fa04ec09592ab09aa141434d83f1094251dc8c944a188e60864824819d008e0f6491f447387e2638410c93e92bdd03f6068805d03ee1ee495e80392aa24abcaba807f058e01f409d812b2556431428290ff01fa141c7fe40fd8432069c281910301fa43c20fbd2bd00725544957957500fe0b1c03e813b00ba034409592ab03ed11a6b20926b05790f6634f954e83ef0b1c28185070a0a07dc0078219218e466c80d918d35b2465a0fbc5070a0a0f6423481f7033a4132234d107034e40021ecc5030a0e0f6487a910f200203f634f80fc87b3141c28283f103ee48f48cb924d209a51149f4944c83ef0fc428198e1112e224442f89293026491cc559224825744fc95587b9223242d4282869b04320fc48ab82c30aee22ec44a812b035e403407c850b1e3613b48a340d1aaea4abccae92bd03ee44b485885710a0a034428385032266401c89594cf008e0c8443c808e81a3141c06841f7b2ba6b3c957995d07b200e4aba9551239e) (q (ReplayFast.packedGroup 6 0x4b6411d8736941304ecbd88a09257a2aa2504c5a724ae1ce43a387dd141229d454b8a0b1566048c2c4841d21b128262d785ab15a2157c55045af940e16a62af8a108b4f16bc2d48a150b4e2822554cf9123952a8e09d97a50b352a568e991cb0b9e471a2d4c5a90b562aa2535d62514d508ae1ef809b0992646c39983a1021a06840fe82032f6208242658a8514ba5e941158e730e660e8496c99070f021e1c54a8e1d1aee383c1658bb32ae608fc60b82851c3e1a2c38d883d1c32167447e8e1a952b641c0a5814f15462a543c392af0b3a1f2c6e58daf06160b945d94aa39b864abc764422bb20e1e043c3822a952b39cc74b814f1c292a1604d847b065929de16b994283a707f423e81d294a711ec137991a84571954498822b07e23872054c3df017e02a2335c1fd0cd5288e20d8b4891af1fe45c7465596d22dbc2af8b6a89d33e4c7e0814f1fc10e6e0ab814b21650d6610f825281bb235c06e905302be684a06ec8d71f11026e0d097a507be0d641b3809b25b24cec06e865529f6082426394c90a920e6c2b384e88cab0da41b39415277e013c341854914a60e6c41e92f30e8e59c42b18557152913a651d841914e90e6e520841914f903960a581632201037604d933b06b20f7c96c83a101ca0684bd280dd073608240fe84c72f62474c341948d09d23f0432a90db23b2175cb0544e98e3e471c2f08ab10ac62a5a1cdc3df01360e8406581a106b24b6499d948d06d2039427491cd0e263eec8e3839b286a6b1a274c3670e3e1c643908fc12f66314cbd88a7713c90e6e8e7839b1e72009c8e8902707931a54d5c439b8a160e6c8e384e923890e6e18f8f3a81bb0f7c04d835906ce4b641b480e501ba087c00d839b0792646a39bca5114ea0aec51d439b8f021e143478e7c81370d64399876d0eee1cdc54280cb06ce031c03d839b017e0da407281a10136288cc8d8137154610043474aa386b21ddc542839b01ca031c065836700f629ac04dc9e501361c4c8bc8fcc950b0da41b383df10c24efca0a811a93bb41fc7e0815f23b1254e0af907a8e6f1ddc1ac836906ce0f7c39b886124b663e49df8209282a045239bc7772f4a1db43b9873706b20da41b380e503420f7c06580c7073654dc95786cb0b3a082442396730776254c53b868f0c9e50d408e495393ca026e0f482db01350d6607281a12f4a0f7c4ee87730eda1ddc1ac8861018e254ca9b92af150a1522545cb4516d2106c5bf4a858b3a082453b869305560472529ca5314fe10645214a53885e1074519495393ba1ddc1ac8861018e1db439980e506fe294c28b8953096257e45428a89b4be47c2542d2550d25254e529835910c2031c06589dd0eee1db43b9873301ca06841ef837f12a612cc52cca1f0239254ebd996732f6211fc4a983630d2624ec537920e92a711fc362807b12a5294e4ee877706b2218406580c70eda1dcc39981a106fe294c349836324aa1b1403d847f0966254e511895294a708241ac886113ba1ccc1ef837f14a6017408e8209143e12cc3034a5386b203948c282090b7e123c07d91fb239a3f3489e8163275a499250fc9712a490d664ee876d01ca06841ef839b14b22a1492d948d06b20824551435993ba1ccc3b6839b06fe0f7c0d08a8514b2039455b84b105360d64690811a86b30dfc1ef81a101ca2774399876d073629645428ab703fa12c4c8d829b24b652340988a8b15120d6450f8a529513505428b836f048e2a22545c37f07be06844ee87330eee0e6c3b6925b01ca29645428ab703fa04c4258991b0536131c28b8017009a4efc17a8a8a956f496ca468aa3822a612c07c829d1a4219ac098838a94b303940d083df150a496cc7c948d0412045407c829d1a4219ac0998a5893bb0f7c4ee83a1098e532499d82090a2e04340fe84b1017e032c07281a12f4a4e5c96c8a8507425ec4a468a8914ba646c96e8edb1d96387c6e387dd029a29ba545ca8b15122972545c7df150a2a24c8d8edb1d96387c73e814f14dd2a26bd78a6693bb0f7c4ee811c950b0a7c349869104922a2a2d7cab5154616bc50549dd87be0e844ee81a12a6e02fc99d92d901ca5e9407c948d0cd62a1452cca770717439c8e6913d206a0e2c52c44d389a665f2542c3df15120a745428691151709c41b74a898f325e44422859c950b0a74cd4837f0492549434984b30f3129de53b9a171f2529de53b90db02ae42e253bc14b027e44c2535d0e7239a052c7e649dd87be4b64535967308f6277453b82f506dd2a0e313869294ef068499d967307be0e8496c948d144653244ee847f01ca29dc4a9920f04921a4a53bc7df14ed254e3ef895314ef29dc53cca7927ba473a53cc7b70f6a47f253bcb9b173e20045d149538fbe474c900921312a63f4a537cb8914de204c3fd8b8e94df2e7c40c8b8c927724ec89890db0286476249dc93b2172053c8ac49dd87be277496c4a6b87be4b64535829d023929ae1ef83a1017e4cec96c80e5034203ec53587870f0a66a47658e35023a03e4a46997d026e379c6e38ebb0bb2387ca8180032a5129ae1ef837f09660e84a9294fa94cf3d2c8f284e923e129660ce8b1c94a747347e6838b05ae2d0250fd0e723f6053c8e6493b82b6050488040e58ca25d94072465d943e19743308679186519ae23e8a52845716f449891ca81cb0394335822b1275) (ReplayFast.packedGroup 6 0x8c19f8a5314b502a605480e3034229f41ef809b00b20eec26482090342157c53a40e381520f7c04d805907761324104806309961fdc0fe822b0b121d7c20e87a301c625e44b9897b12ce238c44e823707421ddc142838b0abe2eacbd18bc68717026c1ef8059077613240fe8a10850b11bc1fa423783b602ac0b281230b52282a115c3df013601641dd84c904122acc50a80a8831f04d486740a9af4a2a7c1ef809b00b20eec264820304125e942ce8a9700c60f7c04d80590776132c3fb84c9040607f40d097a50b0e02a45e18ce708de048c20e87a3264a436447597b112f60e843a980e28153018c2c383df013601641dd84cb0fee13240fe820907860684bd2837f0eaa02a40c7866f0cc608ac20e919d04fe0a148bb8f3d27f600dc0868aa284575e941ef8ce119c61ddc20083a0831f1fdc2c387552f4225944998a7301c71074bd540a99752300c2378123083a1e8c65e97aa80c7018c04d805907be0eec264820304125e9411589ee80c70f7c04d80590776132c264820307861db4bb188430742087c086976500c62614346994d2ae6189cb2e8f2f10462792031c21f12d9016607186512eca038c49d80a90136016432883df05624b040318061046d0166071893b12aa063c02c867101c6194449d8955031e0164a54823c81c70f7c0718773071620e43cc40938092024a1c5c09b01c6106c1c5893b12aa063c02c97a513de157c4f6441b841220fc267438b80b224ec4aa818f13e9038e262841b127625540c7805914ba5e9407187bb1446235c5c5422b95a627b2071c4c52f4a068452e8a850456118c23e8059127625540c783df01c655cc20d870b01361dec25a838b021a4b6418784cf0ea6212438787150562167432a87bb11fa160c58f8b8116fa1a0c59848fd96462e2c5998683171d160e2c191590bc648aa3ddc7bb16fd12d649d8955031e5e9420d805904560f7c25a81188f772e342af8b9e871708ec3d4810d009e0e2c267477b927625540c797a500b208ac1ef811d096b12d4577438b909208fc0c783df2ae611f43b1838b0b7a480c387830a871711f4b3880ed0e961434327868f07151d8e2d180ed1261131620d83df01c655cc49d8955031e0164115847d077e2a1452e809b2f4a0dfc3b69763048e08fc3cc84c510865d9408e94350ef603b449887628ef711f42de96710e965f623b1c59d0ec6486c28b84e524511d8e28b91a711fa47ba385cb5716362d545b18b6116b62d643b187a30b561ff42c187eb0abe26045af89330f761aac5ae88432991106e49d8955031e016404d8209099e211420d468386f61dec12e83d72f42258c4bf88d90fd6576c0d181ab062e42ba20dd7a50a91038e49d8955031e01645428a5d0136068420d86130d06286c58e89e304122afc26786c50fee2c9407186af233e3ee2071cb53169a1b5499e86ab01c61c2a4f1d7a51516286c2ce89e3164a160c7da90cf05ae0fc45a04b2596e20aec5a84b1d83422a1402c893b12aa063c04d8a5d08361a0c1658059127625540c789e48d07184cbd2919d0d062c945a88b4516a62d0459e8b4f0f461fe48e9878d12e64984bd48b1c964b46745b486c5164a2d2a5b4d19d059e473a592c70f16492d2e8e98b3593ee27e43fc89f48d07467430983df0eda279416791cf0d8a210c3cc441b927625540c78059150a297404d81a1083646745b4876d2ec62d2c1218683166a2cf4593833f16992d2e5b68b5b05762d2a5b4d19d2f4a0f7c4f8982904862c8459ac2cf239e189c592c2cd1f812c865a88b4516a62d0459e8b4f164e1d7c3fc878d12c65e8220dc93b12aa063c02c822b03425e945458b21041212d44f194c90abe106a590c1a12f4a016449d8955031e2a2c04d84cf164221142ae89e296435e940d08059127625540c78a8b0ac6106e5b78b9f08362d3a58ed3bb1691286e5aa8b6108362cf20c7c203031d25564aa8a1b163a082495798f8963b286c95795869437016404d97a51436133c104820315df27b4a64966c95a7157c4fa4a23901e1ff45d04a1b92760dfc11583bf098a286c569938e94370f7c1bf822b077e131408e49e396d6288c5c6423d847a286a338c9e30cf219c45c94ad3818e064a49dc3df1276080cbc74ac38b8e170c890464b8ca2192c32b4abf841263b24bec97d2ed924ee0d0822b08fa04d202cc22b08fa06841ef813b00b2082449d97b1023124eebd2809b00b20824267883f127608ac09d938f2cdd24ee09d85a127c1016609d822b08fa0684bd28059157e5ec449d859b27c124ee0d0822b08fa04ec55f97b100b25e9449d859d15852b1e2e4935495872b1c56191390282438a563d1c921aa050c894493b957e4abc09d809b00b2133c41e8839034208ac23e8abf2f6224ea561c15b029e42ca49dc13b07be032c03d95730ada5894349893a957f0164ac34ab78b8618f2551c13b31f2218409a80a901ba020c11d802280b304ec115847d0342016409a813b31f22184b9880dc92af04ec4ab88c09413471c0b0814f20ad1cde0a58fb48b5f46740b1814f1f0d01660d08a5d150a08ac23e84b515465324086813b2f625e94504850d0b7a01642d78737156e4bac3a385090a892ade54f8a158abe2b3a39bc737083a29cc2af8a7c8e6f161c8e990d9101e048c53e40598b7a02fc06583df0a120164b3880230e72))) (q (ReplayFast.packedGroup 6 0x5340a485af0446646a2d7c7770e7e37c46d483990d5d088e10483df0786046408e8055073202fc06584af0412015c3bb83df04461abc7d042858b0a015422586d50da20a143a08cb904e23592142c05508960f7c562837f04e2497c5f841e191c625fc0f041d38a92131441988470fee0824139858500aa10dc22584090c9a16bc4b188e312fe074c2c48d6b03c233ca0e9cd2f19ca1e9caee976d050a04842d181d3178119366b385891a5516be2a484c5108e0154257820904e6111c21b844b0b5e193439b8589183a0994c8d87870aae346239bc8470ac634b2326c64d0b12321c65a82bb19e519366348c9f057633922d7c0550896082413988470b5e1fdc39b45af8eb21d54696454980aa11242c2820904e61522262c055098a12f422384490c9a032c1cc85ae83c30154225840908e21e9c14295dd2eda1fa409085a303a607845e782710da22f323a0c7590e6d1c2e3d388e312fe0a14aee976d0e162f1239bc6792f4116be2d7808301c51c2e09085a303a5131610483df098a04622d7c20904e6015422585ae898b015405f80cb1066211c10482730b0a111c21b844b08120f7c2628a41146e14cc2a787871471038e07182cd05a645b2344c6891f36050c7c546afa51218d2344c2d3215919562d18bb308fe1fc2299c47b14a65792200c55f1f3669347bd40cf9f163f240a48f7a80af015cb518055088e015cb2480cf0ef210041ef837f06b2046425692710e8214ca1acc03706b109a634d9a2e834318f481a40599ea6299a02bc68901960154223844900f619540d0844b00ae3e6c104821e80af068402a86890196111c224807b1b76195422583df06fe076c10f8059097a12bc422884700ae646c08e8fcd2a4a09a4470405987be015422584370892111c02c81a10d120e64065865500f636ec0ed837f278e1abc2558a588d5f3e9c7c58fcf1fa63ec40a182e10f662d42344c3df02320154224844b0412087c32a466db53a2ed232ac05503421004223844901023f222afc55f210e054489c455f82b2057c83041a187be157c104811d00aa112c22484470d121cdc2af82090b7e161402c848f01f61c2c32a875303421d7c4fb89f113ea1abc336920a8ebf05640af905d05ce41aa3a9da270ea605640af905b05da41aa3a9c9f713e201cc3578871275644fa32ac0550896112422386890e6e157c10485850802016421b83df06fe032c05f83990caa19acbd8854902b242b417690ba8e6f290c4f28589146d1c2e104840100aa12f41c8c3910c0d1a4e23e847b0125195607c804900d21a4c25788470caa138415846938a0e181a02bc0570ca91a261ef8055088e16142af86930412100408c83990d120bb48c0468980aa11242c28549088e157c34982090d111a4e5208563146d157e2c28055088e1a0c02a84490896087c2af4263853a098a2afc5850802016402a844b23fa157c3578ab30ace2b3a2afcaab0abe2aea344c40100b201548ad8151214a0e648ca45858eda1e0402a83df06fe5d943cc84bf095e046408e991b053254922afc55f1531099e13386890b0a31ea344c5890b0e31922c2c58518d91a0e51d8a410abe28da338c19d01b11956349925f0d11193610495868b5f11242d045a9945e290c5198a4113fa291450b87550ff21a0a2c1c47d0b06073a262c4c5145e11b451945a78ff2590a2c1c0f909a113165178a3f1486290452286d50eaa1fecb21440180aa112c2248401041209cc2d044b580664772237da9f08370b345da422386fe646c9fd82230045106610494fa88030154224844b0b3a5a8c02a844908961674b248447006e10041acc29106b1100602a8449089610dc1bf8a5d080207f42569271097e64bc0c7d907031d100602a8449089609cc2ce43f58066020a1d0d1bf059a2c821c5c399044a1ea2115d2e904563e4c0ac90b884e70f7c0678118845708ac9744263806e4efc03441a1854a4efc93b418f8f021e1c2d38e1d1daa06840c742379f92686c89c422b828605347cf421f92ae234a0d0c1a1043e048c4f7880f13ed087e53f880f14e90686505880f1425063e4fa8a7d02462842071cfb505923eaa054d1571fbe04fc87f409b8bae17047f440638b7a66f202cc0550896111c36540578412211c268405587be016402a826310c20a4408d405587be026c02c83bb0992080c0fe820909960684bd2837f00c602a43b9979325f620a410f80cb017e5ec402a919d01c6063c11580570045063e868814f029646e49578fb681c74674bd892b92fde16bc39b818e80ab0eec264810d03fa080c10f84cb107a20e441482090786038c011805504e608ac11b85bd0a8a5fbc3a387e10a0a2a0c32e8a66846f08dcbd880ed2396106495c8aa9296a591a115c5a301da169a071c26f004502a603183df013601641dd84c9040607f410484cb03425e942ce80a90eda5d8c326884307425ec4071822b07ea255c1c543f5843e09bc3d4438b846e107486c812313fe27ec19f8a0e846f287453d833f149108ae1ef809b00b20eec264821f04060824bd2859d078606848ce841d0f52294c4ab8a8114f6292436a91bc81c70f7c04d8059077613240d081fd04060824bd2859d00c629fc07188c10455038e1ef809b00b20eec054876d07425d8c10f84cb1086038c515422b831e048c50940e3817e032c02c83c31596) (q (ReplayFast.packedGroup 6 0x2fe45ff8bfb07aa128c47b842192fe1724bb64125891e194404381db064e1fdc37183cb0842119425188fb11ee23e4468896711c625fc499955b024a1ec441288350d6a26bc620893d2bba611cbb64125864e1fdc1c0837f08b639fc2249a73307226c459d8e11024a571a224c6a308921e8cbcc8447264a0524593444993622cec61f95c7108215fc61544478ec20e3411383068843123c328808703b60edc1da83ab07720e041bf8b2d0842302c22d8449088e4f7a224c48f0702021c0ed86510842302c1e587f70bf2301c224882b181a1724bbd93212bad11262fc8749076a213499a87f4888f0e0404383b90b0e16246038c03108217cca4e8c090aae3012210c3cb0fee209441a8c0d18122f9caeb440f87020dfc223840f0841111e1c0837f1656102c5964419808e0f5e18c97348743210c41a8c1283f310243fb83b507560e041bf8831107a211c2648c4318162ff461f8c2b082a556c59d896303f225fcbb48bae87230e041bf8bf7082e30021c5c38106fe4e341abc38106fe10442118bf4852b1d241db83b507561fbc39486a3064e3b0c7308ec7065a0c5c1ab8bd31c960bfc2658295238d0d5e37183b7076a0c5ca76832d17a62fcc94e86bf11862fc43ff834c852b125c5f4428ba50a4cbca7b42858d36652c002800125260afa13adaab1c8509b601b98b884cf0c9c730425b918a093645b946c847b0c9c745422bacb63a2a111d4671bc239ba0fedae1076e0ed41d583b91b2a09fc6bd418f8076631a08ecd85350a3a2a065c181060d02fe26a86b5127a5f0c46e8e650ae2374c706406394da102c53f4061862a682ca53405780c60f7c08e805580ae0154223844907be0184b5f807b01964b6a030c0550976063c03180610b0a111c224844b07be5a8c08d8399017d063e031806100aa112422596a30b39018e02a805700c2018c25f810d07be4b6c126976b095a07f4224843708960dfc0348d21009a4fec0988a5d031d018e02a83df30f2018a10fca25159107860f08b390cee2e620f0c6790ce62cda0e9d1251586448a071d08d1f9e054489f40a9859e0b6c7d8406380ae0f7c96d964900c201540319655015212f42c284470892112c05fc21f01c61a0a054c055088e11241fa406380aa0f7cc3c80570eee07843198055086e111c02b83df0456074c0f0844925b6088c05f80cb2c92018c030858508961cfc3a587450c1618349e3858304ce11fc2558023009e59c42de80a9047a1d8c1d08fe48153167412d80a884cf0dfcc8d93fb04e907861bf83df00aa10dc224805725b602fc11580cb0896111c2c2806100c659240e981e109a24f1c23e8463264e1674041826704b62792133c6510896111c21b85a90892112c2ce868901c502a62ce82670caa02a212dc21f01c5078625580f903c219ac09b8783031d08ae1ef805725b602fc065964900c601842c2877700aa111c224843708960dfc11584ab04b61a44cd4991b27f609b4011425b80aa10dc22483df00ae4b6c05f844b088e1ddc2c2806100c65924065822b01f219ac25592db06fe096c1e18a1e84b71ddc2238449086e2974c8d87870f0a641c12d89310cba3b42115c59d09a20eec23e847f2f620a14111828b009e4b9c32e822b14de087c922428b87760d5a142c6910c160a52031c0570eee0154223844b07be090c145828504e60aac2688063052b1b2431a406388fa0154224844b00c259242ce8a5d0a2e16143a5854300c509ce364811e80c30154224844b041209cc030829486af0d5c01142958b420e42145c3bb052a1342142c3690d0a13441dd82b084b71e1439f99a90cba1abc12d862e84e31fe4516425ba78e3e3c1154223a512047a0f0ca590231074e23d836109a1018610482730b0a015422384370fee12f441984c50a92074c030858903c2088c3c2825b17b631bc6358c5718ce147423886d12f0a258a12dc589086e1024356828b1c4a0e2c0aa8e0f278e37da111c1e1098a1524030858903a620cc02a84af097a1fdc10482730b0a111c21b84093236096c20c805b050a1ab4145838b0446300c673851d07ae19d44ac42238a661d5469982232bba349c472827113024cf465045338f461ef4661897908e2259c699851d18450e2e0a1814d02923e5c893928920b90a2e1a2833b183e308c6018beb0eaa09c43cf86d118350a165ed8c6f18d6315c28e83d70cea1e843aa847112c625ac4b2897f116624cc3f4828b0dd61ef20f0c20907be04741ef8055095e0dfc92f84c50a9201842c4820904e62a6c02a8449088e015cbb580bf019612bc262854900c2074c41987f7041209cc2c2843708120784270991a83c30fd42c4878703c22a841118cdf0aae339a111c4710da257744c395da83c3050c0a68da880c3015425784bd041209cc02b844b07be07841118c2104865dac06580bf09c2646c157873f00c20e2a111c0550812112c10482730fee15240f0843719d220cc69a870b115e1614698844718da074c25783df068a0f5c33a811d00b60a2c12d825f32361e1469441e180aa112c21b81e10b0a158c67a41e19066015425782090b0a112c0f08d6d0446646c3c3854f1a7d088e1ef8119078601542258447191a0f7c06580bf0a660aec65d41e183a615242628833108e015425787f70412015c20484710f4e07844b182850fd2260447295dd0286) (ReplayFast.packedGroup 6 0x139c6f083270d4614443a4873b06fe1f6c1118eb51bfa390c3da96ea87ab0e44b2d8eaf064e1a5404380bf0dc60e041bf871d06ae36dc75a802f26c60f543d887b5330a39ba1eac327355621cc42f8945289a378ccc48dec872302fc1ab83911d5e0c9c34a80bf0dc636dcd55959510da3a8c489871d2d3e178475a43579d26390a14ac0371c0104962e397f4817f02fc283812484eb58cc751418fa6b6164a092ce5b052a376c05f83b70e9a193c9b887110cf618e409286e3031e26441ab82751dba0c546e496ed1ca509d63718eaf06321a5436e894b10da09d46db418f9b0a0ed405f93710e361c4409283b706661b8c757804106320f5c1ea835104fa515c43c887f10da4cb44a79375031e395c729849d331225dc7118e4d101617dc528418f881e1a544bb84191b9e4ee40c744198ffe6342207cedf1b92125c01d91cf05fa66921eac04112d2230a1e5c73b07561e6214ac0bf0a063a0c14a83b5017e0edc19985030e9e0ee452a854509ba293a1c6d4ed10be21fc94b4377861228ba14acdeb1cd60c846eb41e380760bf4c3241258dc602fc28182771cb63abc6ed84191d0502fe74580bf04ee1b8c19386a30e4e04940f1850b0239078e2798d9d1afe35cc18c829535bd04961938277054a3abc34a80870722049472d8ddb1c865f746db41258a1a142c6db82751d06078c74d886b09aa611c70940bf8dc602fc72d81251d160c9c35187290fee075475783770a166a521bbc327076e0ed41bb8333071a376c1d3c695127a242c36d8947119649cc18c8977252a02341a8974508d6696c2d697670f4a5a6a1c6c32706ee6544ca9861306ae0e441c6959110e621ac464894f10be0e84a768dd487431a5436d9273063225dc94a808d06a25d143d0846b34b616b4bb3969a87232644d4a438d864e1a8c1bf8da1063236acd25838b861231121abc037318d0a56ac5832683f3182449a892d0c390756d408e8a824b3a2c72d80bf0dc6021c19386a30e5204940ea817f1bf9075604383270d461ca437180bf1cb6049463181d5069a6a020eac087064e1a8c7048df90d2a075435a86b30f62184c59f830b27e6063c6ba827d1be507560438e371bde0c9c4a388752c72368c9f98d7504fa57246f941259bfa021c1db83b507560ee40ea81f9024a04ec0be8e7f27be36c42ea8077266266e2092c1f903aa021c092834d052a39221a6c37f070a4a6a14ac327010e0d5c1a687b132a6251c43a82951b7e0d4c72643579c7e09f46c0434d87020dfc25f845a852b0c9c4a289170baa5a7a0fcc08702f607e20eac08703aa0a540bd8ee1024a04347244295864e3b346e6869b26bd075619386a30812021c1bf81d5052a36fc1a6813b0942184c7678e4d061e08b4518434d8e921cec20487e1024a0c3c59f429582f63b84092810d1c9a09f46c641d5864e1a543a4873b0d4610243f0935f03aa049459f830f03f300e4c3441d5810e05ec6db4125807a61a207bc871117a50ea05fc6e307020dfc14a87f7024a39ac7308087064e1a540ea919d18c612fc73181f908b6115c3d8883532a624f44a39273253a21d407b82fd1c76513405f8dd70a16397a07bce61010e36b4a218df501ee05347068da506562ec46eb8d7f0336508207bc38106fe2ce45958b2d01ee2cba0fcd19d064e1a5404381db1ade0ddc09d818102d605f46d68e0d1bea15c4a219343005a312c4359357319a1d743d184d909ae26b44a488f9074d07560928e61064e1a8c3938651052a1d2439d840903aa0d5c1a68e630fc21ee40fc434d9cc20c9c351808703060c2a092c2950dc61d2439d837f1d16021c19386a30e4e1944092838d08120d341138357061e060c0bd87e1071607e41c887b91086211c1018e0507122fec5fc856b15d107e61c583a103f2304a1abc38106fe2f5c5ea840b082e2f641d081f8869b3abc09d8327010e1a541ab83171b6e102435187490e76060c3f0838b069a2314996989b0d663934309818e86af0c9c03b8873128a232435a835706a90e361c683171d5d0e3673783d5010e076c3fb83b7076a12fc196838106fe2fa45e98bb717ca0f2c22a84a317e223ec3b088d107190f5619386a3010e0edc1da82271cde0604196830917a50496328832703aa1a6c09241d587020dfc20792cd108607e40ea8417083a2caa0eac38106fe2fd42168b2c824b19443fb838106fe04940ea8c0117ea2cb44188843107a211c6068c091816301c3d0875b2ab6161cbbc41d5824a194419380870fee1b8c1ea846508921084223846d08e20d3446288b703aa30444188c4083ab51b40ea44498fee1b8c3d8883d104a20d435a89ad182a304449e95dd2ab6611c4be4447824a021c1ea84650ca20c9c35187f707020dfc210844907a2556c0ea896312ca4b8c2258bd91826116c223444b8fee1b8c25f88311cfe112c621844717c5112e3c694ed116a0d32224c7f70dc630444d78449187e20c44b987a3188225fc3c693250fd60d34c2388c288431fdc421882b10823054607844b084225ca232c6510fee239c475896712f6556c2258449982220f4224444b8fee210c42083a1181e1754d3944498fee304459c8c3f108e69cc2c38c2887ab0dfc5fb84bf0891049604381db07020dfc247812517ea0f5422d84499cfe0edc1da837f062e0cb45f243d588ca1fdc41d8825106a)))) (q (q (ReplayFast.packedGroup 6 0x5a1a257d3652339128e2e196aa894305cc238d7152aae075a236c2e1233911ae8ce83e785c209f41f3426587c609941574465acc606bc2bb80990e6221e222cc0a1007a062c1cc852b01b5115eb0481d688ab18ec225c3172e09112618095be888f1c3ca69442d8d7a53b2210d5ad12850f9e375972e87c30c64380893d128e25141d3890b1196245c4bb835110165a7a073c0e702310f2e34d82d927ad0ee61769374876f1b94aca43b5859a5a54b4e439187ce1e5a1c1c76d07c10e063b2822d2b8a0a221bfc5190a850da697e86c886cf1ee4ca943618de65fb21afc2cb2bc10d5e01982b5855650d2158c18d0fae167a14ac6510fee1bb43f392fd1ac619843328d69263e30f20eac1e703aa079c6c2850309da3a0a13ac69f121d09b604c952884cf0bec36342578d2a243a115c29f04a107f601782d312c1079e72d80f9010e0edc1da874303fa08aca0b829d03ce4f9c19a8266845708ac6db8e5b03fa03e46ed8eaf010e0edc1da87431c860cd412b82ab0a064f9c133c51706e621141e54257a9a222e445582d3064200bc75185031d0618ecd1d96ec845707f472d80f91bb63abc043874d0e760edc1da837f1d72581c4c8949b00ba18d47218ea90c9e0bdc6fe83351cde0e241908c8f04ea0aac3464223871233520fece8b064e1a8c75786e91cb6021c3a6873b06fe3a4c1ab8635157229a413a822d0556289a0f3ce5b35260a7413641e38ade170ca4a40b381761594059419181321e2208ec13f033a278208ac63b2e0902fe4e28906815f1b9c9b14087815e045408e8e69017e399c04382c7032238ec16d82d91b5a467401d81e30d0a66920c8c115015e04741158e68823b02bc05f81151cce1a8c3888266822b021c164811d0d460c9c08a80bf230a1c44725411d810e0b3c08a80870592394a08ac087022a1a8c95a8327023a1c441668dbc823b02fc05780871c9e371208ac087023a01c408a411d823a064404382c707060dfc0fe868503ce095a0fec087058e0e0c1bf824f03cf00ec1678dc8832302bc04382c7076e0eac15b8360823b021c1638037334a0a9405f80af010e0b1c727949b1b8902fe04380bf059a02bc72d411585ce079a05fc651017e04540c880af010e0b1c1db83ab059e36b408e8e3a832302bc04382c7076e0eac7298dc9023b0d84a4d82b6822b02fc08a80af1b5a4ad471d4115817e04546db865107561cec38a8797076a02bc04382c7076e0cb4a4d82b7256a395472b81fd062e1e2c5f741158d460c9c0c88dbc817f02bc04380bf0d460c9c08e81150592398208ec0af010e0b241688e58822b02fc08e8e51022904760578087059236b208ac3ab017e1c541da80af010e0b1c1c0837f09a2116435d8651017e4dc405783ab076e089c158873b0e2a1e5c32b40bf815e021c11582c91cd102be04380af0e32088c05f811505aa372208ac087015e1c6405f8227140102fe11180af0e3e0eac39d87210f2e0ed43a487ef0e32021c16383b707720e041bf811d1dbe394c6e49a1d06c2366c1b482d7239e02fc22c84571c721f642cb818b022a0e44703411d815e1c8438c87490e760ad43ec82b5044602bc38c871f010e0b1c14a9a1d06c20d7c1b480af023a69d404382c70e321c8405f838106fe115c0c58366872303fc9e489de86cf0ee41d5811504460ed4057808705b637346b88da71b4603fc2838da1039e218c1908ae4856b088c05787190e3e021c163838106fe0ad41b0836908b20b6c1b343618e9a1cec1bf862d04a10ad61118295010d088e057871f07561cec390879726e21c6404382c70e9a0edca4d92ab056a18bc11186572309088e111822b85aa021a111c0af0e3e1c6439d874d255618bc04382c7076e0eaca4d82b50e421e5c9b886571dad02be04387490e760edc1da83ab077202bc11186a30e261c5c19393711d861fbc3cb8ec71d7e392c16982d11b7a471cb038de12512362c15a8e311c06045414180ff15e22bd457986d9100a2b9c1b08aea844702bc043822b00e2088c760422b815e3b04043822b052b0b6c6d5422b810e0b5476040bf897602fa111ce431b6e0bac11140af810e0a5438980af04563b0214ac2951d450d9e16c8db0852b0a5404382c7343a362cd0e965a852b13d4745422b85b636da08ec7490e761c6439087da817f1d2439d838106fe116422b81850fb1021e05f822b0e3e021c07c811d0a16021a115c0bf010e03e41158507010f3abc05f874d0e921cec1da83ab0722021c38f87190e424dc43f78797052a687431781e91d6a09d463f8c8319021b644028c4906c2317a14ac087017e1c7c9b8850307561cec3908797076a1d243f787191d5e0d6c1b382951bd23b7c76b8ebd0c760c8464a8cb1100a32ba14ac0bf010e1c7c14a87190e761d343178eaf0e42140c210836507561e5c1db864b08590a5605f8365010e0e4438f8294885b0c846f24421817e0d941b3835b010e0e4438f9371076a1d2439087ef0e320a543a6873b0c5e09d41d5873b0f2e2fb46498cab195a32a440286631db1021e0438e8a883b534493594a488330c44207c96f26e90e461c88eaf1b0a36dc6ed83d5ab4a4dd21c8c087017e0e4438f8e8a872302fc3a6873b076e0eac9b88e8b1d461c6439092ab0c5a1e5c15a865683234ad47254087817e0e441ea80870e3a596a043c0870322) (q (ReplayFast.packedGroup 6 0x3ce2213c4270855188601688428c23188430843918ece0e4223fc47f31f9025e16a8096913f0b44b30489d805a64da44dc6f527a521d63899a6490c700b4c924849b3524f9a423c1552751211671b983090870bbccb1483f80564e6241dc1af216520de41b836b1f76051c7c54837a0f641540a58f7a9067423483a90850c7a3fba054c0a92daa46aa415da39105520c641886fd0dce47d2418d1f30de64842415cfcf05a6461a412d70f05b6236a067c245019d1ebe3d7930a901f471c1f890e0901713948d0433189160cc23acc7590ff70c8418b901c8fe31fc48ce849d22511fc624b849922391fbe1d792b08fd746841668fc48fd3483419090348fc30b4ccfa47db89ca3d0a3e0d65d0f7b5b747a147bbae3243823d4c14d21a91e9e0d395008f4b224445b99948f4319dc933479f90da5a323cdc4f31ea11afe2ee86be8f1b13c490747898e0e1bdc9284783830201f2123c16f00f508ee11d824700451dee01184c32a6208922a2c04f009615123bbc3b126351dd60ae92648edb1ce4a2a476b8ae20524a1d47638bda4b4a3afc16b037604d23adc59d2a091d4ea89939e8e87035cc8a80d28d7700f41cc82ff02fa262a2cec385014e5ab21d5c1b531150a5638191ae848b1674987908683c31aec01d8245007a1d4c1d58763052a0784313875b0ed507863e685f3106e078214ac6bb048a1d8c1d58753007a00dc01d875f052a1f3441b81e10bf61d820f0c19903c215b63a1856d02ae056c0a98f7e8ed3140c84144ef8a063f1214ac7690ec600dc31186270ede1aec28186470eda13bc7a88f49052a3d3a3b6d1e30ede191c8f5829523d11da63af83ab0b7e1d4c01e803b004a1ec47e391ed210a1da48f7476b8ca619723afc763004a00ec01b803d0ed613d43d8875e8ed71d4c01b8f4709ea1d8e3b186270ed614148f8476b87561d4c01e803b004a189c3d891fb0b7e3f34901908b0ed315bc0af94948757189c35d83ab0ed2145c8f8476987561d8e01b862709e63d2a3afcee31df23d240af81e2872320e41c843ab8ea600f401b86270ede1aec298875f0f021e6c32983b107561f04b5687630ec2006428285030a8e147a3b1c627006e697a3afc037048a189c35d875e8eb7188c31397968ea700dc12286270d761d4c3ad875f8cba1d7cd2f876189ee3d123afc5032df91d6e01b86270eb6140c544475b806e189c06f4759a35a0c5481c47538f96189c35d86528e9f28fc50b833f145d1d362b794628e931bac17383d7063200049504745891e1b8c1a488be874f1bac1d399528e87417c2b68f7702c23e723a0c3ad075e0eac1d983b12bf91c2e3ba92c287bf0a8401b806d00360f7c127456d8ada41f43858fbe8adb417c7cc40a38096028a1aec2db290e6812132c35d04c91146228856c8e5b00d439644c984064e2a1b1c3e306c6132239dc3eb0d890596bbf8165113623a239bc27d00825ce2398c10700ad1c8e99198728e1705540ad8f788db30bdca4d46cf805e0ba403a46cd8ade177434396130d9e1b34368c08d2eb216d235fc89f0a25119e233825d07a65482068d1fd01a24602142c2e7062a0a1235ec5050a06478a336c2c72936106e336841b129a3eba336c41b0cd91abe04c97b48d5b5ddcb5446918ae2053c175990b0b1d1a2643983528d0b1f341cc82ff2d6d1a0e17f86c48ce71c6428b466b842e635232ac2ff336916be2ea99f486d705142d7836b1e1119366a38d491022340a318c5f92ee116a63b5863104290dae2d4836b028a43821b5c64d02a20514859859d005a0574055813b0caa0dac33590e921da1bf42f08513122621b4d02466b8f9e43521b5c13b028a0544859859d29c20514876813b02ba05140a890b30b3a193405586550ce616a4016866b06d519ce25d90d48cd704ec055815d028a0544859859d0c9a195401685e10cd667d437e90e88cd75324163985905b6473a1b5c66b0bc21a0c2f6977d06d61c8c3398ac90f16439a1b5c2ab289e0dac37182c733e91a0e5598ab110222a1a339c70321cd19aec0693c90bda43acc0790e48cab43543eb982333c612ecce782f908c2315438b94ab2eca1954882910b301e443232ad0ed0f16603456787ff151d193632686550b3a05440a290b3005a057433586728cf757d41a94673a1d25a1c436891321da1784cdc90ea8cd717e4bc590d48ccb173c331d6872662587a32ac14502ba43540a2815121661674016864d30461954872466189e2439a32ad0eb0b9266e4489886d2d3919360a290ca8c97252ca0245a982be16a40a290e28c5f49cc34a88dd001a4a522d4c151028a42cc2fb813b0c5e51bc282997725fa16a2317c1450a0618b686f861d89d6439a306c7110a2d182e18a92a28b5f13cc0a290e10a0613b486f45a9a1ca43ac3b490ec8b435a1c93a92948b3b05140af90e28b131f3438786c48b0f0ec41d681d684ab0f6c1f182548b0b0bfccf545838ade1ecca7c425b84b60d3a2bfdae725d9112e164844a856f0eec1d682b68ad70b4ca8d40c7818e21822a4c47d03ad150e24b82dd06a114ce3f394050dc213fc31c85b10a7265f228ec56f2b5d1466203845a89cf4dfcae7858e89bb0c8416a954889b30a74131801b00da093c3bb933a89af1a5416d832112c2001400092932acd0ede34a83b6898b0b9c943893d128e49cc43a92950002) (ReplayFast.packedGroup 6 0x41e01e839902fa041cb1a48ed82fe043401b809f2d86555c1cb89e28a4b0b2c0a796d7326223b2291c5250a452f46d34876a979f05b4a3c4bb58caa05b45da86c2979b50640b394530372344a42ec03104320fc4168885901322172479c161092e1edc9c488f314b12f1e2e9986a978b49c40374bc380f200bc8bf4bc1805e00b48394bbd829e3e325ddc4e5226d2ee645296f4976f133c502483b834e20ea5dac7d10f86667cab14bb3805a657a5d6c02f17592ec627291a2975f68041b54bada9865a725d5c09f02ce537a5d4c4e52109177e24e85df03e12e9e0c094f0965b2cb4a7b4ba589ca68f25d1c1592a1d197e2e398de843f087c33a865e97430b2c8d147c79f620b247d3445f853e661a1fcc7c70ea20f1c1fc845e973f0a749b04b99873205f4b1b4b97a3f6058c8e64b8983b6055c8e782f117120884b5d4b9182ae2e425c9d2ff02be65d25c8c15121012e360ac815723b516160be858507320434c774b899d56038c09f846121d12e1e0b1815f029a472cd62907a97070434c3e46838fae1a0a230c459306e62b4c5744078fae062c17f839908be118423c840694ff558c365437d86fa29fa350c5750d412e062e1997096ff15c4c7f4b7d803259aa5bcc69f3129096e164825a96e312ecd5a4b6fa0e242fcad5918296db02640a380ba96d717f45574b69872a4fea3b1c17f069a1d8a5b1c2f92c012d7e2ed86fd33e903be07781d696bb0be4cc94b5b8bf263da4efc09913bd28debdd8a3696b31d640454b5590da22dc1da4b51af7a16625a7c53b15492d2e52d8878968b4cb49bf87b9313605846e84b4184ee0d24b91806a967f1c24bf64b3b89e63b8a59cc163338d2cde16f802f0e12176ccfa4b33a6ee0064b019478966359d48e74b2fa65a636a596c87f062a69f2595c16929192c9e0a482d513c92c962b785c327625aa2591c18d271d217642e84ff2d9d2c8601884d5008e093427f8858963f3c9430b8f4c963b1774d154897830269ba15ec219006202641f896cb0712225c456885f04620cfc15e48578062215a0c9c0332fc6064c03e4b1b8e3a568242cc147013208641f88859112650aa4efc04713bd2bd6086990527f12bce53c9200825b053c0964a538dee1c2490a424f85fe605a00fc01f0096294c12740598a2201622c4c2ff0b1102e600280b895e3085cc584aef8e1e5322575d1ff0dee4692574c6390895093612694a695332a647a64ae7912222dccf44ae5a71e3be2236c2c723ba11b21cfc521073d2b4eac6973c958b1254c434431862e10c2561c5d131bd2afe53691af0932467255dc69306c5227e018889e95535c0ca024aa3812a211a550d9b1109124fe49f973693ef05bc04f956313ed2a7e80a80f922cd09361648315049a21e254dc2f702ea0fd254cd03701f246aa1cfc03105ba0e7a545c56f2b0666ca1b3c2eb06cd2a16236836723392a063dc937a94ff0dec161439f82a60e7a53ed29706323882483c3172ad51a86350890694eb00649fa4a7389da3d3a537c031261129b624a9aba94cf144c52ec91314b722dca764a5985ba0e243db843494ab63648b94a4983360674ade9102948b1bf42f099f494730bc4cd34a018d36628c9c38a00946f2444b544165916e4cb4c6d8d892ae2559caf785810626059249fc93f079528b619a83c100ae5ad2512c8b729a1288e8b2915e943f0bfcb4240a5814a5ab250ec95928b5286e14e80f905ea1c4c31395a906de0d649404a1785a2513250ad6c13431280637c926293fb51349c39952822b0c8408a49e3b166516a4efd627298915e618a85789363173c2a18987a6e6144a2bcc3f10aee06bca738879112222dc4c3812e835b0b2c34f83191166217c94e88b710fe237c461894b2ada4a54a73857906a25d1436f81ad2ece125cb4d49af859626b64898911116e49cc948800b2529264634f83170596262ebaa85712da6003ca2c4987801e0af24c2c3610f6e176c9d84981890e4c4c199497f8ade170c2c7497dada65a624bdc38914d125e638794ba92e7247c13ac887016d04b634f857107e204b413a496d85ee47724b5c2d112c525a61688e7892cf1ecc40f496582c64fc24b1c3212aa925660848056885b0c5c13e82c90859255e26a869f062e6404a0243058c220c124aac3210119253684794d11fdd25260d7814d2a0124ee49d8ba717720cfc5df493b92762e941a08bac92770cf41a48bba926b062407495be926750c448846918f721a422abc38919950e7e1c498931c2d03a604f80392a6a04ccaab81d70b0e03a407994e3073e034a2a9c5571a0a154c68045578ace155c67f40bd8ffe201456740b7817a000c05b4931808e52040019502925b567c30f490fa9fa1f5cc9e4415ab325a3a1eeca7b13e61054534424387ba090cc1448fd8fde5ffa340c681263d23ee32e92a72c4923e6016836b00f123ae09f94b3287d23a625f885291cf03e48d048e588da459c172917288db0bac23648e382ae0bbc03b48e1a9da44523d3c1590f4d0f3627883cc91b714ec46d46cd834e1b3246dc0472df1235e1d893ae87670ecc1df84ca9043249c41048d382ea69ba468c3f1219915f62be88dc918320b48d548b5862e0c8481043cd89d6477a1c0c3cd070121d6d338874869b0d34cbd48b38596644a318c1850c61210e17c92f484eb135413a442b81f2))) (q (ReplayFast.packedGroup 6 0x2a2433c86770eb232ca206c2f50d910a563c684231019092e9de936e849329ec565841714d1015614e8054848717f4401405780ae143a11fc6ed0e0a46da10fc709052a1bcc8e14057a56a2ac412198e30f3a087c02786c905ea4dbc9a885fd099628ac1de847900ae08fc7154057806e019402b8e2a843f2ac4121879d0d920b1c17a92b30492087cb124249b1c6123c12491af246e49448288f690dee0104596424990062acc59a820101ca514c4ee421f8d920bd41218ab125661fbc3ce98e30492092ca548a23100609c45598b350412087c4ee99bf01c9090e3618243081a108c02d82f5065e076c12093510bfa19345288a87144219d45894423a54a1b0a206c4230a6e1032211c24305ea0cbc55884230ffa2034b1291af246e494482886f70632295a3fec2f50bfa1ff43cbc7f30fda0eb439a87968ffb256c5118c2110261ff45684423985e10364068a2286872a342118a6884871034362862b15620d0c40c931f0486203452148198d8a18ac40c87951019206620691af065e1d3a206c6c50c562ac4b578819263e090c5118d0b2956103454a85fd0c992066362862b0c460db4bbe95e710320eb43cb8d0b186d2066362836d2efa5abc3158ab5103130de32e920e9567081c5594c3582fa0434cb44c2f8c561e5255ad9490f2d2ac617f86c880ab0154a2d48199a16288a401cab110322b244018acc95632ad45588801155d1186d3a8460966705a459948fb8ca223ea4fec2d513f9305e09f870c88ab0b2422a4b8d971a615a5bed2a5185d204e4098c1694030b545004a938092522a1d0c6eb0741119e19e846689b300dc26c44558de2115253cc7f714f10d7634d835c88e70b5423949eb8c4e1b0a102c20500d920762fe8c20900f0cfc52541fb87062df462d80dd026e04e40fd9a71032f20744038a9281bb03740cb89ea9867532494782a304a130c61059815042130b60b19494985700dc4ad93052a460fb40324b93aa464dba567da2b22891ff654a8497151e343497087fd1a1d04c65488b7d02612a465be9636951f125c5c941318262037251dc5c9234d216e64c87fd193520ee42d8c2b185a67dc8a7481b903640cc89d819d21c9206e41d9009033e3fe2408ca3b235d015608580552d6a49c23c6c78d23ed2036408880d102a206c567480d951e20345484c2f92b614dc1284a3b94760cec528485b90b648bc8aa4c2d8ba617148a64c2b8bce45942e79156985347b42e291ee9817256c98f825095a3302c2e285db23691d3e568874e981746e42e791b2867322fc3a78339068a295a568cc0b144e0ce452b41d383a61744c614ab395a22aca3fccac9159a1fe45654c23b4be42148178fc71e8a47bc93690e08fff352c6a487ff1a0530865438aaf10122ad2568c819159a1ff456548199032201c5684675955e2ac433a8a2098170d1419d8a189567302c5594c1fb5ae471a60eca8d14f610445654c1b8032627a1a1d1c7233a474c60d870907d62a3451f8343144d28ae8e3919d23a62a543848a2b1a8e1fe46a544e989d22016402881b10122b4260acc15238d201656488051599290e52f8a3532ae290a60dd1c7233a474c384881195962b244088a8c9467235ccf84413882628ca205c40b1727336c66384171a1927765c989dc983346940b18fb097272e4c7c081611fc1261e2ed85cf23f10d568e3919d130e0d52326c64d1832353440d8d0698332054409880d1a09305e40e88071a2928ae8e3919d152a1c246a44a23a3ee288c9074761b4be1d8454440bdb01a02f4c918a8e94530834be0821484e328ac1388a2894e32fb48e34a5fa35e0b2c8e9441f821a65ca209c41f0826599220fca5f083e29c2192cc17064a33aa60bcc170846105c66c4c17997e104466244e9951a2a3c4008a928817330466a840b19e5018eaf880630822108c52f40e589d2039486d814d23b12ef65de91c6982b30547ed81611ef930560b1815d2131304eb128a88977b577c5de8fda90ab34249638d47100a340a213c8551e7110362068c4d084e33242098cdc944713d47a8440d891e1034626496f813e00f4d6d80da90b74904511485589ea47322bcc2cb0af10f3e56190de848f00e4123431b89ea40d2070c4f7230902b6204804100560864169937510e621ac437896f115a21544348311063a0c6c056827706dd02b6169821900564ce411880fd015a0f3c070885a98230574a5f4a33946228cc2058a34981f069c0ab8bc6825f04bc004808e981b13d48c24669805e19a2605caaf101a2ac2604c4ff0b61301e2798f428f4f01043d34c0589e246a2092c871117a2294435890902b2069c09294969807228c450889124e65862600c919114e24440d385d124a607c486a849521952ffe01a933e8c1f00d430747a189e2480a307c60f267d19a610c82d333ea19a43d04bfd89e244f25fdc1532de92d065a0834a97f3069c9cf4bf7b4d62cfa5fac03311a52fce18a81a72e992fc60aa858c824b152c0924525a38e40bc40791a323ee47b487083150a492fbe8c0907122e6278c85f4bed89e247325f5d19d234a432c4f1907497d347148f090df13c6420a5f3c27f0c150a56383829497cb13c481a4be389e247ea5f0c70333e92f7e8c18bdd8b6e41c25edc4f11f992f668ef84f123c92f5e2e499f497ab0c54c174bd189e246124f1c09917a1) (q (ReplayFast.packedGroup 6 0x2b32091c7b71859015e05687f7066e075402a91ed22fe015c09891c6815b02b40918196840f638cbbe944e832f07ec7e582011fa1048e05687f7066e075402a805703f6065c90386f3130e47e48c18b870245065e0cb82018de6606a0fdc7f731c61fb497e977d289e1cd4406931f06e5065e8ff918923a204c636789211671015e056833703aa1fdcce7805681cb06bcb029759011d037610c869f06420b44a2c40dbaeb25812056c0ad0fee0cdc0ea805501b902b63fb833703aa0154056848f0976261c06d86f30a26244c48b937f124e03940988fbb1f923f2c3db98d2815b1fdc19b81d500aa261c05680db0de6144c489891712224dfc493890901ca04c47dd8fc91f961edc2b787e71702207c2a785b08263144c489886d005e5b9c03a40dba40e47448ff8f4f1fa246243db81630056078a056c987015a144c488927301b63b8c7b794a51fa1036e3fb833703aa01544c380ad0a26244c436891124e65b8c06d40ad85f21fdc19b81d500aa1bcc756920723fe3ac481c8f4f1fa246240158041129243ac0b597ad015a0b4c4d98809136d048e017982c81cb45cc8c1918116723e9a06ecfc701633d148bf902f083a47d202bc057016212ec97e842281b7462480a94a51e4902c625d82f90cea015e02a805701622034c7180dd0ff102c63ce805500ae03743cb80b10bfa1ffa058c0dd065e261c2e288b5196a205c42d405785f212ec36298250fda4a946854055a56a015406d803723ee1e3427282a5286a47aa02ac0db006e015402b92fd01ca02c408681970f861f5c3e8817f33da048c3a896ad04421b1c57a859525a609545144123876613a2058c0db006e02c415294350a1d02c60fd8057032e036c072805525fa04c497d992b0af6076c40185950b2e08043a280dd159229a453d8ab9153a0f74507875707a2048c058838e83f7015c0cb8055065e189c36083bf01ba28fc52b82bb14f5065e02b80db01ca19e2098c05725fa036c27480e581ca04c4152928f29922e4a098d2df1855039601b86270d820fac982895b0495037610f847881b70154197833d01ba039401e80570fa21f5c3e18055065e4bf40cb813103f6036c1d987510c22143a0fdc1fb09d104c601e87d10fae1f0c098839101b60ecc95996ad1825065e06e80e5007a015c3e887d70f860154103819701b60ecc3a886110819065e02b805501ba0394103862725fa13a4a6481971865081e3eb803d02fe1f443e192fd02620e44c9580db07664acc3a295372d5a29aa098c79509d1039602a832f067a015c06e87d725fa0394c9597911006165c1008745325e20da072c13101ca015c06e87d700aa0cbc97e84e90706065c0fdc24105464a3a0cbc05725fa015427487810c4e03743eb919d081a0c145da840518b6065c6108597251e4cdc618413181ca189c02b80dd0fae015497e829525f664ac12882a3099611f4c978c331006165c41b874481cb015c06e87d700aa0cbc97e80e50d8204c48d791f723a61e240fd839125f664ac9598a7b07ba58940b6828683f7090422882b711ea316a098c7d725fa194c1c892b3182503963eb80e5235e297c3a78a3f145e4acc1a08a3481cb1f443eb80e5181613a497d92b304a103963eb83bf01ca0e443f792b329521d3c32e91a881cb13a496f895b0672104c8ce40dd80aa015c11380e50c4e08fc17f80dd065e0cf497e82430ca21d9c3ee87ab33a61494bc8832f25fa1a8c0988ad1103904c63b3870904822ae45668a5708a21a045348ac10eca098430d40dd80ae08fc17f82c701ca189c02a832f067a4bf406e8803100a13a42df82070402082497d992b0e8a3054098827703f61c241ee835483f730648ce40dd865e4bf43b387dd0f565e443c080dd0756123412c824103f508fe0728055065e08fc02b4295986613a211fc62725fa17f49a88c33155e200c40840e580aa015c33b823f05fe1b0497e82950ca60e44c9592b31006589410382012f6203944f9821f23e1194e32984e88cef015402b823f05fe1b0419792fd052a1c14274876725be1f7412087ab03f707ec8ce423f80aa08fc02b4295865e0cf211fc32f25fa08fc33b839104860a5211fc32f23e247dc11f875914ad19de1978677052b0a548d74677a5fa2df427440db82fe67b4050852b0e62036a131c16b0269015602b82f500aa189c14f8c33150507860138f4480ab0bd433b826300ae078433b82f50eb60154511475b8ffa19de17a86c700ae1d6c1c8992b0cee0bd497e81e100aa200446788030b2a165c100820901ae64bc611480185ea0dbc47d8a8880ab12c414e805533a20dba3adc05705ea4bf433a84e8877f1f5c3e1840511ea05b41df875a8cef200433b82f500ae1ff4403826384c6288a403c2f503c24bdc39e8a2300ab12c426080548ffb0bd43fe48018cee0bd425d87fdad5e288a382c5fd0722200a33bc0570e0a19da3a2c9f513e620044fc4705872219e697e82428cef015c97e82f5084619d696f99d52609171691685c5246511e68f886ed23e9108e9a885fd10a9105e38186f32419015e4f58056881b2ec48d0433da35e47dc14ad215319209c637b9214848322fc1208745100d0906546833d14ad015e2878ab1052a1034c7180570f3a1b2412082710f19090602780370482019410182090b3d090612086c284e31fbcbff92b304e2) (ReplayFast.packedGroup 6 0x303c0ab88a3290621b47a7926530064622052c0570fee180c05285cf06531bcc55740a5814a078e8d680f904b1029602b80a5228240e48ff96a9034e056406c40a580ae1c0c0528b8d228240e48e891ff181e2474ce340a5a28240e48d691ff241a13940d382f902b247a4a418f4f0556029400080252a2e03eccb940a582b2573c0f14057814a015c8f7430582960b5c1f88a7700f20c44439886b0126217c937819b33d1015e052805704971394100c50b23c5029619480a504961bd410087e700ae1fdc747830502da6424c7d88ff324e3f1c8428485173a05748e383fb067a16743414305840243842bb80a50496015c285830523bd0cf68bf8339862e07ea194c2010672471c19480a504961bd43f3805723da30a47e3974b32122624b9290e086730ca41008e511f8d0ca6052829b04950c1637a895685371bd414d42bbb08215dc87c424b8402015cd2391a28403092c05286f30b9e015c3fb82010fe652acc7192fd06d20eb4361850b09ca0aecab98a8f23890aee72882ff1f8a19ec8be42018402029214dc69f062e2d54325424b89e6029402b87f704963cbc0e08200849713cc02b80f90a161ef211fc50b1e8508e61b48c8883831fccbbe81c10125065e3fb8b6a814b065c8fa405196c60ca417c84bb06ea0a6c02886c70d9208e43e280a4832f015c058c4e52999015e05891ef0162015c0cb824b047e1bd43f388b50fee39448e3849705765df447e8d0e857732dcc718c968497065c05880570fee3b0c8db904700aa464412593f31ca23d748e3804104fa125c16e96928497411c9168e51238e125c16e88f3213e688c7ae804104fa5a4a11ec6cf253e150a0fdc69f03f653b20cbc197047e1bd43f380b10fee1a8c11e8fc7205e015410f917e847f015c05891a2832f47d4058c0570fee1a8c19380550162065c12593f31ca2472c903823f20661bcc8c18f4905ba09f4b97423fa2de408c11f8f328497065c3fb86a3064e0154903824b0576412480c8a5d167d0aee1258057032e481c3798319056f0cbc52b424b80ae469c0cbc0b10fee1a8c19380550b9e065c379824b27e6394415b82bb060a125c3798513122e0c8e46498ce860b404c2168eea85771f9c37985cf0632144c48b894f0d3e1b7a15bc057203a015c3fb86a3064e01540588e51233a065c37982a322cd092e0cb80b10fee1a8c193805504960adc72886f30b9e144c4898917116e232415d8497319d0aeea769012856f394418c87e70de60adc4d8831923921ab4b5490d512226a4493994571e710ade2e7918122e65aa4cd6974a8497015c125901c85471a7c1908aa9142d092e02b80b1032e1bcc2e791a52d52244493989092c0a432cd488f2f00822d620cbc0b10fee1a8c193805500ae46b48c487091ca247443ac89b08163065c7e580570fee1a8c19380550162065c12591a7050f0a1c80c829586a621cc42f94ec850f1bcc3fb831923060b7c1a9867b10e623242a18351152a205c3eb832f1969092e8e091991fce1c24103c5e10cf5065e3fb86a3064e015402b8207032e0984125426f9a96638c68142618b9e1bcc533424b80ae3ec40cb80570fee1a8c1938055040e1f9c80e86f3043d065e02b87f70d460c9c02a82070fce1bcc2e781db22ce092c7b681970632144c272891712223ea412ac94f121214ca125c6f30b9e144c121cb551225081e8c485cf235a1c2433d8fd08363176c33d4197955e2b343f994ab31c64bf4bbe85bb08c66b9c53d8a8d183a295c5078a2704820dec1e9849f064606c471e863681631fdc351832700aa015c4c380ad0de6144c489886d0162469c7e58353230502c64c380570fee1a8c1938055015a1bcc2898917129e015c3ac869f280902b68d68fd123fe2cdc8c4405780ae56dca78960702d202b461491ef205e47d47a290e100820c8407240ad80ae554401287f705f60da4a788169257a581c5d395b7066e075402a80ad016240cc8e59207047e3d22058c2011e9e40e48ff91d1211e43ac020856f05a25b4c42c40ad827645cc8c09183231215bc4c24057815a3f1c05680570fee0cdc0ea8055016261243fb8fcb1fa236ec37987e7032e090c1558207049604340bf834d2736513c105826f2f3d092e7dd8f7b0712335c1d2839d2ec61f441ed8d0a84873f44c248fbb1ede3b8c11fc04112d5065e7e58fd10fce1fdc7e682550f1635a4bb18537254a335c61e822d1ab502c605687f7066e075402a8fa6815b015cc2480ad0fee0cdc0ea805523de40bc8fa87e7032e02c42e58207055645fc8e3806f28a22184842838902ba334c1028b6681631fdc19b81d500aa02b40584197a3de47d43f3917f08f2087a056c05730921fdc19b81d500aa092c11f805730921fdc19b81d500aa173c0568243032e0aac8e8806f28a22184847838902ba298c10289e8815b173c12c86f30fce02b401786f30b9e5b9ccfa40ada2e63c9401380ad0a2509662798f4e847f015c3fb833703aa0154c24823f049740cc8e5920723060ba4cf286ce847f08fcc2485cf0486065c12542558fda4bf4d41424b805e474490682e917c1090e8c481978de61f9c0cb423f847e69747a4423f8b9e105cc24823f005e109c17499f4847f303479240adb05a67d448b842f084a208202bc0ad1f8e02b402b91ee843f1a7c19094d103f75c0c36f419783f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16a232ec3b5085e092c48086538e020b9c27291e10b8615bcb5497d52d5619ec33184e7122668ac841917d004a4714436810d073266fc325c077029a437a11cc239252d0ed6217824b23da3f1c8ef856f09aa47d434a9ac911be21ac42f83b48c371a6cbe1442f8c36092c32587011f925aa421789108c9b26d46cf442f885e3f42325c61b0496192c28582852061162e2b796a90b16244a325c7010b8615bcb5486631226001cab845bb8b7618ba31bc2851f8d186e28586119f8e0a1481746039e8a40bcbe691368bcf040c83545d3804e1e9a2e2c007146d16ee4bb85ad2ad908ce13f8617046516a601386628b3b172433d45958b920b3c1858c768b17265cab8454f8bf2061425f84cb0b52595a2a1cac5005a52fc45145338d3655ec1e54525a956116a273c1632d622592265c5f90f9e23a2131c1b907ee098a264c6930991127e2758ace8933069cc37448d8d2a695a23cc56f0b821ee42c5446382a62b5a228c56f174510be3758695132e5eea08dc5f9030a12fc3e7995b042a214c1f6811a884f161cc0c44258d36086418a945888470b1c17284b5238d105e5a2887888275d64bfa4405a406185c8c1424ba3de092c3d043b3833a62721d0c63d20650d5624a869b062a2cb49e0800b32c22312125d1a7240a47bc1d083b304964fcc1aa424ba3de092c7e5903307e6481a1d0d20504960ecc8f783550e0264fc027898d2812481c8c1853107420fee2ae8a9c87e71d2413b831905ce1314309868d0c7264344a5895110da22049ec43eb8baa0c64bba43a7922e0e9c48843dd8baa19ea1d9d1a7076648121dfd73d31ce2b121d9d13b23de0ecc12583bf07ba4abc380811713b604140808efc87bb0f7438083eb2066481c18c91832e760a948e593c1118a230c996890b32a24ff4c8643eba40e178c1d043dd858e0b9425a91ca87670ecc90243d3a47e177431e43a185c25a7c489891712224cb4464894f20663a641d099528497092c8f743bfa34e482490291ef0766092c1df83d306a90e9e1d388c9129e0e821e9c98d0e02460c1708a3f061e1f3c5658fcb05ce0d4c1e8c873129e23244358e9920660e8490343bf8496139481e82851fa90ece8f7870107350eae2f1867a873717fc5638aae87230b9c3758695063213143a4929512ee4a5cab697450dba097cb50804308ee528a1bdcb7f050f15742c8426f817622342c84257861228fa12ad56d0473220412b41e1821a2e62052c0a523de0a1c11c80570fee07842f3826f06f61bcc12a437b83c208e43fb8057050e09bc05285e723821c2412a42878472029402b82872466453c7ee91b506db1bd4194c49d05630c5c1668b5527010a1e052823903c2015c3fb92070de60a1c2678abf15190a1e052823904de481c7e591a71f1e092c17f82868473029402b87f705620ca417d95bf06da453c84d823923961264ae5914f2396054cb038f5901fe43ec1bd81eb229e0674822831f0a16485a1bdc8a3110a20fc955918e86db0ca4b0380a506ab13cc7a44329814a47bc05281e105620ca43fb805706f6472c24c85e71f96481c0ab968f082a246401688a7211263ccc364329814a015c89d8329239612642f38fcb240e0e6c20a968f004e24647a488a701f2206cc364329b0920ac605291ef04df029402b87f71076180c194920683c3015c89d80a583c20d5405280570fee18141c841e183c20d542e980a523ea1f9c13782fb2b7e4214bf395cb21c109be3fb80570c0a02941aa87f70ba607848fa87e73092471c24c826f08f2691c7e38157205e303c1d588a31e8a21b4c01917f05d22f0a0f0c355014a0db48e3849900ae1fdc30185d323ea0e443f3826f03c20bec15892ab05a245fa1d5c1a72f9a544c5e3436d80ae1fdc3018355014a0db41c8c5d30fee468c8fa86f5093a1f9c137436d80ae1fdc30183550ba6029417c839106da1f9c8fa436d8fee09bc6a5848f25fa5df4326873b06d90e4617c80570fee180c1aa85d3014a47d48f687e703c24a241b4908502aa5f9c5c7817521c107868f687f70c063f1c0ac856f23ea1f9c2e987f70d3e0e4407c8f4503c256eca4a886b102a23744e398e3137d0e4681781a706421b421aac0a500ae44da158c36918f9095630282b106a9078e48b82551221029602b80a50e12078a11cc6050561029602b80a503c71fdc3028238814b078c05280570de63f448a091ad2c0e0bec7a795bf211e549cae590ea83c7015c3fb860303c608e21aac4cf157e340a11cc5cf155d078e02b87f70c06029437985cf0fee3f448ff9141235a581c17d856f2aa23d3c0408369007204ec610908f09ce123c07f93e4814b078c11c80a506aa0e3e272850b23410d562e780570fee03e41aa87e7063e68cc289891310da0e4428591c51e86055ca124355a2823d3c013982d02ae61248e841e38de6078c11cc057014a0d541c787e70b9e1fdc11c901d223a2abc0d383f284731f9c2e780570fee0eac11c85131226244448c886d1212229c9a483b3204e3fbc0ab8bc703365c5440d43b38fce1fdcb028c0f21aa41eca9b8485341d08e68948513122621b4367911505ea0b5c11c43ab8fce173c02b87f707230be41b49a0e871f173c8a090390a266b8c0d380d90002055ccfa91d1058e3e3a1bdc60534010d563798703014a015c8a09039235a48340d3984923a2) (q (ReplayFast.packedGroup 6 0xb9c3808077134e21ac28583ce818306dcc7d85950bf2595c265820f2ec21e4c060448b85220874245859589ca145628591ea89170ed42fc821d0e02165412543cfa1be62a48f4435da38a05748414291843a0ed4148824a862706142fc87cf097e0844cad884f09160762148c70116b63f4c142903a84af23244a79273072108760b283b5049647dc7a28fc705ce4dd443888a5043a44dc12b93b721c1095e0b2824b076a47dc10e8f451f8e0b9c9ba887310be253c4a2886b1d123a342bd8257081247d441398772bc24a1cb0d89972af218243d1875d2f91095e89b8f451f8e0b9c8e3849502ae0c2c4f28a3502e6145484280ff139d08767a28fc705ce4dd4439894f0bf2087412b87cf097e213c3f2869b23ea209cc4a4257a1c215dc7a28fc705ce4dd4435926f10e6217c8e3814b101e5a5a10ec5f90c2205b447f81b721ba63ec842821d1f8e0b9c8e3815d06164c5c58c8b490b562d4a10ec4cb041e0fb4968416585220ed40b293f304ae5cec12584e5043a5b242859a2b079e471210ec257076a0594b9d93f305221c04125821d10360c4c2e8983506ba18f42d2435d9232229c2e88c01273e409a189d009216615dc217421d85220ed40b293f304ae5cec12589350b92587c4198919114e0874562863d204d087631e9008812705b40db90dd0126531cc03416584ae0a4412583b509ca1d3c0b285c90eae087483784e52c3e244c436850b3456583486f421d8b92587c48988b7265a1024380857b062636e46da968b31b61d747e889070026087435097c92ae10c4e090961f122622dc996886d08121c042bd82e70cc60014003968b25aa1a841ae95ef0eba1efc189963b2efd1e262858e868eaf1c0421182af0f020b9c3ab42af82f20aba0b2c29109ca1c041da824b02ca142c5ad91ea82cb1d3c12582910f1217243c0961f122621b40ed84090e020b9c33188f900ee001400381648f131d3c12b829104962e0c2e4961f122621b441987650f0318f47b7476585ce56423adc28520591d5eb0f891124e6244c43686632b22000483095071fdd1d3e3a282908e9b40b48e2873121bd1d1641187012709095e1da98bd04ad1696804902702823fe212bc2910e020ae412b442383a2206c50742b985c20b9c7d34291876a092c8fb8423205e0a4489b82b90b4a5cecb6491c70d3b4384c4291f48b4b0ae401b824b076a47dc211902f052244dc0248fc70b4a47d441386950d3a438409f960d2a5e21aa34ec69508120b9c7478e891d1a15ec0bc8461210a00b40a88d3b26864d8c4d3887310d61d7434e885f11ba15cc48386a5843a219231dd5cd0269118604f992108c116967e382e7226e471c0ab807710e22294435926f0616638487089e502e642142e68ac485730ed4c5e8423205e142c8bf8fc704960ed48fb8423205e0d4c4358873128a3a24746857b23be0ae420491f509aa0b84d64869d250e586c2b993468573477c8bf8fc705220d4c435890910e600bc1709137238e0c3c24a81570572169431d8389210a05cc2a890e08c7723c417084350d4a1aacc4c45a5a26e471c24a91df1686235c2a3975285733f1c89b91c706a621cc46498d923e90a4602493f30bf23f1c1738735238e1d1428591df23ea209c26a869505220a94a4593cd01da421429d815d113a2e140b690e08523142c8ef84d51d1e47d4024936f006e3a2c8f880690c760a4415c93451a8a024c5e583110b4a50da3a2d3f31f8e0b9c39a85f9090d1cd69f98fc70bf2061425f92d3042242140cd81b728464382243d3f31f8e45fc01791c7090e0c148704487a2fe4fcc7e3816d11fe06dc24398fa88470ed412587350e8a18dc211882d2e76471c1aa913681df03bcb8a4745a26e069c8bf82e12a3647d239dc7ad21c11cd61da93f30c6d1cc6b3f886b2c71121e24390848cf3174433c43e5ae764fcc0bb8935311e04641d685870f260f94c3d94ab11ea212a396c04135c51c16184917108b91b7e5dc887c855f0abcb8a448785be471c187815d260e2d1a0ebd55f0076075a157d557301261f2077c03d02e6555c07741d7aabe05dc00c8081026e04cc2c381d707820abc18384392f3a09020ebc1d70a926b9c24346dd854a65ca368cc033139121e243824088af00d49bc955708ad1b1e9bc9557316e075a349c1830bf25a0cc0387c92ac6027ccee428b851624f400598ca8d035cfca2f8b2d10f2104459743b584960ed48f984e523ce574c8fe85c3242266e44889273252a0034c224679925a66e22c5c00125290ed612583b50b1613948f085c90c7a142c818467789ca2f6230dc63d2059162e12583b50e02162a299c50b207113f63ef8aca876b13f41da9a4489fb0ed47a291ed049640bc212c0410e990ed61da824b23da109427e91372e66471c41682e50d364d7227ec56f2d7e471c27e902f0a16477c8fa84d531d513f62b7882d2d7e471c1728533002613f4c4d893d253a55a2299d6bf0a66471a212d17f05c2109489b861b23be142c8fa902f034e546a30dd1ed0ade135446a91f4884b47b4212804f0a1650248fa8827205e421429883190a4e0cbc64f4425a2fe0b848f6856f23be13542e0861b084a40ba1fac10d02f61cb41fa461bb212438430d891b16fe19d68e3865d83024e3a217d461062a21e404643b5849610bc1da865d120213948f08f430b86) (ReplayFast.packedGroup 6 0x4e42183c10d060d0aee18c86eb05c621e443f932d1192586c21483508473135411c41b983726a449c79a2300664fcc0c0807f058e0aec2ca86110c122fac8ff86f731911826298860917d51846285832e8c13180c30486f7355918268e889e321d5180e847905520f616ce34f83171315165615d81b9271e06049f99a23352211d62728be8857703040dc938f030204ec9f99a23256a6a448e38475236e46d48b590cd20ee234415d96d088eb06e49c78181238e4fccd119a91085d0af6916909f21fa464415e897a885f47d48f6908521c20264baa4299805e5eda0dcc42f1f6210bc060847503723f4c7e88fcb2b4e17e43e586f70b9204ec0bf816d1ef63e2c04c82990a163f1429d8b511a6d0a66b148f6e837310bc23a85951fa23f2c7e486f7037214c468889c31f921a7c51b41b99f96512408680350dee36ec7b784e506323f1435699731f160a640dc4595885e2f6c23acfc7085f1654217850b10161654217850b09ca47a48f186f70c0510be060842f08ea46bc2fc87cb300e569c0bf91a7354e432c397907488eb10bc06085b308ea169481944758b2a030421785b30dee11d22d9d2150bf21f2cad3980702fe061426582e323a111d635183270b925d3c33d891310da11d4ad3813b02fe06140398077005a0b8c83d447580aa462a217c595085e11d48d391a5203a397427285b7234241d401a810d32e61b7414c9167005e06e492e90ca8373043401a81b888eb10bc6028594885f10bc81985a5240d10be2ca80c1085e11d42e485b3211e16dc8ff44758b9211d42d9c243337111d6086803509ca3acc81c91e923fe1b74cb9918905320d4c43599d9037243aa217c5b308ea10bc301c2432e9d11d62d986a3064e1724ba7867b1226244443692730c0601545e68685091611d4c16807700020b8c94a90268c0740542d291888b671bdc383920c8373514ccdf81b9036a12a22cad1a3018216cc3018595289247dcad385f90f9604ec0c2816d21c218248428099238e0b8c016917f0712166429080bb111221c45e146098c4e25e22cad1ef0b6647b4a2485948c0716cc2e2d1f10b6b13acd2445b3a34616ae8fa85a9a05e169618c869f059a2d544b088790b1516562db9084899740e4903908f29d243aa249c4930c924722249c16312a510be9069207211e10bc8ff448b891647240a590e28917058c3d44475a0724834875920723fe419c38381af01b25aa222dc099028e58a2217c70709450f968d19297205d0ed644096408737561403b42918a7616ca08dc1730d8d030608d80c12355092e9d1927c82370304206850b073603048d2824b02360a448d791a3223a1724206901d034e0ed40e890cb0aee20b48d689ab1b3d0ed610e8033203a069cb9582c7180a0ed48d6951b22cd0ed601983e50db90e6e14880c10af6468c460839a808b171c2b79691008a246c34a9ad2808b069c2b7969102b6246c492927312126b4c45395072e2602342da869903e20114af1847509250a4606091a3043a092c060811b2346197440593f307ea6aa4602898d234a46743dc8b81124625148b38a85235906de45a9554823703047d882910182087412580c1036e0a4408d85c909ca0ed40248789223a2304289845b1226469443693492ba241d48b3803508c2362486543b58b92202c24583b5180a2634d13882d354267d21dac80b0b92062c265898d223a0ed40e8842f033e04fc4f044cba3521be41da842289170e6c37491ac88b705642e897d5305a2c9435485c48237046c14880c10439046e1258291036e03048d78fb10c62046a22bc2ed21dd10be85e90d305da00bcb8e411b885e00d408693a5023510be8d285b720e9046e8d2901d147615bc08d90cb354e053406c882d2d51046e0be810d006a2e0ca0c811b337e6a8497c91ad105a10fc32643b582f2115a183c17d04290a4606091a2836f03048d7824b234606dc8ce8fb1223a238c4368913105a60d210ec4f31e5d075e3c284e2836f468c0db85f9147620b455741b79f62075c8ce81b72349075e7d982db233a46cc2b785c109cd06de16d81658ade170c273411b813e00d408697f32831030612583b50182059408d818d271e59e208dc24b076a03040b2938323e6046c89f84e523ce473c24a82cb17e6574a0b2d1f31f9e02a408d91f309ca479cae983152ee65d3a08dc6f7242103060eb811b018205941da824b036e13cc107c4e5047d075e12583b502ca030408d8f4503ae20b4b9d917f085a47d20ebd137238e1a748e382e5105a05dc89b973102ee471c9578307210a054c5a641b7a55e06dc89b8603210a21e40eb88910e7506de38081d70845046e1da80c102ca06dc1078595255e046c9c1420f841e092c10e90ed207615dc0d7842e843b06dc380824b076a17e43ac832f0b92329a107c1b70e020ed40608165041e5cec318918b1ea240ec1708736841f06dc0b28701041e3d4481d91d300820b94340420f876a1a4c06041b7876a03040c1816523ee5cc4957965302360c1a060c165043a2cec12583b502ca087406081b70a161394d158f430ba216a20dbc701036e1c043a282e7147e0c243ab85d1050a40220dbcf9b1dc61cb47b740c1843a092c0b283b50522122c060879b16761f3c2fc84bf109e1f940c287010e0a52ac22d8399036e0dac84790551b12252c5bc41b789ca))) (q (ReplayFast.packedGroup 6 0x3f2a0d8d6a90ade18bc48840ad80f6015c37180ad037214fc272902d00ae1b8c01a810d17ca1c3c36e903b036240520dcc07b2072015c37181e90e4e1a549af90270a7e139481680d582fa0352056c07b00ae02b40dc43dd89ca420cb8691ea83731b8c2d286a1211d02b61f5807b00ae1b8c01a810d07ba1c3c2c086dd015a4854356918a815b176c59f80ad0c6e06e21eec10d006a01ec02b86e30e56160402783dd0d0a2f34245872d0b520b8c5f645a9a6665b6a1eec4f107b9160627285a523d10fae03d80570dc607a439382e70b0216a401683eb211d16a617385ae8b031b8c01a810d0b02107c36e82770e92462433d85c30b171424903458185ce13948f48e811d0a194c8f182572b56192a29fc6a11fdd0f761ee91848a6f173c324442f85ce095c03a40d5821a00d420f867f01a90a6e18a808c81ab65f4284853f260e0dfc06a407b853619d414d807b28926424217407b853600cc03d9a912fc6688c21791c680f70a6c02b86e323da40bc8f9832300f64214298864d0a6e5afc0c096df22fe0b1c34d8219062a51b494e893d0d6a0cbc4dc8b570b02516229bd1ed23e61b8c8e382e5168a21e429b917f131a477c26a80470d360f2c18a9699011e24f4870819b253a05a431d453782c21ee401883890a6e69e48fa45379282250c44388bd017602dcafd8593013203ec8f785bf2b66438203dd1f31d1e00cc043810d02f6019c03d803f009a012c16383f52d7e12e48bf9ab50d36086418a819b28e1032e9c780cb00fd0a6e29b8fc70536137a19cc7e70671036e06d94e68a6f015c8fb91ed1f8e162c38791f323ea0b9c2d4850d0a6e47ba2d4c5a91f8d095e439825710d5162e8f885b509bd14de87794492109137e2d58fc686471c9c02b41c197ce45fa0dcc7090bb62cdc1b096ab122624445b7886d24e6162cc884057864607040dc850900ad0c8e191880b0646468a1f2c2e3005a057426f4323838206e402b83e506461c249f998230a1a139429b8f71207e40a424b82b08a6f13949f983fb0b4a3f121fdc4e523d10c8e0dc81c100ae0f94c1191c7092e4fcc28683231ee6411c37a82b0864706e40e0805707ca608c8e3849723ea1bd48ef9297064621fa1f2c1c10372015c1f2850d0e1213941978a57062a0c5c81f43e5838206e402b850d205e07041f292b50c223f1a1f2c1c10372015c28683fb07ca3f1a1fdc1c10372015c28680333522225cd1191c705960cbc1fd9047208616cc7fd43fb87f60c6437a8a5687f7464490c90fd1642427a103cc27299214dc95296688383081c8d5820707f6070427ec80b0447263460241c1838219740dc83fb0382081c9f992d70dfa1fdc3ef919d22ce0fd483a8a150445081e0dc83fb040e07049f9870909fa40dc286865d0d51081e1fd81b90e1207049f986ff2d7e081a354c7f726a217f435446ff87f606e40e084fd0dfe142c27e870927e6405481887b331b624f494e94ed0a651bfe38493f30fee199428693510bfa1974354c7f714f21f7c6a4466589ca40b2331d02716fe3fe227ec709010a0ade3ac82b6840f1fdc53c84fc8383081c8d5820707f606e43fb86fd0cc63ec46028665203a1434549850b234e03b48d681c1234214ec69e466589ae46b2331c3fb0372081c7d89167354200bc52243f3871e4072103c3fb07e6081c01b84e523ce5bbc1529434840f0fcc1fd81b91f9e1c24103918687e70fec0dc83f30bc2240428587808c6f0c640f143f387f606e438484e50c6e199401b83f30dfe142c36e85e1021a3fbc016866287e7199401b82e70d521b741f9810d211e00b452246658e0e19942858709040e4052383c70907e6081c8c4463787f613940dc8709050a18dc37f466589ca40b48be850d005e19948f146ff8fee40b428691e30382606c8f446a9810a13943ad464983c6144a31bc4f10a1640d21fdc3fb234510a60af87b32886218c43884ff33010fee8f983fb27e606e43fb86ff23da1ecc2eb86370a62421432684291a5a347c0c096df088a17f45bd875f0c9118de95e83fa88531fdc8e387df0f6a34b21fdd1f30c6e3f1c0dc902f053714348f7829b23e90af61cc8a9084e31f7cc5687d8837306e48d786a927e60af42148531240242442938271153906e60dc8509057a1aa49f981b9257a17cc298880b09ca47a437b83fb155d1aa635487070a1206e2397c5a50e5b13c49064707857a13947e282bd03721434382c4e50d8f47a42d2902c8d5b0c6437b8353254621ac13b927300d600fc94a46a9857a18240dc46a18baa5aaa34ec5091f891a06278908a8c13142440544b9897212b41e3442989ca502c8f5440b8a122402183c50923cd0af68d1840b03720c1c95a8033112e688cd4893f30a1a47b429891c705960cbc32684290c12026450a9755057918267fd9add21f910a682b85b3213d0c1e8fb81b90be6102c9f98429030212fc304830723da4fcc298864d13da4214324c14921c110a60dc840b27e647b495e850d3522282432691c723e640bc87087b90ae21644491885f0851102e8d186491f8d100e427885308065d9420543e587ca0d4c8bf464d8a4e4212324c1b90a1a16aa308c5a523e90dee3dc84d50ae2237448d837a883f00d420f4609837605ac10845958be606ecaff816d300e03c410888290b790f96435927323ea0f948ef4429901e) (q (ReplayFast.packedGroup 6 0x5342028c051167613cc79c81631e9e02c47a682f501ee0d842788f511e961c5ca4740f7922621b416b807681631a54374935e80b31ba4b52405180a2075402c80b101ee3b8c7b780411fa20c84045927312225a3c2528fd330a63f3207bc05904b203dc067983f34a103de0ac95bb004e21ac20a84f524e6529414a40b18a22698a02cc2f10af601647718f9b30b612eccf787ab016252f41159a1e80b301641308f192012450426b913f307e03da130c2f10af6616c25d87b133de0fbc3d580b1297a08ac2798f091e9605341308f4d0d0a3d3c7a8869f12660d82130c69b05b6547c37c800526c508ae178822a816313942bd851101626982115c29f307e18a4ccd87d8816300f4c1b809f30fa0fdcbd78d4f28390166272823f07320bc401380b100b203dcc1f822b227e184c16d9269340901661cc82f10af6616c25d99ef0f56142c02c829f30a608ac981994681ef13d489e4051967615ec02881db0802144412c80f734c6098207bc57b03b610040169979082a1bbc374827b052a03dc7a898531e950a5681a9853207509ee04284f315323d4413d8f4a81ef177407f8641091e57b4436891310de21a44359273005a0104a0d805f2e6e0c44a3e405196760754028829501ee139415e84e52bda21b44898361060a614c28a430589ca0c1427a823e860b1394d16429581620a5215ec50b21050a56028908f34be57b44359273005a0bc414f92111e9e40e416d941b16be0c44ccd921481ef13cc067ceed09ae3d32028c57b019e03dc0288401052901460b58051060a0af40af9a4f1df10af615e8260860b0bc4bcd8627053e110215ed5ed10da244c1b0886b24e61a7c15e8f511e961c5c3e686ef2d56269c2be8b9a857b529418d40f789ca3d3c8a0908f23d212ecaf6850b10d640e4939941b062213d4906871308bd033e2bd80cf04b203dc14acf19284a21b4489836109ea450c89e827b8f9a5e6a07bc05104c257b4435927301ee3c24a528ff884c33fbcb808ef881ef15c407b95ec80a313943c480510dc61c5c28583dc84b705c41cc896e847b012455d84c900c907063759a790632251c46593c08367056c2e381b2836f1bac53e41b3834e1d4c30f409382fa024a0d6cfe729da3eb20c7c2bb00ed03569af84ff09cd015e12b87648087010c8d1838f00ad01ee01b98b300c9015e0c781ad328201ec02191a3031e06b427291a100ae1c3c8d791ad0dc63ec406a9823234e1d6429b41ad8086468c0d693f335220fd45f541ad8086467402b807b031e1c3c8d791a3203a1b8c7d885e10a26244c488886d24e61d6416b93d8831f063c32e81b281ab1b8c8d286a101aa41d20c7c043234646ac03d919d035a46b40d993f3131a0fd48d2916720ea6aa43dc85d506ce05840c741b3808646ac8d6901d09ae3ec20d6c043081905160d780992c0a60cca96407b808630148d14043808601ecc99807b0a1619dc2e2807b808601ec9f981ad028a13944c686c71f8906b60a281ad00f64fcc5ed41ad828a01ec02b872b0bf21c9c31887cb0eb2601c166872f204e3fe40a599312895051603d93f309bd04be2bb81af025d02b6cbe837f0b35024e08682bc808701ec9f98057012602b43e38fa70a164fcc6da8db91f8e136c37181db1ede0c547e8869f29da112c0fd951b12c6096c45c929d04be11dc021827704f622ac46188d90752107c1a8850911ee24e47bd8fcb2d4209844b495d6815b024c28580ad202a0a5481c40ad80ae01ec0a287590dc602b40d6870f059a1694bb99189242a144c11e85cf23a2608c90341ad8b4a4624c17920c815b015c049807b27e6051439381e908de1ca431880ac828b024c02b86e303b60b348bf8e891d1a0704817860b062a47d413b827b0d3e53440d6821f0ad652dc20f88b7036e1c3c23b90851296010cbb391f7028a50140d941c990be1a22049c07b27e613e402b86e30392143404984e522fa16748f1409380ae072428680930dc647bc182870f23ea47dc3f3833c860b015c0e483d10e510726382902f23be2eb48bf409380f64fcc02b86e301260c1421081c91f8d0c1602b872b0f9e12fcb2b81850bf2143410a97612c921494426409380f64fcc27c807b00ae1cac2fc86e308421154272917d238a024c017830521bd11568ef91f122fe11548fa442183821394816917d17aa47920e0d02f038247c21e8c07b0bf24fcc02b846f0a1a47bc39a8486815b1fdc9f986e3015a68a403a99f50a1221ac9398873129e25141f5862f32a625dcab685ad07a10fae2e49206815b142405641ad83d2095c1a940cb80da3484c0240ad809e00d4086817f269a107ca6f867f260e65f203dc0ad0196642403d850b2892197423a40cb815a00cc02b86e301966a44bf19a2300fe0b1c0d6903120723fe42d99026835b14c41978759149a264c1f58e951d2247fc8e481ad21c50fae293860286471ee4210989a819702b41f580330646263406543eb815a00cc03d83eb35225f8cd11847487d7015c03d81e909ca47842ea861a836313948f040ad80f602b40d884e50a1647820d8c0ad0a1602b4286807b00ae1b8ca24890109ca478c2519082815b02b47e490310b4a47fa056c07b09ca015c37180ad1ede3f147e8831903620fac3878fd30bb62cfc0f181b887d701ec0568bda83633f442728fc50dc63f3c0d881b98a12) (ReplayFast.packedGroup 6 0xa7401b806502320bc414e80f9075e0eb425b8e0a8993142426492ab1201182e939929d2971132600980f90c160aac48080332d924abcd6383fb002601a401f868709ca1322305c01301f219941fd84e522fa182c8f24689a3d2011c81c4687a05a40547f783671ff11a1680a964f204d19de28486768cff0ef4bb7467780264fcc4804519830a595c3e7971f2c92146233ac5ed26d519c638e8fd28a47148c4c1412b8a4e0404095876a8cbb103442345618276555c9f041bf89766ad40be810d038615840df45bd90e22294435890902b2069ca3f854b06fd16560ce99348ac300745b440518a4e0e240808050890b04345d543b58622066c1da44758f9617e42cc40f18b2a57fc0dd8475090a03c42de4403b00e100a0a3c099028e1582329d1d30c923e0a326c36b2741192e19798c888db11b48b482e522e9084e05a80fb0425134e17883938a124b2c269839301cd192650b97d112d118fe07b91848c6f6a2c94a462f8dee4682305c321140116ceba385b312c1176e60196bc8b670014a4f44f38baa178c7ce401389e6004c3ed459d8c6e5d3a009c4f31e9e182c31785bf0a1618fc2ed84f3002616cc0c1859f0f62167416382e1010600ec792459d89e63bb40098d830b3a16ca31fc4f30c5e178c78c462f89e6136c7a785b32d3e244c48b932d116e23244a7862e8c7736447788d8f00ae3bf231bc9171222253c2ddd2730b7518be2d980130e020b3c18b968b29da61dc1a7865903f10a2e18a828b250918a6cc583a6832f065c0604371a43a0dc4879421bab563fba0fcd28531b61d744839877043607e431f45e784ae507a2d9c4e5180e13cc7a6850b09e6182c2f392b51dda3c9428485b31e9118467a585cf84fe173a2d9c0131e9e1bdc18c82c903f6546c3f381a71ea216cc78c460b8a1613cc28480131dda3d3c7a38f490dee180eb5484111221179e28584f30bb7004c7768ee30b4a3d3a2e7c21905922c522c0c1050b01171681891f9239215e487145b5a16641844599289225116ce0c195a68b5f44a416e91148b5717742e890488b5363648e5459d87c2654a2c0c10320d914f63be877f0dc1149617c8e0a85870fc40ce8ae710f25434005800934420b0a093c3f1033a049a13cc30534fd049e34f832112aa21e444888b704f2049a14bc9752acd0156389979b0f96015210ec69b052d004e009821c825346748659a3120e9033e20e916680271444279812934be13cc0098f47019e14447a7853d0a4a3d3417d8713014a111c7a845259dda149478c8f49034e17442bed69f122214fe93989548a7b13cc27285091e8514de168951a8a4b56dcb018183257a3d3479c965325563be459982c71e4a3c240a38099289a27f445d87b1112a4cd498e8f48819f13cc06787da8a2b6b8c00099f4819f13ccd2f8f4f0a163b8c77680cf0d3e0c840fe94911e49122e0b685ed037604d4c969334854f122c15344f985de2eca22fc69f08bd02ce04c80310712051c98e8893110e02ca27ac13f0ce1139eae0885689bf418483d905502820674a8687a510f1132618e917c897f0674a8a9544894b00ac014907085b31f2c16c44a3883a4452245d27b1d3d121eb73869f329d11d60dd992e83af1e1c0eb43258dde461216cc4c70bf2213c42994ab2ec60c92009c01304390a5e0a1857105b20a5a237d3070265119628886e30dfa03021e8c15b07a20112182d2730609117e190940488ab21b444898c12b7111060e58aa302651036004808a860b069c2068304886b4ffcced442b805e1f82210c0f71e55105634a832105aa0864a2c800d28e110469398321155a6112206c6d701190fd608285e687bb0e241d440d585de03521e8c7b30dfa2c921d4c27511710dfe2e197f486e3083c8eb436789aa217218dc5c3138a28da15ec2ef09cd0a5e15e8a8084b36244095c88d2a1101460aa89732a79004e0ea805104b213cc009812b32123c2414b8f4d25562e9c792838f08550a5ec84831a847f0bdc0c08080825701440ea825909e6004c776869f064204ac784823f1e9a4ad45d38f25071e3ce211fc571041e3ce417b96bf030265747928ef904320b540a4837e82573bb41908b2b02d23c94a788f4d13fa28043d887b30f723d2c7a88f3930a21c7417b845d06e20dd41fb82970669004e009851102530c7c11f40139e323bb434f80130ae206740a1895510f22244ac980110251004e78c8eed06ce3d3417d83210d3e177478495751df205541d48f3902563d242b781a70d0e6b4cb09937f116e228400997cb03e21044162412b9df20d9c7a682fb09ca3d0c6c3857b07a21bcc3778f511e9604ac298853c87a30c84b9b8913122222149399a8c87533c240ba967b269e3c9410c83210d3e04cc09b819b07de6a244aa436786421a7c2ee86e92d3e0d9c35f891312223ce478488b724e605d404589550016066cc588134871f15c434f8e9f05a2217cb6988de86ff267ca2c43678dd224fa19ec19b02650c7616a896286373c2418d820f1e710c6e17b96bf030265747928b271df109763dc82d5043200c41c4816112fe248c4a288ad10be23c41e58231314610d437e825d063a22c2182c56f35a50af61f8970a852b083c894427b82921192130c50b22f908ae8e890eb041f0b644be4051967601442798f25041e3bb47a780f7805e5b84058c87310be)))) (q (q (ReplayFast.packedGroup 6 0x78c2b785750ae61a920d8c1b1019709841f9404584c2080409580d108ca14440098043019600cc022973b05fa0d5436e850b01f60d6c827901120561744c1a84951586246480188a7126a07d40a98ff486b7004c01986dd01f6142c26d82a5044e1944211835b306a244c48b932d116e253c0fc435b8d2a5cec8e585a905ca635c4628fff265a221445b89350d664d4c4838ff30c26148405c435585fa06c60658201025606c217ec0cb01a20984202812b234e1a6c1d3426180261444068804302561194042826106aa0bf41e7835b07a60f3e8ae8ab722c50bf617e98430c790d5613082010256034423280cb079e0f841aa85d10c790d561f0973b06a90f86b9d85110026010c8999163059e15e418a863d0c1642cc2df893d323218a21e7c0cb04025cec130812b079e19e41aad1cb05ca0d521e7c2610256034423282fd8a22004c021859d227509861e7812b01a211948d381a7306a244429f91ac840304ac068846505fa102c2888013008611b4272826107c213941008a5d306911b6d1584238a164022205c2fd07e703441f944058a22004c0219a2b0a1640121f0c4e507a314cc8f4426184c24052100c20120650e9e009901d0a164abcb6491a120ea620c865435b834e0e9cc1a42fd82560344232835b05f90f3e00980d10a22010c88e435b86b617442898085034e0e9e48883a1a4e60e5e3ac808c86b714440098043223a16748a042fd8256034423280cb05fa021428880130086460c74c91a722760b8490383e10632654c3d8835b23f22fdc1d3973686b70634c0883a085fb04ac06891cb0a22004c02191a7227623941aa40d1808a032c068801300660ad412ec0f90cc903460658045025603440098033056a0fea068c01300660ad4374825d05fa68acd7185d1001a011c28980d112225b241e742fd8dd2004c01982b527e65b3427291e1238a17241e5868b08f22dfc84185212832437a12ec01300660ad4c9f423382fe0e5a065c04502563f2c0658f9b046611947d8983509ca245c4888fc5129e3f442dd850b1edd08ce0658f9b0ba2004c07c8f6f034e15f47e840cb802608cc27280cb131a3f12119c6e91fa1032e7d380cb1f9215bc0098511008603e47b782ab09ca3f1420f8fd11a2214c434a9a3904320c844fe94590f6619c44e140cb8026144402184e51f8a5cb47d380130a22010c07c8f6f1b6e36ec7e880ad1f1615dc0d78414815b01bc08582ab02da032c05697f10c8a2f120d8c51100260cdc0218701345613948f198351226224411981b128824714c6282fd210653cc3d6817521bd08ce380851100260cdc0219a2b306a246445385d109ca5cec8e298a52d92437a0cbd1c90cfa474a068c01301f268ac8168e811d0a478434083d115364712022c12b008a2f6c2888013066e010c38080d1158e1c9c0cb40d1802600cc288833700861c04068949b271e063411e872701821fc454641a1915208ca068c7a10b920682022c12b346a2f6c602835b0026097407385110bfe004c563899501f2047c55580d10122592c20281a7141607442058a9b0df21bf47508ea5008a4732205c56f0a2655c4489425d80260d6c019804f2d9a1d0410d801300665b340ed80f900b613c49019035230a47348fd82eb12fa0974873848521150f7e2ea85c923f10d6e602801327e600cc28880f9271e4aacb64807f023e074440d8a0d0122178c50586050b2e284c355842306b60d9442089ff13f61fa43378a108437523417984d8825704ac23683df0a1a1754304850904350f7e272850923c1086e272861a834313c40d040e785e6523414e803307be1364036801b32ba039a095c40b08da04ac00980f90cc22634331821b345619dcd638a9b30a6199434084e50dfa47aa340c6bf2e31198633180130a2219dc3308a9b14e119862ea8bed32ba1984009829d0dc61be437e8a39241d1986340851312264dfc3b586608cef004ca4682f308121362331c01317c626340d8421b80260bcca4680332d9a1362095c40b08da1aa4356801300660ad4272917d043668ac58e8663238a2a6ccae90df0256420a331c4e508121ee40ad8051210627dc10790de8437004c01982b52d9a6b1c00982ab04361b8c37486fd0cee1b5c331908e8daf004c086817b069a08542f9820f2b5643b2331c21b0dfa1ba42ea80ab02c2149c3458531123e221c331816929b64852331c0ab002600ccb668bef071200c405d809921d5086e2ea801300665b3407c83cb0dae1a2c10d86628daf1ee42ea801300660ad42d183cb16fe1a2c5b797192b5627f484743cb924625141e546ad8026102c01986a9056a11b40d846a9881611b45f186a900261ab427891cd227a461454d995d21ce04ac84546ad8baa10243dc84f1227a46140ad820f21ce27dc028908a8d53004c01996cd17c6047c35491cd22e6175430b8aab0be61f7c8e987b315791aa627885d50d521ba490646a9add24cb41e5468b8a4e54fa095c031025519de399873f0c6a1a2a25bc33703ce00d40df43558e020d52236c677096e102c2369141235a143481c85e30c7913268eb84c931b11a1e9e084c9ab16230a236c50909ca11b4b9d965f099111b60098b2308d918a60bb859e88db14242728013006611b4264d1c509ca3a048d09a2b0a1a178c81699b907c218a225bc0130992102c019896c80cb) (q (ReplayFast.packedGroup 6 0x28fc55c887310de16fc360885f110e2f3c0d485990492253441b950b21a9037602285110026010c012d9cf09ca46248be82b5004a121a06cc72d00b203dc5e8405980b203648a0805901b2004c0228f9b2c0e1bdc88e40d98026011428880432c0e03640d881ab1fa21444009804305560114ce796071f4e3f247e589011f7615bc20f8d1101ba28547bd8531071226f20d8c511008a1b8c06c8013008606acce781b083af011428880130086131ccc885f90f964b4c3c7884f09121fd43a3853508e906c62888045014a004c02196071f963f4c7dd85c905b106ae02280130a22010cb0381479fa21bbc7e640d98a22004c02280432c0e03640428fa71f923f442ea86ef0de63f347e999cf0be666447dd93ff071e3e2cad58f7b0a6234441ce855681b30114c1180130a22010cb038fa71b763f447dd87630de668a47bd8fd30712567424585211f16285ca608b6c80b3051c02c80d9228244e4301913a81b301140d5801300666a1c0a38059345603640279141222a44ec88e91290b5e06c431c85792a36138c859819b260e05dc09941ab828e01647cd40d9828e016400980452c0e3e6a02cc0d90026011428880432c0e3e9c0d599cf0e2601bca288fbb0a62344443080591ef5036600981ab008a1a8c19380d90a22010c02781d7015a5144ce796071f4e3f2c0e1cfbb1ef602cc7c541478a12051a0d8c0450026450488a8f9b2c0e112c88e41ab80260114288804302cb581c5ed4147b4560366288801300860114b03890081a30e6422c818b07f1032e01996cc808b011427291e72ba60114288801301a2011400991ab03d2059414e80d90362484c0658a39239d032e02280cb1f9e051c89f81ab23fa0564009805b1532484416b83210d3e587206cc04501963f3c0a3913f035647f40ac85e30026016c54c97d532f2144c35f908d01b243a404f819b026605c441241ab802601148d58165053a00dc0a3913f0bc6032c7e7805b153213948f3832709e2482c36e8509242203ec9028321034e023448a887d211a22945c481ec82cb01148c3804501963f3c009805b153203dc9084147808a46ac00984e523ce013ca0a80450026032c7e784e523ce013c0a391fd02ca48142db940921190596022814723fa17548d5801301963f3c7558165096e423429897430d422a5c0d896c682cb168c02280cb1f9e461c017801309ca479c02791cf170e60b40d89213281228542f996772119051e02291872356004c02d8a9909ca479c04281e91d560c9c0b28147240a06ac8e781b124260c4c056854e8363144441841ab808a032c7e7801300b62a6427291e723563aac19386cf10d613c4b3f920b015a43a20a3c0452356004c0658fcf1d561d8c2f6908d028e12ec0c2936d0cea08441b581c313de178428c9212828f011400991ab1d561d8c84685ed01963f3c8c3802f239e1dd41c4886f110e051c50a8a62828f01140098eab0ec642342f08147242643a4263867482cb01140658fcf02ca48142e4842a82cb01140658fcf005e46ac00981e91d561d8c2f6908d155e178490984c70cea43a41b5993913e621bc0c28887239e0e240a340cb808a13948f395d3008a144400980cb01a30cdc021913f09ca479c90886792e81032e0228013006646ac06582b52e51032e02296ee80b30e24666404580b2011406580d10a160fec0b285e304865a7a0b2c0130a220cdc095c043346503462728013205a03444c68be481a3144400983370086402480a991d02c90166068850b0196034402c812b2039034606584e501a101660658013153e011402c95d110da244c0b280f90bc65a7c8d641658bc65a7c81c40d18026239c8164059808a032c0098a9f05da00bc0f3805b0a2203440d8804302ca03e432882ab083e37746ec8ddf20723fbc34a80590976142481990ef206206140568ff906d623e444e942310e626844ce81ab10be119ca9540598026144402180f920721ba4155841f1fde377c8138a150d0a016431084f9206240ec43785f9015a1c744438ff9028e333a0d8c013223a03e480441658196004c288804301f22f92068c0130a2268ac02180cb04ba004a065c045050a004c06880cb04460344065812ba82e004a068c511002603440218045223a459cd50802f105a178ccfa40d18026032c0f38045036203440f182ab330604ac0b2802f2ba221b44898871114a21ac939887310be076c00982ab010a178cb4f9207034e541c2de800b001247fcb0a90eb03fa47440bc95ef07de04d409b93c70b0e606453a41fd8bc6004c0ab8bfb03da423c07d803532e505968c191890ba21ba428a412b83fa5744436891310e625140178013010a29140b282012d3e04ac8a04201802617241ef9209227602b438e831282cb291400982ab010a0804b4f92072282474420f8165099602b48ff420180260aac28885bf0b920f7c60f83eb241244ec37499530e3a131c3c7841f00de54ec1a141fd80260aac8c191152312107c3749a2717ad078e02281b101a22f4401784f124061724cfa86e90e5906c628480ca8257485434d9ac303f9034602280711055032e02284e509ae47a2022c0130a2204ac068804308ca098402280cb0362142c819869b059e40242d598352d12244c99698db0eba14cc167869b122622dc1be932d31b6245c4a788c9062e189448398d90db6) (ReplayFast.packedGroup 6 0x6c600980070012263448041ab8bc666e206ec5a5234d02b68e2987f21bd00262788059001216948d4400980b203740038045015a13c48d48fcd23f61bdc18097370d7e002412390e68013021402c80450eb203740a38013122624444429273011602340008009033a06ac5fa90e3108e41520d5c919114e244c44281ab108e41d44d7907a835746948438ac52391051e0ed85dd26cd02b602c80dd0026001c01b804509e246a47e683190dee0c0425a972b239a61fc8734059800e0114a4880ad008a001c009960701ba13940428147036213c48f291fb009e1fa40d5836100b2483a0d8c1db002605640ab82370abe096c8e441ab922624444369273279601ca0a3c0ad008a001c17a80dd09e21a7c0d581472d1e535490741ab808a02143f485e3002613948f2804f03b6001c01b908b005a04044b0891505ae54440ce91cd21ce134cbfe4147815a011400382f501ba244c48888b724e613d434f832112aa5dcc045819b05ae002cb8a90d5058a1f5c0c5987081bb0374d158007002626345fe40dd8a2201140098043000e286ca0b9a34815b0114009800714364ad45ed40598026001ca13804505ea0a74042871706de0dd42598a2c804b1c5cad04007828e03740128007028e06ac04280ad00b246245758a5306a6178c43592730362481c0d38396836317ac197875914a106ae05680072359059650a8a46828f001c7e88007008a051c8ff8025015a46b40b29207034e17440d5908f25124744b5e815b11421634484854d06fd06ae2938bf0828f00940228007010a016437180ad231246b45298165240e069c0098033350e1f2c8e887590d8615e4046861321d621e49579889110a22a41cf908e81bb009400384e523d2462401795b90b7a162a056c0ad000e0164371802509ca1444022801323d246242f1802f01ba02949039215034e0b4c3348075241a21ac43882ab24e622940fe808d23a20c445ae40dd800e0592056c013008a581c7e880078a22051c056802503b617fc06e80590dee074c272808500262bac8d3862f034e1b34182804f000e003400889a911065be442381d10a7241d430784e2828f016406e84e50a1218ba06ec0dd01ee051c06e80ad00b200948c091830d9a0c14003886b2b71051e06e80f709ca14248be40dd80260114b03802503b602b4279851100b202147e481471202013c28485ff1f96069c3668305000e003400889a911065be442381d10a723deca7784e317fe190c11240ad80b21bdc06e81270159037605680250bc603dc05680dd00b21bbc01284e503b602140099183230a45f40d382ab009e255443c887d10da22949a49071006a01ac07d8109182e07b485f813b08e102b605680dd00b21bdc01280450026459c8d38fb1034e00ccd438537233902b600980452c0e02b2093c0f722cd037628480dd09ca03dc8be40dd81ba011402c86f70de6004cb0391af0bd61f2c2cf813b0c5200ccd43919d004a049c86540dd80b21bdc7d880ad81ba016437986ef004a3f340568fd281bb016437b80450026459cb038fa680b306c406e8059235a06ac06e8059004a0214022801323fe3f448c486bf2e6e00cc875891711a623248e887592e7906ae0d581b181ba01640d891ac8357009402c80dd035646b4042804500263f448c4920700666a1c0d391d1092a0b743ac974c8363037401283ab231106ae06e81658a120fea06ec1ab01ba016401281db02ca06c456381e30372144a0f1d1a504f2469a0d8c0dd02ca016401281b1004a142427291e12e6e06e616489ac8363011400991a51f621afcb9b80332196244c46988b7142e46720b2c059004a01140098fa72302459c01986bf2e6e42fc48b88d31192295206ec16501ee03740b2c059004a076c0428511008a004c0b281b1037214240f18033350e178c19787590402133c55f860519210806022870f056d078e7d886791f9506e60228013037213c47e691a9240600ccd4383190c3e2b4c8e641b98a1206c6272804500263f148d08033350e178c18c91c5077e4abc841416580b20094272917d22ce19e40b24059804a01648c480450026581c7e885e30855016602c81ab81ee037601284e522fa178c2898913122221b49a4907101ba460418281658a12460a06ec91124e600944aa80d983360674b8a90be80b3011401280132c0e3e9c02c87131202144406c80ad1fa6142405240d9804a076c9b489011f92144c4888305037102b600980452c0e24042848fcb034e546c163844680b3004c0b28044804b009402c914100c703dc88a40258a22004c021805901b2018c1558045339e139401280ad01ee47a48ff91d1083e1b3c0b1806f211e21bc07d8527071209d2056c02f0a22004c02182ab008a673c27280710d460c9c07b91e91d664744056841f0d9e20dc875806f211e21bc04c80fb071262fa012c5110026010c03180250089018e06e8063035648348ff85d50cd106ae07b80dc80c7011437185110026010c06e80f7241a1c0c90a84c70f9617e4429854f109e4b4c8e893170706018a06ec3252311036602c80d901ba14440098043008a1c4cce781ab005e51442988493153a1574c1641ab8a22004c02182ab09ca46048be86a1083e41c206ec0450a22004c02187130556289cce78071010a0374017806f28a2285469080fb14d208a4116807533ea))) (q (ReplayFast.packedGroup 6 0xfc026804b021a03b4cd780451a72061468b859f2baa1ec43ea84b90a6a08443a5819b0c9e023c34788790c264cb410141c38a0614147e585f70a2e1c7ca3781c3030a166c19897bd1fa6670c7e241c3838605fc086806d055a28a20e1d37d02da070a101c2cf0d7101169be8203008a154a10ac21108ea0852259c21907b111fe95e85f70306580c599847f26f90c164598304845b51341164489892e1bd41a8448791664152242c24334620c6a23fc183098e68341088475b2b64cdc95f41fb8dea1f9c0fd447186321a546cc446d89da3f12198c5f732ee0cc423f8210800f001c5de4467800e2e82232c0071781116e00388b488b3001c4074453800e4192225c00730bd10ae003963e8847001c91c441f800e471a205c00722a51016003909c87f7001c76243f3800e468a1f5c00724690f860038f5887bf001c7a243d3800e3a221e8c0071d190f3e00391f2877f001c8ef43ab800e47ba1d3c00723ed0e7e00391f0872f001c817438f800e42121c1c0071d150dfe0038e8e86fb001c84d4361800e427a1adc0071df50d660038f7c86ab001c8fa4343800e3d72193c00723690c9600391208637001c8704313800e43f2182c00721850bf600390fa85b3001c78542c5800e3d6a13cc007246109d6003915084c3001c849425d800e46c2129c0071ebd09460038f308487001c8bf422d800e45aa0f1c0071e4d06f600391168373001c83941ab800e4642022cfd304863ec2009c0132272004c8fd80450026078a022c01303563f2495e938f352214142818181008a06e482590a3220248ec22d91d88373140c27591e0808b004c02240df8dda503a009c1ab00263e6c0dc938f2d924abc282813b2166140c06f914b201e41a44ef916081bf4abc28196c921664e3c0c6850501be06f411684eb201508b618c84eb20c64524b17912a837b13ac88f40dfa55e4e3c0c692ab2c0e01d604881bc802706ac2fb822d257a4fcc0c1973100260acc28b85030b36167c03a80df0e161dc43928535106a09263a586470cad004e95e95b70025090e24b8fba846f3f34118c4f71dc5036e2e580da845b3f340d5850333f906ae0ec81ab0453001c89b41ab835608920d0c4f7000e3cc42e78f2680170f5c1a7800b03422312112c0071f8d088e5be82218dda50420fec04f2fbd078e27b8f4683b3001c8f641d78c2e19220ded06120124454324912883733c6427b913c83574fcc54484f70255051e0bf81b88257001c9f98f44814b1c6413382fb0d921dbc72899590fb901d6b2981830bee551c28b40598e32689428b4045a3c20164022913880b313ac8dd4045a71e0604d4884d52556421c81890e323924604023889e8027060c2fb960332b24df2004d2c52551001e2728009000e0f42004c0090a16016402284e50026002407c91a116aa244c0d540458a22004c095800980260164022800900ea07644c681470ba2001c80e90150dee19ea03ac511002601140218007201101160098009000e016428881470b46011438980a5207601d4818869f037a4024272902d02b2170c15585ff0b6e0c6c7f7803532e6075c80a979b27c61ec422989a528e5075e02c856f0b861a7c01782d32b721144439886b0a9a217c48485b10daa51b20dec0070012011400999cf3322286c81396e7062240540b194a080eb004c0048045300614440a385a30e26029402c80072076405434f802f04320b4c0eb9009037a01d47fc887310e222b442f88a528da14a41f795371fde054400395371fde174480a8dd91bba0024328801300b60404be981f50336068c09a846702f21a1411841d78012011438981d683b301642728009000e011480f86f70562192c24e870f2081051e0038225206504a62989aa9152d016609485110026016407c8043008a68cc0a381fd0066526c9c7850b0a1a5f8c11e85ff101613945438495238904a60f1801300b203e402281fd006607642859a872d9204a437b84e5044104a6009800702522a7a0fed9f300b1078e288801300b204ae07c812a80b3001c02280130a223dbc02c96070dee010c804822320625cdc48989171122232411481e303f908a6003822589ca14248164223800e004c02285112c0e010c80485e30dee00cc02d9a87204e1254c6c98d7118e3fe44528177255e621c572400980121cb2100d17531ae43020f1c51100260114b038043000e4a245fa8fef1ff2206ca424059800e0114009901d2c0e3dba004c0590012090c0f181ab00b1078e288801300b20cdc0f14009844a00220fed8d9204d00261118059066e07f40a385110026010c022820100660024286949b271e17fcbf1823d150e12548b985cf2399088e111822583b22f6a111c059066e07f427280130dee01141008033350e0024b64850b04430c5c056420180b23e9c2e78fcc83fb144400981e38086001c23641d9a56a0112094c007203a011400980330a1a4abcb649a870252469a0e9da312339016602c8c0483730d3496941b182fe043407c92d3041a12c40ec4059802603e4004cbe5000f004c003805909ca00244c691e880b31cb4004c013000e002404281b1131a13943638013000e016427e41b18026001c00482a5008a189c01b81b129ea0c0412881b9000e0114004862700260a9401b81b10602094c110825106b2193c3468aef0d1d06e636e84530d95) (q (ReplayFast.packedGroup 6 0x118e0808462818f01640ed80c70a064e3ca4d96c900fa4abc282818d058e12dc3888517065e17d498c8abf049a0c6452544b7849a12d618c81db03a2206cb1686eb2e9a283c38d8a6c849b4674865916720ea02cc8d340c780b2031c126448382ee076c080815315aa292cc4799f085cb10240ed819d13fe1c8c525424d84860fcc34f82c92a36093417243d7818e018612183f305c20184a8d82e5877e069c0ebc5090755031eb038357079e090c26e83be80b30164056c0ad206a031c056c0ad2556075cb9d8f4b23524734a2b8105092a21fc464820321ce05dca7a98f12415080e24a819d0282120a0ebc2e5015a4aacb9d81d702ee53d410142fd8a0a24d2101c7590406140c22742038de213dc79c86871e99075e955973b040653d409d818903ae13dc7848f391df2067424a81010905080eb9d92ab03ae0c6437884f71e123ce41018f4c815b5cec95582e52d924ad428180ad2352482c37584c9036e4732056c44f0de20c6427580ac85cb0e7cb9d841f25560fcc378831905ca0f5ca7a817703120bf4080987f20a90bf60bb813b2e76107c24a8483034e067428482fc89074f0cab643d7a5560fccb9d841f0de20c6434383ce85cb13ac5ec420385ca0674d4b42018b9a1c3202cc059206a031e1cb850309d640b202cc059018e08048c291a904061a7c164824d2a363d540d385091ec508061eb85cf03af13dc79740c780b200cc0639a8703ae5b242818201230a46a452d8879252e55b40ce90f284030804238c5cf089f13ac8d04201889e1bc42758200889f13ac8b441d7873e0fcc2e78242818f0164c5e407f834e1b7c30f405980fe0164b03876080ff01fc81a80c709ee3bb2063c033271e25b4957964b023e1a140eb80c714c9075e7f7810113b101fe03f876106ca580c0ed805d022e075c2234365ac06017424141d7823e01740eb920b03b61a5423882c706ca0104082898f239a137c42e90e686cb0d9479f41d7adf61b9430b844f03ae3ce43248ef888e33d2c08289cf05d64732227c617147a0bac79c810513b1111e8c283d789ee3c921b2c1ad1e1d075e082828313b60d944e6407f806601fc16392af2abe25b41eb850303ae46148f284dd2415075e34f81d7239e06b487441d789d645f484181d723890f5e20f839f071e090c0eb83ce83e31c7c14f8037282e4a3494597f90a2e01342f78849335e1e44beb41119f92004c11281f10221088e1b4822283e3140c0f842c39f623f3c7e584711fa507c60478f6f03b607c416a82c30c4e1c441528a830d060f5c7d8832f0e2214140ed8fcb034e24ec2c394eb0d850f5e38884cf10721b0a161c50305860c647e786950dd614147e5861f10fe21f4464894f12564f04a028fc50aa23f4c7dd8f8b069317d4cfc42c383e23ec205cc101017107c60e281efa82e0a7401b871f25165fe402683ec838b505ccff4111844a04440e141ad82820b0a088c225002604447b78503089e0f5c7d88505035a1bd47e987110a0a17d43e589790b32167cbde813b1f96069c30f85cd10fa22940f881ed091e0d2442992c90ab230920d6c3190e2207140d68fd51fb212743f398e4835b0c6493c887910fa22dc49581ad034e07bc7e941c58e22076c2fa87cb088e0b1c0e28fd5034e17345e4974d194e260424a9a011f79071693c962b10fa123c495884f0fca3f2c0d385cd03890f5e2818fb1089e3e9c7e78fc50dd60b8434a8319008e06dcb159709091e12743f28fbb1fa609463e78250801709fc37882e1001600041eb444f9f9a3ec42e78fa6801709fc18c86f105c2002a088c225089e00d416a85030e3e0aac945806d009a0444bed44758bd2167a227c2250026076c22785030e3e0aac03699e107db21241f697da87b368e41ec8fca889f089416adab309dd045637282d502290f6610c83a9834e0f62101c04128ae0414015827d10ed03960a983890752285a009c0452272004c022820303b2113c81880e500765ccc9a091a50a0a1712072c3ff0a0a6a44281946f257a11d484a90792142416407290a888eb4e3c0c08505352211d48c040e58632011c2e580e4889f004c0228203089e076223ad1f9239268c4871444f855a0ffe7a3850309da4782156c71f271e0aac102851684073f24022c013008a08541014253a22a3c641f3913e842b140c11442039f36080c10a900884a31c6ccd0421583c604ac28292af271e5b2409d90b3226a447483086af2275080e7cd812b00fa078e93f913480b30bec02c808080fb1c7c02e8033055601f4945412b97762b3a03ec06d009701340258aa0808b004c02293f3030604ac2fb92bd0a0a01f4b2985170032166ccbb871b0e221dc41ff937d026e113c10a412b82560e5c9f987c12b6e078c02083f30632515c43f887b10fa253c434892b030653d412195a70a1200ac13e83a70756017c37a85cb0fce50142ac8c0883c7060ca7a95b727e609440f195a70a120c6412981fb07c104ae9f982032cf20e5c0958041055a20b41f9831928ae21e443f88b711920f9c121973b083e0b3c1a888b3092e0c6c34983a6855b594c95592bd16660b1c121831b0432142421583d884074fcc3e04045802608942fb8f6f0c1a004c11280450387140c047c46d1dc5011628185f70a2e1c7c7d88319010e1b8c282946f1f9e070c7d382a5006e49dcbfc93950036) (ReplayFast.packedGroup 6 0xb140488ef909da1da2048c57b008a0b14048810b883a137a048c57b008a689c1628391010e02441d28f1502160adc78f43a5b44e3c942fb8f2f074a10841d783b78a063d0a1d7c2df252e21e4436877500f22ebc79c43a5ad0e21cc435894f0b76141431d43a38206138a1c8c08701220b1410a857b008a128c78c430f89da45f2162c57b008a068607b8242810f02442bd804503420b1404390610bee145c3889a2720ea37ec6ff842f03d1021e2bd8045012206841628087222a4474281913505d34a5c5128878856f1c4428b85f522861bd415b410b9c5a38a421740878bee51bc28285170dc61c44174830f030a65dc2cd87d526524b3caea85350e9618d4043836b13de159c4fa40878bee06142cd946f32ee4ca458896490216145c388808704c64fac184866d2c8a24121bcd1a733864682187c02d05a60c3c50a937d027605b4126831900f228c4439886b06f20e24464894f24e6473c29e839085d317dc28b8711005a39147209167085e461a162c043045102c615580b083430684159c57b01ee011210fc7e7043d08562fb97be83430244155824301631c7c281806d0a2e0fb42fb99e0812315ec0228091042a02c48c283a5083a00bc78e8d971b260b1479a85f706320b7c2178f6703423cfcc119a011ec60dacb268f0e83430574a5b40b1842a02442bd8045016213dc77a93651ded02c627b857b008a024410a81a105d20e8c05885cf1e2902c615985f701620614d00836b1e5e0c6413f832f165102c625780b10ee90e8e7908f1306321bc42fb83a330466804794836b2c623c0a1d1c5f71e460f9424784971e5a1f2c38a840285d313dc01682e9076e173c79b42e99e423cac6be8d79085d085610a8091088e15ec02282e9074609241d742e9842a024417484f704923c62174c0910ec108560488447042a0ba41d2c4051dfe140c276909685d315ec02283b72119085604884470af601141748215074a0ebe20e8f1c874b0e9428185f709760614108819b075e010404484ed10f2488443683b8875f12ec2fb81850422066c7b38f5505da011c25943a58a060e941d784ed24410ebe276995923ae188491143a59ece3cfc31099591ed1085622382e90af60114281841d042a13ac7ab42e98af6011417483a3883a0b12174c41d042a3d32124c5f70ce502462bd804501220924174913d0b9e4472174c11308e218fa16ed297239a422c139cc1110f10946750842f241509268c281df222a044e28180428167077c8c24091866e075412880b3022602443eb97fd05f2575412482290e3209ccc26424985f25ff43eb817909765b0c131985912e21de429283af074502462bd8045066e075408f8249012244f42bd8045227e0bb4bdc82a7927a4a74a26424982f212ecb61867504920e7c2fb850332ee18c48f2854725fa483cce19202849312ec0bc82a70bee140ccbb95c3042218c43ea97872baa50341248534854f0f3c10ac2ed0c2e5ee449e929d29a1044e05982510af601140898215227a08a4151c503340d0856151841f05d2085420299e50ee90a8e0b685f70e3265dcae197f10fa20b7429a421582da569c20f83a70dda122c15183aa822715ec0228215227a44a489f811320c1085613a839f042a0e3a13ac16d0bee65dcae187710a6a146c97c876d2bfe52ac2638721341a5d844284215883e0f3c089c15d274102ce128857b008a02cc1d281132166085413a90690a0a446c1534215842a0be43eb845b093d044e17c87d709760614c2c845d28ea680c105811325b6675a0a2c3ab074e051418d43a58af601141d2839f2416422c87382ed08890e961d28503071e19341e7445b8e321b22153d4e922c102ce128857b008a0a9c85982290a0a44a483080b322750a9e15385f70a0619cc1d2920b239a0bac84590e7088b53a42829202874b57dc1b593a12de10a9e18d82a7083d0b763a592f90c666712128d1850486140c0efc4eb22f9036624a82dd0695031e009811103b6031c22d80d902ee077cadf89352a6a555c2f4859f088a257a0efc45b06ca076c08b825103be010408284e320ea0cbc0bb875909b2022c4cc819b09ce21e20efc45b06ca076c08b825103be0e94197831902ee3be408082c909b22bdc56a819b03ba61ec21c8b02874b076c08b8177074a3be42318f3883bf05dc77b810106420cbc56a84d9034e077c2648f3289b305dca8d84d9058e0fbcb958019026d094612884df89da12de281917c84a312dc790832f04a113262f48b0684a30c644e840d980b2031c22d84c92b7e0b1c06c8251020a138c26f819d2a35137e02e90ca84a30164063845b09920364adf82c72a36067478440d9ab7e0b1c02e8f25020a459c18c945709be45cc06c887f251223244a791870dd660044bb974d23161f94247825089cb04f425c44c988b6076c08b84c889c700ac020827d299512e608284b92bd5137e10190be8993076c28281d10992134e082881b1395132677c81011396069c0ce8f0c85231734148445b89924abc0ed811706b6134c197845a89a705dc269896d003204cc09b819b07de090c26cc69f06420864d44808c89a7076c08b8177083e090c1d28463071d0e961d287730ef26222264d2af0991116e22d89d0835b06b418d44c986b60e3c1ef831b2bd604f425cc55d097d0d6e082810106b512de08281011de9))))) (q (q (q (ReplayFast.packedGroup 6 0x17c40dd81692d866ada085c08503b601c40098b2b35820c6c1e7838f0ae21a5429380290215023e282808e829f3a94128408f83b6021404785a503b60214031800704260fcca48814e841308241c7414f83b60214047800707be009c1e795a53409001e04281db000e053c28296bf0436010a0a7c505010a076c0038071002600cc02196cd2c0e107c1e78695054e0ad4d4883bf0636053c1bd42a783b60214003803300865b3420f9607079e090c1758695073e185c37282a70d6507e637581f8847b113411e40e982de03a2141c0292b4509162b0856c840f00dc103401f892e091200bc017003d09160b08a58842714143b04007848a001a0dfc695098a1d24375935f0c2609dc0498c74826313ac8e641298d4603c42758ea5211600b412840f19d0a3a0402b9082800f023c03181d5050603c42bd80070be207c4a3797f9235e04342eb8128800f15ec01b804306fe5cb450d83bf079e1a5409895ab037e0c6c20f800706f504c60218a1b079e5cb41df838f005a149c0af832105b6240c439886b10de251442f9273110e6624ab39641074e003c0cd85f3042503c628282a500860dfc0ec972d14361d8c2f680f1079e0e3c18d8695005a0c840988a770dc6651c20f42a3a852010a141c5050a120ada098c2db005a0c6c1b588f914ee4d5c435841f0f620b0417884bb32cd023e0988245011e140c1124245866e087e28280428263087c11b8fb10262089210fc50900c667fc11281f11f610826ad295ec83ff15bc2e082bc83f71a5437282ef27ad070e293810b8206033e3dc81610b22246c48f88dd110e004405a40638012018c022cf9b0013042c022800903fe070c2d280cf1f4e51bc18c8fcb03f63f4a0e1c045021600240ff80cf234a51bc8d785d7234e15bc3f381c3040b140c8d041c3a34e14ec10240cf819e070c06782d50412087c9b2835310d649cc94b920323ca16dca05908a843f08248c29183075e2f72104d1fb26ca4602067c0cf1f6246a48b391a509d64684a0596f720e907fe282810a819f3ec40678f2e838708dc22382df06324d942078f4a8013042c02281c30012087c141833703aa091428181a903fe0ba420e85c10ade140c7a1853b32b23d443f382058b62533c49441ff861e3c920d4c5030e3e5144bc0946f339e0aac0378d210a62145c10299a9041207fcb4080ed289e04cc360851f2efa06a43d74245848a0e94174841d0b823d3417697bf0bf60a8c7a843a587aa461a122c71f28a25e04a3782ab00de3484d138517058e08140ff85bf0266091403c887310e2251445e83a50ade43bc2c7908d0f6642421d2c61524090a0e10f800923f246041d2850323c214ec141850323021c7ca2899cf055601bc8438493142a145c8e4820501da0e245b243a5a3fa0bb41408283883a3d1a140c71f28a20aac0378d21210e145c10281ff3561087e00481318e3e4f42004c3b90a0a0e940048281043e480c14185c10ade1c64a05995923ca483c29d87e7026216c48e6892f09762d8c1da9ab4843f140c10f43c586d2607210fc3c50502087c27584f71e85087ea05995909d6087c8f543c585021014174c41d1e910a068c28719230665641f6918a8013100c004920b24060bb414091e528160a0e20e8f4a850315bcd64893d0789002621085c10502002417481e924263d34376878b05066afa174c5c10d2a0bb430b86e52f72565c4a18f51121a1e2c3f389668013047c2fd84c70e420ba400482c706e60c442078f4d163e1b946a042818b82502ccac84eb23ce47ac30b86e50f161f9c3d98281331a207a210d2050d2a0bb430b86e52b2e3d24202d40b09d6478a201d185230e13ac8be940b07ab3c94d1c83d487db1bb43c587e7159257a456643c5b312656490743b98a0a0e945ef995907725bdc84543b9adee424410f9088874b65648c091fb23f2480410fc6ed043d0ba62fd84c700125682159c2ed08510a8e3f382b33311070e08581c30a060a8c04742b38ade24f44a18909117a16c42a6858285475144a0599fe8463066c5b841c38216070c08582310a0a1c640228fa70a063444298995933fe5e04ce782ab00de145cb4082090c261b04a2786532efa33e2118c045021604441188fcd0e3e5efccac93d11f9e16fc2988d110d2a3f2c7e986e70f66270c28e410f89aa043a118c2310ca2344429899592eba194408f8fcf354a34947e9410f8f661472085c24301ee0892043c04100be15942b48592808b021c159810f021615ec031804483631c7c01a928b0556140c02683ed00d9042e2bd8045042a042c0338f250a063cbc1748f4280cf17dc0bf8035021a4b4ca37806733da07dc2a28b10821f0acc08782a32279043e15980870af601140878147074a06c41dc86111e5d0ee62fb817f006a0434a058091b3da569c04885050a822c421d7d40b03bd0e960d8802f074a3cbc1d78d971b2610bc7b343af80163d321d2c5f702fe0434a0592d3041a123c0cd82c506320b7cb0786eb0de2482a162c44f235106c6792940b0165043e08781478a0603aa087c10f1c8e0eda087c5f702fe043c01a810d028e67245d583c50a0a06c2159c2c5056606f2162c57b008a0b141d2839180860f7a162c2c5010e15ec0228391074b10741214391a8a20f7a162c229010e1d84a04804f056f2e945ec409192b65f1406b4087810e) (q (ReplayFast.packedGroup 6 0x1704057829f328e04a48e78123242502be04d96f30055026e04d80af001a033c1428f2e813702bc04d869503b60214006802b000e004c7e58ee31f6215bc2e0804128ae1bac16188790bf61c6c05f40af8136076c0428009001a00ac003829f0e3e651c08780af0af6032c01381290fbe044c2b785c1057a65bc8e94113a396659490440cb800e3d24caa80ca815f043c01581db010a002404d829f0e3e651c34a800d0226009c09482152392480457982ef015d04a62638b1b06e60b1c20c41138e3e67347a3410f8056076c042800901360a7c38f994700263eec2bd87b932b23f4c3ef996a81e3169479740eb89ee480a065cf511e722ce49ad9a52813700ac281800d0127391c0758f42801b024c006802b352202140ed807100264af40038503240a4234874954b23cd024e015800d271e04ec0198783352202140ed807100264fcc95e80070d2a024ca378503055a026c2b785c1021e032c8e290830a4e0522065c56f0d2a1354be198eb1236065a04dd1e321ca0dec8e54093810a076c0068071002600ac019878335224fcc00385030d2a526c163938f0276024c2b785c118ea1ee42c7892312362514be186b50dca0dc2049d1e321ca04b48e5400d800e076c0428009012600347e792050b6e4234086940b2ff25d7a006c00d0126076c0428009006e00ac003869501960a94a37898d2ff249dc00d9395021a0134cd788490dc6026c089856f0b82043c11c80f0821f1a542bd91a13552043c8d74113a34e482484482e710c5026e34a857b1f963f146888fd30136043a065c02b0a06024c00681db010a0024cff82c5037e04a2006c1db010a00240159417011e0034baf408f853a505c01b80ca801b00ac04981130d2a076c0428009053a505c2bd800702622e7c1788311186a663c298852702be023c00695fb0c5a246c0b589a32f7504c6015809302261a540ed80850012505c2bd8007011e15bc2e08c7512ca04c4491891b179a2514be181fb06e104c62e0856f05de2594877891b2f86420a047c08f23c5044e0ed808500120a74a0b80371f8a13ac7e680cba8de4a2c946871f272a0134cd78848812700ac09880cb010a076c00980090056001c2818113012651bcbfc80ed050a46948d785f7030a0cc41bc409383b602140048013019600ac0898503058a13143a481290c2609dc049411383b6021400480130a0600dc00382db022605ec152946f2ff249dc00d9395021a00fc02699af10921b8c0c78e6d1ce2467402b907a831f1a540c7831901e208e493c9709057616b41cd418fa0ea18848d7417b83b60214004817b031e2f3419588ed28063a1a0c7c129058905ee0bd85770c5905ee04282c504721d32089c2db1d3a469c74c91cb02260c6412b91e3031e49e2065c02b019604c68fe810b83d26732065c1db010a002414e802b282e004c34a80cb02162e7c17883112f0230d4cc7800d0c5a2e7c19b81d5006e098c19a83c32871042e04281db00560024a0b810b239247140f78130821700ac065808503b6004c004941705de06bc085817b2fbe2f340b3809f009a08cc3f1410b8056076c042801301961cc408541af83de0a020bdc02b04ea346a085c1db010a0024a0b90e321be07bc30e40cb83b602140049417000e47e48f181ef011f13ac901402b810a076c04780710026001c065802b07560f3c1ef842507e500ae065808f07be0f3c015824302165afc20f402ba57a00ac11f841e819702140ed808f00e2004c003804307560f3c34a80cb048652345959ac102760c6c1c795fb085667ea065c0430196107c04281db00e2004c3dc8695000e0eac2b7837f00220e3c086817b069a082c0cd8414802317042b7852702c200c41c4851d002209ba047c08f066e010c090c3cf044a0f441e985e707bd023e0ea83cf07e6089404783df019f009c1e4408f83b602141e78695044a001c1d58009053a023c0ec80cf083e0bc461a838f05b643ba067c5c10ade0bbc4b290ef12360e3cbe181fd077d023e0ed8085001200dc1e78695044a0dfc00383ab28520e3c0478b9f0622003418d99e7287100360d7997f29b20034a34408f879e107c177838f29d2188427c831b074e21cc435816d098e17e442f92730422066c1908296800f1414067808f000e083c090928931760f7c0ddc38f0746090a090c20f019e023c20f821b28ae21e445b81212b564ad4a7683048243083c10d945710f222dc20f808503b6023c038801302420c6c0dd8169026a0fbc1af4121a8ae21e445b8885083e04840c884868437001c1ef420f819e023c95e820f174e0fca107c41f000e023c06783df010a076c0388013071e149c10d831b037605a409994f129ea02549a7820f058e222c42f822c843704841ef8191110649bc22c942c841f0584141418184d60cd2067c505019d0526d3c87b90551033e067808503b6023c0388013000e168c1ef83cf28ae21e443f932d1192253cd3c82cf06321a5437589770d6a5d141a895d926425dea067c505000e0f7c06783f3011e060404281db00e2004c2bd96cd079e657400c8695071e14c4bf28527063615c40c881491106268c46e40cf800e0f7c1f9841f010a076c04780710026042c1e78243005656ac107831a805700ac34a83d307a2010404281db00e2004c1c7852702c2040c1c480cf016e13ec04b4213a57a) (ReplayFast.packedGroup 6 0xda47a58f5104423d22022c02503b6021400f807100120a8c1ef4025801a076c042801f00e2002417a8007004a011438c949132b20da400f8011000e03ac2db908b303a4242022c0250022082400f4025800e003400f81db010a01c400482f5004a1c64026949132b20da47a4801f00223be47a58f510d3e149c0af87e70dda2724aa640258022001c00681db010a007c03880090af614c402285c105ea0f7c1c7829d0d3e149c0af80252a9a17f44e0404585ea15ec1f0837d053a286c293802504f2081c2fe935129260faa00fc00d0126007c02292b509da13ba022c055002215ec00681db010a011495e8e51065e14c404b856f014205a40528319149a264c29388d520e102962bd8531233a6aa41978759015e41d2050c09700aa0214006809303b601141978e51257a028428180a48143004404b85c10126076c0428045257a15ec2988055001a0cbc7288007233a6aa41908c9d0bf646bc3f387b7194a4bf4651401f801a007c95a801f1dc600340498503017a67fa00fc055002200340ed8085008a4af47288097065e028400f8169064215ec2988f391df2149c057c16116ad007e04b80a100aa0214006809303b601141978e51257a02bc792801f1e7102be7908ef703a63c12050c055010a003404981db008a0cbc72892bd0a066a4405080a58022029400f91c520f6552c86a401fa9da217c43f88bb112a0c64008857b0a62007c82a83f1025d007ea7688bb11de17042939a31003e32742fd90ec814b45f485f954b20e10286003824c812f015404281db008a001c95e80110af614c419790890eb25c82049c00d0142024c02a8225257a06ec1f9409387220156006805500b6024c9559491046d024e00680970e320154008857b000e076c0428045257a2e9ca7882fb012605a4281984f341215ec2988041014a02bc2769082815f149c13d90bf21aa0e241688c4e814b478c8e5908923060d9c8724097801a025c050d2b50449025e0068007044a2e9ca7892bd083e05a41c784850755024e38c8267304a029202ac055001a001c042809325563b8c04b8fca8127003400381db010a011495e9607174e53c47a48ef91e4a3ce40b49a311e11015600682252c0e0f7a026c2f50e320a74c0596af06de1304258802b2fbe008602683348023076c042801300e200240068007004201540508011017e024c1ff81db010a01c4004800d0c4e1c443ac817f0d06140cad380af01b6506c43f88c909da47148f582e30911036e79c8f431ea20b8c24b86f52c5502fe17a824929221c64cac91fb078a4802050c0550042076c042801300e2002400680070022028404980bf07fd032e28191e0817f076c04280710012003431387110eb21a0c28180af017e506c43c886d09da0d748e282e3320502fe77c8f431e7200b494b82e304e502be79784ed2341024e01080550a06024a050c2f50e32619c124995923f6088c90040558042076c042801300e20024006800703b20eac1bf83df064213b41df805507e602841c7817f108a569c18d80db074d0286006800707560c84a0d887f129e49b418d816d2b4e0e9c37a845e80ab076c0428071000e0034004838300aa1d82010c1db010a004c0388009001a001c0088021012e02bc08680bf05fe2e0c0f08399020e161435d817d070a0284b5a80d70c4618ac150852f07f21cf420340bf821a021406580bf179a027c0b3956332ed02fe05f85c4819704340ea8e5d234a23b405fc5f702fe0834ad39337145102be00681db010a004c0388009004202f40038011012e140c05782ff058a0c6419782cd145d02f6a3787110c4e0a949ca8a83251e1b0a057c085000e00340ed801300e200240088021012e0cbc281809b06320b3405780bf09d602f4016908a817f47841ae816d13cd02f627582dc815f0c6403888372c9a18b204dc5030589025e281803705ea1c64d49829d011e0094d1b96af328e0dbc1b484c1096200acbef94011d0e3a9cc108eb680570a7417a80370302535a010c01103b6021400980710012003400381d90706010ca1482f5053a01540128b7d074e172c015804f26de00843eb84bb030a5eb405e402180860a7417a8025071e00dc20f94d702ba00845e78144805702142874011801a001c1d591f90a0617dc8f184eb0c1a480a006c00703b60214006809b00e24af400980111e9a48148469743020609ec874934102d200ec040918709c646ac17b91cf142e05841ee4011810a076c04d8071002615ec01592bd001a001c2988011012e5ccc1978759015e5c8408540af8af614c47a48f2f1df23c942b785271372235204bc08503b601c400992bd000e025c02080af0ade170405f973102760cbc3ac80cb28c6467205fc695094a042c0e180be821741c41f39074815f472c8d390890dd6515c2938416812f1a547a48f391e5e3be42b785c10dd602ba008c503047e4aac04281db00e2004c34a92bd000e004425280970ade13b48e281c32105025e02092ab010a076c0388013257a001c74e8e99239642248c191e30a4e040c0b0838909aa025c05b40cb8ade15ec29886950f72163c491891b128a5eecd3c9aa9137102fe2359172815f149c19140118d2a3d2479c8ef91e4a1ee4008409b81363f3c05785a5235502be0ed808501363f3c0068f4d004e07a40039205001200ac08591fd0ade))) (q (ReplayFast.packedGroup 6 0x56e4435887124e622940fa848f06e60c449ff867f0116046401f983c81bf039c004801701d60aac03680fb0e3e145c2ec815901be461c2818505336e0b1cba38871114a07b40d3918281bf0aac03680fb0e3e66a4690833703ce002400b8071000e021435186952192037c01a952502120294186807d217d03ae31f800881cf002400b91810a0a012c8fc40df8bb205640389a272b7221c445281ed0336110c85f40af81be039c0588009015e005a073c0df00c6461400480170a0a012c90140df8012025c00b40b1836202c2031c0630a0602fa067c0f71e4902fe0d08008815f3c94017856b29a20b4c0cd819d10be3c24439971500f2054477c4097848600bc2b594d105a6066c0ce885f063621ccb8a807902a20e3a031c1df01ee0022025c1a70ad5005e0048071000e0214031804b227a005ca48913e802f00240678016809713dc00bc04b001201c40428063066e075400380b3002e0bd438c804d0103140c0f14017800e3c64059808100960024038808500c6001ca0b829d066e07540388085227e38bc89e8097226a1a540f8871f2272135419082db2276549400b856f308a0bc4a2c886b048a001448140a586de0dd423d8434809b00f414e804c802f0cdc0ea8e2f1e320a741b783750cfe11ec00b833500f62564b5a404b800e012c114850300b6078a025c00900e202140318007010202cc78c804b2279025e78c81ef227902060048071010a018c0038f19282e681a004c0a52556002200ac527071d002605780a505f6002400a8097010204ecaa084ed0d79025e05780a505f6002400a810500b6001c06f857b0bb201d4121831b2aea045c298838f0a4e055457d8adb02ea0b4420f4015800e002405780850026025c059804125560174252857b0a62016c08b82fb0102445483081030a4e2bec4cd82d1043244a40ba90b3002a0642057c00900b6001c05280bf2556017408b80af07ea039c2bd97430a622752073c085018e47f2057c0070012016c05280bf00ba045c9558041015e0414073857b0a622754293831d20e1039e00480a52556010404280c7063a4602057c695000e002405280bf010a004c07380eb0216043c17b808102ea02bc859410f800e44a2085d2ab222903ae02e800720c1039e02e92ab094a41840e1856f0a0a44ea05fc00900b659e40528009008202cc08280bf01ce176403a831b02de0c74a46824281cf02fc05280df05e656fc0ec40df810a031c0ec40bf801202cc082805b000e045c05f857b01b714c4a19838e817f002405980a5010a0764063803b05e65234b95813b071e12e418d40b3800e08a2057c1911116217cb1e40a5844a140c2368008812f001c7cd4075828612fa026c37506de11ec9ff833507862874b5a402b88f64ffc015404ba82e0a7401b804a801b6b2c8e94009800e0214004800d255604440268ee31f36505c0f88a1b1f8a3f2c7e784d5034e14ec34a957e809b002495581c51dc500360268009801a0214004807500ba018c04b871f1dc63e9c01a82ab25160ad428b806d007e086405299b70a0a0b1c1d48fca814b3e9c7e7882b07b258f42f7929d1fa624f4cc440a189aa2a2a04bc00d00ea017416a409382860674cfd989080fb05c4aab4075801200341ef833703aa001c0428035044a08a41bf96070bb20f3ccae8695083e056c3dc807506ae0efc149837b07560c6cade816f013e07340e39563086a0c845b04075ac0e0f3ccae841f0f72090c0ad839f023e185c3728691063605bc04f9563172901565bf819d33f50036006805525563b8c0038037053a505c03a804b8e3e4a2c02597f880eb4aac0e24055801a01361ef800701ce0892008c3cb0d15003600380090af6004400681170a623c6477c85272ccd00360038085001a581c28186d9003e01d4059998f0bb201348f3805123890136bad85d900a204548e6401f8a0601f2006c57b0a62001c6888401001a1c642818fc533fe0aac28b850500da66dc7e580ed05f214ec0cc8b74801b02140318f7b020217647d3857b1a2214c40038fcf00a200347dd8fd30e4212f400f82ab00da0dcc9ff867f0231007e7e78fa7023e3f34b2886e51a45004600483df000e08941c782290486581c29381550bb20f3c34a8051083e2a6c18d819d14de50bc441400d82aa1a5437387b32aba248c48f8945110e6624358822f016d002600380850222031c0ec8f472c0e140c8f0918123fa045403e91fa800f001c0ed8085003e01c400480110af61d640068027081e506c43c886d2bda01ccc88813b02c6009401e986909da1fac2d2803d1cba432c8ce809f020e50f4a0940458b4a0fca006c00d003e001c078400d83b6021400f8071000e0e44004800d0a0602f42d28007058900962d29074800f00340268719000e076c042801f00e2002417a949132b20da45be8025007a0cdc0ea80110af6011425d985b073205f45b1994733de13a43e98743051e120475b941c808b003400881db010a007c0388009009a0114a489959004e001c38c82f516fa01541b4809300e6104443540938af6058c5cb822123a5015690180df2411013600f8045004e0104012833703aa076c042807100120044003832107560dfca0d894910f20c6c436809f00e613b40b183bf2c42107a022c00d03b6021400f807100120bd400380450e320134a48995916fa) (q (ReplayFast.packedGroup 6 0x4e3c0b7818721aa45cc0ce8571119a002c12a8a6d239a1c6c4cb405f9e4a0b84a8d84dd034e1af202ac045004200340048007010a0154088805f00c647f4b8b956d10f222dc4488319010a141490280a90d3e0afc05f800f323e43a2031c08509ae044202fc0850222017c8fe91872e2e15aa02fc08502220c6437582b9098a1d2402f97fb00c619648c2802f029d018e04281110e920c6437582b900be5fec12f863904ee131430980ab0ca21a3434783810e365324197838a80bf252c4a8894f10da232caf9958f00ed01560108045001a00242ec805500be01847e782d50dd60c6404282a5065e09a41458fd30c261c6c34689bb194e18e4c8785ef0ade3f2a030c5a50041017e0788ee280ab0084022805f00aa3f3c8c393652415015615c80551f4e002c7e6405f8042011402f8fcf230e0d4c435812524e6481494b830680bf0c6437582b900aa3e9c02f893d11864a1ccc4834f0c263f4c13b871b15d21a3202fd273121616ec94b869d1f95015637583192e8e21cc435894f24e614f494b82570a063a02022c02106320024042804500e20f3c416805503b2031cb9d8687083d015601080090382107cc628060808b0024022822480970cbc20d837680430034004802100964a248ce8f2f29364e3c180816f0312459c86591a5142e0fc445d88952dc9012e010800d0012012c79791a503124e3a025c021001a00242ec8f2f23564e3c34a813b02de061c8658055233900860048007010a0084031811100be469402587590d3e026c04286270a0a19548d3919d034e055c16b808d2c9a21e486588b7017d012e0048063010a044402f91670a0a012c8d3406380123ec42bd8009001a02140318f2f0eb21a7c2d990c905ae432c12d919c80c70024093405f80120fca010c0091f62002402f400d80b60024003808500420034009857b223a0c64031811720c214c40818527065e2c12031c063000e0034004911d28ae21e445b80211f3602ac03a94f502de16d203ac007001a002488e945710f222dc4704063800e0034004911d28ae21e4442932d00423e6c042801300b644fc1299a7922526314b3d9061032242ca006c06309da022c006807529ea04ecaa086bc80eb0034040945710fa229408284e30116008402d800700ca46042ec807527de42fc8b981752512045c838853102aa4e72006c08128ae21fc4648063011613b408280af001a036c056973b2c2259ec843813b0972438a056c00700b6018c08284ed01160204a2b887f119202bc00680db022e0c640048085019602b406f80cf0406139483d40df807605dcb9582c7065e2b5459886eb30024f04d5e8b0881b70c640038085318a032c17e80cf0406140c8e240cfa1aa69b487440cba3fa69b48e4400d815e0204a2b887d114a21fc4a78879116e4cb408284e300c6022c27b84ed0082016c003857b0bb201d49f780cb022e14c400696112cf604ec82a95412b62149c872953321d900362bd85310bb241ec0aa9a990a4e56c40068b0c819763140fc91ce815f0204a2b887f129e21e445b932d020a138c27b84ed03f2461a040c08100c5022e2768063004213ba032c0850af6031a031c0070452041402d8009000e00841f982250632515c271887f0486232495a9679105a4f0420f973b318a00aa010c02100ca018a010c1050042018c0048027008213b404585a128ae21f4b7f84e3114a12dc0a385050a061c4431391e30d0617340d38979238a2afcc36408b80c6020600484ed0409018e0038229020a008402d800900e20fcc3b0812128ae138c43c824310da189c32a82cd2d1a107a010c0630042019602d80070101018e27680210196174c35e405f89ae46aa026c71b33550086004800700420c9418c82cd081d008600483f303b26b54a2b401782a24d240d38bb910e1002600b802100120f7c27583b6802f0084004808b1e960084026800929223d32004c04d0012005c0038041004e041434f94a506420f2443c887b10da22dc43484ed09ee56ec02f827700ca02bc0a38071010a1c7c2828063017e033c17a9498819f4814874813f2a81018e43a8062817f03bc5789536815f0e7c1e780bf0c4e1c4cc339a672b5260ac1b798630999019606581d880c748140719540809b0024031804d083a0382026c00900c6005c02680970e3e135c032841d3092461a032c009002e018cb73841d294a45cc3cf8878809b0024031841d2302005c03180092b4a56ea01fc1050bb21902015c1d9022e036a010c05b00c6002400b8007010a00dc0579417011600ac0ac80212de2482c0f8928b2ff200fc07d9519240900ae04580af282e001c04280212de2482c0f791fc80430cdc0f3829d05ea1c64026836f06ea00ac33f84ab0042019205fc2f5079d02be057857b0012005c190869f0b66432416b831b083e096c1c7802d2bda21ac4379273110e1972057c1d9015e600c04583ce815f0e7c0ec8037079a013c004808b079e005c003837f064202fc20f80af074e1e2c067813f02a20c6c230838e819f0e9c2f282f516fa033c0c58b8b0a121812067c037071e0404067831b2ffa05e41c98ae0819f0674aa18594817f002404583cf05ea0b5c0578b7d074e1e2c52040af85ea5352045c4d70011018e0048063015e02fc0678009002e001c04280e702b21764075871f055601b407d80df005e) (ReplayFast.packedGroup 6 0x4f3c03e40bfae8e04948e540a9808202a2059c1430c3224742ef40af8a8203b4cf640ad833a15c436840aba87e21f445293a7313902a613e886701f902965bf891d0765028e01a8109316e538cc2a40a1887224da04dc30b104628d2040c495312d01d60078846803f00048d6801f00571414003401f80ea00ac0008085003e001c02e811706ca07442698f4e803f4aacb0196c90102007c04bc503012747a4045c4eb2419020621192070356107c239831280fb04144e5402b805600048d6402b8056015600091fe80570004908802b00aa01f4003407faa2a55da03ec5d900020194955805d0db24624847805123a100ae000802b248e00ac03e83ce805700048ff802b00fb01d402e8531022e00048478057286501d602a806580023f42015c055044a0f7c082802b03b217640ec995d083e056c3dc821d13ee0c6a02ac05500024842031c13f020a009cccc859480ab0154003800121d6000428191e905b623aa027c0010bb224c400491e901f6013ca03405580aa001c000908f002e017a030d2f100ed015e2c081011e01015602a809f000e00040428057235a505c8f486890d3601848ff81732e2a55940cd947a80c30004050805f8a0a481a02bc05503ce001c0008085231246b4ae8886b24e6015c8ff85032e2a668c8f44057a3123acc03885d902b2015c906811f0c2e27c435b817123a1015e01a809f05561c7c9469525014601f418680a480ab0004022c00d1e9e009627691e8801b140c003400bb48204e2004c19d08aa228c2ca400786aa00060008007010a004c2d28024800f002c2bd8531000e0024042832f0002009418c972120c1002e0008007004a0c64022805500ae4a24005938f2936140c0b782c7256a02148949135051a445410c84690a0a206a005c04500ae4a2402a80250002003400380851e2e002c4c890b280af0114000800700ae4e3c0b7818721660a5489f4057800200340038f1880ab000405940458002009400385a51f350096003800100124472005c2470a0a03a2000c085004a01c402280010af64ad40634001801a002c02a8025008a015c02f85050001017e77c85032936420c180838d20e1015e022802500e2002c00680091e5e41d4a4d810106020c0c8b38065233a6aa40724045804a01c402a800b010a011402b857b00b2031cb9d805f29365b2416385050969017e0068055004a011402b857b00e20214063973b1e9a3ce40db83b680af011418c802500aa002c0068009000e021402f810100020184281949b058e015c8fe8d1b23c21bac026962b093a4802030c10100ae3d1a000c10106320094005800d0012001c0428001271e04ec02b807f23f100067a380011e91017e0228319004a0154005800d1df24234843850329361a54375998f21060b1cb1580a1093a42240269090808b009402a800b001a00240428f2f235641d4281938f234204ec02296c92196141404c87592eae469a022c00900aa0094005800d1e5e140c8d084d5271e04eca4d82c70d2a41d404291a50a626aa42ec954d0126469c8658175233a1a2c4918945065e1d64cc5804519390096042805500be0444030802502a201fc0a8882f0d79018602a800900c214148d34061810a017c0888009001641d40a881a7295a0e84450405f80160024003808500be0c64012810100ad00960058009004a3dea02fc00b001202147d890752bda00b4435886f24e6221c4238759081901560068009010a0fcc1ef8055079e017c038803300c207640639a8729ea107c0bb869f059606b2030c05f00aa0f3c005838f020200241f9800d07be1764136831b17ea107c56288a311422214939863680bf002c1c7810100120fcc18c800d07be001c042822502a2015c0ec805f073e13ac1df807f03ad017e0a883f300be20bc1df405f931a025a02bc57b0a4e14c4526802113a901561e883d300160e3c00483f3010a015c112805503b2016402a81d900120fcc005838f07a60f4402b82250d2a0c6400683df010a0f5cb9d832f059e107c24a84830359015600483f300160e3c1e983d100ae08940808319010a15ec2ec81550a4e09b40e085310636107c0ba956e8003149c0aa8101353200040808666808b17bc8d74021b3c20ccc1de83ad0231002e02a804500160084006805f0a0a4a240428061271e05bc0c485c480c34abc7a3405f8016011402a8021001a0024003850525120c64042805f271e05bc197881b03a227fa02fcf3903663d2202ac08500aa01840884055808a002c010800d00be018c16a8009008a008402a850501b9018e31385a51dc60a941278fbb036614147e5405f80420114042850300c23e9cd518b4b252901560ac85d9034e187ca3f805510fa22942a54055834e104c30f404580160214022807100aa076422480c680ab008400580452512107c24a83190bb2056cb62831b02de091cade94f5058e066ca8d8242808b00842d2822480170084006805500163d349c7813b02de061c0c490e9239e47f40ce85710bb2176a005c05500420c6400686eb00160114c62805f271e05bc0c490e330fe472202fd8c50dd60c643438f38808b002c02a8071008a008400680651e8e4e3c0c38503239206dc8f0400b808a01540108319001a002404285d90382002cc628f39271e05bc19790d5132606742b8825480170704375831900be)))) (q (q (ReplayFast.packedGroup 6 0x17347b2403f803e0084004800100c601940258495008e491c01f8f6a808f007c00380090042018c032804b092a00045c682cd00ee21c44528069008e17942ec92491ec213dc06e4047971a01dc43888a510e623c40fa986d020a066c0238f6080d3000406381f530da04140d38f6480c7001c2828065003e001c004802100c2055c24a82cd000201dc43888a500c616fc2e685e51eca493c27b93db2495018e0ab986d03ea066cb8a805680c300047a091cf283e21ac93997cd359d015608285cd034e5f34a8981f280430084004801f00ca0b340258157092a01542b4815700ee21c44528001076643aa02ac07710e2229400080de8043001c2828020809700048e840478f7210cc0ca40218012007c0008021008e0b345c6804b0002031c03b8871114a4e7c0d392068097000405f91da808f3fac02a8fe2804300840048085008e00d404f81732e2a128408d80d30b0e03cca6e94e500d5011e000804b0012007c0008065059a2e440238077020221c484090ab114a2fe2010c009003e000401085d90af603ec7e882cd171a5d1c43888a503ea12548e840559f8612647f3402181f60024003801f000202140108109009e3f8c07191db171a125403b8871114a07d428280c6809f05cca9b84a12aae257a010c009000200840cc856d01b6429a025c5cd240d011e0008b9100c201dc0d388712156472c4528ac48043001c004801f004214142e683371466026c8e54021800e14140048007003e000404284270032069c85591cb1fce493424a988725de13e200cc337141617d45368bb680130084d3d80090032012c0008069000e007c02380550bb2013c03f80631e9d01fe2ec8001221e3c44a3281052a8244444eb85ef2211013e2ec80011fd63e54772819d020a550405980c913ad011e004804b0042006400f8001006a522403f85d90002007c00c804b000e00240108035291201fc02380cb009e43aa065c0011fd63e547eb819d11b6282c05980c99fce17bc7f6407f9fc6038c88188eb243d011e0048021006a522400c804b000201a400f819b00fe011c027910f21ee0b9c1cd4047806a52240008feb1f2a3f5c2b8804728c501fe7f180e30736487a034c069028605647ca4069b4223f8a004c0690096008400c8007003e0004042807f2cde5e3400485d91fc6440c0ce811d0aba032450340098002032c00490ea8197039c072407f80d2012c0108019000e007c00081090196032403f90eb033a281c2ae8009833a04ec07d8009091e10ec22696c53076280a004ca0b140a17bc24e8fed22220024924407f800e00840348109019604ec07d804b0032007c19b8001010a26040e7847d00fe17648ff40dd809a490a03fc19b00fe0c545288a4b093a0372065c04b0032001c00f80010196039c88185d901c9039e0ce811d13c2050c7f140e5a21e440c7ca815928ca27bc2f791108197012c00c8007003e0cdc00080851302073c23e80cb0bb23f8c881813f062a279a065c31513ce294452580cb0bde12741428fec80d3000402580cf010a074400f8337010a0cbc18a89fe8097012c01081712571012e010801f00d261f40254069800e1414042801f066e01a4b379ae5066600840b8801930120c5400089ff13ce069c0ee923f1fce00fc7b240698042042404f8171072a00d4c1c801901ca353caab93fb078e138403440e58042007cc1b804b866e021418a804a81c30154000920711b647a2010c001211e000400c810101c2006400f8337010a00840008531011a0c5452640e3a48e0b9c7f140e18a6202344ea40dd8bde140c91340db8a6202344f640c78b9a176491f408d8a4e47fa00cc08d0032063495c4019800e141400c808d031a4e3c08b800100ae02140e880cf139500660038505000e0d24046818d003e0cdc04280c70eee1524c3d8133087200648ee40c7803e00040468007031a4e3c02b8349022e0cdc042832f00020c54581849d242902360038085011a031c28281d10002062c7e8811d21d5032e7f5813f221d031e046818b000e007c19b80852a6e5c541a480c7087a4c0423a8586818f001c282801f066e0214046832f0316555c00383492e2a0abc25098090b0e106c18480f5333a031c06581e5062a2cf2065cc5d0ab63182063c337010a0cbc18a8af6811b000484780012422000406380cb020202342478007003e036c06e876510e621bc438885f110e22940f5967d033a0392063c08d000e007c19b800102f20d243bb81f733e214140638101211d031e3bb81790af6102404298e30a9204d409983f7087210f421b84d107c6306c20d8afd15c62bfc5808755034a169a046c0012422000406380e1211e007c24e80070002040406580e300ca0b9c9a4802d10e621ac437885f24e6221c072819d12ba542404684ff0a420d0432d40e5805a0b9c00091110f9e64ec29080b5001e55a2071c00101c6005c90340e38002032c0808f9504023f9a070c001211e031c00f80010202032c06e934910e2229406fc1eb033a43aa06ec001019604047ca819d03d62284939829a81b7032c06781eb1146228443687651f2a494c7f340cf833a069c88440cb82a204f47ca40c7800e007c000908f018e12741a48fed002e141492740c7803e040419b808513a60084bf5408182b6176408085270101026e24a8337013501f602d8337140a) (q (ReplayFast.packedGroup 6 0x5467b4029883e12540ad819906b2149c080853115b628cc5b94009845200fc20f815b06b612542ec81f511460f7c1c7835508ce00a4293800880830eacc42831a807f107c11484950bb2000c01f8035044a526c286938f0bfe08f4543403f86aa08a4001822507be107c9f788a3116e13dcb2e841f08ce014c1cf94ed2522090c10b94f50602189c06140098d3e0c5c004400380e2000c0cc803f064a41d401685d9269216dcb11886f064e15c44438441219500fe20f82e30006112c03b8871114a142c09585d9158a2ea4130400387e6107c22582e300ee21cc42f850b007e0124171835500064a443dd821717fd00fe285841f08960b8c03b887310be21ac01f83431e861354001835f308a0b641f7955907c100fe01f84ed0a16097201fc02700e621c445293ef045100e618b86eb128a232442f9287069e4a44309866a805710b41214025800a5162010da430721007ea5b8242801b142c1df4009910a22dcab080b480070c5cbaa800314ed001e3759a7931026362000c001001a00047a780250042001c0048001010a502c01c801f005646248d6868906a621ac93980890336514c87599d900bd007e010803500120434003940b003e00048ff85f702fe019c048403980120084a05800100a900ae0048021257a0192010c00100423d3c2bd853100020214015908f011a00e2015c57b000e007c0048001066e141428181d50352024a012c0011e9e002400f8007000202f404b4021800247fc00380090bee007c00085030c1a024a00fc0090002021400f9211257a423c010802523fe14c4046802b00730cbc3ac8a4c80570d5495e908f1e9e040c955823f231247443dc8161071202dc443891f005616449038571042643aa012c001003e00241aa92bd211e48440108f4f020602140c197312312009405491ac804b141423f4021800200249f98033352247fc3c1822a803f002400080390f620194012802124223d3c8ff803f235a507c43888bd0082423c21292072b56007c8754041a83e21c445e886f10d20b9c013800102be0234043859109fe103c19f9362807f01940108001007200947a78027008247fc1aa800909ee656490692150fbe1c7c25d93d1240e4bf42db894909d2423c875876704e1008603280012422015c000802123d2002401c835509d6483438f97bf011e0aacca2806e8043009400091ff24220d5403280390f620024a05908f008a46b401f82e70a2e16fc010404586aa502c847808d242247fc023941732b21b8c8c482b324290096000804b0089003600680248097001c032803900120004281921123d201848d6804f02fe019c01a8505009602bc90692070df62d3a027c001001217dc847804f0eca570c0b6886b0ee214d493980a7067a55da030c0070a0600048f480b10002022a025c5f70095011e9e8804680974b4c033883d0e4900e6003803900ca07a400085030096015e14291ac809f0b9c00080850a0a132a025c71f0002024a01fc1e9000246b417391ff0dc60024847808d0b6e10a490392150e36483427b821f1e9d00e601c8517000d00e600480010b7e003401c86e306aa17dc2f885fb00ca47fc0f49207242a47a43d9853b01aa16dc55391d1211e4c1c2a384ed02fa028c7a74039801a0024000803f00720d542fb8065009600242fb800123fe4844903921523d21ecc26a804f14e600040048055a3d25144045404fa3fe14c4847815f011a43bcaa686a71a59012e8d691ff242265b490a4047a816505c7e8908f23fe48449038457231100fe2f88354807317ec1aa402b8a4e11e2010c15f0a4e68fca21401f829a15c4143985c803b6abc49089648033043401e817d020e0e645cc986901ae1d0c00e8d4f0ee201ec25698a73569002600091410056002400385030002033c87591e9240e55dcbac8550802f0bfccb440098002011400b96c9000201140048017800e140c28280e0801300240008085002e102400c809f02e65c5401a955706aa1414027858730120f0407980d329be1dec11d8a7e8033000400385030a0a01940ab908f0002021408092070d12546200bc0090002021400b809f02e654dcb8a80352aae007c28284a130120f0407980d30ef600648e8401f82e660e4a7f9557006a5c54a9b809f07f6107cd0097fd315a0e542dc852b27f660243a880d30986006621f99b4802f0004003850500ca481c0008017211d0026000801f0012008400c8039007e012c24a804700ae176402a910f062a233202bc49500023d848819247149204140a081eb0f4a228a023c01f000e00240108019007200fc0258001271e140c09d80470bb20154056910e80ab1764052800121d5011e24a800122062924055921e8073001c2828021007e00e40b78083010a03a201fc001211e0004908803f003e0064000808123fd0066004801f066e000400c804b092a021419790eb0eb20b9200cc0070a0a00640108009000e007c19b8001010a24d402b8117007e1254023815321560154780404782ee2b6426793c50bea11bc3148adf15ba5e442aa8ae0807f000400491d08033001c282801f000e002401096c9271e06240258495066e000404281d1019e281400c8a330b9a272c08090aa8043019400f8007001200840308157059a01dc43888a50a0a007c24a8065007e0214010800900020744067986d00fa) (ReplayFast.packedGroup 6 0xc61bf8383113207642968031079e0bfc02280d080ef01f407c83f3048600dc024835506fe01cc166831700ee21cc44c81d903161184018831b079e04fc17f84a7065a2cf203bc07d01f20fcc1aa837f062e1a7c166803700920e0c464885f057e085c5ff8023019a0c6c062809d027e62cc00f8017079d01ce20f815700fa03e41f982e306aa015406d951d2bc10016114807d01f20fcc0108243006e0d54001852102a200b403980c3000a107c24a82e307ca01e4378887310de0e7c42f88870c4e0a9434f80b9057d0016351852105fe01f407c83f3018600b40a88037059a1a7c03c887310de232442f8887007e0afc13b800f042e0012039c02d0452054403e80f907e60084121803706aa000c29083cf05ce1d94439886f10be221c01c9291070e624a018c2e706fe583403b831b02ae118420f402b80fa5c54ac0819b276a0eaa010c227045203241f980dd071e008411281510111008606e838f004203241f9803100560f7c591805480570d54a7688b911560b24113827d0056566c37180d7104e184c1d38073079d037606e92af00a9037606483f30042089c0018229044a037418d813f01110376164852100fa5ae41d5845103b254dc1f781c90a520d5206dc3ef2a6e1162010c0cb01b60e3c06e8021255e0762010c41f00420c6c114865f019e0eaa010c0dd01b60e3c0b7841f04520d549c783df29da0c5c94e88c30041037620f8227045208940ab808881b708a400185210202107c1c48153016e222c42f94ed06a903662e387ad033e092a06bc6f506a9035620482cd06361164c5a814b058221aa069c50b00f9033e286807c80a7014cb2e40cb87e60326d31807c818f698c1f9403f86aa0f3c061834f06961bc401f839e81870c5c1aa403f8c4e127424a83a70b12107a00fc337003d000e00180c2803f0d5441698d9003e00fa061c3df00fa13b42859a608003000434240c180022a7a05fc0012c9502ee0008dde816b000481240b380023772057c0011bb502b60008ff8815700047ff40a980023fc2053c0011ddd0296000901481470004774409b80023dba04cc0011fdd025e00090268127000481d4091800240e2047c0011dd902360008ef081170004773408180023bca02dc001206901060009016802b00046ec400785c617342a1400380fa03e400183f2800b5acc05d400380fa03e40218229000a000c1aa836d074d001600182cd00aa01f407c80430fee001400383cf04520d544168b55062e0ac445188c51296125424d8491069e107cc3a85eb002a0eac32897fb04be0104121802f314649ecb70404187a20f4c03e80f9008608a402d8227306e0a241c788af02a25bd40d188d8800f0154002800300fa03e402187cb121e5ff42cc841f08a616fc114807d01f2010c00382cd092a150c1b08317006e0b3403e804916aa0ac445188c51681001e1668465000e01e443888a5158a06e4a5b8360800b000c02a80052b3a01f407c80430452000c00282cd00aa0d5418d83ab0082067c20f942326b20e3a002c2cd00fa03e40218049079e08a41aa831b105a583418b813f31ae21cc43796d90112107c4a2885f110e09dc01b9287120e00fc3098005042e0e640118081071d022612194b706a9001e003840a8007000c11240878dea0ce2019c2cd0d3e08a41d588990ade21cc43588dd10be6a3a001c003006601f407c804304520fcc1218355010e01549c792af2abe04ec0c6838f0636107c1c484950861021e163949a800701f407c83f3008608a401983550006107c02a955f0a1a0102001c0012e76000a042c6d30f59020e2ec81010062149c12c4081820254e203fc0010af6000a03ec001072d01ee03c853b0b8215bc435887112125f0c45e97490b621a5c34c946b0cfa163c23b85232bb501d61ef83ab071e223c18d40738f9a0c0c362406f8a8e03b42a097bd07621ce43cc8cfd0ac6159458b40618af6017c0308111339a1414a4d938f2d920634ba881d1157e206c5df40618af6004a02fc05f00ae1b8c030851680d700048044069800240ca032c0012059018e000903680c3000437a85f52075017e28380598002407202bc04f0a0e01560008002809f0004818404b83b6004a023c05900250116311865480535b041ce83db06e9008613e80d8803f0e6420f40158e4e0302001c39734c6000c0ec400985c65a32001c3f30042000c00482290bb2007c01481750a1a17fc2988015071e05545bb4029804200a40048229079e0e3c1aa8225005a0b9c3b2887310de217c44380752521007e0048229002a0e3c18d809928ba0112004c229005200240248003079e0d5434a82cf062e007c18d96b917fe0eac10b856f28b21354006401f86aa00d40a1801f34f6089200fc2cf003e0e6401fc077007221ca014c3f3007e08a40148003008e65041124047802a14c42ec811706b62c343b086070f9a1c3c50f8b0f008e2bec1818224808f0d1c1a2833b16162bb41328b04807f00a4114803f0ade011628683aa807f1764b11838e8053000c1148009251208941aa8159003e0e6412d8c47073e0c6c3788317059a226c44c82b1074e21ac24787cd05820fbc769401f82b2007a004da4307bd001ea5b81bc80070fcc20f800304520f3c003835480070fcc001841f0452176424a803f001200a4a4d80330a1a4e3c11e85ff0a62))) (q (ReplayFast.packedGroup 6 0x2a92000c00500d60034000809b00b202440ac8027000a001c00f800d00b2004c048800909aa000404d8627054a1d6412782cd004a025a006c07d000a001c00f801301221c4400484d50002026c19b8a1b0a2e02c4a2880c10a0a013c300802f00d2210ca588096801300240324005800a003401f805900fa016c0588012800b00340038005255e026a002c03f00b600340028013066e001c03e806700d60244021805f0652024a006c04f000b018c00280410135001603e800500220034031869b0042001ca05806509aa17042b797c30a02246c49589652e9208c404b400d80c60034035802b0022018c34d807d282e019414e800709d6006c02d9997012e07c4c468068801b01ac052802f02b20bb403c8873128a21ac004806509aa003404898f5331200a4034400d814a00bc176815900f221cc4a2800c80230044031801700560064003803505b601ac0868021017602bc059801500b20294032856f0b82007404b817d00660534056809f287a00b41ca84e128b500ce26a802f0532123403d402d800e05f40868035013e514ccdf943d072a06d4254945a8033001ca05806a802f0044035857b002e00ac00c8006802f018c01081ff012d004600b974710e621ac4a2894f10be016403194650d360044328802900d25f0c04894ed03f10046031869b2e8e21cc4a2800700b61becbf4989b017e025c01e839900720242003c033000e0044027401785b60b3405a4011800e00dc04c809100d217042b78011002d008e03e853b0075005eb0b809a8013140c03e40078012001c035807d0bee140cbdf80228013001c03e806b0bee0024031860d003d002604c8007006601a4004809b00d6007c04880590dd600b403e85f728de024c00b87e712961d649fb400980fa00040048062808701f42fa93da800f010c01980990026018c0348007003f00fc02d400780fa1c44000809b02a202c40808059000e007c04b80ad0fae0d2450f8093014a59f4977829880870264019806900fa00fc02d8101002602c402c8041013605440169687000e007c4388097015a22941a4967d0125010603e800980120242009c01300fa13b401d403f80fa13ac01dc50300c9008e011805a806f013c29380988043008403440338a0a01f2015c02b006313b4009402b80ca15ec2818054802300040088062804b15bc34f8025296100a6049804d019d009ea5b80a4804713ac03240218a0a033a00fc19f0109005e173886d265a01e4b0d813b2b69004e1ef8507011d003e00b8042801b024405f97b900b50006048800f002653c4b03805d25560034000850502d2140c00f8097014a02b4d188068803f022c27680a88003004cb03808f003e004c007871900ba4aac17d800d0052581c00080a500d6025c07f82d1022e2be200fc00f0026017404c400d801e004c02e80990026581c047800f002608d4b018ba7015a013c03580d90019005e07c807c8027004ca4d808f00b2004c0078017257a4a24123806b012e02b4c42800c802f0cbc95a80590026526c04c8759014a0b2413e810317a60fa457b401380b2004c002800e8027004c95e832f06020c0c18b800102c9004e035800f002655d402c801700ae0c0c282801f23962644055401f80b20c0c0569885012d004e007850500260c041818a15002e064c02c938f0042025c24a801e8043235c9e2925b19f601b409c836307fa028200fc00114c1005e007801300e2005c388860d0bea018200bc57b00e2011a009c301001e004c051850309da0102009c303012e01641978303001e004c13b827f04fa02043888503062e029c12088d70a0a02342a3853b149d004e3fd832f06020c0c50c857f14961254035400f80fe003a008c00900fe0024007c0710096000a006c50500d1002e043809280130024002c503000a023a004c00b0012015c03e938f0a06061c0b7805d00ca025c056805909aa63a2005c07d0a0a002402b807d271e04ec281869500160194034809900d657ecd48891b314202b2005c00900ae4e3ca4d800b014a0bccb9985d90132016404b86eb0021002e04c85d9010601440568175012d002603e938f0a0601c42bd818902ee004c282806500d2026414880ac800b13b4032400380aa00841218005044a00ec1aa82292e764aac1f9800306020f3c416841f31ae557c18d4003845200141128021048600ec00185212b7e5caca4d80cf00e9001603e800d045200240a8800507be009c1aa80030a4201f4c81887310de217c44393b32f8e0254007831b0016076422883ab0396672c09c400b800a0f7c013822900120544c81886f01fe000c2908887276602dcbe3831b001e025443888a510e6217c1aa8017083e604c1f7800a802f05e4ce58136801300141ef800926ea01f4006c0d300460efa004c07d001a0e3c1148021048600141ef8009083e007c00b807d00470c7c16683f2803f00f41bf807d02b204fc0ec831b00a6118200bc0cb10e6232401082430012107c114801713ca062c02a4017807a0bfc00f83ce801301f4063822902ae00141ef802706aa01f4004887310e2217c45280c301aa0d7c01583ef03b2556401940058042090c0018229000a0e3c03b83bd07760eb4039807d01f20fcc01b804906aa0b3434f8317006221cc464885f057e085c5ff8023019a0c6c062813f003e0f3c01f8277002d) (q (ReplayFast.packedGroup 1 0x162858001804201f4002801f001a01640098091000202f4a37800b0149000603e8005003e008c2d1800d01221c4400484db0002015c02f804300de) (ReplayFast.packedGroup 0 0x200141df8003001e00c2000c5070001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40799 : (runProg 6 (evenMask 217) (s40799,get4 s40799 0) p40799).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h34 h36 h38 h44 h72 h85 h98 h103 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s40799 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3269,Z7065,(R u1 Z3 1)⟩,⟨Z813,(R (R Z4771 u8 8) u72 72),(R (R Z7758 u34 34) u98 98),Z813⟩,⟨(R Z1495 u85 85),Z5352,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2484 u108 108),(R (R Z6196 u34 34) u98 98),(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3390,(R Z7246 u119 119),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1003,(R (R Z4848 u8 8) u72 72),Z1003,Z1003⟩,⟨(R u91 Z1590 91),Z5496,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2682,(R (R Z6533 u34 34) u98 98),Z2682,Z2682⟩⟩,⟨⟨(R u44 Z578 44),Z3642,Z7384,(R u44 Z578 44)⟩,⟨Z1140,Z4965,Z1140,Z1140⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z5729,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨Z2875,(R Z6762 u119 119),Z2875,Z2875⟩⟩,⟨⟨Z711,Z3882,(R (R Z7525 u34 34) u98 98),Z711⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5164,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2339,Z5986,Z2339,Z2339⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6913,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3288,Z7110,(R u65 Z31 65)⟩,⟨(R u65 Z866 65),(R (R Z4792 u8 8) u72 72),Z7791,(R u65 Z866 65)⟩,⟨Z1512,Z5388,Z1512,Z1512⟩,⟨Z2571,Z6282,Z2571,Z2571⟩⟩,⟨⟨(R u65 Z441 65),Z3469,Z7278,(R u65 Z441 65)⟩,⟨Z1029,(R (R Z4875 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1628,Z5556,Z1628,Z1628⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z6553 u34 34) u98 98),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z618,Z3746,Z7426,Z618⟩,⟨(R u21 Z1164 21),Z5065,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2117,Z5799,Z2117,Z2117⟩,⟨Z2905,Z6794,Z2905,Z2905⟩⟩,⟨⟨Z729,Z4147,(R (R Z7643 u34 34) u98 98),Z729⟩,⟨Z1356,Z5191,Z1356,Z1356⟩,⟨(R (R Z2380 u102 102) u109 109),Z6030,(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨(R u57 Z3106 57),(R Z6944 u119 119),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3307,Z7144,(R u1 Z89 1)⟩,⟨Z922,(R (R Z4810 u8 8) u72 72),Z7836,Z922⟩,⟨Z1533,Z5416,Z1533,Z1533⟩,⟨Z2619,(R (R Z6361 u34 34) u98 98),Z2619,Z2619⟩⟩,⟨⟨Z489,Z3543,Z7311,Z489⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4894 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1649,Z5594,Z1649,Z1649⟩,⟨Z2797,Z6618,Z2797,Z2797⟩⟩,⟨⟨Z674,Z3813,(R (R (R Z7451 u34 34) u98 98) u119 119),Z674⟩,⟨Z1210,Z5090,Z1210,Z1210⟩,⟨(R Z2217 u108 108),Z5839,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2937 121),(R Z6837 u119 119),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z758,Z4595,(R Z7680 u119 119),Z758⟩,⟨(R u91 Z1390 91),Z5281,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2436 44),Z6080,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3186,Z6988,Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z175,Z3331,(R (R Z7192 u34 34) u98 98),Z175⟩,⟨(R u27 Z954 27),(R (R Z4827 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1552,Z5461,Z1552,Z1552⟩,⟨(R u36 Z2655 36),Z6462,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u27 Z515 27),Z3579,(R (R Z7354 u34 34) u98 98),(R u27 Z515 27)⟩,⟨Z1108,Z4918,Z1108,Z1108⟩,⟨Z1811,Z5674,Z1811,Z1811⟩,⟨(R Z2831 u39 39),(R Z6710 u119 119),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z690,Z3854,Z7479,Z690⟩,⟨Z1236,Z5113,Z1236,Z1236⟩,⟨(R u44 Z2236 44),Z5863,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2953 57),(R Z6872 u119 119),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z783,(R (R Z4751 u8 8) u72 72),(R (R Z7735 u34 34) u98 98),Z783⟩,⟨(R u91 Z1424 91),Z5322,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2452 44),Z6134,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3209,Z7023,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3273,(R (R Z7072 u34 34) u98 98),(R u1 Z9 1)⟩,⟨Z822,(R (R Z4776 u8 8) u72 72),(R (R Z7762 u34 34) u98 98),Z822⟩,⟨Z1500,Z5360,Z1500,Z1500⟩,⟨(R u57 Z2490 57),(R Z6226 u119 119),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3417,(R (R Z7252 u34 34) u98 98),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1013,(R (R Z4853 u8 8) u72 72),Z1013,Z1013⟩,⟨(R u91 Z1597 91),Z5505,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2694 u100 100),(R (R Z6537 u34 34) u98 98),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z593,Z3663,(R Z7390 u119 119),Z593⟩,⟨(R Z1144 u85 85),Z4975,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u103 (R u101 Z1995 101) 103),Z5737,(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,⟨Z2879,(R (R Z6769 u34 34) u98 98),Z2879,Z2879⟩⟩,⟨⟨Z715,Z3887,(R (R (R Z7529 u34 34) u98 98) u119 119),Z715⟩,⟨Z1324,Z5174,Z1324,Z1324⟩,⟨Z2348,Z5994,Z2348,Z2348⟩,⟨Z3052,Z6921,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3294,Z7119,(R u1 Z37 1)⟩,⟨Z894,(R (R Z4796 u8 8) u72 72),Z7803,Z894⟩,⟨Z1516,Z5400,Z1516,Z1516⟩,⟨Z2582,(R (R Z6309 u34 34) u98 98),Z2582,Z2582⟩⟩,⟨⟨Z455,Z3489,Z7282,Z455⟩,⟨Z1033,(R (R Z4882 u8 8) u72 72),Z1033,Z1033⟩,⟨Z1632,Z5572,Z1632,Z1632⟩,⟨Z2762,(R (R Z6558 u34 34) u98 98),Z2762,Z2762⟩⟩,⟨⟨(R Z640 u5 5),Z3752,(R (R Z7434 u34 34) u98 98),(R Z640 u5 5)⟩,⟨Z1182,Z5074,Z1182,Z1182⟩,⟨(R u44 Z2133 44),Z5809,(R u44 Z2133 44),(R u44 Z2133 44)⟩,⟨(R Z2909 u119 119),Z6801,(R Z2909 u119 119),(R Z2909 u119 119)⟩⟩,⟨⟨Z735,Z4227,(R (R Z7648 u34 34) u98 98),Z735⟩,⟨(R u27 Z1377 27),Z5199,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2389,Z6044,Z2389,Z2389⟩,⟨(R u121 Z3132 121),Z6950,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3311,Z7158,(R u65 Z115 65)⟩,⟨Z927,(R (R Z4814 u8 8) u72 72),(R Z7842 u119 119),Z927⟩,⟨Z1538,Z5425,Z1538,Z1538⟩,⟨(R Z2642 u119 119),Z6366,(R Z2642 u119 119),(R Z2642 u119 119)⟩⟩,⟨⟨Z498,Z3550,Z7332,Z498⟩,⟨(R u21 Z1096 21),(R (R Z4898 u8 8) u72 72),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1653,Z5606,Z1653,Z1653⟩,⟨(R (R Z2803 u102 102) u117 117),Z6656,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩⟩,⟨⟨Z678,Z3818,Z7456,Z678⟩,⟨Z1219,Z5095,Z1219,Z1219⟩,⟨Z2222,Z5848,Z2222,Z2222⟩,⟨(R u121 Z2941 121),(R (R Z6843 u34 34) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z764,Z4719,(R (R Z7691 u34 34) u98 98),Z764⟩,⟨Z1394,Z5294,Z1394,Z1394⟩,⟨(R u44 Z2440 44),Z6090,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3196,(R (R Z6995 u34 34) u98 98),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3353,Z7198,(R (R Z190 u72 72) u100 100)⟩,⟨(R u91 Z971 91),(R (R Z4834 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u27 Z1559 27),Z5477,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u36 Z2659 36),Z6482,(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨(R u91 Z544 91),Z3595,(R (R Z7359 u34 34) u98 98),(R u91 Z544 91)⟩,⟨Z1112,Z4939,Z1112,Z1112⟩,⟨(R u36 Z1825 36),Z5678,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2862,Z6734,Z2862,Z2862⟩⟩,⟨⟨Z699,Z3861,Z7503,Z699⟩,⟨Z1245,Z5129,Z1245,Z1245⟩,⟨(R u44 (R u36 Z2241 36) 44),Z5870,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u121 Z2974 121),Z6880,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z796,(R (R Z4755 u8 8) u72 72),(R (R (R Z7739 u34 34) u98 98) u119 119),Z796⟩,⟨(R u91 Z1428 91),Z5329,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2463,Z6158,Z2463,Z2463⟩,⟨Z3233,Z7030,Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3277,(R Z7080 u119 119),(R u1 Z16 1)⟩,⟨(R Z827 u72 72),(R (R Z4781 u8 8) u72 72),(R (R (R Z7766 u34 34) u98 98) u119 119),(R Z827 u72 72)⟩,⟨Z1504,Z5370,Z1504,Z1504⟩,⟨(R (R Z2537 u97 97) u117 117),Z6250,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩⟩,⟨⟨Z343,Z3443,(R (R Z7256 u34 34) u98 98),Z343⟩,⟨Z1018,(R (R Z4857 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1614,Z5535,Z1614,Z1614⟩,⟨(R Z2698 u100 100),(R (R Z6545 u34 34) u98 98),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z605,Z3689,(R Z7397 u119 119),Z605⟩,⟨Z1148,Z5029,Z1148,Z1148⟩,⟨Z2011,Z5750,Z2011,Z2011⟩,⟨Z2897,(R Z6777 u119 119),Z2897,Z2897⟩⟩,⟨⟨Z719,(R (R Z3983 u8 8) u72 72),(R Z7544 u119 119),Z719⟩,⟨Z1331,Z5178,Z1331,Z1331⟩,⟨(R Z2354 u38 38),Z6011,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3093,Z6927,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3299,(R (R Z7131 u34 34) u98 98),(R u1 Z43 1)⟩,⟨Z904,(R (R Z4800 u8 8) u72 72),Z7808,Z904⟩,⟨Z1521,Z5405,Z1521,Z1521⟩,⟨(R Z2590 u98 98),Z6318,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨Z478,Z3510,Z7296,Z478⟩,⟨Z1037,(R (R Z4886 u8 8) u72 72),Z1037,Z1037⟩,⟨Z1640,Z5580,Z1640,Z1640⟩,⟨(R Z2774 u38 38),(R (R (R Z6563 u34 34) u98 98) u119 119),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z665 u69 69),Z3763,Z7440,(R Z665 u69 69)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5079,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R Z2165 u98 98) u108 108),Z5814,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2929 57),Z6821,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z742,Z4307,Z7652,Z742⟩,⟨(R u91 Z1381 91),Z5208,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2403 u39 39),Z6058,(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨Z3158,(R (R Z6972 u34 34) u98 98),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3315,Z7169,(R u65 Z125 65)⟩,⟨Z931,(R (R Z4819 u8 8) u72 72),(R Z7851 u119 119),Z931⟩,⟨Z1544,Z5436,Z1544,Z1544⟩,⟨Z2647,Z6386,Z2647,Z2647⟩⟩,⟨⟨Z504,Z3566,Z7338,Z504⟩,⟨(R u21 Z1100 21),(R (R Z4902 u8 8) u72 72),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1657,Z5636,Z1657,Z1657⟩,⟨Z2811,Z6676,Z2811,Z2811⟩⟩,⟨⟨Z682,Z3825,Z7464,Z682⟩,⟨(R Z1225 u8 8),Z5100,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2227 44),Z5853,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2945 121),(R (R Z6847 u34 34) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z772,(R (R Z4737 u8 8) u72 72),(R (R (R Z7695 u34 34) u98 98) u119 119),Z772⟩,⟨(R u27 Z1398 27),Z5312,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2444,Z6102,Z2444,Z2444⟩,⟨Z3201,(R (R (R Z6999 u34 34) u98 98) u119 119),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z247,Z3376,(R (R Z7205 u34 34) u98 98),Z247⟩,⟨(R u91 Z980 91),(R (R Z4838 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u27 Z1566 27),Z5481,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u36 Z2663 36),(R (R Z6495 u34 34) u98 98),(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R u91 Z554 91),Z3603,Z7364,(R u91 Z554 91)⟩,⟨Z1132,Z4947,Z1132,Z1132⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5700,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2866,Z6743,Z2866,Z2866⟩⟩,⟨⟨Z703,Z3868,Z7509,Z703⟩,⟨(R Z1251 u72 72),Z5136,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u37 Z2285 37),Z5954,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2978 121),Z6892,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4762 u8 8) u72 72),(R (R Z7744 u34 34) u98 98),(R Z801 u8 8)⟩,⟨(R u21 Z1455 21),Z5338,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2470,Z6176,Z2470,Z2470⟩,⟨Z3260,Z7044,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3281,Z7090,(R u65 Z21 65)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z4785 u8 8) u72 72),(R Z7774 u119 119),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1508,Z5383,Z1508,Z1508⟩,⟨Z2559,Z6264,Z2559,Z2559⟩⟩,⟨⟨(R u1 Z411 1),Z3449,Z7266,(R u1 Z411 1)⟩,⟨Z1025,(R (R Z4870 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1622,Z5540,Z1622,Z1622⟩,⟨(R u37 Z2708 37),(R (R Z6549 u34 34) u98 98),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z614 u108 108),Z3696,Z7405,(R Z614 u108 108)⟩,⟨Z1158,Z5058,Z1158,Z1158⟩,⟨(R u121 Z2093 121),Z5792,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2901,(R (R Z6783 u34 34) u98 98),Z2901,Z2901⟩⟩,⟨⟨Z723,Z4067,(R Z7559 u119 119),Z723⟩,⟨Z1350,Z5187,Z1350,Z1350⟩,⟨(R (R Z2376 u102 102) u109 109),Z6016,(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨(R Z3101 u108 108),Z6935,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3303,(R (R (R Z7135 u34 34) u98 98) u119 119),(R u65 Z66 65)⟩,⟨Z913,(R (R Z4805 u8 8) u72 72),(R Z7815 u119 119),Z913⟩,⟨Z1528,Z5411,Z1528,Z1528⟩,⟨Z2594,Z6340,Z2594,Z2594⟩⟩,⟨⟨Z483,Z3521,Z7303,Z483⟩,⟨Z1041,(R (R Z4890 u8 8) u72 72),Z1041,Z1041⟩,⟨Z1644,Z5584,Z1644,Z1644⟩,⟨(R Z2779 u38 38),Z6578,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z3789,(R (R Z7447 u34 34) u98 98),(R (R Z670 u69 69) u109 109)⟩,⟨Z1202,Z5085,Z1202,Z1202⟩,⟨Z2170,Z5820,Z2170,Z2170⟩,⟨(R u121 Z2933 121),(R (R Z6829 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z753,Z4387,Z7673,Z753⟩,⟨(R u91 Z1385 91),Z5224,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u103 Z2417 103),(R (R Z6063 u34 34) u98 98),(R u103 Z2417 103),(R u103 Z2417 103)⟩,⟨Z3178,Z6979,Z3178,Z3178⟩⟩⟩,⟨⟨⟨Z139,Z3321,Z7182,Z139⟩,⟨Z935,(R (R Z4823 u8 8) u72 72),Z935,Z935⟩,⟨Z1548,Z5451,Z1548,Z1548⟩,⟨Z2651,Z6450,Z2651,Z2651⟩⟩,⟨⟨Z509,Z3572,Z7347,Z509⟩,⟨(R u21 Z1104 21),Z4910,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5656,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2824,Z6698,Z2824,Z2824⟩⟩,⟨⟨Z686,Z3830,Z7475,Z686⟩,⟨Z1229,Z5108,Z1229,Z1229⟩,⟨(R u44 (R u36 Z2232 36) 44),Z5857,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u57 Z2949 57),Z6858,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z776,(R (R Z4745 u8 8) u72 72),Z7719,Z776⟩,⟨(R u27 Z1404 27),Z5316,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2448 44),(R (R Z6129 u34 34) u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3205,Z7008,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3384,Z7232,(R (R Z272 u5 5) u38 38)⟩,⟨Z992,(R (R Z4844 u8 8) u72 72),Z992,Z992⟩,⟨(R u91 Z1580 91),Z5491,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u36 Z2667 36),Z6510,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z560,Z3615,Z7371,Z560⟩,⟨Z1136,Z4953,Z1136,Z1136⟩,⟨(R u36 (R Z1841 u34 34) 36),Z5721,(R u36 (R Z1841 u34 34) 36),(R u36 (R Z1841 u34 34) 36)⟩,⟨Z2871,(R (R Z6754 u34 34) u98 98),Z2871,Z2871⟩⟩,⟨⟨Z707,Z3876,Z7518,Z707⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5159,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2296 37),Z5973,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2982 121),Z6906,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z806,(R (R Z4767 u8 8) u72 72),(R (R Z7754 u34 34) u98 98),Z806⟩,⟨Z1477,Z5345,Z1477,Z1477⟩,⟨Z2477,Z6190,Z2477,Z2477⟩,⟨Z3265,(R (R Z7058 u34 34) u98 98),Z3265,Z3265⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3270,(R Z7066 u119 119),(R u1 Z5 1)⟩,⟨Z815,(R (R Z4772 u8 8) u72 72),(R (R Z7759 u34 34) u98 98),Z815⟩,⟨Z1496,Z5354,Z1496,Z1496⟩,⟨Z2485,Z6202,Z2485,Z2485⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3412,(R (R Z7248 u34 34) u98 98),(R (R Z298 u69 69) u102 102)⟩,⟨Z1005,(R (R Z4850 u8 8) u72 72),Z1005,Z1005⟩,⟨(R u91 Z1591 91),Z5498,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2684,(R (R Z6534 u34 34) u98 98),Z2684,Z2684⟩⟩,⟨⟨(R u44 Z580 44),Z3645,(R Z7386 u119 119),(R u44 Z580 44)⟩,⟨Z1141,Z4968,Z1141,Z1141⟩,⟨(R u103 (R u101 Z1985 101) 103),Z5734,(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,⟨Z2876,Z6765,Z2876,Z2876⟩⟩,⟨⟨Z712,Z3883,(R (R Z7526 u34 34) u98 98),Z712⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5165,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2341,(R (R Z5989 u34 34) u98 98),Z2341,Z2341⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6916,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3291,Z7113,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u65 Z872 65),(R (R Z4793 u8 8) u72 72),Z7793,(R u65 Z872 65)⟩,⟨Z1513,Z5389,Z1513,Z1513⟩,⟨Z2574,Z6294,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z443 65),Z3470,Z7279,(R u65 Z443 65)⟩,⟨Z1030,(R (R Z4876 u8 8) u72 72),Z1030,Z1030⟩,⟨Z1629,Z5557,Z1629,Z1629⟩,⟨Z2753,(R (R Z6554 u34 34) u98 98),Z2753,Z2753⟩⟩,⟨⟨Z621,Z3747,Z7428,Z621⟩,⟨Z1167,Z5066,Z1167,Z1167⟩,⟨(R u44 Z2118 44),Z5803,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R Z2906 u119 119),Z6795,(R Z2906 u119 119),(R Z2906 u119 119)⟩⟩,⟨⟨Z731,Z4155,(R (R Z7644 u34 34) u98 98),Z731⟩,⟨Z1357,Z5192,Z1357,Z1357⟩,⟨Z2382,Z6034,Z2382,Z2382⟩,⟨(R u57 Z3112 57),Z6947,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3308,Z7146,(R u1 Z99 1)⟩,⟨Z924,(R (R Z4811 u8 8) u72 72),(R Z7838 u119 119),Z924⟩,⟨Z1534,Z5417,Z1534,Z1534⟩,⟨Z2623,(R (R Z6362 u34 34) u98 98),Z2623,Z2623⟩⟩,⟨⟨Z491,Z3545,Z7312,Z491⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4895 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1650,Z5596,Z1650,Z1650⟩,⟨(R (R Z2800 u102 102) u117 117),(R Z6622 u119 119),(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩⟩,⟨⟨Z675,Z3814,(R (R Z7452 u34 34) u98 98),Z675⟩,⟨Z1212,Z5091,Z1212,Z1212⟩,⟨(R Z2219 u108 108),Z5840,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2938 121),(R (R Z6839 u34 34) u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z760,Z4607,(R Z7683 u119 119),Z760⟩,⟨(R u91 Z1391 91),Z5282,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2437,Z6084,Z2437,Z2437⟩,⟨Z3192,(R Z6990 u119 119),Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z181,Z3339,Z7193,Z181⟩,⟨(R u91 Z964 91),(R (R Z4831 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1553,Z5462,Z1553,Z1553⟩,⟨Z2656,Z6470,Z2656,Z2656⟩⟩,⟨⟨(R u27 Z518 27),Z3589,(R (R Z7356 u34 34) u98 98),(R u27 Z518 27)⟩,⟨Z1109,Z4922,Z1109,Z1109⟩,⟨(R (R Z1815 u97 97) u100 100),Z5675,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2859,(R (R Z6721 u34 34) u98 98),Z2859,Z2859⟩⟩,⟨⟨Z691,Z3858,(R Z7481 u119 119),Z691⟩,⟨Z1238,Z5114,Z1238,Z1238⟩,⟨(R u44 (R u36 Z2237 36) 44),Z5865,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u57 Z2954 57),Z6874,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z787,(R (R Z4752 u8 8) u72 72),(R (R Z7736 u34 34) u98 98),Z787⟩,⟨(R u91 Z1425 91),Z5326,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2453 44),Z6146,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3210,(R Z7025 u119 119),Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3274,Z7073,(R u1 Z10 1)⟩,⟨(R Z824 u72 72),(R (R Z4777 u8 8) u72 72),(R (R Z7763 u34 34) u98 98),(R Z824 u72 72)⟩,⟨Z1501,Z5361,Z1501,Z1501⟩,⟨(R u121 Z2516 121),Z6238,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3418,(R (R Z7253 u34 34) u98 98),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1014,(R (R Z4854 u8 8) u72 72),Z1014,Z1014⟩,⟨(R u91 Z1598 91),Z5506,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2695,(R (R Z6538 u34 34) u98 98),Z2695,Z2695⟩⟩,⟨⟨Z596,Z3666,(R Z7393 u119 119),Z596⟩,⟨(R Z1145 u85 85),Z5003,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u103 (R u101 Z1997 101) 103),Z5747,(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,⟨Z2881,Z6771,Z2881,Z2881⟩⟩,⟨⟨Z716,Z3890,(R (R Z7530 u34 34) u98 98),Z716⟩,⟨Z1328,Z5175,Z1328,Z1328⟩,⟨(R Z2350 u38 38),Z5998,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u44 Z3069 44),(R (R Z6922 u34 34) u98 98),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3295,(R Z7126 u119 119),(R u1 Z38 1)⟩,⟨Z896,(R (R Z4797 u8 8) u72 72),Z7804,Z896⟩,⟨Z1518,Z5401,Z1518,Z1518⟩,⟨Z2585,(R (R Z6310 u34 34) u98 98),Z2585,Z2585⟩⟩,⟨⟨Z459,Z3491,(R Z7285 u119 119),Z459⟩,⟨Z1034,(R (R Z4883 u8 8) u72 72),Z1034,Z1034⟩,⟨Z1634,Z5574,Z1634,Z1634⟩,⟨Z2764,(R (R Z6560 u34 34) u98 98),Z2764,Z2764⟩⟩,⟨⟨(R Z642 u5 5),Z3754,Z7435,(R Z642 u5 5)⟩,⟨(R Z1195 u85 85),Z5075,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2150,Z5811,Z2150,Z2150⟩,⟨(R Z2910 u119 119),Z6803,(R Z2910 u119 119),(R Z2910 u119 119)⟩⟩,⟨⟨Z737,Z4239,(R (R Z7649 u34 34) u98 98),Z737⟩,⟨(R u91 Z1378 91),Z5201,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2392,Z6046,Z2392,Z2392⟩,⟨(R u121 Z3138 121),Z6953,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3312,Z7159,(R u65 Z116 65)⟩,⟨Z928,(R (R Z4815 u8 8) u72 72),(R Z7844 u119 119),Z928⟩,⟨Z1539,Z5431,Z1539,Z1539⟩,⟨Z2644,Z6370,Z2644,Z2644⟩⟩,⟨⟨Z499,Z3551,(R (R Z7333 u34 34) u98 98),Z499⟩,⟨(R u21 Z1097 21),(R (R Z4899 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1654,Z5618,Z1654,Z1654⟩,⟨(R (R Z2804 u102 102) u117 117),Z6660,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩⟩,⟨⟨Z679,Z3820,Z7457,Z679⟩,⟨(R Z1222 u8 8),Z5096,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2224 44),Z5849,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2942 121),(R (R Z6844 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z765,(R (R Z4734 u8 8) u72 72),(R (R Z7692 u34 34) u98 98),Z765⟩,⟨(R u27 Z1395 27),Z5303,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2441 44),Z6092,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3198,(R (R Z6996 u34 34) u98 98),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3372,Z7199,(R Z191 u100 100)⟩,⟨(R u91 Z973 91),(R (R Z4835 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u27 Z1560 27),Z5478,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2660,(R Z6486 u119 119),Z2660,Z2660⟩⟩,⟨⟨(R u91 Z546 91),Z3596,(R (R (R Z7360 u34 34) u98 98) u119 119),(R u91 Z546 91)⟩,⟨Z1113,Z4941,Z1113,Z1113⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5691,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2863,Z6737,Z2863,Z2863⟩⟩,⟨⟨Z700,Z3862,Z7504,Z700⟩,⟨(R Z1248 u72 72),Z5131,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2242 44),Z5871,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2975 121),(R Z6881 u119 119),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4757 u8 8) u72 72),(R (R Z7740 u34 34) u98 98),(R Z798 u8 8)⟩,⟨(R u91 Z1429 91),Z5331,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2464,(R Z6162 u119 119),Z2464,Z2464⟩,⟨Z3234,(R Z7034 u119 119),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3278,Z7084,(R u1 Z17 1)⟩,⟨(R Z828 u72 72),(R (R Z4782 u8 8) u72 72),(R (R Z7767 u34 34) u98 98),(R Z828 u72 72)⟩,⟨Z1505,Z5371,Z1505,Z1505⟩,⟨Z2541,(R (R Z6254 u34 34) u98 98),Z2541,Z2541⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3445,Z7257,(R (R Z347 u69 69) u72 72)⟩,⟨Z1019,(R (R Z4858 u8 8) u72 72),Z1019,Z1019⟩,⟨Z1618,Z5536,Z1618,Z1618⟩,⟨(R Z2699 u100 100),(R (R Z6546 u34 34) u98 98),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z608,Z3690,Z7400,Z608⟩,⟨(R u21 Z1150 21),Z5033,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),Z5751,(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,⟨Z2898,Z6779,Z2898,Z2898⟩⟩,⟨⟨Z720,(R (R Z3995 u8 8) u72 72),Z7552,Z720⟩,⟨Z1344,Z5180,Z1344,Z1344⟩,⟨(R Z2355 u38 38),Z6013,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3096,Z6928,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3300,(R (R Z7132 u34 34) u98 98),(R u65 Z62 65)⟩,⟨Z906,(R (R Z4801 u8 8) u72 72),(R Z7810 u119 119),Z906⟩,⟨Z1524,Z5408,Z1524,Z1524⟩,⟨(R Z2591 u98 98),Z6328,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨Z480,Z3512,(R (R Z7297 u34 34) u98 98),Z480⟩,⟨Z1038,(R (R Z4887 u8 8) u72 72),Z1038,Z1038⟩,⟨Z1641,Z5581,Z1641,Z1641⟩,⟨(R Z2776 u38 38),(R (R (R Z6564 u34 34) u98 98) u119 119),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z3776,(R Z7442 u119 119),(R (R Z666 u69 69) u109 109)⟩,⟨(R Z1199 u119 119),Z5081,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2166 u108 108),Z5815,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2930 121),Z6824,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z747,Z4327,Z7661,Z747⟩,⟨(R u91 Z1382 91),Z5214,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2404 u39 39),Z6060,(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨Z3172,Z6974,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3316,Z7177,(R u65 Z127 65)⟩,⟨Z932,(R (R Z4820 u8 8) u72 72),Z932,Z932⟩,⟨Z1545,Z5441,Z1545,Z1545⟩,⟨Z2648,Z6390,Z2648,Z2648⟩⟩,⟨⟨Z506,Z3568,(R Z7341 u119 119),Z506⟩,⟨(R u21 Z1101 21),(R (R Z4903 u8 8) u72 72),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1658,Z5637,Z1658,Z1658⟩,⟨Z2813,(R Z6682 u119 119),Z2813,Z2813⟩⟩,⟨⟨Z683,Z3826,(R Z7466 u119 119),Z683⟩,⟨(R Z1226 u8 8),Z5101,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u44 (R u36 Z2228 36) 44),Z5854,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨Z2946,Z6848,Z2946,Z2946⟩⟩,⟨⟨Z773,(R (R Z4740 u8 8) u72 72),(R (R Z7696 u34 34) u98 98),Z773⟩,⟨(R u27 Z1399 27),Z5313,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2445,Z6110,Z2445,Z2445⟩,⟨Z3202,(R (R Z7000 u34 34) u98 98),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3378,Z7207,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z982 91),(R (R Z4840 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u27 Z1570 27),Z5487,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u36 Z2664 36),(R (R Z6496 u34 34) u98 98),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u91 Z555 91),Z3604,Z7366,(R u91 Z555 91)⟩,⟨Z1133,Z4949,Z1133,Z1133⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5703,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2867,Z6744,Z2867,Z2867⟩⟩,⟨⟨Z704,Z3873,(R (R Z7512 u34 34) u98 98),Z704⟩,⟨(R Z1252 u72 72),Z5139,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z2287 37),Z5958,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2979 121),Z6893,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4764 u8 8) u72 72),(R (R Z7745 u34 34) u98 98),(R Z802 u8 8)⟩,⟨(R u21 Z1456 21),Z5339,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2471,Z6178,Z2471,Z2471⟩,⟨(R Z3262 u119 119),Z7048,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3282,Z7092,(R u65 Z22 65)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z4786 u8 8) u72 72),Z7782,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1509,Z5385,Z1509,Z1509⟩,⟨Z2563,Z6272,Z2563,Z2563⟩⟩,⟨⟨(R u1 Z415 1),Z3456,Z7267,(R u1 Z415 1)⟩,⟨Z1026,(R (R Z4871 u8 8) u72 72),Z1026,Z1026⟩,⟨Z1623,Z5541,Z1623,Z1623⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6550 u34 34) u98 98),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R Z615 u108 108),Z3742,Z7407,(R Z615 u108 108)⟩,⟨(R u21 Z1160 21),Z5059,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u121 Z2100 121),Z5793,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2902,Z6787,Z2902,Z2902⟩⟩,⟨⟨Z724,Z4087,(R Z7564 u119 119),Z724⟩,⟨Z1353,Z5188,Z1353,Z1353⟩,⟨(R (R Z2377 u102 102) u109 109),Z6018,(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨(R Z3102 u108 108),(R (R Z6936 u34 34) u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3304,(R (R Z7136 u34 34) u98 98),(R u65 Z67 65)⟩,⟨Z914,(R (R Z4806 u8 8) u72 72),Z7833,Z914⟩,⟨Z1529,Z5412,Z1529,Z1529⟩,⟨Z2600,Z6354,Z2600,Z2600⟩⟩,⟨⟨Z484,Z3522,Z7304,Z484⟩,⟨(R u21 Z1044 21),(R (R Z4891 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1646,Z5586,Z1646,Z1646⟩,⟨Z2790,Z6588,Z2790,Z2790⟩⟩,⟨⟨Z671,Z3792,(R (R Z7448 u34 34) u98 98),Z671⟩,⟨Z1205,Z5086,Z1205,Z1205⟩,⟨(R u44 Z2175 44),Z5822,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2934 121),Z6830,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z754,Z4407,Z7674,Z754⟩,⟨(R u91 Z1387 91),Z5231,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2418,(R (R Z6064 u34 34) u98 98),Z2418,Z2418⟩,⟨Z3179,(R (R Z6982 u34 34) u98 98),Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z141,Z3323,Z7188,Z141⟩,⟨Z936,(R (R Z4824 u8 8) u72 72),Z936,Z936⟩,⟨Z1549,Z5452,Z1549,Z1549⟩,⟨Z2652,(R (R Z6454 u34 34) u98 98),Z2652,Z2652⟩⟩,⟨⟨Z510,Z3574,Z7349,Z510⟩,⟨(R u21 Z1105 21),Z4912,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1765,Z5659,Z1765,Z1765⟩,⟨(R Z2827 u39 39),Z6700,(R Z2827 u39 39),(R Z2827 u39 39)⟩⟩,⟨⟨Z687,Z3833,Z7476,Z687⟩,⟨Z1231,Z5109,Z1231,Z1231⟩,⟨(R u44 Z2233 44),Z5859,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2950 57),Z6859,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z777,(R (R Z4747 u8 8) u72 72),(R Z7721 u119 119),Z777⟩,⟨(R u91 Z1421 91),Z5318,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2449,(R (R Z6130 u34 34) u98 98),Z2449,Z2449⟩,⟨Z3206,Z7010,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3385,(R (R Z7238 u34 34) u98 98),(R (R Z294 u69 69) u72 72)⟩,⟨Z1000,(R (R Z4845 u8 8) u72 72),Z1000,Z1000⟩,⟨(R u91 Z1584 91),Z5492,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2674,Z6512,Z2674,Z2674⟩⟩,⟨⟨Z565,Z3616,Z7372,Z565⟩,⟨Z1137,Z4957,Z1137,Z1137⟩,⟨(R u37 Z1882 37),Z5723,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2872,Z6756,Z2872,Z2872⟩⟩,⟨⟨Z708,Z3879,Z7519,Z708⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5161,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2329,Z5974,Z2329,Z2329⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6907 u34 34) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z807,(R (R Z4768 u8 8) u72 72),(R (R Z7755 u34 34) u98 98),Z807⟩,⟨Z1483,Z5349,Z1483,Z1483⟩,⟨Z2481,(R (R Z6193 u34 34) u98 98),Z2481,Z2481⟩,⟨Z3266,Z7060,Z3266,Z3266⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3271,Z7070,(R u1 Z6 1)⟩,⟨Z816,(R (R Z4773 u8 8) u72 72),(R (R Z7760 u34 34) u98 98),Z816⟩,⟨(R Z1498 u85 85),Z5355,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2486 u108 108),Z6210,(R Z2486 u108 108),(R Z2486 u108 108)⟩⟩,⟨⟨Z300,Z3413,(R (R Z7249 u34 34) u98 98),Z300⟩,⟨Z1008,(R (R Z4851 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u91 Z1592 91),Z5500,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2686,(R (R Z6535 u34 34) u98 98),Z2686,Z2686⟩⟩,⟨⟨(R u44 Z583 44),Z3653,Z7388,(R u44 Z583 44)⟩,⟨(R Z1142 u85 85),Z4970,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u103 (R u101 Z1986 101) 103),Z5735,(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,⟨Z2877,Z6767,Z2877,Z2877⟩⟩,⟨⟨Z713,Z3884,(R (R Z7527 u34 34) u98 98),Z713⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5168,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2342,(R (R Z5990 u34 34) u98 98),Z2342,Z2342⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6917,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨Z35,Z3292,Z7115,Z35⟩,⟨(R Z878 u85 85),(R (R Z4794 u8 8) u72 72),(R Z7794 u119 119),(R Z878 u85 85)⟩,⟨Z1514,Z5390,Z1514,Z1514⟩,⟨Z2578,Z6304,Z2578,Z2578⟩⟩,⟨⟨(R u65 Z447 65),Z3472,Z7280,(R u65 Z447 65)⟩,⟨Z1031,(R (R Z4879 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1630,Z5558,Z1630,Z1630⟩,⟨Z2755,(R (R Z6555 u34 34) u98 98),Z2755,Z2755⟩⟩,⟨⟨Z628,Z3749,Z7429,Z628⟩,⟨Z1173,Z5072,Z1173,Z1173⟩,⟨(R u44 Z2129 44),Z5804,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R Z2907 u119 119),(R (R Z6796 u34 34) u98 98),(R Z2907 u119 119),(R Z2907 u119 119)⟩⟩,⟨⟨Z732,Z4163,(R (R Z7646 u34 34) u98 98),Z732⟩,⟨Z1358,Z5194,Z1358,Z1358⟩,⟨Z2386,Z6038,Z2386,Z2386⟩,⟨(R u57 Z3117 57),Z6948,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3309,Z7147,(R u1 Z100 1)⟩,⟨Z925,(R (R Z4812 u8 8) u72 72),Z7839,Z925⟩,⟨Z1535,Z5418,Z1535,Z1535⟩,⟨Z2630,(R (R Z6363 u34 34) u98 98),Z2630,Z2630⟩⟩,⟨⟨Z492,Z3546,Z7314,Z492⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4896 u8 8) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1651,Z5601,Z1651,Z1651⟩,⟨(R Z2801 u117 117),(R Z6624 u119 119),(R Z2801 u117 117),(R Z2801 u117 117)⟩⟩,⟨⟨Z676,Z3816,Z7453,Z676⟩,⟨Z1214,Z5093,Z1214,Z1214⟩,⟨(R Z2220 u108 108),Z5843,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2939 121),(R (R Z6840 u34 34) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z761,Z4659,(R (R Z7688 u34 34) u98 98),Z761⟩,⟨(R u91 Z1392 91),Z5283,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2438,Z6086,Z2438,Z2438⟩,⟨Z3193,(R (R Z6992 u34 34) u98 98),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3341,Z7194,(R Z188 u72 72)⟩,⟨(R u91 Z967 91),(R (R Z4832 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u27 Z1554 27),Z5474,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u36 Z2657 36),Z6474,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R u27 Z531 27),Z3591,(R (R Z7357 u34 34) u98 98),(R u27 Z531 27)⟩,⟨Z1110,Z4923,Z1110,Z1110⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5676,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2860,(R Z6729 u119 119),Z2860,Z2860⟩⟩,⟨⟨Z694,Z3859,Z7482,Z694⟩,⟨Z1240,Z5119,Z1240,Z1240⟩,⟨(R u44 (R u36 Z2238 36) 44),Z5866,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u57 Z2955 57),(R Z6876 u119 119),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z789,(R (R Z4753 u8 8) u72 72),(R (R Z7737 u34 34) u98 98),Z789⟩,⟨(R u91 Z1426 91),Z5327,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2454 44),Z6154,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3211,Z7027,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3275,Z7076,(R u1 Z11 1)⟩,⟨(R Z825 u72 72),(R (R Z4778 u8 8) u72 72),(R (R (R Z7764 u34 34) u98 98) u119 119),(R Z825 u72 72)⟩,⟨Z1502,Z5362,Z1502,Z1502⟩,⟨(R u121 Z2523 121),Z6246,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3420,(R (R Z7254 u34 34) u98 98),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1015,(R (R Z4855 u8 8) u72 72),Z1015,Z1015⟩,⟨Z1603,Z5508,Z1603,Z1603⟩,⟨(R Z2696 u100 100),(R (R Z6539 u34 34) u98 98),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z602,Z3668,Z7394,Z602⟩,⟨(R Z1146 u85 85),Z5022,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u103 (R u101 Z1999 101) 103),Z5748,(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨Z2884,Z6774,Z2884,Z2884⟩⟩,⟨⟨Z717,Z3891,Z7536,Z717⟩,⟨Z1329,Z5176,Z1329,Z1329⟩,⟨(R Z2351 u38 38),Z6006,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3074,Z6924,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3296,(R (R Z7128 u34 34) u98 98),(R u1 Z40 1)⟩,⟨Z898,(R (R Z4798 u8 8) u72 72),(R Z7806 u119 119),Z898⟩,⟨Z1519,Z5403,Z1519,Z1519⟩,⟨(R Z2588 u98 98),(R (R Z6311 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨Z462,Z3495,Z7293,Z462⟩,⟨Z1035,(R (R Z4884 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1635,Z5576,Z1635,Z1635⟩,⟨Z2768,(R (R (R Z6561 u34 34) u98 98) u119 119),Z2768,Z2768⟩⟩,⟨⟨(R Z643 u5 5),Z3756,Z7438,(R Z643 u5 5)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5076,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2162,Z5812,Z2162,Z2162⟩,⟨(R u57 Z2915 57),Z6805,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z738,Z4271,(R (R (R Z7650 u34 34) u98 98) u119 119),Z738⟩,⟨(R u91 Z1379 91),Z5204,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2398,Z6054,Z2398,Z2398⟩,⟨(R u121 Z3144 121),Z6954,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3313,Z7164,(R u65 Z117 65)⟩,⟨Z929,(R (R Z4817 u8 8) u72 72),(R Z7846 u119 119),Z929⟩,⟨Z1540,Z5432,Z1540,Z1540⟩,⟨(R Z2645 u119 119),Z6378,(R Z2645 u119 119),(R Z2645 u119 119)⟩⟩,⟨⟨Z500,Z3563,Z7335,Z500⟩,⟨(R u21 Z1098 21),(R (R Z4900 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1655,Z5621,Z1655,Z1655⟩,⟨Z2808,(R Z6666 u119 119),Z2808,Z2808⟩⟩,⟨⟨Z680,Z3823,Z7462,Z680⟩,⟨Z1223,Z5098,Z1223,Z1223⟩,⟨(R u44 (R u36 Z2225 36) 44),Z5850,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u121 Z2943 121),(R (R Z6845 u34 34) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z766,(R (R Z4735 u8 8) u72 72),(R (R Z7693 u34 34) u98 98),Z766⟩,⟨(R u27 Z1396 27),Z5305,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2442 44),(R Z6094 u119 119),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3199,(R (R Z6997 u34 34) u98 98),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z3373,(R Z7200 u119 119),(R (R Z192 u72 72) u100 100)⟩,⟨(R u91 Z977 91),(R (R Z4836 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u27 Z1564 27),Z5479,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u36 Z2661 36),(R (R Z6493 u34 34) u98 98),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u91 Z548 91),Z3598,(R (R Z7361 u34 34) u98 98),(R u91 Z548 91)⟩,⟨Z1114,Z4943,Z1114,Z1114⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5693,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2864,(R (R Z6738 u34 34) u98 98),Z2864,Z2864⟩⟩,⟨⟨Z701,Z3864,Z7506,Z701⟩,⟨Z1249,Z5132,Z1249,Z1249⟩,⟨(R u44 (R u36 Z2243 36) 44),Z5872,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u121 Z2976 121),Z6887,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4759 u8 8) u72 72),(R (R Z7742 u34 34) u98 98),(R Z799 u8 8)⟩,⟨(R u91 Z1430 91),Z5334,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2465,Z6166,Z2465,Z2465⟩,⟨(R Z3258 u119 119),(R Z7036 u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3279,(R (R Z7085 u34 34) u98 98),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z829 u72 72),(R (R Z4783 u8 8) u72 72),(R (R (R Z7768 u34 34) u98 98) u119 119),(R Z829 u72 72)⟩,⟨Z1506,Z5372,Z1506,Z1506⟩,⟨Z2548,(R (R Z6256 u34 34) u98 98),Z2548,Z2548⟩⟩,⟨⟨Z406,Z3446,Z7259,Z406⟩,⟨Z1021,(R (R Z4868 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1620,Z5537,Z1620,Z1620⟩,⟨(R u37 Z2703 37),(R (R Z6547 u34 34) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z612,Z3692,(R (R Z7401 u34 34) u98 98),Z612⟩,⟨(R u21 Z1151 21),Z5039,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u103 Z2045 103),Z5752,(R u103 Z2045 103),(R u103 Z2045 103)⟩,⟨Z2899,Z6781,Z2899,Z2899⟩⟩,⟨⟨Z721,(R (R Z4023 u8 8) u72 72),Z7554,Z721⟩,⟨Z1345,Z5181,Z1345,Z1345⟩,⟨Z2367,Z6014,Z2367,Z2367⟩,⟨(R Z3099 u108 108),(R Z6930 u119 119),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3301,(R (R Z7133 u34 34) u98 98),(R u65 Z63 65)⟩,⟨Z908,(R (R Z4802 u8 8) u72 72),Z7811,Z908⟩,⟨Z1526,Z5409,Z1526,Z1526⟩,⟨(R Z2592 u98 98),Z6336,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨Z481,Z3517,Z7301,Z481⟩,⟨Z1039,(R (R Z4888 u8 8) u72 72),Z1039,Z1039⟩,⟨Z1642,Z5582,Z1642,Z1642⟩,⟨(R Z2777 u38 38),(R (R Z6566 u34 34) u98 98),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z3786,(R (R Z7444 u34 34) u98 98),(R (R Z668 u69 69) u109 109)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5083,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R (R Z2167 u98 98) u108 108),Z5816,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2931 121),Z6825,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z751,Z4355,Z7662,Z751⟩,⟨(R u91 Z1383 91),Z5215,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2406 u39 39),(R (R Z6061 u34 34) u98 98),(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3173,Z6976,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3317,(R (R Z7178 u34 34) u98 98),(R u65 Z129 65)⟩,⟨Z933,(R (R Z4821 u8 8) u72 72),Z933,Z933⟩,⟨Z1546,Z5443,Z1546,Z1546⟩,⟨Z2649,(R Z6394 u119 119),Z2649,Z2649⟩⟩,⟨⟨Z507,Z3569,(R (R Z7343 u34 34) u98 98),Z507⟩,⟨(R u21 Z1102 21),Z4907,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5648,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2815,Z6688,Z2815,Z2815⟩⟩,⟨⟨Z684,Z3828,Z7467,Z684⟩,⟨(R Z1227 u8 8),Z5103,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2229 44),Z5855,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2947 57),Z6852,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z774,(R (R Z4742 u8 8) u72 72),Z7699,Z774⟩,⟨(R u27 Z1401 27),Z5314,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2446 44),Z6114,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3203,Z7004,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3380,(R (R Z7228 u34 34) u98 98),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z985,(R (R Z4842 u8 8) u72 72),Z985,Z985⟩,⟨(R u27 Z1571 27),Z5488,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2665,Z6498,Z2665,Z2665⟩⟩,⟨⟨(R u91 Z557 91),Z3613,Z7367,(R u91 Z557 91)⟩,⟨Z1134,Z4951,Z1134,Z1134⟩,⟨(R u36 Z1837 36),Z5705,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2868,Z6750,Z2868,Z2868⟩⟩,⟨⟨Z705,Z3874,Z7513,Z705⟩,⟨(R Z1253 u72 72),Z5157,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u37 Z2290 37),Z5962,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2980 121),Z6901,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4765 u8 8) u72 72),(R (R (R Z7746 u34 34) u98 98) u119 119),(R Z803 u8 8)⟩,⟨Z1470,Z5340,Z1470,Z1470⟩,⟨Z2475,Z6186,Z2475,Z2475⟩,⟨(R Z3263 u119 119),(R Z7051 u119 119),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3284,(R (R Z7108 u34 34) u98 98),(R u65 Z25 65)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z4787 u8 8) u72 72),Z7783,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1510,Z5386,Z1510,Z1510⟩,⟨(R Z2565 u34 34),Z6276,(R Z2565 u34 34),(R Z2565 u34 34)⟩⟩,⟨⟨(R u65 Z434 65),Z3458,Z7268,(R u65 Z434 65)⟩,⟨Z1027,(R (R Z4872 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1626,Z5552,Z1626,Z1626⟩,⟨(R u37 Z2714 37),(R (R Z6551 u34 34) u98 98),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z616 u108 108),Z3743,(R (R Z7424 u34 34) u98 98),(R Z616 u108 108)⟩,⟨(R u21 Z1162 21),Z5061,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u121 Z2106 121),Z5797,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2903,Z6789,Z2903,Z2903⟩⟩,⟨⟨Z726,Z4127,(R (R Z7633 u34 34) u98 98),Z726⟩,⟨Z1354,Z5189,Z1354,Z1354⟩,⟨(R Z2378 u109 109),(R Z6022 u119 119),(R Z2378 u109 109),(R Z2378 u109 109)⟩,⟨(R Z3103 u108 108),Z6940,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3305,Z7140,(R u65 Z69 65)⟩,⟨Z918,(R (R Z4807 u8 8) u72 72),Z7834,Z918⟩,⟨Z1530,Z5414,Z1530,Z1530⟩,⟨Z2616,Z6355,Z2616,Z2616⟩⟩,⟨⟨Z485,Z3524,Z7308,Z485⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4892 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1647,Z5587,Z1647,Z1647⟩,⟨Z2792,Z6590,Z2792,Z2792⟩⟩,⟨⟨Z672,Z3810,(R (R Z7449 u34 34) u98 98),Z672⟩,⟨Z1206,Z5088,Z1206,Z1206⟩,⟨Z2207,Z5834,Z2207,Z2207⟩,⟨(R u121 Z2935 121),Z6833,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z755,Z4435,(R Z7676 u119 119),Z755⟩,⟨(R u91 Z1388 91),Z5233,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2431 u109 109),Z6070,(R Z2431 u109 109),(R Z2431 u109 109)⟩,⟨Z3180,Z6983,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3325,Z7190,(R u36 Z161 36)⟩,⟨(R u27 Z941 27),(R (R Z4825 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1550,Z5456,Z1550,Z1550⟩,⟨(R u36 Z2653 36),(R (R Z6456 u34 34) u98 98),(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨Z511,Z3575,(R Z7351 u119 119),Z511⟩,⟨Z1106,Z4913,Z1106,Z1106⟩,⟨(R u36 Z1773 36),Z5661,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2829 u39 39),(R Z6702 u119 119),(R Z2829 u39 39),(R Z2829 u39 39)⟩⟩,⟨⟨Z688,Z3835,(R Z7477 u119 119),Z688⟩,⟨Z1232,Z5111,Z1232,Z1232⟩,⟨(R u44 (R u36 Z2234 36) 44),Z5860,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u57 Z2951 57),(R Z6861 u119 119),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z780,(R (R Z4749 u8 8) u72 72),Z7727,Z780⟩,⟨(R u91 Z1422 91),Z5320,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2450,(R (R Z6131 u34 34) u98 98),Z2450,Z2450⟩,⟨Z3207,Z7011,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3386,Z7242,(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1001,(R (R Z4846 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u91 Z1585 91),Z5493,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2675,Z6520,Z2675,Z2675⟩⟩,⟨⟨Z570,Z3619,(R Z7375 u119 119),Z570⟩,⟨Z1138,Z4963,Z1138,Z1138⟩,⟨(R u37 Z1883 37),Z5724,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2873,Z6759,Z2873,Z2873⟩⟩,⟨⟨Z709,Z3880,(R (R Z7522 u34 34) u98 98),Z709⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5162,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2332,Z5975,Z2332,Z2332⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6909,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z809,(R (R Z4769 u8 8) u72 72),(R (R Z7756 u34 34) u98 98),Z809⟩,⟨Z1489,Z5350,Z1489,Z1489⟩,⟨(R Z2482 u108 108),(R (R Z6194 u34 34) u98 98),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3267,Z7062,Z3267,Z3267⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3272,Z7071,(R u1 Z7 1)⟩,⟨Z819,(R (R Z4775 u8 8) u72 72),(R (R (R Z7761 u34 34) u98 98) u119 119),Z819⟩,⟨(R Z1499 u85 85),Z5356,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2487 u108 108),Z6222,(R Z2487 u108 108),(R Z2487 u108 108)⟩⟩,⟨⟨Z317,Z3415,(R (R Z7251 u34 34) u98 98),Z317⟩,⟨Z1011,(R (R Z4852 u8 8) u72 72),Z1011,Z1011⟩,⟨(R u91 Z1596 91),Z5504,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2688,(R (R Z6536 u34 34) u98 98),Z2688,Z2688⟩⟩,⟨⟨Z592,Z3661,Z7389,Z592⟩,⟨(R Z1143 u85 85),Z4972,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u103 (R u101 Z1988 101) 103),Z5736,(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,⟨Z2878,Z6768,Z2878,Z2878⟩⟩,⟨⟨Z714,Z3886,(R (R Z7528 u34 34) u98 98),Z714⟩,⟨Z1307,Z5171,Z1307,Z1307⟩,⟨Z2345,(R (R Z5992 u34 34) u98 98),Z2345,Z2345⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6920,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3293,(R (R Z7118 u34 34) u98 98),(R u1 Z36 1)⟩,⟨Z883,(R (R Z4795 u8 8) u72 72),(R Z7796 u119 119),Z883⟩,⟨Z1515,Z5394,Z1515,Z1515⟩,⟨Z2580,Z6308,Z2580,Z2580⟩⟩,⟨⟨(R u65 Z450 65),Z3475,(R Z7281 u119 119),(R u65 Z450 65)⟩,⟨Z1032,(R (R Z4881 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1631,Z5568,Z1631,Z1631⟩,⟨Z2757,(R (R Z6556 u34 34) u98 98),Z2757,Z2757⟩⟩,⟨⟨(R Z639 u5 5),Z3750,Z7431,(R Z639 u5 5)⟩,⟨Z1180,Z5073,Z1180,Z1180⟩,⟨(R u44 Z2130 44),Z5808,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R Z2908 u119 119),Z6798,(R Z2908 u119 119),(R Z2908 u119 119)⟩⟩,⟨⟨Z733,Z4175,(R (R Z7647 u34 34) u98 98),Z733⟩,⟨(R u27 Z1363 27),Z5197,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2388,Z6042,Z2388,Z2388⟩,⟨(R u57 Z3118 57),(R (R Z6949 u34 34) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3310,(R Z7150 u119 119),(R u1 Z101 1)⟩,⟨Z926,(R (R Z4813 u8 8) u72 72),(R Z7840 u119 119),Z926⟩,⟨Z1537,Z5420,Z1537,Z1537⟩,⟨(R Z2641 u119 119),(R (R Z6364 u34 34) u98 98),(R Z2641 u119 119),(R Z2641 u119 119)⟩⟩,⟨⟨Z497,Z3548,Z7317,Z497⟩,⟨Z1095,(R (R Z4897 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1652,Z5604,Z1652,Z1652⟩,⟨(R (R Z2802 u102 102) u117 117),Z6626,(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩⟩,⟨⟨Z677,Z3817,Z7455,Z677⟩,⟨Z1216,Z5094,Z1216,Z1216⟩,⟨(R Z2221 u108 108),Z5847,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2940 121),(R (R Z6842 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z763,Z4671,(R (R Z7689 u34 34) u98 98),Z763⟩,⟨(R u91 Z1393 91),Z5292,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2439,Z6088,Z2439,Z2439⟩,⟨Z3194,(R (R Z6993 u34 34) u98 98),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3351,Z7196,(R (R Z189 u72 72) u100 100)⟩,⟨(R u91 Z970 91),(R (R Z4833 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u27 Z1558 27),Z5476,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2658,Z6478,Z2658,Z2658⟩⟩,⟨⟨(R u91 Z541 91),Z3593,(R (R Z7358 u34 34) u98 98),(R u91 Z541 91)⟩,⟨Z1111,Z4938,Z1111,Z1111⟩,⟨(R u36 Z1824 36),Z5677,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2861,Z6731,Z2861,Z2861⟩⟩,⟨⟨Z698,Z3860,(R (R Z7502 u34 34) u98 98),Z698⟩,⟨Z1242,Z5126,Z1242,Z1242⟩,⟨(R u44 (R u36 Z2240 36) 44),Z5869,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 Z2973 121),Z6878,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z793,(R (R Z4754 u8 8) u72 72),(R (R Z7738 u34 34) u98 98),Z793⟩,⟨(R u91 Z1427 91),Z5328,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2455,Z6156,Z2455,Z2455⟩,⟨Z3219,(R Z7029 u119 119),Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3276,Z7078,(R u1 Z15 1)⟩,⟨Z826,(R (R Z4780 u8 8) u72 72),(R (R Z7765 u34 34) u98 98),Z826⟩,⟨Z1503,Z5366,Z1503,Z1503⟩,⟨(R u121 Z2529 121),Z6248,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3441,(R (R (R Z7255 u34 34) u98 98) u119 119),(R (R Z326 u5 5) u39 39)⟩,⟨Z1016,(R (R Z4856 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1606,Z5515,Z1606,Z1606⟩,⟨(R Z2697 u100 100),(R (R Z6540 u34 34) u98 98),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z603,Z3670,(R Z7395 u119 119),Z603⟩,⟨Z1147,Z5025,Z1147,Z1147⟩,⟨(R (R u103 Z2009 103) u119 119),Z5749,(R (R u103 Z2009 103) u119 119),(R (R u103 Z2009 103) u119 119)⟩,⟨Z2896,Z6775,Z2896,Z2896⟩⟩,⟨⟨Z718,(R (R Z3975 u8 8) u72 72),Z7541,Z718⟩,⟨Z1330,Z5177,Z1330,Z1330⟩,⟨(R Z2353 u38 38),Z6009,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3089,Z6926,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3297,(R (R Z7129 u34 34) u98 98),(R u1 Z41 1)⟩,⟨Z901,(R (R Z4799 u8 8) u72 72),Z7807,Z901⟩,⟨Z1520,Z5404,Z1520,Z1520⟩,⟨Z2589,(R (R Z6312 u34 34) u98 98),Z2589,Z2589⟩⟩,⟨⟨Z475,Z3508,Z7295,Z475⟩,⟨Z1036,(R (R Z4885 u8 8) u72 72),Z1036,Z1036⟩,⟨Z1636,Z5578,Z1636,Z1636⟩,⟨Z2771,(R (R (R Z6562 u34 34) u98 98) u119 119),Z2771,Z2771⟩⟩,⟨⟨(R Z644 u5 5),Z3757,Z7439,(R Z644 u5 5)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5077,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5813,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2916 57),(R (R Z6819 u34 34) u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z739,Z4303,(R (R Z7651 u34 34) u98 98),Z739⟩,⟨(R u91 Z1380 91),Z5206,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2401,Z6056,Z2401,Z2401⟩,⟨(R (R Z3155 u109 109) u117 117),Z6956,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3314,(R Z7165 u119 119),(R u65 Z118 65)⟩,⟨Z930,(R (R Z4818 u8 8) u72 72),(R Z7848 u119 119),Z930⟩,⟨Z1541,Z5434,Z1541,Z1541⟩,⟨(R Z2646 u119 119),Z6382,(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨Z501,Z3564,Z7337,Z501⟩,⟨(R u21 Z1099 21),(R (R Z4901 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1656,Z5634,Z1656,Z1656⟩,⟨Z2810,Z6670,Z2810,Z2810⟩⟩,⟨⟨Z681,Z3824,Z7463,Z681⟩,⟨(R Z1224 u8 8),Z5099,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2226 44),Z5851,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2944 121),(R (R (R Z6846 u34 34) u98 98) u119 119),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z771,(R (R Z4736 u8 8) u72 72),(R (R Z7694 u34 34) u98 98),Z771⟩,⟨(R u27 Z1397 27),Z5308,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2443,Z6098,Z2443,Z2443⟩,⟨Z3200,(R (R Z6998 u34 34) u98 98),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z3375,Z7204,(R (R Z193 u72 72) u100 100)⟩,⟨(R u91 Z979 91),(R (R Z4837 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u27 Z1565 27),Z5480,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2662,(R (R Z6494 u34 34) u98 98),Z2662,Z2662⟩⟩,⟨⟨(R u91 Z550 91),Z3602,Z7362,(R u91 Z550 91)⟩,⟨Z1115,Z4945,Z1115,Z1115⟩,⟨(R u36 Z1828 36),Z5696,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2865,Z6739,Z2865,Z2865⟩⟩,⟨⟨Z702,Z3866,Z7507,Z702⟩,⟨(R Z1250 u72 72),Z5135,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u37 Z2278 37),Z5907,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2977 121),(R (R Z6891 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z800,(R (R Z4761 u8 8) u72 72),(R (R Z7743 u34 34) u98 98),Z800⟩,⟨Z1447,Z5337,Z1447,Z1447⟩,⟨Z2469,Z6170,Z2469,Z2469⟩,⟨(R Z3259 u119 119),(R (R Z7043 u34 34) u98 98),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3280,Z7086,(R u65 Z19 65)⟩,⟨Z830,(R (R Z4784 u8 8) u72 72),Z7771,Z830⟩,⟨Z1507,Z5382,Z1507,Z1507⟩,⟨Z2554,Z6258,Z2554,Z2554⟩⟩,⟨⟨(R u1 Z408 1),Z3447,Z7261,(R u1 Z408 1)⟩,⟨Z1022,(R (R Z4869 u8 8) u72 72),Z1022,Z1022⟩,⟨Z1621,Z5538,Z1621,Z1621⟩,⟨(R u37 Z2706 37),(R (R Z6548 u34 34) u98 98),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z613 u108 108),Z3694,Z7403,(R Z613 u108 108)⟩,⟨(R u21 Z1152 21),Z5051,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R (R Z2063 u72 72) u100 100) u102 102),Z5789,(R (R (R Z2063 u72 72) u100 100) u102 102),(R (R (R Z2063 u72 72) u100 100) u102 102)⟩,⟨Z2900,Z6782,Z2900,Z2900⟩⟩,⟨⟨Z722,(R (R Z4035 u8 8) u72 72),Z7558,Z722⟩,⟨Z1347,Z5184,Z1347,Z1347⟩,⟨Z2371,Z6015,Z2371,Z2371⟩,⟨Z3100,Z6934,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3302,(R (R Z7134 u34 34) u98 98),(R u65 Z64 65)⟩,⟨Z911,(R (R Z4804 u8 8) u72 72),Z7814,Z911⟩,⟨Z1527,Z5410,Z1527,Z1527⟩,⟨(R Z2593 u98 98),Z6338,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨Z482,Z3519,Z7302,Z482⟩,⟨Z1040,(R (R Z4889 u8 8) u72 72),Z1040,Z1040⟩,⟨Z1643,Z5583,Z1643,Z1643⟩,⟨(R Z2778 u38 38),(R (R Z6568 u34 34) u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z3787,(R (R Z7445 u34 34) u98 98),(R (R Z669 u69 69) u109 109)⟩,⟨Z1201,Z5084,Z1201,Z1201⟩,⟨(R (R Z2169 u98 98) u108 108),Z5819,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2932 121),Z6826,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z752,Z4367,(R Z7665 u119 119),Z752⟩,⟨(R u91 Z1384 91),Z5221,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2407 u39 39),(R (R Z6062 u34 34) u98 98),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3174,Z6977,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3319,Z7180,(R u65 Z130 65)⟩,⟨Z934,(R (R Z4822 u8 8) u72 72),Z934,Z934⟩,⟨Z1547,Z5445,Z1547,Z1547⟩,⟨(R u36 Z2650 36),Z6398,(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨Z508,Z3570,Z7344,Z508⟩,⟨(R u21 Z1103 21),Z4908,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5649,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2821,Z6690,Z2821,Z2821⟩⟩,⟨⟨Z685,Z3829,Z7474,Z685⟩,⟨Z1228,Z5106,Z1228,Z1228⟩,⟨(R u44 (R u36 Z2231 36) 44),Z5856,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u57 Z2948 57),Z6853,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z775,(R (R Z4744 u8 8) u72 72),Z7701,Z775⟩,⟨(R u27 Z1403 27),Z5315,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2447 44),Z6122,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3204,(R Z7007 u119 119),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3382,Z7230,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z989,(R (R Z4843 u8 8) u72 72),Z989,Z989⟩,⟨(R u27 Z1572 27),Z5490,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u36 Z2666 36),Z6500,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u91 Z558 91),Z3614,(R Z7368 u119 119),(R u91 Z558 91)⟩,⟨Z1135,Z4952,Z1135,Z1135⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5718,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2869,Z6752,Z2869,Z2869⟩⟩,⟨⟨Z706,Z3875,Z7516,Z706⟩,⟨Z1254,Z5158,Z1254,Z1254⟩,⟨(R u37 Z2291 37),Z5968,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2981 121),Z6902,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z804,(R (R Z4766 u8 8) u72 72),(R (R Z7747 u34 34) u98 98),Z804⟩,⟨Z1476,Z5341,Z1476,Z1476⟩,⟨Z2476,Z6188,Z2476,Z2476⟩,⟨Z3264,Z7057,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3285,Z7109,(R u65 Z26 65)⟩,⟨(R u65 Z859 65),(R (R Z4788 u8 8) u72 72),(R Z7785 u119 119),(R u65 Z859 65)⟩,⟨Z1511,Z5387,Z1511,Z1511⟩,⟨Z2568,Z6280,Z2568,Z2568⟩⟩,⟨⟨(R u65 Z437 65),Z3463,(R Z7270 u119 119),(R u65 Z437 65)⟩,⟨Z1028,(R (R Z4874 u8 8) u72 72),Z1028,Z1028⟩,⟨Z1627,Z5555,Z1627,Z1627⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6552 u34 34) u98 98),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R Z617 u108 108),Z3745,Z7425,(R Z617 u108 108)⟩,⟨(R u21 Z1163 21),Z5064,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R Z2112 u97 97) u109 109),Z5798,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨Z2904,Z6790,Z2904,Z2904⟩⟩,⟨⟨Z728,Z4131,Z7640,Z728⟩,⟨Z1355,Z5190,Z1355,Z1355⟩,⟨(R (R Z2379 u102 102) u109 109),Z6026,(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨Z3105,Z6942,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z88,Z3306,(R Z7143 u119 119),Z88⟩,⟨Z920,(R (R Z4809 u8 8) u72 72),(R Z7835 u119 119),Z920⟩,⟨Z1531,Z5415,Z1531,Z1531⟩,⟨Z2618,Z6358,Z2618,Z2618⟩⟩,⟨⟨Z488,Z3525,(R (R Z7310 u34 34) u98 98),Z488⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4893 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1648,Z5591,Z1648,Z1648⟩,⟨Z2794,Z6614,Z2794,Z2794⟩⟩,⟨⟨Z673,Z3811,(R (R Z7450 u34 34) u98 98),Z673⟩,⟨Z1208,Z5089,Z1208,Z1208⟩,⟨Z2211,Z5837,Z2211,Z2211⟩,⟨(R u121 Z2936 121),Z6835,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z757,Z4527,Z7678,Z757⟩,⟨(R u91 Z1389 91),Z5264,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2435,Z6078,Z2435,Z2435⟩,⟨Z3181,Z6986,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3326,Z7191,(R Z162 u8 8)⟩,⟨(R u27 Z945 27),(R (R Z4826 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1551,Z5458,Z1551,Z1551⟩,⟨Z2654,Z6458,Z2654,Z2654⟩⟩,⟨⟨Z512,Z3577,(R (R Z7353 u34 34) u98 98),Z512⟩,⟨Z1107,Z4914,Z1107,Z1107⟩,⟨(R Z1791 u39 39),Z5672,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2830 u39 39),Z6706,(R Z2830 u39 39),(R Z2830 u39 39)⟩⟩,⟨⟨Z689,Z3837,Z7478,Z689⟩,⟨Z1234,Z5112,Z1234,Z1234⟩,⟨(R u44 Z2235 44),Z5861,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2952 57),Z6862,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z781,(R (R Z4750 u8 8) u72 72),(R (R Z7733 u34 34) u98 98),Z781⟩,⟨(R u91 Z1423 91),Z5321,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2451,(R (R Z6132 u34 34) u98 98),Z2451,Z2451⟩,⟨Z3208,Z7022,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3388,Z7244,(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1002,(R (R Z4847 u8 8) u72 72),Z1002,Z1002⟩,⟨(R u91 Z1586 91),Z5494,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2680,(R Z6526 u119 119),Z2680,Z2680⟩⟩,⟨⟨Z576,Z3620,Z7383,Z576⟩,⟨Z1139,Z4964,Z1139,Z1139⟩,⟨(R u37 Z1885 37),Z5725,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2874,Z6760,Z2874,Z2874⟩⟩,⟨⟨Z710,Z3881,(R (R Z7523 u34 34) u98 98),Z710⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5163,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2333,Z5982,Z2333,Z2333⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6911,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z810,(R (R Z4770 u8 8) u72 72),(R (R (R Z7757 u34 34) u98 98) u119 119),Z810⟩,⟨(R Z1494 u85 85),Z5351,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2483 u108 108),(R (R Z6195 u34 34) u98 98),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3268,Z7063,Z3268,Z3268⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40799 ok40799)

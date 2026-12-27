import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s31716 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8523817057) (lf 90117) (lf 90117)) (node (lf 1368227) (lf 1035935128759353396) (lf 1368227) (lf 1368227)) (node (lf 869299194036617376) (lf 1112519961656279088) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 128108474425509) (lf 792718202181648410) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 401423) (lf 3391797) (lf 401423) (lf 401423)) (node (lf 15906349233) (lf 1144040762276560998) (lf 15906349233) (lf 15906349233)) (node (lf 1925327) (lf 8117261023746805940236) (lf 1925327) (lf 1925327)) (node (lf 9150666052579048063144) (lf 891802890871013412) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 828750302635278484) (lf 3293533) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 134702322458773) (lf 8412616113201252728878) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232641470535) (lf 1044912086343942156) (lf 52232641470535) (lf 52232641470535)) (node (lf 7584211025) (lf 999902477678149692) (lf 7584211025) (lf 7584211025))) (node (node (lf 121508719730837) (lf 1116999920173121560) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723839311901) (lf 806229005090111500) (lf 68723839311901) (lf 68723839311901)) (node (lf 9298167940976811344076) (lf 1062927584633421838) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 974935))) (node (node (node (lf 873787397950718084) (lf 3162371) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526037914533249156) (lf 954870336271843392) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56629748359175) (lf 129754385449028) (lf 56629748359175) (lf 56629748359175)) (node (lf 131407277777095) (lf 1044919782925271066) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1812111379) (lf 3178813) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 8265105198911463276568) (lf 16040468655) (lf 16040468655)) (node (lf 14832738445) (lf 738667310608580620) (lf 14832738445) (lf 14832738445)) (node (lf 68726792478821) (lf 846773492338098224) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 120409073901723) (lf 3178861) (lf 120409073901723) (lf 120409073901723)) (node (lf 1466519) (lf 9298167925027583557696) (lf 1466519) (lf 1466519)) (node (lf 66526963769431) (lf 666610815545278478) (lf 66526963769431) (lf 66526963769431)) (node (lf 132507124990184) (lf 120952453791812) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 122606352326811) (lf 1116999920441557020) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557138589) (lf 98415686582284) (lf 106115557138589) (lf 106115557138589)) (node (lf 123710025162911) (lf 720657308803399700) (lf 123710025162911) (lf 123710025162911)) (lf 8389615675))) (node (node (node (lf 122887) (lf 3195157) (lf 122887) (lf 122887)) (node (lf 3288670247) (lf 1135017070347386952) (lf 3288670247) (lf 3288670247)) (node (lf 5436416071) (lf 5682236762817187397644) (lf 5436416071) (lf 5436416071)) (node (lf 57731273269289) (lf 8191147090228696973344) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 99516071190675) (lf 3162439) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362477615) (lf 9298059818845317169180) (lf 4362477615) (lf 4362477615)) (node (lf 13893165199) (lf 846753700323491852) (lf 13893165199) (lf 13893165199)) (node (lf 9298240007368016167116) (lf 8707755012281399296048) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 51131384569883) (lf 3252619) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120639529) (lf 9371954905720602493000) (lf 8120639529) (lf 8120639529)) (node (lf 6376104027) (lf 8117288046444081840142) (lf 6376104027) (lf 6376104027)) (node (lf 2056439) (lf 1071965570348023878) (lf 2056439) (lf 2056439))) (node (node (lf 1318945) (lf 878297596123529256) (lf 1318945) (lf 1318945)) (node (lf 4228341791) (lf 98415820701710) (lf 4228341791) (lf 4228341791)) (node (lf 6510338129) (lf 8117414150532183326740) (lf 6510338129) (lf 6510338129)) (lf 8389369917))) (node (node (node (lf 221195) (lf 3440927) (lf 221195) (lf 221195)) (node (lf 1532079) (lf 1135024766928781398) (lf 1532079) (lf 1532079)) (node (lf 1900745) (lf 6493920523659648335884) (lf 1900745) (lf 1900745)) (node (lf 132506789404873) (lf 1044923081460154400) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10671562903) (lf 3293521) (lf 10671562903) (lf 10671562903)) (node (lf 16174817457) (lf 9371846796239801221150) (lf 16174817457) (lf 16174817457)) (node (lf 48933972254741) (lf 1071933684510654476) (lf 48933972254741) (lf 48933972254741)) (node (lf 131407411994799) (lf 8781650074967428808752) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 88521223397517) (lf 3342721) (lf 88521223397517) (lf 88521223397517)) (node (lf 11585104751532957909018) (lf 9150593984532266614870) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725987057693) (lf 846754799835119630) (lf 68725987057693) (lf 68725987057693)) (node (lf 7852564533) (lf 1044957166320730192) (lf 7852564533) (lf 7852564533))) (node (node (lf 123705863954589) (lf 900827139535339566) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362592305) (lf 98417028759584) (lf 4362592305) (lf 4362592305)) (node (lf 15772475619) (lf 990873288056700948) (lf 15772475619) (lf 15772475619)) (lf 2089087)))) (node (node (node (node (lf 286739) (lf 8523620417) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 1144021519816441908) (lf 55528894308389) (lf 55528894308389)) (node (lf 581699) (lf 135802303053884) (lf 581699) (lf 581699)) (node (lf 1099008067021611234) (lf 8707655920994969059354) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 5436219407) (lf 3522869) (lf 5436219407) (lf 5436219407)) (node (lf 15906152589) (lf 1135043458626453624) (lf 15906152589) (lf 15906152589)) (node (lf 1053962173398220994) (lf 6493974566855176880140) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1925227) (lf 1062939679261229092) (lf 1925227) (lf 1925227))) (node (node (lf 101165808427158) (lf 3277151) (lf 101165808427158) (lf 101165808427158)) (node (lf 9002839869819446395028) (lf 9371846808334429126708) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976631495) (lf 8560280119092047478796) (lf 122609976631495) (lf 122609976631495)) (node (lf 62129722695761) (lf 990895278289256508) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1302559) (lf 878294296783290396) (lf 1302559) (lf 1302559)) (node (lf 11658900736126696767516) (lf 806234502648332300) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 9298154428528259072156) (lf 8707908115977032499214) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 2023639))) (node (node (node (lf 303109) (lf 3547567) (lf 303109) (lf 303109)) (node (lf 6912598055) (lf 1035935129564659776) (lf 6912598055) (lf 6912598055)) (node (lf 127008023060679) (lf 12013207632) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076843046387410583718) (lf 8191345245313766752282) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161240211) (lf 3350935) (lf 14161240211) (lf 14161240211)) (node (lf 131404458762415) (lf 9298167903037351002136) (lf 131404458762415) (lf 131404458762415)) (node (lf 5436465223) (lf 8707601870102859120652) (lf 5436465223) (lf 5436465223)) (node (lf 13429788193594314408036) (lf 891809487940780080) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 981886983818403986) (lf 3309933) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1368215) (lf 9298239982621621616704) (lf 1368215) (lf 1368215)) (node (lf 66526426882073) (lf 693632412504244238) (lf 66526426882073) (lf 66526426882073)) (node (lf 132507124957360) (lf 1062970465587003460) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 122606352326799) (lf 878300893987373086) (lf 122606352326799) (lf 122606352326799)) (node (lf 139101174472861) (lf 1112510063635562508) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918371161194702) (lf 738671708118220820) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 16980599003))) (node (node (node (lf 11208351879) (lf 3326229) (lf 11208351879) (lf 11208351879)) (node (lf 89464347826477860678582308) (lf 1026937276360065108) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 57729796874309) (lf 6936615359831718608908) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738633) (lf 7305757417884556427296) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 117110136316053) (lf 3293511) (lf 117110136316053) (lf 117110136316053)) (node (lf 62126769446953) (lf 9371909845535072895004) (lf 62126769446953) (lf 62126769446953)) (node (lf 7583965257) (lf 8117414146134136815628) (lf 7583965257) (lf 7583965257)) (node (lf 69826572574823) (lf 999895880608383024) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 33537319477261) (lf 3473785) (lf 33537319477261) (lf 33537319477261)) (node (lf 12416622745) (lf 9371972920119112007752) (lf 12416622745) (lf 12416622745)) (node (lf 6376087579) (lf 738668408778031118) (lf 6376087579) (lf 6376087579)) (node (lf 1859763) (lf 8707863110767084290118) (lf 1859763) (lf 1859763))) (node (node (lf 35736342749209) (lf 900827139132686376) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341855) (lf 1062947927880466446) (lf 8523341855) (lf 8523341855)) (node (lf 53332555800609) (lf 81369766592532) (lf 53332555800609) (lf 53332555800609)) (lf 139105067180221))) (node (node (node (lf 1171471) (lf 3309861) (lf 1171471) (lf 1171471)) (node (lf 1450125) (lf 1080987068958376032) (lf 1450125) (lf 1450125)) (node (lf 647235) (lf 666609716570521612) (lf 647235) (lf 647235)) (node (lf 128108608430249) (lf 8781650066171335786528) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14429708439) (lf 3490133) (lf 14429708439) (lf 14429708439)) (node (lf 483379) (lf 8412616109902717845544) (lf 483379) (lf 483379)) (node (lf 102762974726248130400632852) (lf 8191246158425383026700) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372026984762366017710) (lf 103359462277180) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 103914386186389) (lf 878294296514854936) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819325083) (lf 9298240000213807661152) (lf 12819325083) (lf 12819325083)) (node (lf 105180088500219139439820828) (lf 8560136005003482988558) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16712114389) (lf 1071984262045827152) (lf 16712114389) (lf 16712114389))) (node (node (lf 106113677893785) (lf 1026927929101942830) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362477601) (lf 98417297195044) (lf 4362477601) (lf 4362477601)) (node (lf 59930162520101) (lf 6493974574551758274586) (lf 59930162520101) (lf 59930162520101)) (lf 140204578824383)))) (node (node (node (node (lf 1204357) (lf 8389533793) (lf 1204357) (lf 1204357)) (node (lf 10773348921001831055364) (lf 963877535123947578) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 55531042054213) (lf 108863664209988) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008067021611172) (lf 8117414153830718210074) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 3288604685) (lf 3473719) (lf 3288604685) (lf 3288604685)) (node (lf 26941189316623) (lf 8265006119719660945432) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436448781) (lf 720652911562194956) (lf 5436448781) (lf 5436448781)) (node (lf 1941739) (lf 90165859713060) (lf 1941739) (lf 1941739))) (node (node (lf 50029859676187) (lf 3391845) (lf 50029859676187) (lf 50029859676187)) (node (lf 93696104730989123072213014) (lf 8855337977568157040698) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1108007568553951382) (lf 8781650055176219508748) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 62129722499121) (lf 1044943972181000260) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 52228882915343) (lf 878307490923020316) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953559227) (lf 1112485874379390988) (lf 12953559227) (lf 12953559227)) (node (lf 53332690001951) (lf 693635711039127572) (lf 53332690001951) (lf 53332690001951)) (lf 136905641238713))) (node (node (node (lf 4630618117) (lf 3326217) (lf 4630618117) (lf 4630618117)) (node (lf 15503532199) (lf 1144021520621748288) (lf 15503532199) (lf 15503532199)) (node (lf 8486466157489704943750) (lf 135804584968272) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243941) (lf 738678305187987488) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 46732801155093) (lf 3522881) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452239) (lf 9371657643955939688476) (lf 16040452239) (lf 16040452239)) (node (lf 6375989319) (lf 7305703363693911605260) (lf 6375989319) (lf 6375989319)) (node (lf 13429788193594314358860) (lf 999895880608284720) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 18143888236557) (lf 3260783) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515577) (lf 8412670170690432434248) (lf 1515577) (lf 1515577)) (node (lf 66526426865737) (lf 8559982882616152113166) (lf 66526426865737) (lf 66526426865737)) (node (lf 958547) (lf 108857557385286) (lf 958547) (lf 958547))) (node (node (lf 122608365592731) (lf 954870333990141982) (lf 122608365592731) (lf 122608365592731)) (node (lf 16980091037) (lf 1071955127001006092) (lf 16980091037) (lf 16980091037)) (node (lf 9371954918370892693662) (lf 792714902841458708) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 16846119099))) (node (node (node (lf 891803995751956615) (lf 3522841) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 128105521160357) (lf 1135023667417153620) (lf 128105521160357) (lf 128105521160357)) (node (lf 5973352521) (lf 639588118806249484) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642281) (lf 87966299488288) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7822230220957885309074) (lf 3244363) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11879702697) (lf 9150611967044938924060) (lf 11879702697) (lf 11879702697)) (node (lf 6107603027) (lf 8781496932788888633356) (lf 6107603027) (lf 6107603027)) (node (lf 69826438291503) (lf 990888681219489840) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 51129237020685) (lf 3219847) (lf 51129237020685) (lf 51129237020685)) (node (lf 16711688377) (lf 9298239987019668127816) (lf 16711688377) (lf 16711688377)) (node (lf 14832853147) (lf 6936768483318561112078) (lf 14832853147) (lf 14832853147)) (node (lf 8389599349) (lf 122052099637328) (lf 8389599349) (lf 8389599349))) (node (node (lf 35736342732825) (lf 1026927928699289640) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114341567) (lf 990890334245060628) (lf 17114341567) (lf 17114341567)) (node (lf 123710025212065) (lf 1062930883168206868) (lf 123710025212065) (lf 123710025212065)) (lf 139104664395965))) (node (node (node (lf 113261375774854) (lf 3457321) (lf 113261375774854) (lf 113261375774854)) (node (lf 1941669) (lf 1035953271707844708) (lf 1941669) (lf 1941669)) (node (lf 876635) (lf 8781316788803793485836) (lf 876635) (lf 876635)) (node (lf 136904835899593) (lf 792723699739787300) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5972893719) (lf 3424599) (lf 5972893719) (lf 5972893719)) (node (lf 1466515) (lf 9371846801737359360040) (lf 1466515) (lf 1466515)) (node (lf 134155184283858) (lf 76971720179724) (lf 134155184283858) (lf 134155184283858)) (node (lf 9372022478413690945710) (lf 1062952873400762428) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 121508719730843) (lf 878307490654584856) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026805) (lf 9150621013826612281444) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053766813) (lf 1044913185855406094) (lf 139103053766813) (lf 139103053766813)) (lf 16980549813)) (node (node (lf 864779649745649816) (lf 1144021519413788718) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115557171377) (lf 98418102501424) (lf 106115557171377) (lf 106115557171377)) (node (lf 64328745918501) (lf 720660608680460314) (lf 64328745918501) (lf 64328745918501)) (lf 1148555360443547838)))) (node (node (node (node (lf 1597575) (lf 8121098305) (lf 1597575) (lf 1597575)) (node (lf 12148088997) (lf 1116999922454822970) (lf 12148088997) (lf 12148088997)) (node (lf 97926681115943859833552900) (lf 12013207620) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 108203214782563847118798886) (lf 891797393983979546) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 663585) (lf 3391803) (lf 663585) (lf 663585)) (node (lf 91277957943850287122137102) (lf 9371846792941266337816) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7315628109) (lf 6493992581253686394892) (lf 7315628109) (lf 7315628109)) (node (lf 1925347) (lf 1062939679261327396) (lf 1925347) (lf 1925347))) (node (node (lf 85232590957989897477251082) (lf 3408231) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515671) (lf 8855337980866691924032) (lf 1515671) (lf 1515671)) (node (lf 53332287348821) (lf 5682263785514463297550) (lf 53332287348821) (lf 53332287348821)) (node (lf 7583965233) (lf 122052099571780) (lf 7583965233) (lf 7583965233))) (node (node (lf 86441664369572614550765582) (lf 1008892084880957468) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12685107357) (lf 135799081828364) (lf 12685107357) (lf 12685107357)) (node (lf 105784551419033653416149022) (lf 8117261028144852451348) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 1121531563521933496))) (node (node (node (lf 10000375941) (lf 3260685) (lf 10000375941) (lf 10000375941)) (node (lf 15503581351) (lf 1026930679290298440) (lf 15503581351) (lf 15503581351)) (node (lf 57729259987013) (lf 135805658841168) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642343) (lf 7305703374689027883040) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 83418980840616371656237074) (lf 3227973) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1450033) (lf 9298023790048298139676) (lf 1450033) (lf 1450033)) (node (lf 6375989263) (lf 8191147079233580695564) (lf 6375989263) (lf 6375989263)) (node (lf 16175177957) (lf 891809488611885104) (lf 16175177957) (lf 16175177957))) (node (node (lf 33537051025429) (lf 3359091) (lf 33537051025429) (lf 33537051025429)) (node (lf 8120639541) (lf 8412679177889687191624) (lf 8120639541) (lf 8120639541)) (node (lf 66526963769369) (lf 720654010268516366) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056437) (lf 1062958370958999622) (lf 2056437) (lf 2056437))) (node (node (lf 8191210140627843104918) (lf 1080971123556745246) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592303) (lf 1112477078420455438) (lf 4362592303) (lf 4362592303)) (node (lf 53332690051153) (lf 8707655917696434176020) (lf 53332690051153) (lf 53332690051153)) (lf 8389566573))) (node (node (node (lf 4899282969) (lf 3277083) (lf 4899282969) (lf 4899282969)) (node (lf 1044931881915957412) (lf 1026938375871692886) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1646790) (lf 8707502790911056789516) (lf 1646790) (lf 1646790)) (node (lf 132506789404901) (lf 891800692518862880) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1237015) (lf 3178833) (lf 1237015) (lf 1237015)) (node (lf 132503030849705) (lf 9372080982320913285148) (lf 132503030849705) (lf 132503030849705)) (node (lf 1744981) (lf 990868890010025996) (lf 1744981) (lf 1744981)) (node (lf 110621361578709332299202606) (lf 8191345257408394657840) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 85837127663781805736280084) (lf 3473789) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1531963) (lf 8265105231896812109908) (lf 1531963) (lf 1531963)) (node (lf 16846119067) (lf 8117360104038119899150) (lf 16846119067) (lf 16846119067)) (node (lf 8389566565) (lf 999920069864292432) (lf 8389566565) (lf 8389566565))) (node (node (lf 6509830169) (lf 1116999921246863400) (lf 6509830169) (lf 6509830169)) (node (lf 12819226783) (lf 135800021352474) (lf 12819226783) (lf 12819226783)) (node (lf 15101296800) (lf 990873288056635412) (lf 15101296800) (lf 15101296800)) (lf 1139548161054572732))) (node (node (node (lf 2214715405) (lf 3457327) (lf 2214715405) (lf 2214715405)) (node (lf 12685025445) (lf 1144039662764933220) (lf 12685025445) (lf 12685025445)) (node (lf 1794253) (lf 693631312992616460) (lf 1794253) (lf 1794253)) (node (lf 136905372803241) (lf 8560081973902582349860) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5972959257) (lf 3178845) (lf 5972959257) (lf 5972959257)) (node (lf 93091568025198314593337364) (lf 8855473075661373751336) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364884) (lf 1062926485121794060) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856946257) (lf 8707755018878469062716) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 103914654638221) (lf 1008913529116033048) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860085) (lf 9298276037806919712880) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890863261) (lf 78071231807502) (lf 123709890863261) (lf 123709890863261)) (lf 9298276040562678857908)) (node (node (lf 1335331) (lf 954870335466537012) (lf 1335331) (lf 1335331)) (node (lf 7121298999747529801888) (lf 990890336124108848) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 107598382910851810972958756) (lf 7305649328194964455450) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 8523849841))))) (node (node (node (node (node (lf 155653) (lf 8523817025) (lf 155653) (lf 155653)) (node (lf 1859747) (lf 1080971125033140276) (lf 1859747) (lf 1859747)) (node (lf 869298094524989600) (lf 103358656905267) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 134706081112293) (lf 792718202718519322) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 663567) (lf 3424565) (lf 663567) (lf 663567)) (node (lf 15906250893) (lf 1117024662070427760) (lf 15906250893) (lf 15906250893)) (node (lf 1794243) (lf 8191048000041778364428) (lf 1794243) (lf 1794243)) (node (lf 8855486620552901755048) (lf 90165322743844) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 87971199107220) (lf 3342685) (lf 87971199107220) (lf 87971199107220)) (node (lf 6936804533563976614036) (lf 9371846805035894243374) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 1062926485121859596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584210993) (lf 1044938474622943292) (lf 7584210993) (lf 7584210993))) (node (node (lf 121508719730829) (lf 1135014318682636312) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570810909) (lf 1112473779751305228) (lf 68723570810909) (lf 68723570810909)) (node (lf 8265136760400524181660) (lf 1071934784022380558) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 2040055))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 963877535526600768) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848834) (lf 135805658841156) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 131407277777063) (lf 1062934181703188506) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10134659219) (lf 3277117) (lf 10134659219) (lf 10134659219)) (node (lf 97318524477583) (lf 9150548914451132366872) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906480269) (lf 8117306059743079727116) (lf 15906480269) (lf 15906480269)) (node (lf 68727060930661) (lf 8191201142220318539824) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 837756402579759250) (lf 3195245) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564839) (lf 9371954901322555981888) (lf 1564839) (lf 1564839)) (node (lf 53332287348761) (lf 8117234003248553295886) (lf 53332287348761) (lf 53332287348761)) (node (lf 1085498367919587504) (lf 127550328864836) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 88521357582479) (lf 1135014318951071772) (lf 88521357582479) (lf 88521357582479)) (node (lf 139101174472885) (lf 76973800554508) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202833862815) (lf 720657309608706068) (lf 140202833862815) (lf 140202833862815)) (lf 8523833403))) (node (node (node (lf 581639) (lf 3227925) (lf 581639) (lf 581639)) (node (lf 3288670245) (lf 1144024269602144328) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 5903597691702104670220) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642341) (lf 8707655924293503942688) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 99516339658901) (lf 3211591) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446959) (lf 9371846795140289593372) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040845519) (lf 7305757406889440149516) (lf 16040845519) (lf 16040845519)) (node (lf 1957999) (lf 8781541988576371720240) (lf 1957999) (lf 1957999))) (node (node (lf 18143888187405) (lf 3375481) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120639513) (lf 8486529204579442917448) (lf 8120639513) (lf 8120639513)) (node (lf 6241869907) (lf 8560009904213916385294) (lf 6241869907) (lf 6241869907)) (node (lf 2056419) (lf 8560280150977884684358) (lf 2056419) (lf 2056419))) (node (node (lf 18144022470681) (lf 878300894658461736) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523341883) (lf 98415820800014) (lf 8523341883) (lf 8523341883)) (node (lf 6510338081) (lf 8560136008302017871892) (lf 6510338081) (lf 6510338081)) (lf 68726792364093))) (node (node (node (lf 1155085) (lf 3473695) (lf 1155085) (lf 1155085)) (node (lf 128655344124066) (lf 1144031966183538774) (lf 128655344124066) (lf 128655344124066)) (node (lf 647245) (lf 6936642381429482881036) (lf 647245) (lf 647245)) (node (lf 132506789404841) (lf 1062937480238071840) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10268893319) (lf 3375445) (lf 10268893319) (lf 10268893319)) (node (lf 132504104607913) (lf 7084360464600666636328) (lf 132504104607913) (lf 132504104607913)) (node (lf 51132995510293) (lf 891789697402585100) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203773485231) (lf 8781695110963702595632) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 103914654638235) (lf 107215269134347) (lf 103914654638235) (lf 103914654638235)) (node (lf 105016045559963) (lf 9371954913417183887446) (lf 105016045559963) (lf 105016045559963)) (node (lf 51132995575837) (lf 7305757407988951777294) (lf 51132995575837) (lf 51132995575837)) (node (lf 7852433461) (lf 1062971565098647632) (lf 7852433461) (lf 7852433461))) (node (node (lf 106113677910169) (lf 954870335063883822) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738221944865) (lf 135800424103968) (lf 35738221944865) (lf 35738221944865)) (node (lf 15504007331) (lf 8191345242015231868948) (lf 15504007331) (lf 15504007331)) (lf 8523735135)))) (node (node (node (node (lf 548883) (lf 8389599345) (lf 548883) (lf 548883)) (node (lf 55528894275589) (lf 878307492936286266) (lf 55528894275589) (lf 55528894275589)) (node (lf 1630403) (lf 103366106153020) (lf 1630403) (lf 1630403)) (node (lf 1062977070778040484) (lf 8781442897289941483546) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 270349) (lf 3359031) (lf 270349) (lf 270349)) (node (lf 15906349197) (lf 1144050657881211000) (lf 15906349197) (lf 15906349197)) (node (lf 5436448837) (lf 6936696424625011425292) (lf 5436448837) (lf 5436448837)) (node (lf 7449976939) (lf 1071946878650187812) (lf 7449976939) (lf 7449976939))) (node (node (lf 101165808427156) (lf 3318163) (lf 101165808427156) (lf 101165808427156)) (node (lf 9002857884217955877012) (lf 9372026952319524274228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 8707854071681992327180) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129722695729) (lf 108857020432452) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 18144022454287) (lf 878297595318222876) (lf 18144022454287) (lf 18144022454287)) (node (lf 11658900734477227950108) (lf 792710503654096908) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 9298167940976408625308) (lf 5903651739295679725588) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 2039929))) (node (node (node (lf 565253) (lf 3383707) (lf 565253) (lf 565253)) (node (lf 11342766243) (lf 1080971125838446656) (lf 11342766243) (lf 11342766243)) (node (lf 127007083520135) (lf 16576610384) (lf 127007083520135) (lf 127007083520135)) (node (lf 9076870068535266164902) (lf 6493992592248802672672) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1220629) (lf 3375425) (lf 1220629) (lf 1220629)) (node (lf 131403519221903) (lf 9298239960631389061144) (lf 131403519221903) (lf 131403519221903)) (node (lf 6376005711) (lf 8781388846397831544844) (lf 6376005711) (lf 6376005711)) (node (lf 13429734148749317144652) (lf 96762392510512) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 981886983952621714) (lf 3342701) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2023591) (lf 9372026958916594040896) (lf 2023591) (lf 2023591)) (node (lf 53332287332425) (lf 693632413309550606) (lf 53332287332425) (lf 53332287332425)) (node (lf 132506990739632) (lf 1044957166320730180) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 87421577519247) (lf 878304192522305566) (lf 87421577519247) (lf 87421577519247)) (node (lf 12685058205) (lf 999897532962947084) (lf 12685058205) (lf 12685058205)) (node (lf 8265145767599913156766) (lf 738671708655091732) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 16980598971))) (node (node (node (lf 13355835527) (lf 3375385) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402149) (lf 1035944475614822484) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436416069) (lf 639588117464072204) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738601) (lf 846764696245076000) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 117110136348821) (lf 3342663) (lf 117110136348821) (lf 117110136348821)) (node (lf 7583703081) (lf 9150593952646429409308) (lf 7583703081) (lf 7583703081)) (node (lf 7584096337) (lf 8191201122429109239820) (lf 7584096337) (lf 7584096337)) (node (lf 62129856897071) (lf 1044931877553176624) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 51129505521677) (lf 3506553) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711622837) (lf 9150620998433449492552) (lf 16711622837) (lf 16711622837)) (node (lf 14967087323) (lf 738668409583337486) (lf 14967087323) (lf 14967087323)) (node (lf 1728691) (lf 8781650087062056714310) (lf 1728691) (lf 1728691))) (node (node (lf 53328528793625) (lf 954870334661230632) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575611) (lf 98416223354900) (lf 12953575611) (lf 12953575611)) (node (lf 6510321745) (lf 990873288056537108) (lf 6510321745) (lf 6510321745)) (lf 139105067049149))) (node (node (node (lf 3154370575) (lf 3326245) (lf 3154370575) (lf 3154370575)) (node (lf 1941681) (lf 1117015865977405536) (lf 1941681) (lf 1941681)) (node (lf 745551) (lf 8117234002149041668108) (lf 745551) (lf 745551)) (node (lf 136905372803301) (lf 8707908125872637149216) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14429642887) (lf 3539285) (lf 14429642887) (lf 14429642887)) (node (lf 1482931) (lf 8486403086197690269736) (lf 1482931) (lf 1482931)) (node (lf 102762974726248130400518164) (lf 8560181039900245147660) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8855513644349823500462) (lf 103359999148092) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 121506572230805) (lf 878297595049787416) (lf 121506572230805) (lf 121506572230805)) (node (lf 16845856923) (lf 9372026976508780085344) (lf 16845856923) (lf 16845856923)) (node (lf 105181121531399715726917660) (lf 8707709957593427836942) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16712114357) (lf 1071986461069115472) (lf 16712114357) (lf 16712114357))) (node (node (lf 123705863938201) (lf 1080971124630487086) (lf 123705863938201) (lf 123705863938201)) (node (lf 96716463925156082222497824) (lf 135800692539428) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 59930430971973) (lf 6936696432321592819738) (lf 59930430971973) (lf 59930430971973)) (lf 140203773386943)))) (node (node (node (node (lf 1597573) (lf 8389533761) (lf 1597573) (lf 1597573)) (node (lf 10773348927598900822020) (lf 1008913531397734458) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681115943860034904130) (lf 135802974158916) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892455) (lf 84667764604954) (lf 1892455) (lf 1892455))) (node (node (lf 5436088333) (lf 3506487) (lf 5436088333) (lf 5436088333)) (node (lf 11142112670088899641358) (lf 7822320290746845429784) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6241755205) (lf 8117288045344570212364) (lf 6241755205) (lf 6241755205)) (node (lf 16040943843) (lf 990882084149657636) (lf 16040943843) (lf 16040943843))) (node (node (lf 32437673615379) (lf 3457381) (lf 32437673615379) (lf 32437673615379)) (node (lf 1515699) (lf 9371846811632964010042) (lf 1515699) (lf 1515699)) (node (lf 1108003719927611542) (lf 8707908114877520871436) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7584161873) (lf 1062958370958917700) (lf 7584161873) (lf 7584161873))) (node (node (lf 86440483642843358226989070) (lf 900827138327379996) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 106115557187741) (lf 846775145632071692) (lf 106115557187741) (lf 106115557187741)) (node (lf 69825498701855) (lf 7305604288900155785236) (lf 69825498701855) (lf 69825498701855)) (lf 136905708437736))) (node (node (node (lf 2483200005) (lf 3178765) (lf 2483200005) (lf 2483200005)) (node (lf 11745419427) (lf 954873085252239432) (lf 11745419427) (lf 11745419427)) (node (lf 1646665) (lf 129754385449040) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 8560027928508030550048) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46732801187861) (lf 3547567) (lf 46732801187861) (lf 46732801187861)) (node (lf 131403384938639) (lf 7084360458003596869660) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449731143) (lf 792710505600253964) (lf 7449731143) (lf 7449731143)) (node (lf 139104396091627) (lf 1044931877553078320) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 33537319477275) (lf 3285391) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362543157) (lf 9298113886230101524552) (lf 4362543157) (lf 4362543157)) (node (lf 48933972287513) (lf 6051252710184853962766) (lf 48933972287513) (lf 48933972287513)) (node (lf 811091) (lf 990900775847329862) (lf 811091) (lf 811091))) (node (node (lf 122606218043535) (lf 963877533244899358) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401697948) (lf 1112519959240359948) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9371950412022486253726) (lf 792714903646765076) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9372081034554964132026))) (node (node (node (lf 335897) (lf 3162395) (lf 335897) (lf 335897)) (node (lf 128105521225897) (lf 1144030866671910996) (lf 128105521225897) (lf 128105521225897)) (node (lf 7047094345) (lf 8117206980551277395980) (lf 7047094345) (lf 7047094345)) (node (lf 62129453998121) (lf 990879885126303776) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7822230218758660702340) (lf 3260747) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953460911) (lf 9372026939125384740892) (lf 12953460911) (lf 12953460911)) (node (lf 14430150867) (lf 891789696731480076) (lf 14430150867) (lf 14430150867)) (node (lf 110621361578709332567834702) (lf 999895880608448560) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 51131384569877) (lf 3375485) (lf 51131384569877) (lf 51131384569877)) (node (lf 12416524441) (lf 9372026963314640552008) (lf 12416524441) (lf 12416524441)) (node (lf 16846151899) (lf 792711604306575374) (lf 16846151899) (lf 16846151899)) (node (lf 8121131109) (lf 127550328864848) (lf 8121131109) (lf 8121131109))) (node (node (lf 4362346525) (lf 1035935127954047016) (lf 4362346525) (lf 4362346525)) (node (lf 12819325103) (lf 1112510064172433428) (lf 12819325103) (lf 12819325103)) (node (lf 15101313244) (lf 891794095449096212) (lf 15101313244) (lf 15101313244)) (lf 139104127525053))) (node (node (node (lf 113261375897743) (lf 3522857) (lf 113261375897743) (lf 113261375897743)) (node (lf 1548429) (lf 1080989267981631588) (lf 1548429) (lf 1548429)) (node (lf 99740291233317385855844362) (lf 5903651734897633214476) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 136904835899561) (lf 792723700276658212) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 2214797333) (lf 3490135) (lf 2214797333) (lf 2214797333)) (node (lf 1482805) (lf 8486529186987256873000) (lf 1482805) (lf 1482805)) (node (lf 120960574963860) (lf 990868890010124300) (lf 120960574963860) (lf 120960574963860)) (node (lf 1974385) (lf 891816085681651772) (lf 1974385) (lf 1974385))) (node (node (lf 88521223348365) (lf 900827138058944536) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222026781) (lf 9150666049822886068324) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890928845) (lf 1062927584633323534) (lf 123709890928845) (lf 123709890928845)) (lf 16443547861)) (node (node (lf 1008894837821505688) (lf 878304193998700596) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115557171361) (lf 135801497845808) (lf 106115557171361) (lf 106115557171361)) (node (lf 59930162274341) (lf 8117288053041151606810) (lf 59930162274341) (lf 59930162274341)) (lf 1148553160883421374)))) (node (node (node (node (lf 1335443) (lf 8120967233) (lf 1335443) (lf 1335443)) (node (lf 15369314469) (lf 1135014320964337722) (lf 15369314469) (lf 15369314469)) (node (lf 1630279) (lf 16576610372) (lf 1630279) (lf 1630279)) (node (lf 108203214755541699262988326) (lf 84668301574170) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 663601) (lf 3440955) (lf 663601) (lf 663601)) (node (lf 11142328850567594819598) (lf 7896161310237346398232) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6241755149) (lf 6936714439023520940044) (lf 6241755149) (lf 6241755149)) (node (lf 1941613) (lf 1071946878650286116) (lf 1941613) (lf 1941613))) (node (node (lf 85232590957988797898440714) (lf 3457383) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2023609) (lf 9371846814931498893376) (lf 2023609) (lf 2023609)) (node (lf 48934106603593) (lf 6493920524759159963662) (lf 48934106603593) (lf 48934106603593)) (node (lf 132507192107241) (lf 127550328799300) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88521357615255) (lf 1008913529384468508) (lf 88521357615255) (lf 88521357615255)) (node (lf 16980091067) (lf 891811141905858572) (lf 16980091067) (lf 16980091067)) (node (lf 105785658228184424664121374) (lf 8559982885914686996500) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 136905708339384))) (node (node (node (lf 11074117765) (lf 3293453) (lf 11074117765) (lf 11074117765)) (node (lf 15503515783) (lf 1035937878545055816) (lf 15503515783) (lf 15503515783)) (node (lf 4899528773) (lf 1112511168515915868) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243881) (lf 792721500716531744) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 83418980840614172431630340) (lf 3260741) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737416622121) (lf 7822320292945868685340) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449731087) (lf 8560081960708442816524) (lf 7449731087) (lf 7449731087)) (node (lf 16980517101) (lf 891809489148756016) (lf 16980517101) (lf 16980517101))) (node (node (lf 51129237069845) (lf 3391859) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362543145) (lf 9371909869724328706120) (lf 4362543145) (lf 4362543145)) (node (lf 66526426767385) (lf 7305631307199385174030) (lf 66526426767385) (lf 66526426767385)) (node (lf 2007267) (lf 1071965570347958342) (lf 2007267) (lf 2007267))) (node (node (lf 8191210140627843104910) (lf 1116999920575774750) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592287) (lf 806234502782550030) (lf 4362592287) (lf 4362592287)) (node (lf 6510338141) (lf 8781442893991406600212) (lf 6510338141) (lf 6510338141)) (lf 8389566557))) (node (node (node (lf 9740205152083657146372) (lf 3490077) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 1044936279962468516) (lf 1035945575126450262) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15570903238) (lf 8781289767206029213708) (lf 15570903238) (lf 15570903238)) (node (lf 136904835916005) (lf 87966836457504) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2080579607) (lf 3211601) (lf 2080579607) (lf 2080579607)) (node (lf 132504104607919) (lf 7822320294045380313118) (lf 132504104607919) (lf 132504104607919)) (node (lf 48933972369477) (lf 999876089398984716) (lf 48933972369477) (lf 48933972369477)) (node (lf 140203907735783) (lf 8707854091473201627184) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 85837127663781805736280076) (lf 3539325) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11584834534455804051482) (lf 9150548947436481200212) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1810525) (lf 8191147080333092323342) (lf 1810525) (lf 1810525)) (node (lf 8389566549) (lf 1044956066809086032) (lf 8389566549) (lf 8389566549))) (node (node (lf 53330676293657) (lf 1135014319756378152) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325167) (lf 1112510064575086618) (lf 17114325167) (lf 17114325167)) (node (lf 6913040483) (lf 999880487445594132) (lf 6913040483) (lf 6913040483)) (lf 1139548160517701820))) (node (node (node (lf 3288457229) (lf 3506479) (lf 3288457229) (lf 3288457229)) (node (lf 11879620749) (lf 1080990367493259366) (lf 11879620749) (lf 11879620749)) (node (lf 1925325) (lf 7305604284502109274124) (lf 1925325) (lf 1925325)) (node (lf 132506789159081) (lf 8781442902787499622436) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 84628054252200188107210772) (lf 3195229) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 93091568007182266614972436) (lf 9150620980841263448104) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134155184283796) (lf 1071933684510752780) (lf 134155184283796) (lf 134155184283796)) (node (lf 62129856946225) (lf 8781541995173441486908) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 121506840682637) (lf 1026927927625547800) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570860061) (lf 806222408020246540) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218653) (lf 990869989521752078) (lf 139103322218653) (lf 139103322218653)) (lf 991351)) (node (node (lf 11208532131) (lf 963877534721294388) (lf 11208532131) (lf 11208532131)) (node (lf 869299194305118384) (lf 1112510066051481648) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 107598678058756990325784612) (lf 738675006653104154) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 8523849825))))) (node (node (node (node (node (lf 286725) (lf 8523751521) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 1116999922052169780) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 103366106054716) (lf 1597507) (lf 1597507)) (node (lf 130307766132901) (lf 8117360110635189665818) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 3288604687) (lf 3473717) (lf 3288604687) (lf 3288604687)) (node (lf 12684927117) (lf 1135039060579942512) (lf 12684927117) (lf 12684927117)) (node (lf 1925315) (lf 8707556834106585333772) (lf 1925315) (lf 1925315)) (node (lf 9150634525732254580904) (lf 90165859614756) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 828750302635278484) (lf 3162463) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9002857885867424759972) (lf 8855301945472603127860) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511405016791359471638) (lf 1071933684510818316) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 62129856716849) (lf 1062952873400860732) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 8117414157133615939724) (lf 1144021517937393688) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11658630518499585720348) (lf 806232303625043980) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 9298167940976811344028) (lf 999877188910776334) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 2089207))) (node (node (node (lf 106501) (lf 3326211) (lf 106501) (lf 106501)) (node (lf 3154452519) (lf 1008913531800387648) (lf 3154452519) (lf 3154452519)) (node (lf 98530627489893313900199942) (lf 108863664291910) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 1071941381092147226) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10403094675) (lf 3309885) (lf 10403094675) (lf 10403094675)) (node (lf 131403519221927) (lf 8855446045267516456984) (lf 131403519221927) (lf 131403519221927)) (node (lf 129757137707148) (lf 8191093036038052151308) (lf 129757137707148) (lf 129757137707148)) (node (lf 68726792429645) (lf 8707709976285125509168) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 981871590655615122) (lf 3244397) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564823) (lf 8855464081656258527296) (lf 1564823) (lf 1564823)) (node (lf 66526426882121) (lf 6493947546356924235790) (lf 66526426882121) (lf 66526426882121)) (node (lf 1085498367919587504) (lf 129749620555844) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 122606352326807) (lf 1144021518205829148) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953559197) (lf 135799081926668) (lf 12953559197) (lf 12953559197)) (node (lf 122610245099679) (lf 8117288049742616723476) (lf 122610245099679) (lf 122610245099679)) (lf 17114833147))) (node (node (node (lf 4764852231) (lf 3277077) (lf 4764852231) (lf 4764852231)) (node (lf 7046766629) (lf 963886881576763476) (lf 7046766629) (lf 7046766629)) (node (lf 7047028807) (lf 6051171644292049518604) (lf 7047028807) (lf 7047028807)) (node (lf 62129454227529) (lf 8781442900588476366880) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 117108525703317) (lf 3227975) (lf 117108525703317) (lf 117108525703317)) (node (lf 7583703087) (lf 9298113862040845713436) (lf 7583703087) (lf 7583703087)) (node (lf 14966972559) (lf 846753701128798220) (lf 14966972559) (lf 14966972559)) (node (lf 62129856929895) (lf 96762929479728) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 33537319477269) (lf 3408249) (lf 33537319477269) (lf 33537319477269)) (node (lf 12953526453) (lf 8855464086054305038408) (lf 12953526453) (lf 12953526453)) (node (lf 8255152219) (lf 8707583856803861233678) (lf 8255152219) (lf 8255152219)) (node (lf 2056403) (lf 8707854103567829532742) (lf 2056403) (lf 2056403))) (node (node (lf 2214846493) (lf 878304193193394216) (lf 2214846493) (lf 2214846493)) (node (lf 4228243487) (lf 135799216144398) (lf 4228243487) (lf 4228243487)) (node (lf 53332555800657) (lf 891794094777991188) (lf 53332555800657) (lf 53332555800657)) (lf 114852565098911132447113276))) (node (node (node (lf 9887797112474035109892) (lf 3490079) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1450149) (lf 1026943873429831776) (lf 1450149) (lf 1450149)) (node (lf 745549) (lf 666609715228344332) (lf 745549) (lf 745549)) (node (lf 136904835915977) (lf 1071944679627030560) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14429659287) (lf 3391829) (lf 14429659287) (lf 14429659287)) (node (lf 1080969475564880040) (lf 7084387486198430908456) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 102762974726248130400632900) (lf 891789697939456012) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203773452463) (lf 8781713125362212110384) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 121506840682651) (lf 878287699444989976) (lf 121506840682651) (lf 121506840682651)) (node (lf 12685107355) (lf 9150621006130030886998) (lf 12685107355) (lf 12685107355)) (node (lf 68725718556701) (lf 846754800640425998) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980582645) (lf 1071978764487606352) (lf 16980582645) (lf 16980582645))) (node (node (lf 123705863954585) (lf 963877534318641198) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362575921) (lf 98417297096740) (lf 4362575921) (lf 4362575921)) (node (lf 8634112179769926238370) (lf 8560280123490093989908) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 8523735103)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8389599329) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773132748219717271556) (lf 900827140340645946) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1728707) (lf 135802303152188) (lf 1728707) (lf 1728707)) (node (lf 1099005867797004452) (lf 846761396904886298) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 401421) (lf 3408183) (lf 401421) (lf 401421)) (node (lf 1062952877964951692) (lf 1144052856904466556) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 6241787981) (lf 720652910756888588) (lf 6241787981) (lf 6241787981)) (node (lf 7449960547) (lf 891802891542118436) (lf 7449960547) (lf 7449960547))) (node (node (lf 1269787) (lf 3514795) (lf 1269787) (lf 1269787)) (node (lf 466983) (lf 8855301948771138011194) (lf 466983) (lf 466983)) (node (lf 122609976533143) (lf 8560289126291302236172) (lf 122609976533143) (lf 122609976533143)) (node (lf 7584194641) (lf 108857557303364) (lf 7584194641) (lf 7584194641))) (node (node (lf 52229017165851) (lf 878300893853155356) (lf 52229017165851) (lf 52229017165851)) (node (lf 11658900736126696718364) (lf 806241099718197260) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1826911) (lf 6493947549655459119124) (lf 1826911) (lf 1826911)) (lf 8121032793))) (node (node (node (lf 1409392645) (lf 3178761) (lf 1409392645) (lf 1409392645)) (node (lf 11745435815) (lf 1116999922857476160) (lf 11745435815) (lf 11745435815)) (node (lf 7896134315035445444742) (lf 135804450734160) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870067985174806694) (lf 6936714450018637217824) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 29139004497941) (lf 3408193) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745419407) (lf 7895918118056491204636) (lf 11745419407) (lf 11745419407)) (node (lf 7449747535) (lf 6936768482219049484300) (lf 7449747535) (lf 7449747535)) (node (lf 13429788193594314408012) (lf 96762929381424) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1286173) (lf 3162479) (lf 1286173) (lf 1286173)) (node (lf 2023575) (lf 9298276011418640646208) (lf 2023575) (lf 2023575)) (node (lf 66526963769429) (lf 693632413846421518) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007733) (lf 1062977062656868420) (lf 1007733) (lf 1007733))) (node (node (lf 105014032031887) (lf 878307491057238046) (lf 105014032031887) (lf 105014032031887)) (node (lf 16980091061) (lf 1112511163147206668) (lf 16980091061) (lf 16980091061)) (node (lf 9371954918371161194654) (lf 8117306064141126238228) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 17114816747))) (node (node (node (lf 13355901063) (lf 3408153) (lf 13355901063) (lf 13355901063)) (node (lf 128104984289447) (lf 1080980471888609364) (lf 128104984289447) (lf 128104984289447)) (node (lf 5973286981) (lf 7305550241306580729868) (lf 5973286981) (lf 5973286981)) (node (lf 57731139051561) (lf 8117414157129253093408) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 6641530511650192507012) (lf 3162443) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7583834161) (lf 9298167905236374257692) (lf 7583834161) (lf 7583834161)) (node (lf 101553901350691461298487368) (lf 8560136003903971360780) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 69826572574767) (lf 1062946276331094064) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 51131384602653) (lf 3539321) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953526441) (lf 9371981927318366765128) (lf 12953526441) (lf 12953526441)) (node (lf 14832853203) (lf 8560027918612425900046) (lf 14832853203) (lf 14832853203)) (node (lf 9224480056518695862450) (lf 8707908146763358076998) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4362346527) (lf 963877533915988008) (lf 4362346527) (lf 4362346527)) (node (lf 12953575599) (lf 135799618699284) (lf 12953575599) (lf 12953575599)) (node (lf 6510321697) (lf 999880487445495828) (lf 6510321697) (lf 6510321697)) (lf 139104664527069))) (node (node (node (lf 95668115988614) (lf 3375401) (lf 95668115988614) (lf 95668115988614)) (node (lf 1548453) (lf 1135030264486920288) (lf 1548453) (lf 1548453)) (node (lf 876623) (lf 8559955859918876213260) (lf 876623) (lf 876623)) (node (lf 132506789388489) (lf 8781713116566119088160) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7895918115861830975622) (lf 3359063) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1532083) (lf 8855337967672552390696) (lf 1532083) (lf 1532083)) (node (lf 121510330785941) (lf 8707754992490189996044) (lf 121510330785941) (lf 121510330785941)) (node (lf 9372026984762365821102) (lf 990895278289092668) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 103914386186381) (lf 878300893584719896) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227824150620029082) (lf 9298276029010826690656) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105181121517887267174711324) (lf 78070694838286) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 16980549861) (lf 999920069864292440) (lf 16980549861) (lf 16980549861))) (node (node (lf 123708011454621) (lf 1116999921649516590) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691421857) (lf 98418102403120) (lf 106115691421857) (lf 106115691421857)) (node (lf 59930430971941) (lf 720660607338283034) (lf 59930430971941) (lf 59930430971941)) (lf 1148555360443678942)))) (node (node (node (node (lf 1204359) (lf 8389402689) (lf 1204359) (lf 1204359)) (node (lf 10773348927599102173188) (lf 1026927929907249210) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 97926090784102505085681668) (lf 12013142084) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273482279) (lf 990876586591420442) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 5436219405) (lf 3522871) (lf 5436219405) (lf 5436219405)) (node (lf 11142328850567662002214) (lf 8265042148516679974936) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7315497029) (lf 8707583855704349605900) (lf 7315497029) (lf 7315497029)) (node (lf 16846282987) (lf 999889283538616356) (lf 16846282987) (lf 16846282987))) (node (node (lf 50031738740763) (lf 3539301) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564857) (lf 9150611983537613340730) (lf 1564857) (lf 1564857)) (node (lf 1108007568553853078) (lf 8781695091172493295628) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7584161841) (lf 5906235460) (lf 7584161841) (lf 7584161841))) (node (node (lf 86441664369572614550798358) (lf 954870333855924252) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139101174472891) (lf 1112492471449255948) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825364418591) (lf 693635711844433940) (lf 69825364418591) (lf 69825364418591)) (lf 1121531563521933496))) (node (node (node (lf 4630683653) (lf 3195149) (lf 4630683653) (lf 4630683653)) (node (lf 15503515811) (lf 963880284506996808) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453701) (lf 135805524607056) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273498697) (lf 8707601881097975398432) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 83417800140907063963435012) (lf 3178821) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131404458745999) (lf 9371756723147742019612) (lf 131404458745999) (lf 131404458745999)) (node (lf 5302181903) (lf 792710506137124876) (lf 5302181903) (lf 5302181903)) (node (lf 16980484331) (lf 1062946276330995760) (lf 16980484331) (lf 16980484331))) (node (node (lf 51129505521691) (lf 3309935) (lf 51129505521691) (lf 51129505521691)) (node (lf 3825639465) (lf 9371900862525073948744) (lf 3825639465) (lf 3825639465)) (node (lf 66526426865689) (lf 6493974567954688507918) (lf 66526426865689) (lf 66526426865689)) (node (lf 111830139851395718072385586) (lf 999907975236288582) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 122608365592719) (lf 1008913529518686238) (lf 122608365592719) (lf 122608365592719)) (node (lf 1564735) (lf 806225706689396750) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 792714904183635988) (lf 1843297) (lf 1843297)) (lf 2072701))) (node (node (node (lf 598041) (lf 3195163) (lf 598041) (lf 598041)) (node (lf 828759099802173604) (lf 1008923970718318603) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7047159881) (lf 8190993956846249820172) (lf 7047159881) (lf 7047159881)) (node (lf 66527500509225) (lf 1044923081460056096) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7822230220957683957892) (lf 3293515) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16174686383) (lf 9298275991627431346204) (lf 16174686383) (lf 16174686383)) (node (lf 14698602707) (lf 76971183210508) (lf 14698602707) (lf 14698602707)) (node (lf 110620845065368920025317422) (lf 1062946276331159600) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 51131384569869) (lf 3416479) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711622825) (lf 9372062992111659581512) (lf 16711622825) (lf 16711622825)) (node (lf 14967070875) (lf 792711605111881742) (lf 14967070875) (lf 14967070875)) (node (lf 8121131093) (lf 129749620555856) (lf 8121131093) (lf 8121131093))) (node (node (lf 6509830173) (lf 1080956277062393896) (lf 6509830173) (lf 6509830173)) (node (lf 12819325087) (lf 1112492472388780058) (lf 12819325087) (lf 12819325087)) (node (lf 123709958095008) (lf 8117459186528457113620) (lf 123709958095008) (lf 123709958095008)) (lf 1139548161054703836))) (node (node (node (lf 927837191354310790) (lf 3359023) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1941693) (lf 1117018065000661092) (lf 1941693) (lf 1941693)) (node (lf 1695949) (lf 6493947545257412608012) (lf 1695949) (lf 1695949)) (node (lf 128108474212521) (lf 8117360116132747804708) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 48930482233365) (lf 3539287) (lf 48930482233365) (lf 48930482233365)) (node (lf 33538661720085) (lf 8855464068462118993960) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098999269653364884) (lf 999876089399083020) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856946281) (lf 8117459208518689669180) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 103914654638229) (lf 954870333587488792) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723839311931) (lf 9298276031209849946212) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218709) (lf 891790796914212878) (lf 139103322218709) (lf 139103322218709)) (lf 16443547829)) (node (node (lf 1008911880453079196) (lf 878307492533633076) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115557105825) (lf 98418102566960) (lf 106115557105825) (lf 106115557105825)) (node (lf 107598678076773038304280644) (lf 6493992588950267789338) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 9408965512754617893054)))) (node (node (node (node (lf 1597587) (lf 7584096321) (lf 1597587) (lf 1597587)) (node (lf 12148056197) (lf 1144021520219095098) (lf 12148056197) (lf 12148056197)) (node (lf 56630151028807) (lf 127555362160708) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407277777123) (lf 990876586591518746) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 5436219425) (lf 3506491) (lf 5436219425) (lf 5436219425)) (node (lf 11879702695) (lf 8265096191712208519192) (lf 11879702695) (lf 11879702695)) (node (lf 7315496973) (lf 738667309266403340) (lf 7315496973) (lf 7315496973)) (node (lf 62129722712165) (lf 1071946878650351652) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 85232590957989897410068490) (lf 3539303) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564851) (lf 8855446067257749012544) (lf 1564851) (lf 1564851)) (node (lf 66526426882133) (lf 6936642382528994508814) (lf 66526426882133) (lf 66526426882133)) (node (lf 132507192074417) (lf 129749620490308) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88521357615247) (lf 1026927927893983260) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100906021021) (lf 1112497969007476748) (lf 139100906021021) (lf 139100906021021)) (node (lf 105785658228184424395685918) (lf 6493974571253223391252) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 2056315))) (node (node (node (lf 11074183301) (lf 3326221) (lf 11074183301) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 1080973874818842696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933703852103) (lf 1071986465699643500) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500755017) (lf 792721501253402656) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 83418980840616371454885892) (lf 3293509) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288719401) (lf 8265042150715703230492) (lf 3288719401) (lf 3288719401)) (node (lf 14966972615) (lf 8707655913298387664908) (lf 14966972615) (lf 14966972615)) (node (lf 16175177933) (lf 8117459201921619902512) (lf 16175177933) (lf 16175177933))) (node (node (lf 33537051025421) (lf 3473779) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543129) (lf 8412724213885960978504) (lf 4362543129) (lf 4362543129)) (node (lf 103971162662587912732344344) (lf 720654011073822734) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2007251) (lf 990900775847395398) (lf 2007251) (lf 2007251))) (node (node (lf 8191210140627843072142) (lf 1135014319085289502) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523358271) (lf 806241099852414990) (lf 8523358271) (lf 8523358271)) (node (lf 53332690018385) (lf 846758098370002964) (lf 53332690018385) (lf 53332690018385)) (lf 8389501021))) (node (node (node (lf 106507) (lf 3359007) (lf 106507) (lf 106507)) (node (lf 1044936280432255142) (lf 1080981571400237142) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 15570903238) (lf 5682263784414951669772) (lf 15570903238) (lf 15570903238)) (node (lf 128108608659625) (lf 990879885126402080) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5838675991) (lf 3244369) (lf 5838675991) (lf 5838675991)) (node (lf 12953460905) (lf 8412616104405159706654) (lf 12953460905) (lf 12953460905)) (node (lf 51133264076869) (lf 1044912086343778316) (lf 51133264076869) (lf 51133264076869)) (node (lf 132507192058031) (lf 8781641067768174051376) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 85837127663781805736230924) (lf 3383707) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11585104751533025091634) (lf 9150593983432754987092) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 68725987057749) (lf 8707655914397899292686) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389566517) (lf 1062970465587003472) (lf 8389566517) (lf 8389566517))) (node (node (lf 6510092321) (lf 1144021519011135528) (lf 6510092321) (lf 6510092321)) (node (lf 17114325151) (lf 806241101060374560) (lf 17114325151) (lf 17114325151)) (node (lf 6778806307) (lf 1062930883168305172) (lf 6778806307) (lf 6778806307)) (lf 9335178535360133824700))) (node (node (node (lf 5435940877) (lf 3211569) (lf 5435940877) (lf 5435940877)) (node (lf 15906250917) (lf 1117019164512288870) (lf 15906250917) (lf 15906250917)) (node (lf 1695939) (lf 693631313797922828) (lf 1695939) (lf 1695939)) (node (lf 136904835670185) (lf 846766894463025188) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 88520954929301) (lf 3244381) (lf 88520954929301) (lf 88520954929301)) (node (lf 101716973625493) (lf 9150666016837537234984) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 990868890010189836) (lf 1761367) (lf 1761367)) (node (lf 7584211049) (lf 103359999246396) (lf 7584211049) (lf 7584211049))) (node (node (lf 121508719763613) (lf 1035935126880305176) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738221977629) (lf 1112467182681440268) (lf 35738221977629) (lf 35738221977629)) (node (lf 121510330736797) (lf 999877188910710798) (lf 121510330736797) (lf 121510330736797)) (lf 1040503)) (node (node (lf 1351843) (lf 1008913530995081268) (lf 1351843) (lf 1351843)) (node (lf 869299194305118368) (lf 1112511165563125808) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 107598678076773038304034852) (lf 6936768489915630878746) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 8523849793))))) (node (node (node (node (node (lf 286727) (lf 8523751489) (lf 286727) (lf 286727)) (node (lf 55528894275619) (lf 1135014320561684532) (lf 55528894275619) (lf 55528894275619)) (node (lf 565315) (lf 103362079522876) (lf 565315) (lf 565315)) (node (lf 134705812644005) (lf 8191147086930162090010) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 5436088335) (lf 3506485) (lf 5436088335) (lf 5436088335)) (node (lf 15906349221) (lf 1144046259834699888) (lf 15906349221) (lf 15906349221)) (node (lf 1925339) (lf 6051252709085342334988) (lf 1925339) (lf 1925339)) (node (lf 9150666052578913616040) (lf 990882084149559332) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 101165338640532) (lf 3211615) (lf 101165338640532) (lf 101165338640532)) (node (lf 9002857885867424759956) (lf 9298023803242437673012) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215052822) (lf 8191345237617185357836) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7584194665) (lf 1071960072789819452) (lf 7584194665) (lf 7584194665))) (node (node (lf 8117414157133615890572) (lf 878288799225069596) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11658900736126696767540) (lf 1112477078286237708) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 9298167940976811278492) (lf 8560280120191559106574) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 2023655))) (node (node (node (lf 172037) (lf 3514795) (lf 172037) (lf 172037)) (node (lf 6912548903) (lf 1026927930309902400) (lf 6912548903) (lf 6912548903)) (node (lf 98531217785703672605851654) (lf 135802974240838) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 999883785980543002) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403111059) (lf 3326269) (lf 10403111059) (lf 10403111059)) (node (lf 105015240155279) (lf 9150593950447406153752) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695823) (lf 8560027917512914272268) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630988) (lf 8781496952580097933360) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 981886983952629915) (lf 3260781) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2023615) (lf 9150666030031676768320) (lf 2023615) (lf 2023615)) (node (lf 48934106505241) (lf 6936669404126758780942) (lf 48934106505241) (lf 48934106505241)) (node (lf 132507124990128) (lf 1044956066809086020) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 105014166282383) (lf 878294296917508126) (lf 105014166282383) (lf 105014166282383)) (node (lf 16980123837) (lf 135799081992204) (lf 16980123837) (lf 16980123837)) (node (lf 140202699579551) (lf 738671707312914452) (lf 140202699579551) (lf 140202699579551)) (lf 16980599019))) (node (node (node (lf 10134610055) (lf 3293461) (lf 10134610055) (lf 10134610055)) (node (lf 7046832169) (lf 1008922877850550356) (lf 7046832169) (lf 7046832169)) (node (lf 48933703852101) (lf 6493893502061884063756) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129454227497) (lf 846764695439769632) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 99516071190661) (lf 3260743) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362477609) (lf 8265105201110486532124) (lf 4362477609) (lf 4362477609)) (node (lf 16040714383) (lf 846753701665669132) (lf 16040714383) (lf 16040714383)) (node (lf 69826572574827) (lf 990888681219424304) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 51129505521685) (lf 3449251) (lf 51129505521685) (lf 51129505521685)) (node (lf 12416622761) (lf 9150611991234194735176) (lf 12416622761) (lf 12416622761)) (node (lf 6241869851) (lf 6493992582353198022670) (lf 6241869851) (lf 6241869851)) (node (lf 2056371) (lf 8781641079862801956934) (lf 2056371) (lf 2056371))) (node (node (lf 35736342749213) (lf 878307491728326696) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523341871) (lf 1112510063769780238) (lf 8523341871) (lf 8523341871)) (node (lf 6510321753) (lf 81369229721620) (lf 6510321753) (lf 6510321753)) (lf 139105067180253))) (node (node (node (lf 112160656171140) (lf 3227941) (lf 112160656171140) (lf 112160656171140)) (node (lf 1548465) (lf 1035951072684589152) (lf 1548465) (lf 1548465)) (node (lf 876621) (lf 666609716033650700) (lf 876621) (lf 876621)) (node (lf 136904835915945) (lf 999887084515426336) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14429642899) (lf 3473749) (lf 14429642899) (lf 14429642899)) (node (lf 434227) (lf 9298023796645367906344) (lf 434227) (lf 434227)) (node (lf 102762089264516544363790356) (lf 8117459182130410602508) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9372026984762366017742) (lf 891816085010546748) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 86322065875085) (lf 878288798956634136) (lf 86322065875085) (lf 86322065875085)) (node (lf 138001394393243) (lf 9150666047623862812768) (lf 138001394393243) (lf 138001394393243)) (node (lf 105181121531399715726983244) (lf 8117414147233648443406) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16712114405) (lf 1062977062656868432) (lf 16712114405) (lf 16712114405))) (node (node (lf 123708011454623) (lf 1008913530592428078) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362575905) (lf 891811143516471332) (lf 4362575905) (lf 4362575905)) (node (lf 1876069) (lf 8707854076080038838292) (lf 1876069) (lf 1876069)) (lf 140204578824415)))) (node (node (node (node (lf 1106053) (lf 8389599297) (lf 1106053) (lf 1106053)) (node (lf 10773348927599102173218) (lf 954870335869190202) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1859779) (lf 1112510066856788028) (lf 1859779) (lf 1859779)) (node (lf 1099008066820260004) (lf 846761397710192666) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 663565) (lf 3424567) (lf 663565) (lf 663565)) (node (lf 1433647) (lf 7379562404179991855128) (lf 1433647) (lf 1433647)) (node (lf 7315529805) (lf 7305631306099873546252) (lf 7315529805) (lf 7315529805)) (node (lf 8255299691) (lf 8781541981979301953572) (lf 8255299691) (lf 8255299691))) (node (node (lf 32437673631771) (lf 3375461) (lf 32437673631771) (lf 32437673631771)) (node (lf 319511) (lf 9298023806540972556346) (lf 319511) (lf 319511)) (node (lf 1108007568553951430) (lf 8707863078881247084556) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7584194609) (lf 990900775847247940) (lf 7584194609) (lf 7584194609))) (node (node (lf 52229017165839) (lf 878304192388087836) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557187765) (lf 792710508217499660) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825498701911) (lf 6936669407425293664276) (lf 69825498701911) (lf 69825498701911)) (lf 113643491687329514818043960))) (node (node (node (lf 2483134469) (lf 3211529) (lf 2483134469) (lf 2483134469)) (node (lf 11342766215) (lf 1135014321366990912) (lf 11342766215) (lf 11342766215)) (node (lf 8486430125394151096454) (lf 122057803939920) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 738678304382681120) (lf 1908841) (lf 1908841))) (node (node (lf 46731190542357) (lf 3440961) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226767) (lf 8264852999531353325596) (lf 12819226767) (lf 12819226767)) (node (lf 5436465167) (lf 792710504794947596) (lf 5436465167) (lf 5436465167)) (node (lf 13429788191944845590604) (lf 990888681219326000) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 18143888236565) (lf 3211631) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653869361316282518) (lf 8265096218100487585864) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332287332377) (lf 8117261024846317568014) (lf 53332287332377) (lf 53332287332377)) (node (lf 958563) (lf 1071986461069115460) (lf 958563) (lf 958563))) (node (node (lf 122606218076303) (lf 900827138461597726) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100905971869) (lf 1062947927746248716) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918371161129118) (lf 8781388850795878055956) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 17114816699))) (node (node (node (lf 13356032135) (lf 3490073) (lf 13356032135) (lf 13356032135)) (node (lf 128104984289445) (lf 1117009268907638868) (lf 128104984289445) (lf 128104984289445)) (node (lf 7047028805) (lf 639588118269378572) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642313) (lf 8707709967489032486944) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7822122132367603810436) (lf 3195211) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11216124835161333678120) (lf 9371954881531346681884) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 5839167571) (lf 8707709956493916209164) (lf 5839167571) (lf 5839167571)) (node (lf 69826438324327) (lf 1071953475720052784) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 33537050976269) (lf 3187075) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953526425) (lf 9150666034429723279432) (lf 12953526425) (lf 12953526425)) (node (lf 16846135515) (lf 8707601871202370748430) (lf 16846135515) (lf 16846135515)) (node (lf 2007157) (lf 120952453791824) (lf 2007157) (lf 2007157))) (node (node (lf 6509830175) (lf 1008913530189774888) (lf 6509830175) (lf 6509830175)) (node (lf 12953575583) (lf 98416223453204) (lf 12953575583) (lf 12953575583)) (node (lf 6510288977) (lf 1044916484390289428) (lf 6510288977) (lf 6510288977)) (lf 139104664527037))) (node (node (node (lf 113260302033030) (lf 3408169) (lf 113260302033030) (lf 113260302033030)) (node (lf 1351821) (lf 1144037463741677664) (lf 1351821) (lf 1351821)) (node (lf 647179) (lf 8707529812508821061644) (lf 647179) (lf 647179)) (node (lf 132506789388457) (lf 792723698934480932) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1253401) (lf 3408215) (lf 1253401) (lf 1253401)) (node (lf 1466531) (lf 9150485872852442087464) (lf 1466531) (lf 1466531)) (node (lf 134705007206549) (lf 8781541968785162420236) (lf 134705007206549) (lf 134705007206549)) (node (lf 9372026984762097385646) (lf 1044938474622844988) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 121506572230797) (lf 878304192119652376) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548349) (lf 8855473108646722584676) (lf 1548349) (lf 1548349)) (node (lf 105181121531399715324264476) (lf 990869989521653774) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 16980549845) (lf 8781650099156684619868) (lf 16980549845) (lf 16980549845))) (node (node (lf 123708011454617) (lf 1135014320159031342) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691323553) (lf 135801497747504) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731139018789) (lf 720660608143589402) (lf 57731139018789) (lf 57731139018789)) (lf 1148555360443678910)))) (node (node (node (node (lf 1335431) (lf 8121098337) (lf 1335431) (lf 1335431)) (node (lf 12148056227) (lf 1080971125435793466) (lf 12148056227) (lf 12148056227)) (node (lf 97926681079912863791333380) (lf 16576544836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616135) (lf 1044919782925172762) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 401441) (lf 3359035) (lf 401441) (lf 401441)) (node (lf 11142328850567662002190) (lf 8855337958876459368472) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 5167947789) (lf 8781370831999322030092) (lf 5167947789) (lf 5167947789)) (node (lf 1958123) (lf 1044925280483409956) (lf 1958123) (lf 1958123))) (node (node (lf 85232590831888008332066826) (lf 3359079) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515687) (lf 9372026955618059157562) (lf 1515687) (lf 1515687)) (node (lf 9076798001593970114710) (lf 8781713105571002810380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 62129454063665) (lf 120952453726276) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 86441664369572614550798350) (lf 963877533110681628) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 139100906021045) (lf 98415686483980) (lf 139100906021045) (lf 139100906021045)) (node (lf 105785658228184424664186958) (lf 693635712381304852) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 136905708437688))) (node (node (node (lf 4630814725) (lf 3244301) (lf 4630814725) (lf 4630814725)) (node (lf 11745419399) (lf 1008916280780783688) (lf 11745419399) (lf 11745419399)) (node (lf 48933166964805) (lf 130853897093200) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273498665) (lf 792721499911225376) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 83418980732527781374738436) (lf 3195205) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8781505959783715618958) (lf 7084387479601361141788) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449862223) (lf 8117360102938608271372) (lf 7449862223) (lf 7449862223)) (node (lf 139104396091621) (lf 1071953475719954480) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 15944730714125) (lf 3482023) (lf 15944730714125) (lf 15944730714125)) (node (lf 3825639449) (lf 8265105225299742343240) (lf 3825639449) (lf 3825639449)) (node (lf 53332287234073) (lf 6936696425724523053070) (lf 53332287234073) (lf 53332287234073)) (node (lf 2023669) (lf 1044943972181082182) (lf 2023669) (lf 2023669))) (node (node (lf 8191075032088930599054) (lf 1026927928028200990) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592315) (lf 806232303759261710) (lf 4362592315) (lf 4362592315)) (node (lf 53332690051161) (lf 8117360107336654782484) (lf 53332690051161) (lf 53332690051161)) (lf 8389615725))) (node (node (node (lf 598057) (lf 3244315) (lf 598057) (lf 598057)) (node (lf 8560118009301034123428) (lf 1008923977362178134) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15570903238) (lf 8559928838321111941132) (lf 15570903238) (lf 15570903238)) (node (lf 108807751488355205353373736) (lf 1062937480237973536) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7822230220957885309060) (lf 3342667) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751783081) (lf 9372062967922403770396) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430134419) (lf 76971720081420) (lf 14430134419) (lf 14430134419)) (node (lf 110621361578709332567638062) (lf 1071953475720118320) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 85835946946058649289785356) (lf 3441021) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16711622809) (lf 9372081006510169096264) (lf 16711622809) (lf 16711622809)) (node (lf 14698569883) (lf 792711605648752654) (lf 14698569883) (lf 14698569883)) (node (lf 8121131061) (lf 130849266401360) (lf 8121131061) (lf 8121131061))) (node (node (lf 4362346521) (lf 1080971124227833896) (lf 4362346521) (lf 4362346521)) (node (lf 17114325179) (lf 98416626008090) (lf 17114325179) (lf 17114325179)) (node (lf 15101313184) (lf 81369766690836) (lf 15101313184) (lf 15101313184)) (lf 1139548161054703804))) (node (node (node (lf 122893) (lf 3440943) (lf 122893) (lf 122893)) (node (lf 1941645) (lf 1135032463510175844) (lf 1941645) (lf 1941645)) (node (lf 1679555) (lf 6936669403027247153164) (lf 1679555) (lf 1679555)) (node (lf 136905372803273) (lf 8191147092427720228900) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5972893717) (lf 3211609) (lf 5972893717) (lf 5972893717)) (node (lf 93091568025198314593337380) (lf 9150611973642008690728) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134154714497172) (lf 1044912086343876620) (lf 134154714497172) (lf 134154714497172)) (node (lf 7584211053) (lf 8560181066288524214332) (lf 7584211053) (lf 7584211053))) (node (node (lf 121506840682645) (lf 963877532842246168) (lf 121506840682645) (lf 121506840682645)) (node (lf 33539064504349) (lf 9150666050922397696102) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890928797) (lf 891790797451083790) (lf 123709890928797) (lf 123709890928797)) (lf 16443416757)) (node (node (lf 1008911880453062808) (lf 900827139937992756) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115288670369) (lf 135801497911344) (lf 106115288670369) (lf 106115288670369)) (node (lf 107598678076773038304280612) (lf 738675005847797786) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 8523849849)))) (node (node (node (node (lf 1597603) (lf 14167666970339222224960) (lf 1597603) (lf 1597603)) (node (lf 15369412773) (lf 900827140743299136) (lf 15369412773) (lf 15369412773)) (node (lf 56630687899719) (lf 135805256138820) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608643271) (lf 999883785980477466) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1204243) (lf 3522875) (lf 1204243) (lf 1204243)) (node (lf 11879702671) (lf 9150539907251877609496) (lf 11879702671) (lf 11879702671)) (node (lf 15906611405) (lf 738667310071709708) (lf 15906611405) (lf 15906611405)) (node (lf 68727060930667) (lf 846773491532791856) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 102815008792731) (lf 3309929) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466535) (lf 9150593972437638709312) (lf 1466535) (lf 1466535)) (node (lf 48934106603545) (lf 666610814739972110) (lf 48934106603545) (lf 48934106603545)) (node (lf 132507057856689) (lf 130849266335812) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 105014166282395) (lf 1080971123422527516) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953559221) (lf 76971183071244) (lf 12953559221) (lf 12953559221)) (node (lf 140202833862871) (lf 6936696429023057936404) (lf 140202833862871) (lf 140202833862871)) (lf 8523849851))) (node (node (node (lf 1105927) (lf 3178773) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 1117002671837872200) (lf 1384489) (lf 1384489)) (node (lf 57729796874311) (lf 5460875833932270125068) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500754985) (lf 8117360113933724549152) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 83418980840616371656237060) (lf 3342661) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 62125695688745) (lf 8855337961075482624028) (lf 62125695688745) (lf 62125695688745)) (node (lf 16040714439) (lf 8781442889593360089100) (lf 16040714439) (lf 16040714439)) (node (lf 16980484325) (lf 8191246178216592326704) (lf 16980484325) (lf 16980484325))) (node (node (lf 51129237069837) (lf 3539315) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120705081) (lf 9298167929425630068808) (lf 8120705081) (lf 8120705081)) (node (lf 1794139) (lf 720654011610693646) (lf 1794139) (lf 1794139)) (node (lf 2007219) (lf 1044943972181147718) (lf 2007219) (lf 2007219))) (node (node (lf 8191210140077751713934) (lf 1144021518340046878) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341807) (lf 846775145766289422) (lf 4228341807) (lf 4228341807)) (node (lf 6510338137) (lf 846758099175309332) (lf 6510338137) (lf 6510338137)) (lf 8389500989))) (node (node (node (lf 122891) (lf 3408159) (lf 122891) (lf 122891)) (node (lf 1044936280432255140) (lf 1117010368419266646) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 15570903238) (lf 5903624713299868942348) (lf 15570903238) (lf 15570903238)) (node (lf 136905372803303) (lf 999887084515360800) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5838725143) (lf 3260753) (lf 5838725143) (lf 5838725143)) (node (lf 16174686377) (lf 8855337962174994251806) (lf 16174686377) (lf 16174686377)) (node (lf 51133264076821) (lf 1062926485121695756) (lf 51133264076821) (lf 51133264076821)) (node (lf 140203907735727) (lf 8707863098672456384560) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 88521223397525) (lf 3211649) (lf 88521223397525) (lf 88521223397525)) (node (lf 94905178124558541550665754) (lf 8486511197877514797142) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555767837) (lf 8781442890692871716878) (lf 53332555767837) (lf 53332555767837)) (node (lf 7852564565) (lf 1071977664975962192) (lf 7852564565) (lf 7852564565))) (node (node (lf 106113677910173) (lf 878307492130979886) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 1112485875721568288) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 1071938082557263892) (lf 15504023779) (lf 15504023779)) (lf 1139544861982818492))) (node (node (node (lf 270351) (lf 3375413) (lf 270351) (lf 270351)) (node (lf 12685025421) (lf 1135033563021803622) (lf 12685025421) (lf 12685025421)) (node (lf 1794255) (lf 693631314334793740) (lf 1794255) (lf 1794255)) (node (lf 9150666052579048063176) (lf 846766895268331556) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 101715631349909) (lf 3277149) (lf 101715631349909) (lf 101715631349909)) (node (lf 134702859460757) (lf 9150422825756193669166) (lf 134702859460757) (lf 134702859460757)) (node (lf 52232775721031) (lf 999876089399148556) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129856913489) (lf 990895278289190972) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 121506572181645) (lf 1080971123154092056) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311925) (lf 806225706555179020) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103053717661) (lf 1044913185855504398) (lf 139103053717661) (lf 139103053717661)) (lf 974951)) (node (node (lf 15235063971) (lf 1026927929504596020) (lf 15235063971) (lf 15235063971)) (node (lf 869299194305052832) (lf 1071955129416925232) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 130307766132963) (lf 792718201376342042) (lf 130307766132963) (lf 130307766132963)) (lf 8523817073))))))
set_option maxRecDepth 524288 in
private def p31716 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d2a472c93911c942ae2a590030b5d422e04d908b010235d2854c5c70acd427e00e8488a133155409347eb8fd616ba84bc40f0e99425634b8488a117026c779909b0136129c84590971cb205140a69098a117026c84d90a52116427c253806f002a003c70c909382c24254033508ba14a026c086908b031206a4849508ba14a026c84d84a700e60a3c83f846d08d6118c79c8f330d5a248c4938951126621f447f856d0ad616d485483df059e090c84550a983ea05cc6e984df1e61429e5178488a14b026c85050a38b7615aa850c0971cb1427e0c481a9033a424a84ec01720e924a6237846b08c62484494894f1216214c41d81170006019284dc09b011a338a84bd097033a38640a0813921333ccc7dd8dd2a12f04b483f806f1e660054007814100ce386484ac479024940e6237846b2071424e253846f08da11ac2318f391e6a386435684b712423cec848c94f10a6421e8438118a11f003c841508d89b215b2845c26f1d19422649988a2907b22a441e508786b24216158869704c6005c0385083856201c247dc95111f5420634b8263003e122283fd071001e01ba83ec54b0b5d41ee2e884a102f6152c2d785830b0e1f9c83cc76f0fad41de05287dea0eb1a5c1315073814a15540925071894205ec033506f8f121e142d4506d855601c23c8c7910e9921664998858a0d707f4146506983fa098a833c5b11201419623b906385e20bbc0104f879f0e1ab2106c243041941860d485aaa0bf16fc2e785c71eb13e8624f8fa0a0bb068c0d3832ea0b7089c7b845b1921624a22d6c5b108fe16b282cc0e70a213fce3c283d71fe51fc63c287f0a0af0bac0618349060d4156644813f1c7d414e2e8858691af235c2395051916e236a827c3d107f51e5e3c1879689f71e0c27d504d8f0619dc7dc479b8f061e6a825c95112453e6e3c18f9aa0930d5c7cd50478b1e3b4a822c6790f31410e1e8840086bf0ba4087835ea0830ba41af47998f061e6281fc5490322045a81ec325080140ee0f683fea073028408b48b792a222da81bc1171f1220ca27dc67d09f540d62698512a06720f445488bea06324144a788d89107251c441502f81620be244bc95d112d40b609f8d908cc7198c815c2310c5140a645683ea82030c9408050279b4231940988d909fe31e0c1aa8ff0a04b1e142cf87f1064a145a811c0ad1fef3fdc17c50218e321c3c3818f6aa03f1e0c7f841bb8ef60ce40dd501d8f060d543b286790f29406e33c8ff8a0330f6c3754fff8eda3ffa806c34d07a20b8c1fd48ed8ef61d547c2878f201a23b280bc3b907d522260a98c80905320a444442f985ce0be280ac7850f4a1fb2809c95511c940460418c52a01f0bac1d183450ee20c1a806c95d128521c649b8870a017168c0db50098d761f6a803c76d0fb12a8e0358aa2a00b209c4a5430b85d60c2a801c7a50fad4006438893712913ffe35b87d683771e3c17b8881128906de0db832503753ff609d8c729b1f363c09f8dc09ff71dc43ec48b1905222c248dc9371235177e3c187670bbe0c5c3ca4ff98f061dac1a587949fef3fdc07d493992aa2132415c82b12721cd27fbc8811099177e2ef862895430c4455083ea9feb22b4440c95511013fce3d787f0911720ac4458310922f257448b4ff18eca1e526c5c14b1b153fbe3a3832e9fdb2e8403b8bc29fd71e943a64fe98c460cba455c8ab07d53f9e152832e9fcb03b4197484f827e04c46d24827904e213a7f1c2ed0f0a1ebc3a6430585d60c12184c2eb06113f8675a87bd1d5d3f7e3d0835d85d20d727e0cfc100ee3f76041808119653f6e48b895d10d918463088fd980ee020c64f4fd792ba23b27eac7a50fdd3f4e20a8fd1816e3f3e45d8845926621123efc55102490c0e17583028fb71f7c39c87da9f9b1e0c3b387989f1b3e340458099189d3e36621808f1a792a867c688aa8c2331140478d4a8c171e0c55044f58e721d1427a410b8c161cec308410382160c6408144038b9e171c6bd43ff88060c541ff4fcb814a04927e4c7730c113f1e1e887f09f8b04240838fc382e6247e01c80669047208c48f4fc19f82026c0478c469f8335540468c4e9f7f249445cc94111713ef619183fa8a0f1e042834fbb894200e40bf80669f730d443cd4aa7916e254447b4aa3853221de1888877128e223a217c40b085d2a7e3c184fb86aa1e6a279c4f30e7a13ea43cc7390e8a13c212fc93710f1096612c831704bd1e661aa8798953b2a7454f8aa30a322a9a7dbc0c909ed3ed61ab879a95430d5c3cc4a9d95362a8428e8a9c953714842968a9a9f671d9c3c94fb181d2169c1ee85110e8a1fc27d7c2a10dd53eb620384950bd600ac20b4fab868a0ff27d4c56b1f4f20e47d2c93311fd3e8e20384950be600dc20b4fa18d221222109c037080e105c1098f9f917a21a648588689f3b15542444f9b8eca1e5a7ccc29f00e13e5e1a784009f2b255449d4f93929e23027c8c6fb0d553e3e188887f1f1b25744454f8b87ba1e947c14f89929e214a7c3c929121620ea7c2c4cf0a053e0e3c285a30fe13e061eb87af06d93dfe26380749efb0d3c0f481049ef71e143728b77847218b257dcf7b16ee191c57d4f7b8c6218dc57e4f798c6218d45a74f778c62176c2fb4f7581ca14427b9c253049a0cba5b2c77f0f022d9257fc3b707722bfa7b8c5db0c31) (ReplayFast.packedGroup 6 0x30bc2588c250dc6067484246e381523f4c7a486e31e9530be371819d0de630ba850c251065d424602482b300e130be61784a7210b3e04842508f868a0d3c066507383560cba810c0a91fa63d2485e80a91fa63d24850454d8a9a1d327c0cf81210d3d2e7a584b109663d927a4c4a909561c447a44fd38152129c7e981a900e60ac48104fd381523f4c254809720e5422e1a7834501a5225618888b3112921564a88854a10f0ac447b507ba0f605040a68deea0f739740998e1ca0e71c3c7314fd38e1e1c6479c4aab8aaa06bc5554deb9bd6322c63b8135199137ae6f58131029638426f5ce4d027e37aa41ac95110693ed620684889c531ef47764c83990605040a98d189907348c09c8d2e978b0bb47c04469944a28c44008a2c88c700d4235846908c6138c2b6841511ff23fc49988ba9557228c09249299252341c0a08c82925304f40aa8e2890cf067483b485386b241d2420c7c30d590abe157832e86db0bb41ea836c8807100c0a48133029a3202289c01508df0ac47bf4403880605540a08c728807324c09e8df287131e0c7da42cf8e861a5431486f0841b0bb41b641a58e9a42bc20784888153210425481a5094e02a425a8d6509623c040d484b307c63c1a0d2c0a9108212cc25a84b10952129c1678bc51afa360c6c0840303420694695820d025a04f409c8141189e34846bd84a10ba2152c2c185870ede13b43eb85130fce16a2106c4a9096a12c46be81a11a560624237846d08d6118c49483891af61f0c3568921124a249c4a789411266214c43388ff2072045c2b68d21013e002400184d902e600e406a82f304de08346a54389895212d42588d7d12520684695818908da118c250817b20a61ed43568921129e214c81c838892530684695818908da118c627892912471efc3564403908212cc25a84a9059e360c2588d7d0152129c201812d1246313c83d8d7b0282054c69590731a41248e096813d029e05546958d2120ee35ea201c841096a12a41678d810966360c2588d7d0152129c236846b08c60234627907b1af61f0c3568927126623fc2b584a9096a100c6bc42cf8152210425984b10952129c7e982cf124606a40ce8f651c3e423c0a08f589247129c42084a901523f4c83f84b3059e01bc007801521260f8c7af81411c490b3e0548fd3108212cc25884a9094e11bc236846b08c60b3c0c481a9033a3d947b18e1f211e3d643e186ad21222482167c0a91fa6210425984a9094e01cc15882ce90fb1e2428942cf894e01bc039828f008e012483f82b908da11ac2318f6b186e30e47af87c30d5a248c4938951126621f447f856d0ad616d4157832f210e0f7c1a782cf0fb61c9c0298aaaa10f07d40b98ddf09be3d5a7e9c0a9108212c42548fd30352023467a508183ea07cc1a783fa9fa7210437184b30952023467d40a9908212a40548ef5812e392a49dc28d05621a5c834486592761cd2054c841096212a4236846b08c602a44328f591ec6397c3e1814d0d5a249c49988ff0ad617247a84865908212a4432895f812e398a47bc6970dd9219604b80a9108212cc25a84a9094e11bc236846b08c6397469e8e650f861ab4490894f10a621940c481af1bde050484348a3802a01ba450c2b10d2e42b2432c8410952129c25a8d3d09660f8c73246e3894e0f8e1588072870f243443240a981520e1c2eb43899f7634821c3c841015242fc15c83ff012e152c25085b5096612d425484a708de11b423584631cc634f473287bf07ca1ab44908923124e253c4a8893310a623dc4af88a3103e1f841f18389070e04b417986e3031206bc6f7811d0272027c6d1803901aa1a5c2ba90a68dc7396c2a585b309fa110c7dd8da3016602b429e43e38a962282054c841096612d425884a90572129c236846307fe42fc25086e31afa360c6c08d3d0a960f8c3df86ad1242249c4a7893310a6228c77a8189015204b409981450b0e160c6958d210ede02943eb87ab025102a625884a9096a35f42a584b31b062f0c5e284a1094e0e241ac8fd3015234aa7e9c4b1095212d46be854b0966360c25084a72072348434b817f1322122277ac54b094216bc77a8389025a161c2c1876f21553bd625083590d2e420424486df14551b8e25884a90dc6422a450c359094242e2054c16f157226440948583091202a43b790ae8dc742fc15c83ff09523bd473183e3095212cc7b5854b0942129c237846b0dc606240d78e2302663f4c3da90bb071204647c488a09fa704cc25484a10b0e16040bf84d91e3a3f4c6ee46e38b5e01cc36f86e31456122277ac0971de93f4e0508fd29deb42fc25984a9094e11b42318e650f7e1ab4490894f10a63bd40c481af1bde3eec8594ef58a9612842d7807300de1b8c77a50bf8952025c0468c90a17b12c484550bb86b242e61589080a167368c09c9038a117025c72f4fd3806a11a423180f308763f4a77cc5c90ad13bd600c8488908342cc77c908b10821ef477a4efb835e41ca6b1c92312a2236a420d0b31de612bc6b184ad1df6129c420908f013a3922420d0b31de60254661482f905e254442048439282210a85bc853129e22d2478c94711e142d60fe8220a167422c04d87bf1e71423e8479070a0a7152c82950b1a15e122281ac789206942be34a86930e9942b6131801700e93d2e49c8f3b096e3cd249cc4ad0956)) (q (ReplayFast.packedGroup 6 0x3bcc137836d178a10ec73f87390e860b3c48686f10be6090c30786630cc22ba242cc8591dfe3c1408c8cc5129e35947748495080e23040d48f01033a383c2a48061119e22e41378e7f006e17cc4a04a9b814204ec08b48599e0a0464662894f1aca3ba424a8407118206a4780819d1c1e15240308189094241c47dd8023002600ec6df8e7f014217cc1348a9b1d4211cc46b88cf0486216443588b9042a045c059841895371a243458f07098e0ac42448071153640e63d8836c9283250420c48c19182253c81c506d916a151c44850399aca3f4e26383e29f3b16dc2b44f9589863e72006c00d11ad230608c8cc51e0a3c1c7e9894f1aca04646628aab1de610247828f070d163ba4460800104de39fc2f990a71f2923067828f070d16230477f894f1aca04646628aab1de6102481c8ee920da126444889210d5617cc1378e7ea0db151c2a08e0f11663c0281cc94f1aca04646628aab1de6102478288c11dfe1264783868b02c205cc7078dbf00c2151c44888b51dd200d4271843b0829230608c8cc5129e35947828f070d162304838907f0df6008c01d84c11dd239fc77984070be610ec7ca4fd38df63bf61348ea0929f253c0408ea0929f04647e948c19e0a1bdc460494189ba3bf2300c1ff0c0122860af8fca8c3b1d1443e411980ee359408c84a7181a250408ccf0500ee35944508eff093a18740c481a9033a3c047078541027e0464419802500c904664508eff027e3c1424e806300ba3e2481c81190d160d6478382b120ea131c4a7801720d941ae14f8072a0b7137420a41fb83f6008282cc151005a019281fc03d21811b5649a86d4a0733e242a381170016224281bc5470142046a7bcc617084d3c0e49a88c898171f8427e85ac914322842538c0b00ee3594606c1a91e0212dc2588f071de6012c8414c0b9142250603b8d65128e2552450cf05181630347bc86f30c3a22840f387070dee1c3c7818f071d4201dc6b281a703460aac7b982e49143255430e8f7911423c1424e8c0b181a01dc6b281a7033a383c37b8f072122250482e8dbf07ee07dc7c0c0fd01fe0cba30ec08d1f011806300861d0bc93e067bc8f051d423e0403b8d651f6f0aac7c2c4c700e53e0637b8f069ef302344604f718982012c03a4a9b802e098a4aec6230479253e83590749143253c37981771b7e05947828a9b0df63c1c450895c9e97188421748a19c1e12746058941098e3e044504a9b9d4204b4782849d02ee36fc016806510663e240b28e0f014201dc6b2894115352aae260804b00dd2a6e14f807300da1204262801704c63c041ac85490235257603d8d64929f253c4aac08d1d4125060c481a9128215247804951898e22824a7c12d1e0a12740bb8dbf005a01944198f8902ca383c15c88c1207206248618947894e01cc03782ab00963c1c2598ef2859f1d041674941805a40da0ddc757037523b628e88ec8fd7130c3f5493f80c240fa49ec77f20b5213e09b884e92731ddc7db49378a722a6a496c77f1ee1186e3bf861a8c331dfc30c4415880e105220cc4070831104e2038412882f101c20b436185d20d821adc2e906b5140e3c0850292271e047c2478f8ef61e3a282c7810a090476030811c8237018408d411980c20462211c4090845109e2048426922318cc7bc411780c2045a17bc2e705ed0bee17382fa884b1024212406580ba0192433c15f10cd22a64548f4a921b131c84348b3898a2aaa454c4a91271227e459889e90e722cc439485191662142446c94711190036454800c914f22a4453486b915221aa424c8a9109123364a888cc91e7243447948e9921a23a242dc90d10b5242e49b891290cb2554432490592aa244244cc955113121d64ae887490bb257442e48a592162292462c941118922464a788909043253c41048d5929e24b2469c94f12091cd649f873491a324f439a447391a611ca467c8d108e523364678472912723542394891919a11ca188c8930621223e4488310911b223c1884825911a0c42006c82500192086410800c9f2b12547ca50498f064122815c7872055198e3c386629fab135c82c465b8f0a3f522efc65b0bbd3f1e3c28fc69f631e147d84fb38f063eca7dcc7831f713eb62278fac8863102c21847ed8f0a1fb23fac7850fe91fbe3c287ee8f2b1e0c3ca47938f061e4a3f9c7850fe50c1e17583068c531e1c3144b778f0e2dda316c7870c5918963c386248c4f1e1c313462b8f0e18aa216c40b0859179620785e49eeb1e247ba450f8f12143a28bc7890a2d14463c485108a2b1e2428a5091898e42427e6c6731f992d963bd8b6491833a847e988c11de63a848618933809613047cc49099266242281bc05d026e028481b8064a18701dc6b250c1865e03fc17e80cca17f12fc244454d8a9e1532460cea104d2331403b8d651e0a09a4662849d0812010c0128ee908763bf41328e7f0be6105c7ca88b50d16253c78388c1098e0aac212807309fe06a478050bd88ea11fc2c150bb833a1f7c0fa8015014e0fbc1fb806d21670a8c1974935921624d2857c7e30dad4186262854b0ba24182856c4c705561baa855c4c720d9429e21b8efca10b0fbc15482e4a0431a2c36b4fdb9fb609227e9c26919893e5620b8f499f7e1aaa418c8a9106130be3e1856a8dc70c4439a8f95111902a60548fd31e923d2c37984a72042) (ReplayFast.packedGroup 6 0x2342212c443008613fc42c8424a2f3150424c8c2ea2ef00ac2259128a2eb125c01884148d67127c24386b30b11109e0218426a2e723e447e8f891172045c0018414a2e3105447f8566a2df03a4288516d833a2aaa8b2c1a915551cc645c841289d7152c7d044e789d61cc42734b43866e2d0a2f2c0df1225013602685e49c9f4594727516b929a1e3a8b4c249200340043c75167a16a0a328b2c3e722c913a626784e8a2cb0f947214e4f9c9e0fa47524f25a2ca3d542258f24a2cb11342288f1ca17f102c85f46e38bb61b8a8b1c04b098210b28b0c34f07f9457e072887ca2bb0c9418a8108a13f427c094410182020ff28adc03d01a6006c1104045896a0112410c043104145663e987d10c11455e2ba876f0fa936262d18d4f87ba1fca6a6cd891a9235342f58d4e9b13455c2f785f31b11455e6b985ed1ae112f643e84bd0a2145563bd834301b622328a9c67b08bd45460478d80a29f12542458cf8a29b114422684431e15452e8a48f3108963c328a4c43b08823c528a3c0df11d9451607081bea28711342218f108d63107c79f46a98d52119c358514184e6046289fc09b01062ef25f2c02b00522f927cfc60904e21832689c4950bd6112420b4ca7a06601925b0c7a10782250c44b835c96bb33540448c4a8bff105c7cf82148a9b17fc2a6471781ce0082385c70b0e2e3c725adcb5b197a31640448cf896b72d6c766807d1ab92d6e04a807b1b012d1e65385f31a252d165888eab010235b2588c0830136354a57ec2771f812bbe1ec83d520e92bb603d8d6c953b118454e4aeb895616f42664ae9806a44a2322c64515d12b7e3c387850dcd2a765758937888a114c22a8f308ca72c4455f810f15bd193e54e864f0ca6148c28f8b5c8ca72d6c2978b608c9f14d449b852916b1028e01e80d1019e0bac05146458c9e2bb4329864515ed2bb63278afd0c9a2dca327c64f0caa192457a4ae995d22bb45a2864b169d2bb63238651168d2ba65768aef0c862ba289ec68b095a224289dc18909fa16722c5c541095623322c2c58508f2162a1b5c36906d61fba89ccfa50add3e1e24e8f8700c944de0b287dea06f13fc022c045084902f681b80bd06f215b289ac7c30ad92a6e2a38a9aa267137c4a7513191fe15b273cce791d2d240e4538902a25f03fc1fb81f6a25b105447f8568a257128c48f512989161052893c04308494496015844d1c1d39e6892809b04d239e2892c08f194d448e1b28128a2431fcc3f683150e721e5a831c6dd0472189a3d4c7a50b3e3f1a119c02120c608cc19747a78f4e1ea4244511f8c6624b215ac2b5034e01ca88ec4a102f6160a88dc7a50fa944663ab878ea22f0f2c106511583da0e841fe4ea180963a82889c75b067a0dfc81751119ca61ef472b510f87b61b7c32d510d8e721cf42cf8511064a1fc2885c6db0fe5442628e891296970ebc82b4b43816203ea575cb4315de2bac3198ae896872d2c325863f16852d2e5a58637168d40c625584cd2062165a883c7a50fe1428e2a090a2a20b152c2618488a20716e42664ccf811e333a880c5cb0e02133287fc03b20e143f644889210d5943e612490f90bed3c1638e8f04a177059485d50fb82ca15442c150f9920a21ba87bc4870b0543d62a8812888e711cc7d28566a1e7057c0d08fcaa1e31e0c34050ef884a3bd429180b6a1db13140d4806ea1d703dc05b492b91222362435c86b125543a646c84cca1cf231446e50e5811e0462871c547119942c60d48fb69f6b102c85844bd897a10ba7cac6971f29224e34b8fb48147028c19746d58daa224a870c7ab0419437e34590db21a508467cf82109df300ac24984dd089a3be447f8414a1bb42cc0d9c1b300dd436e2d88892883300dc2f98418a1b3231446750b1897e42c286bc4a102de019a835c4950829331626281af20d5046608c8cc4a1ab1ebc77ec3d70fdd255601a89549deb14ac28c842482333bf408c8ef49df3137477c50d38be63e42868c0e90a293e463458f90954f13fc29ec415154e14f2867c4b7112142ce03790b300e143361a4830681eb138407a8fcf08290abe4248902855b0ab415750b387b242ca725c16b014a04a2662ccc50232022c725489f913e1cd2865c549022d41ce0238049065d3de62598f78835b06b483948e79216239a7edc2271fb624f207ac4e101e91796027832e81eb03d405b420384061792864c34902113d2e25f8f4aa18f16ec2b348579086215a06bc76b01ad43160668777019d430e3d5836ca183033406787770609429e3ba830aa10f231447e508389fe10927dac2b104c53e762ac836b0251035e1a5879681a3035c00880d09e0f155c3a64f059f6e0aac84881a7034641747b983f705c93c0648c89050bed3bfe24f86c11de71f343e3854d1f6a1d32774c19d1141255624989549d4313040384e7f89c602da707c4e1082936fe263908292ab138c20a411992aa09dc08c49558232331413589548feb0f5c3d787f491a317dc48588d09acb01bc023832e89a7134c2884c0d908a02f208dc5470235253e2a08f9c928f109420a89419f2622d2460c5ef089e105a42cc5991212231a416c76f0fb1129e7c9882c82330464253894f1aca303408c8947155602a475041198232331478288c1129e35940ce8ee910b21a243458f0704d2131c84882b11d4201c400b804b04c6))) (q (q (ReplayFast.packedGroup 6 0x39fe34584b31121233634584b31199390624988d09c7f25547e78e7e9c7b05bc8fd4d9d87a21fca0b7d203246a026c91e816f005609bc04c8e451c56228e37c921a82df48f404d816f23ee131c2458ebf013238e4720826f1c563e8c45a88b91f26234c46e82b1084e184c6ce8e3f0a8216e426680730de6062445186e89b3b38ac7d182b1116a131c245840700e2003c00b90d71b3a478c6f4416fa47a026c13791f7098e122c20380991c7238ac2548fa3116a3e4c2138613056201c4039800f002e06bc6f480611b3a22442a38e3f08b205ba6cec6890de241d454ac273178905be71c8043095238f4015848b09423eec0338d9d020604b40b7912509c203dc5498de9116a22ec2bb80a11f2621148778a94a47f25542718147227344e445d523d81360264721523b885a10c43108460a27b018489e52398c4210c291bc68b0d59104e23888b711f6104c35085669e03176c7808618a46b026c04c8c88a467246c4a451e580c24792918c865123224f2917c4c70f0a1e1c15886970de148b67328e3124571a2c914c6fb2431489e7d188bd0b62434c6df8cfa90a7006c04f885281eb028409780f4a44b0eac110513d8a8e44f2850d0a10999488e46c8aeaa44322f42d886a8a43f17cc108521d879e0e941fc4e338be617ac719521b8be6483290cc0370be63d2290ac2eb05de088275fc4a909563afa181c219068e0eac181453da42e485429e5217806a138429e52159b7213747dd8edaa42705a4094521181c20cba907c7e1204148363458f488a172bac828850aa3d313048f44e7f826a00ac07980a11cfd214e429811ca413151c90450fd8d161bec87e520b8076435a904c1350ad1437e20390dea14344f446c424b84964282901c44b240e025c9015207889a3b12902c5b10d5d480e2268e5aa40311347ab51ff889a3d42412d041113220928fec551024d47ee64880971965478e03091e2a3f317cc35551f785623a828fac44b089e10ec79b50bf99ee10e46714e4b894242fa6f9c5511c95362e0a4814f1b45213e4278d8b028605446f94d8b909e362c6cc514d830e45340c251ef892e00c409f91ef23e73e9c03241b3808e06ca8f8c08b17c147be2a3813f0ad547b67bf8015025542ce02490b2a3d7012c55581a3216547a63c38789009610c285bc19d024d3936726815502a2367a726ce4d029e3692819c0652066105254dc955216e2a6a7b7c4ad09563dba734c5c11cd1479e2599126a3cb12ac8f1c54911213d4e226844f1ea53de60218f789e8f12b42548f46a3c3151c2a08e1ea3bf0bc41768128a3bb21b443a82989b0b062408e48a38fc2166a1c2c0651b0a0e123efc165033a228c3ef419f833e013c81f51db898a06a403951b390fa16ca8a6c0a50255452e3ba8304a1e31ce43a1860c9acb41746b250af8f0e43c20bac1751f0207c246ac8d511b12ba625b90ae8a17138457440e781ce142a108c037042103d601a80f4884b12c4212513d891e44f2880c4ad2201253e249894ea06f12d481b48d1805623428a4d14d2295450e221914888ab11548a15115868a4452460c0291181434e24a90d2a173131c85c41bb85ce06ea377c3cf0ddd46c619c91b28c3718dc30d514f892e453a20cc4950831446619c9118856b131c15a50598936416249ec63712793d2624a8f49082d1a661d191b084071a641014b4b8ee22d2a81ac0e52069180634986009fab1e247ea50bf8aa242fa7bcc4391ef120be1e682b68b3315042cc450b81ca142c4175019a0321b9a83bc16b20ed47662548441084d475e2a881710b11475682884cca3a706842aa81630249474627e85aaa39f0d5c3cb51cd89be15a28e5c4351f454726092847f00dd1b5625b86d4929f13744a751c7818200828e2c489212f103484b4efb82ce3bea8e1c7690f25470634b871d1f5d46fe204854109622242879c6eb0dd20f7434a8f82a07315548794121824240e2108c211082d2a9e07b8aa6a19f15048674445888a3de2167c2cf04191bbe0f191608dd31bbc24086e8a2f316e489e88f922f107ee0528122809f102c02781faa10712c48414deb8ec20be2201c4031bd546f63bb80c9219946ee06e80faa373225c43f51b78eba0be28dac679153d46ce3ab82f6a3630d148d7c771060946b61a88f9aa3571e8482051a987b61fca7fac3eb1fea0bda27ac4f522ad389e06b8a9f0441063e0c78e26a34f0f3c1fe508986960c1a733c34b0ed60c126c2d089107106363a287ee8317062c69f818d1b09062e0c8818b1ccd469624e8064a34704ec63f51a19172233a8cfc40b081a457a827c351209d46760ce81612126019c00a847500dd182e3b4860aa3370e941ff51998fa21d328cbcbc50b5946560258020a327121437851918982012c555842d031213f42cc5185a30a3ad404d8f1ca0ff13140d4907ea31f0d2418146d98096238436c893508e21b4a2c5c48d0b15463627e8430a317215c08b51898cda042a8c3c2ab1d41461678e8269011e337a495c92b099920be86284f1019d129e02d882f0169066e253805a814f029c0cd8124a3070d1c181518180963d2a36cc4c111c2236449a88d30b36165c0c484fd00ea10c414786130db145fe0f08aaaa2fb1f0c3458f86a2f70ba41e088948c37089c2ed861aa13f0e9c3ed505b8ab20d9c84f48d1889a416a347c68b0d1e) (ReplayFast.packedGroup 6 0x6246df804b19c616fc2124791892a101c7388ecf1d723e8c372ce7f11691a7e7498f5f24563b1a1e9c495080e3b247388ecf096e0f4a34ec4951bb636a46ef8653896e437a2cdcaab1e72124c8ed80731ec611d42638fc31ed6377472f8a9b12aa16444a091e68a7b12cc830854b09fa16bc8f387e1119224d481042b38df61a2c4aa8fbf1081044636f86e50d01000622580070566122c015853d01360004088800f007600e471f90ed1cee12ac2cd86531c16228c6fa46538ca61a2c73d8dbb04e63e8c27080a11d4e22ec17a81391819194e255848b080e3afc8f186f92445166e2038e031dae39cc1e9c0610a921a2c3c841118a7a026c000802b0916101c8ce9071022232ec6308cbd0df209cc34e4111a0e2467429e809b0002122c20384c50352459487681b323b60054024828f0d3e044446884dd0b8a22ec45c8fa511ba166a088c40709160a3c34f845900563b745fd8e0517f23d1c37c868b022205cc7a485f31cea40fc1e987270ca51a7e7018ed71da23aec03085470df212b4345913d119a2364461892f099a449c36b85b5181500063f3848b080e46743008adb09562dfc2de8a930a82000446884dd116a22ec7d285670f861a7c8f182731bf92a4e838919d21220ad42638bfb1c0a2fe42a48d6515262fd46db81731f0238f40c4842523ee3af25fac0f7242d2a4e26384fd09fe2a4c75e4b7fa0e2467484882b509163b445fa8bf71c0616e472f8db502e63e041588dbf04e6005400b80cf20ea21e41064adba0e246742458ed91da6381c46884dd0b8a151c45d8fa50ace1f0c1398ea28b37122c284846b0f7a159a088c0610056101c2798db709c203dc89280a115b622d445d8891108a044405b453d8056122c203809b1daa2dfc00780391c7e43b46dc8e091dbe449407b8061095616f42a488b5117214f444888d311ba13f427f8aeb1d821304555923b03123b94363859a96ff3b54245919d20e2382476d85c50a8e390426e88bb1f4a2dfc2b44ebf880e382c73d91e3116a3e8a73bce7711463b8234ec5410b7212ac24584071c163a9c03087c3028215ac47c88fd1f4a224445c88df082e1a742e64e5f92aa23fc6c24e3f801e00440ce8161239138f60378015019a0d140f84d858a8e138c09d8568997b122c20385cd00022364701913d1dad31867698e071dc2171489e86f918c132ee7688ed91ede381476e85bd00c2152437c90a098c312b48744b7f84e605047524951a0a244a23f3c00f1b7d180615891da8a1b1e243c285ac8567112c003809b056612a42558cb122ca32e2159c09b196a32f42458007080e0acc65c85bd0a1a32dc26e800111a2150437c88b5117632fc7d285670d3e1f0c8f18cad18ea06741b289508a1b026c0038cbd196a0acc65c848b080e143465f86f90d162bac46d88d9116e478c8928c7510ce3182286c09b196a001c65e82b31972122c286870d15d514362638cbd056632e4245840711b6236445b8f931f463eb48928c99197631844338c7523c61a24158826d12762f1437886130c42476465842b389160acc65b85c511a222e446e85098e1a1332159c1a9098a41842e8854b09fa16bc3f082b3197e142489391651961142637c88c9126a408414791da856706a426285d10a9616bc83084fd00562e4424587eb0fce1c342e784cd11b6236445b8f931f4645dc7d69125082e449c64c84d9197631842f38cb102ee012c284850d0c423dc42c182b30dbe18023c8d1a11f451806300879116fe00f48324791865e092c3c8868092bf1f0c0a0856a8827242c2fb400189ba1714245840715d6236c45b8413225200042c545cd8956440a231c19d226d08ce46e8aea82df46f418387710b0905b620584c11d422aac0d3905d046608e47ea843081eb08b412b40f3879a0fea003d20302de38f40038ecd1c76125407a8e711f4617cc45e88bb0b623e940798ec7228205343e186af08e217342b540f39d9a39c47d188bb108a17cc24a82730232361401580f305ea05144af821281eb001c7668e3b02da3b2407a8ec70a820a1408c814d08c503d601d80f482db001c71d8ecd1cbe3b1c0b68db31df638042a3813508c73be4762416d898a125471f8955028e380445a88b3035e15547c9816d1556046475c87c3247e118c2da91d1224d397e01d80071d9a03d624a8e3b1d8a03d46c2cfbb1b6503d607a90d71c01084624a84171f7e1aba003c02b0422025c73184951b0a48b471884c71f4617cc12188bd117e487c4348831000e07e410a805b0d2e0ac413182f301de01c40398015001e011c57782730372046408f82f51cbb03346d14d859cc6125472f8e5b1b0a39742a088d109ba16dc45d8fa50ace1f0c75f4d859cb6398c7e78d84a0f7010c8414fcf8076125401580f709c2449445d88451f9e435c6f74d859f76368a549c04b2475257e00480b4842313144af8495012e2a4c77d8def20f648b47188fa30be6090c45a82111f1200240fc8fbb056241d472e807306b2151c6c2507b812e257c5498efb1bde396c24a90ef1cba234426e854711763e94142811920f644d2877c09712be3eec549ce5b092a00ac6d180f7224a138445d88bf108a20c45498e310be6090c108800700b52a4e72d8da301ee040c7e78def035e482c2798a93155611627e7c0a1016e04e475fc285023103e607c80f31bad)) (q (ReplayFast.packedGroup 6 0x1a9a0b6c16d11c9187e30f8202981b41b44aa4bf98a6a1e3a472c26511c91a9e34586f70d4d2c9638386a917f22c92605c7bf0d51239603b88e497f71e143744bf9901e195a5fbc5f30bd639e2472c267011e00c424b869b11ca353420b88bd0b622fdc3838d7e97ef1aa43df81188d571aac23684cc8b9f1bdc34585ce96ff035c1104adb8be648847d145cf8f7e053c7c345098b9e142254dc6f7246d239603b88e50062125c0478d791a422b6c45f883d00ca053c15649258be60d92472c07711c9248e30984c3238123961328031092e023c6bc8d4b0be63e8c45a88bf1f2620f403283651b0604746ba907b1afa40e4695813d05590d9637b920c833f053c032403d8aa2029c0bb803d0aa22284052819e82c706840b18365213120d641a81f691a342147f3483581c207d23f3c27902311f7e17690748d5b1a2c37c86ac87e70fcc6bc84371ae90fce22384351aed0bf60aa917c82db112c0b642ad84ce0462125cf5f09ba3d5a051cf81014505b62268d78823b12fc31091c081ff012c216400191a2000408e8ecc8003000446880ff011e3b1207fc0ff023b023c00040ff91a2000424b803100ba101c5f88bf3089a04747388fa3011622d445f8e3b1f2620f40b680650fbe04b46d9824b008e012c75c907b1d9206a481c91db1c0204fc76385d1055a03fc0f9424b9b7e43b47678ec90d161f9a08ec44d11a2000424b8031023a36cc892808b116a22fc71d8f93107a1f7c0b6c4c1098a3ae483d8ec8823b23445f98bf10002125c018808b1c76047400a80470092012c75c88351d9206a481c91db1c0205b47638e41027e329a0b6c1770ba240fc1e681f4823b00f42268bf317e2125c01890ed1d9220d475c8aab0312069c0d1819d02da380418b82fd01fe152412588b5117e3e2441e8065025a04fc09e903f01a23b1c08c809f07e604740fb83590aea0eca125cbf317e2125c0188fad082e45d476585e709b2092c8ad4835889a125c018907b118620d445b80651c823b1c4338e01027a09b408c48d1811a0002429ce630be638c23f3d0cf0dca3b1c4338e008fbf019482c81371d8e1f7c700479182ca47f236ac1770b091a7e0b28551216d1a7625891e28d1f022c73041ff881e07fc010468d8be617ac74b46538eda183a289c61323b1066e346868e815303ec47284e8800f0d141974001880e001c00080a90866066c1e985131e4a45249008495009613048b2842f1d421a2c309828f23fe166c1f186fb240d166e2268e1a8a7b3b1421b8eb88a2702a421980012292012c7a58f5287c701842a486d4833702a4000844d19e102a600080070152066c1f183d31c46386c7008e25092a1a2c37d92191bf600ec83882851c3a144c08c43e3833602a40008007229e33e46598cf118fa33ec34586fb2432327c136811907c633cc289c841124a22e446843e3a432327c136811910ce319c56d88bd0b62248a0cdc0a90002001c0cd83d31c46386c1378dfb1f4622d47c982b123b63a8470f907b1c310f4e71f919c833702a4000800719e231f40ce819b094a33cc72088b51f260ac47b88f7f19c6006401f90831f2a33d20cdc19d0a26118a054c001000e01841f180a9001e008c01d803921da066c24a853d07a6166c329869d0142138456d88bb108a03dc05b81392281194e23885491d2a48a47b2459b80c2194c2a48f508a7b1f9c054419b800e0f8c054800f21da00e401d802300023b347aa8e991bba3d8c12180f70a7a06245558f390086066c841453d8a92028407b84e104e6046417a8139231602fa054c00707c60184000840720e214f424a88531556166c7e9869f0a8e1e441398119015205043e190fd1eae3a6c26e91311f4523fe0a091348ad313742b448538a7a125400383e320e2018400081890352166c42983d30d3e151c139811902821f0c32984dd22e615b2329c4951d223d443298f5690a7166c00381a9034e062429e849507c641c4000885311fe151c26e8273023205043e19131092a234247fcf591d263e8c45a8f93056236fc750803f21063cca429d091092a41c46158e9118523d3c7d18547153622d445d8dd71f123e940b98f8104e60ac408c885302821f0c84680ce8b3709bc1f14569a262390229ec00707c641c40008ecd1eaa3d7424984dd0a8e14f4555859b1e7209bc74c8037082a22d445d88bf1f263e9441882b11ed609cc08c8141129e15a47b190ed007e090c8f3852300b514f68388f5d1eaa137424981a91ec614f474c8037082a22ec7d2894f0282450229ed0711eba3d5414281190282390447f894e87c70004003914f19f232cc67883e3001e489c64f803d0a7a319c89288b51f2643b45558cf520f6338a29ec1a919ea003c6788407007a319c89288b51f2641ec67184c10a7a48ec67d868b0dcb12dc8f1453d99ea33c427e85bf17e90f8e0008cf1196633e48a78061000e101c1f18cfb0df62dfc5558ce317ee33d429e8cf31c82151c3724bf799e20184203854909fe233446191e68a7b2aac67184c50ba2476c147853c96ff000467c8cb307c633ec34586fb2432327c6788ba51742453c0308007080e069c0d481a319ea152425b91e3119e22d44628adb18ce00ac7d6841719ee179c125907b19c6012c85a82fd02d92b6e01a8e0e952703dc09d80b687c7131c1f1800119e2001c0d48cf50a92) (ReplayFast.packedGroup 6 0x23c5d74ec188fa01c2217c04b098210ba5d7cec11db22eba760c08304ee3b045e4826900013b661358ed685e30bb4178819d02be048a76bc09b17193b06610809b04d62fb25ffc73f0e960bac17884f101a92ef65ff88931779128e2518fc285df0bbc178840b23292ade0b28ec091270bbc176889295670bb41758ab715652f7635f860e970b026c5ee82690132023c5c24ed5886a1faa0b6c2ef05da05b2769c24f04412ae6225844118212ade55c8379156d2f7604c8bdc9d8315448ef4ebf819e0d2406a4ebd8936125c78b44538896114c2288f2286cf112c01f40a5814a0d9c909456f829a15ba753c44d007d084624e82108bc317843134e75813239d274bc14719b139d66b189330116338a6c7c4951b1d358e1348d629c0f17142664d639ac6381c73a808f1cef09ac64a4d639c0e110473a808f191a228c1328c868c07358c108454d8c061532464c435007d1b4e36988c89ceb09a404c8e0784ca381a6bfc4971afd30ae246858b11b6173220acc2b082905be1a4816e9ce7131486e4e5d891a4402119c441046641ea222c043088938fe04c8c8c9c4b12cc27f907b0fc6231c48485969c2309ac67c4e079c0e09ac731808b19f1381e7038e11087600fc1348c9e9c33331c83d8cca9c23381c20d91490be600dc1b24e079c0e3942707c4090a82436483d4e078116381a705cfad12823de2704c341049115be3e1856e9c0f09a466a4e0384d23412275c4c509d537f60a890591f4e44ca6fac13d1b7700bc0324d8f893a123c66a48c588461b145754233918a08ca019cd8f18ca00cc64e4d8f805e00b46d34b8397063d9c21c8f38970710d42248f4c836713140d948a3806e228a5c0cb8317020cba6c5d0bf086a11246754d7f8916124c6794d77826e384235ac7c70f9a1ad48e24d758e8a1ce427b4c619b1e04f40aa8d9897eb13fc21146d3926a1b4a592c2090c9606ea54dc5a10a211f2e3e591988e831d047f7403d82ee00f2498c3ab01a523de82491ad03ed23563d288b38eca1f62434c15523e6214e3e090a2907b09ac3f5c077007e45420d8c1b10fd51a3e049868e8fcf035c3cb876704411aae19782a905ca1a9e1e886ec8d1f01f469b42a9854a0aa2346c73f0f2d167634b8fae85530aa419741f99f361e5c3b48588800f0bac003416d854241d201fc08f01fe00c424b81f90bd63eb445e88bf10d220f4418808b00ee34f40b680651cca42ac00a800f007e16741328e308b3b04b4122821500b60bcc05680ef1cb907e604781f901fe1a3a1f8c2a111ed07e604581f884a73e4c41941f9811e167407f869b092e2f8c5f083f1047e093c12682531c62214c90f81f9053e1a9c73284c70e3a1a32353c03106c90fc6132859d011e03fc5f08be30062125c7188fa3117e20f4032812d0d4e399415584c70e3a42ac84882e500e600540078047079e0cbc1f8834f068a04640668d8a8d4f00c404780ff0d36214c1b2468d80e606b417e459d81fe0f8e03180771f190bf61559075121a099c3d7836c854f0bb417782628497055409e8e1c82db1a2c2f586f51e9103fe0b6808f01fe3d4a0b6c0ff011e092c0b682ab098e3a848ed8fb7033a09940188497080e1a3420b88bd116a16c47c982a70de61c1c79b8f611c4212c421391e30c261a2437542a78d1a1aa43df82ac8497023c07f82650d361c84018849702161a3420b8365117a3da474d85b110461c1c1228b2505ba2bd2108c7bf1535068e1a0916881ff068c07f816d04221a9c8a48433230236ea108d14922ca2fd20d1c0ff0f7a05b4018824b049e0a9c17e845907c60aac2638fb70e3a0ad435582e503461a241fb82110bce31821f1c0ff054e0bf422c824b0f7a156c34d83e30ba635fc2dd8b3f04f21f6a1f1cddf02d90bf63de816d22ca2aac750819d055635fc2dd91ef011e3892153c0ff049600c437b82fd011e1f9a125c0ff0f7a05b401883e30496131c38e86ab054e1a242cdc5f30421092e3de855b0062125c6bb85f31f462b6c10888bb0e1a11c47d2824b21523d5a1f1c7bd0062125c02e84070d160d9437b8a9b0be63e1c49085b1025a04fc86788e11aea44044598dfa831b113421d8f3c81ff0634219816d01fe46048a440ff831a10cc0b68497080e23545fa91491b761f8c2608aab1d42012c07f842f0d161bdc25b8189033a0a3c27e861315d20f8c498859b121217042ce4dbb889648025fac44b23fd23568b29148831b09940c647df91aa2ba2355c2ab23b60ad456f86ab0dd906360b6818d2156005c155922f0fbe3c12355cf050e8e1fc2153c08f17d62fa4782418d82da125c355816d0062125c1b285f31b7606346ba808f1d263a4474685bf054e13fc4338bf51b511aae6dd8d770be63e8c45e88b5117216c47c988dd1bbe35fc6fa870d0b821aaa6facf3b20f63d5a6efc29f23b536ee499816c9aff023c7b2418d831a35fa6dcc5c1099906362e8818c9aff023c7494d77811e3a6a153cd75092e017420382a7011e41ec6fd88c30a9223326bac08f1d290a9e0478e8c831b43b483081a90a9613148ed804710fa16bc153818c9a9b22048144cbd89722242353c4b70d4d32ee7fc8220994f01dc6ba4c618d061a1c85786230f2e1cfc1974c2b9176211405f48e5851e2ba20b6c07702d91a9e3de868b092e017420385bb0a82433c23989210822)))) (q (q (q (ReplayFast.packedGroup 6 0x155e5798afb16e62bd45b8445f8c5e463c1a483050e6e01340618e6722960fe40f18fcb04b2120c117823b1539080e1e5804f231e0d241828737000e1ce4100804d222e030c06080c704060fe40f190931f96120c11780491f8101361a482eb08160134117420387960d2402783050e6e1ce488b918f1cce452c8de8202853b15942b08a468407001c100829d04d6030c06080c70d3243240f781e30daa424c7e59083090608bc115823b05c21a0422a845f0406155c66e8d0109ba362a2abc0770fd635c225cc23b045d0e1603b8d7084073d6c6848f431daa3c9a027d0c9079607f40f781e303d241b406380c1070a013c5568ff309721644101800704de2eb2101cccb237a07bc0f1909903d2080c88b87ab04de33fc68385570b8a33d22abcacd0f8609c4687404f87961434564804f000d12e61c291bd03de078c83690990182031c0f48349079607f45568ff30972001c3a091171f96424c241847917522eb45d3822f0aae2aac5be826501022e422abc5b70f0e01445ce812109fe12c45d98b6316be29545ac86cf0ac6383a25cc385237a07bc0f1906d2132030406381e903fa013c101826f04ca098484184b9196e020462944b98aae050425c8cca8aaf31d40408c40897305046638c491986110c25c420386560c041758fcb09061ec42ab822f0e9a087c11d8202870b46f40f781e320da426406080c703d207f403190e515622b1c0278ac9070a055409e89291f96120c557822e959340e4564861d222d0e1683691bd03de078c84c8ab1070a023c7ac4ac9a072465a1c2c49b21ca0d641ef82f3004a0e12563c3cb06b20f7c17980070a1a30ec012849b02aa0e12558d0e5237a07bc0f1906d213207a41e581fd0b1a2ab47f9859102aa04f4558800717b63f2c23f826100e601dc5e34ab18b2204f40aa8ab1155f0c04175821f155d2ac6117847d090601bc5584aaf8656012411d8aaf0f622ac67e580771a5d2abe88b8fcb04063c1a556d06d03d2078c1e587891f66001a2c8caad0b222b1c2ca8ace8b23164c2c88ac8955b2abc556858f15610a8e02482a300d9426683b86d5211b1eac88b4ca9812a04625aecca91a452bb68468b5d012a2bb2846ccaf1d5601f46a95087a10a3adc37c8eaaa10b1c4437d8f1ea1070124036507b8932127466c4429885221f2836c349020d2b163e1815309c62b127d9c0c70182013c28b874509aa3f2c88b422f818e471a115c22f04553b7e44b8ede9aa3123c8504a93804e137c5494cad9d3e04646a890e5195a3bde13b80009aa3020c6a84e198f7a428a689c497082d33463c98fb30eca1b0221fc119087e023c660443f82323bdc21f906d007e41ec0158d13116a3e4c0418c49088a33448588e18a0f7046477b843f007e026464540879916021c624506d9dce00fc661443f887e11247734ef79dde3bdc4648ccca0cb08647f350638a5246ea115c22b004137c63d687ec90ef08b415b429390ee0a4a696c44f007d145623d90f6831f2aac03780470a29062e0c58df1031e34b210ac35103f1083e2bd83a90fb5001610a8005041d417e2f985ed1e4d40de81b89411f4539ae205845c9c6b38d472a4e578b424342719ce331c6a39aa2cdc0370b352dbe2588e0e8e871ce43a1860e95f3038457bc5a303712bd631d8af695e72bcc5b78af50c662be25b7c64b0c7e2dba579c6510c72190c5794e35a0be38d42f78e56a0bf17ac2f68e2e9e47199c8154455a3ea115479150598c9a41461048e78a0530c8c18a82548ad3124c2b450219ad6421c89942af8142151c01382ae9fdf028409c80b69fa3028401a81371fa245d22a9c5ab0b5a154c6da4fe7868e46ba7e9c65f20c53b862c6905f1dc13f3e12182471cf13ebe0a581431b8137f624d8dfc8a17111c285469d88121a726c2c4931b091ab624786ac9cbf124c72f45cd891a17327d4c1df24393e565c291f09dbb47a476e4f918ba23e4277dc7631df53b7e1e18ede9d7b124475e400f801e435a7b6c0e91ed92f865c28be098672ebc6194ef1891a45e236cc4b70db1129e01384a69ad7110c83d4ccf8232333c77842af89be35ac1578a929ad712342e291cc999f333c1348d6a9f23152c88e4ea58b22332a6b5cea5023200040448d6a9d47131c84882b51ac9383e2218e0e9cff102473f4121898e0482665cf7f1d4604640478cca9f0f112c4514f7f813604627bcc4990d16436c7c84f6f89021b02665c269199504866df86970562005c00c848900e6048483a4f6d8b42134a7b3c1511f5241627b0cf611e5a1c5475a4f618e1e1c1c7594f4d80f6347a768c0d7019938f60aa8dba8973151c2db8191097136d636f83db0fdd362e08585e11b162cc2654c07b1b6d2d1e6b7807b19b11d2e7568ed109c636d2190c3210e961442370c2d7069a03ca2f0cb470bd617bc65440f585b203d211bc06f00e6003c11b8f811c7a35922acc6e104721782052c5590149210634584990df621027a5c1a1226d21661d887da8bc708d42f18628897312e427f885900893d1e06d853b22f645aa79dc2f902b2216c4434f3786a21d9c3cb4efb866e02c417d4ef98efe176c9184bd5827e2f52285c48b0a15038e07080e300dd31de6648c63027631da770c5bb0b823d3a2e5d05f1ea2172c7b64edf8f460d7276ec4c123d53b6e3b487969db30f441e587b2975f) (ReplayFast.packedGroup 6 0x9a43a4469d8d3a20ca3a4c7b117e225243a487b1063e0c4c12a884f0512000460a4a558d761fdc51747b1975e1a6c3d88889800244fa3d8c09b17d91d263a4809b11111d26444874904862fa460a894900020a243d8494981022f0a488c0951725222601d8bf1175e1a6c393474980761c9c34d8baf17e20c7418982ed05d609d41fd81190d760f945718ae506f22b9a3a2c63d14e900ee488803b010202344498b7a80770c4c18f888912220ae412e874900763f3c3a28081012e25245d782b9063a0c4c17583fb14aa2f845f4811909460f945e782f515c529564498bc892930a2c395474591122444189831f057209743a4869b00760ae43a3873f0102025c13987d71292224c5dd8bb70f7e1d124a4c893177d1d2615c872b0e921cfc144860c922324440b68bf0807700ec90a493784e632b2494c083011e2dea488c889175e1a6c0b6872a91131b0c38e888917e2020c5de4889813602044498bc2909f213c5c6808f17e1213e3d880951dad1ec60468ba08e8b0c7418982ed05d60fec5df83e5160e2c3c17a8377176a05cc55945a78b4e0f7407487f10e8a145a3c4c3c501b6222a286c6eb0fdd024e049850c8e67103423b858709f11ade3d990968d570f3416d840087c70d0429886550f1d08d61f182348287050c6468e9718c904d64278135190231ac0978c928d2731e466c813b18c9085e0008fc08127024c5ef809517c505460a8821688ab24dc22a4135826a3ff462f4135828e04d462e415182a215942af8b3e82a32ccc2b08b2e828705446e581431ca505460a581511b411a3e4a2878e8c8b25244a2890b202617ec39984e48c57018c045804e8c4f02340478ec6812702440498bf28b97021462545579caa050c6e7450d970e2e4404e8ba486570cac8594007873e001a243cc6b1bb202546db447998d2468c67e445f83de10021afc3c106bd0136046815c800f0d240268fbd000d0a564ce802083fb264c010412388fa464a063c25f0529013e027808d011e38ea027cc8901363242003c04d018e048c00383cf0a1a013c1a491af1f8201cc240906882df08648144123818e0d2413791ae818f048c063804d07fe07a40f780d702de2b5456c8801159905be06b816f159e1fdc565416f901a1fec56b412783de0ffa091c34908be001c1e7850d009a013c0fe812d02de463c091803b00ce11d423c8073024e022624385570c4e320c2e580891bb1189e6b380890231172e6418139011238722abccad1b6e04e4702448788a6121c0448cad02a605046c644879906347409d8d2688a704640a981411b29048e09685570246049c00d848704c507f6003812d079e1434026804f069207ec0fe84530b96189c6568e05027a32da313c08d013633ca2e5cfc508ea01cc2c8c5910102026c6bd45919ab2020c763445388a63f1423a80730ac605042c88e01010634922c8c081013634aa2b1cf7f1959114e2298f7f02aa050404d8c7c88a732b40aa814118e908064948cca83fb04b48de90bd00e63eec7e040078a1a031c026804f237a0d241fc800703de078c0f48737060a0c1c0fd81fd04de098c100851508a51436026834901e5080628687890b222eb40468bfc80a33b842e5404d84ca0d24028906d060a1cdc084845907de013410080068aaf04b40b7823c8973052409e8dec88a7114c25c8bd5181d12e60aa813d17b5114e195832717522e040a08b94887f11dc2418582847b08f421f8c6102a235da21fc23d18ed10ae11281a28603089470483410eaa400212dcc971ac6323a11acf8d010601fc64840878d1e021a028c2e100a108ae21f8cce81833bb466081511b7901468de834904561dc4060918f0186014422f858480a308ac3ba91bd0182463c061876b0ee21cdc028804f05d608bc86483ef03c6001c0fd82a30602096c11a845304763c6a180cf730d0d096e12d83010106361a180c3010282020c6b44301810634c212dc1191eb60504710423b88a63d4a11acabd042e2afc2658f5a845f07bc86440c1818208ae1a482650609087610e8e29199d08763e087bf1e51085e55d8ac10aba2af2028c62f1ff20b8402841ff8b121762083c6b70c11031e3c283d1000d014611582dd046a031c169821f0692155c10b821d0c8a014411d81ff045e041c18341ff93a219445394107818e03061a48301020d01463c380c70c5e0d2400383cf07de014408280c103fe08bc205862880a310ac0288f850c5508d612d823488bf07bc084423585ba08ac063862f06920bac10b821f04fa0b8453a8ad10c8a155c5b9878708be08d4117842b0c5218ac0288693098e1aaa22fc22b009e2c548078b7506f61c1c667422b85ba08aa101c5e708be080a12dc0c31ef908f611e825b18ba0504635425b8272222211ec14f18c108ae17085e70c8a18bc23040c786920c1439b80c7000e0d24317825b07a20d24182873b1cce452c31785630c52189c25f82e107e1031e1a4918f0182031c733914b009e08f41158563046b08d425c423d803e121411e82d704c51176205862f08ba24dc51c8911147508f600f80190f6208f416d85568f6308e436ac4850c8f007c131445f8c96190c4eb420393b22a0c3238a74809f0d241e5804f231e452c1828e6701861cdc39c8007222e0804101845f0daa120c3778fca8dab080406080c7045e08ac11d856385c2)) (q (ReplayFast.packedGroup 6 0x3d41f284ed168209541a38b0906a62a641aa8b550eae203c5ab86bb06b622044a28887104e0ae40e083b1158607c4056906316763db45c0cb3517f22266317872a86b740bc17c8b35015a15d442c8ac284ab2c6c1668b53058e2bc41608b0301ea0f9411682b906b62514440825504ae081410d821916922c241f0c76105ed095633c866f16aa2d24407875316ae2dec58482f7040a09521adcb1b059a2d4c1638af105822c0c07a84ed16820f841f288990cf219bc5aa880f16ae0984589835b16122dee1d6906486b718bc5a486bb06b62cd42ba887922ad0d6e3a98bf9153207ac0f28ac315c2043c3e7887f112e0d6a44ccb1b059a2d4c1638af1057246d45aa880f16ae1aec39540f5866203d2430c21904a903d6199833f16122d5410c867901e9217e68e822f80f6318a0c9c219230505be0c98b0910be08bc16e816e845f064c584885f064a08bc5c2485f83262c241a2872d17020ff20c9c1930e5a2bc45c0916116f51cb61a682dd07f5064e1da83cb079a0f3c5c38b1316062b840e081ed03de2b0c54c806b021e0cdc05680db0326218442f888311320be4396835e970f0ffc16e915d170b2dec5784b8195e207bc5bd4b75879e469c1fd81e705c22dd227ac3eb115e220c17c87cf01562cd42ba84f496e703640708b7311150fe61e683a707f12dee0298a9896eb2d4c5a084cb02312dce1e28ae087f30b4c1fc4b71a356056442d889c96d31e0418888f30a0d24c66cc82ad1901056e0ac82ad02b511e623c82ad12612b960878ae496cf41cc03a4b63866e46da5afc5651b312d6605980af12d926ce4d989bb0a52259a4cec989131a08244ce412fa04e0ab4646812f18f12cce3bf82290f112cbe9198618962b1d5c8114b0f81b645ea583d119200a03ea57dc345073e0fea07ec0fd000d178e336845689db205440d82c716ae2d5480e8af084731b9c11c86ec828f051c0a68c628043178c314840f0041069627684ef03491cbe794905f1d0d17f602180f700b517e62fc872f0bf90b3e83a8267178a0b3a57ac44d10792abe1168aae8da72d9c5b4880f1639111630b86d308890ab60478137029e02341568e009263378409f8d968f9f02cc17c47119262033a35ac3cb0bff0f3413140379a7a00dc69a826b0f9e2bd201bcd390d6a2c1c5878afb1a6600dc24582c7012a310c58a8d370bfe0dfc13b8d450e222b6a58ac09504e6310a583cd3915f634cc35a85f30bde35146a18b070e3e34d469e83e51a6e0a2c04a8c42960f2bec6998d390be635142f38b0f0d6a121423b8bb9176e1b043e48d3707ca34d441e828318852bee57d8d3504de2cba57dc27d04f6310c3e7cd39161e1faa35acafb18861ad46a287cf16292bee69c840b1a762c1c35a8d450f9e34d450f8afb1666289c137918896671ad46a28d390be609bc6994afb8d6a351451587111a791f3e69c8b0f15f51ad613a87cf090611dc206847d17722edc35a8d411666288459fc76f09e12cce69c84dd1a7d2c560468d348f9f34dc58a8d350f9e1efc6a28277165f02346214b159a6e1f3c3df8b148f9f34e43e78b0f15f62c561358d44961f34e42058d3b160f10d469e47cf9a6e34d41ff83e5145d1f263e487cf212d2bee01f8af584d2310a4aac5410f7a431a05ec0a10a8e138c4aa88b511763e244228fa501791e9e3d390788b4b16948b74af384521b444964ae78186463a572c3c120820654571c38711392b6611282bb04912b5e231819d002a01b2239c541096e11ca549c0a115252b5616a807095a3059c8954acf8f420d7a566c34d045a0952565c04f0c5602646594ac7874a0ff2560cac1158e37a2564c4950f86390426e91388cff086c33f4ac7813637ba560cac104d231ca560c08f1bdd2afe38491d51f592af602f8cbc95770b9c1dd8f8f121102a628f80dd0bae174c0e0855b01510e561e5839507f92ae61a8879495670d4476d4087810e0462558c755099e2192557c3d9242124263ae837f05ed237e3b491ce918f1dac84448c58ed60d2c18447178ea614ec3c740eb81d61c5a367c2dd23351b1e4858884839714bc06d81cb16850e761ce90e088db1f0c356446789fe11c4233846d087a16f446289090b2e1b1c3678aeb21ce108a462c43d09fe119c23688c711be23124a4c5bf12912ab60b68c150f62023c1348b96953b15d4278416d82da2ab2213c43b084d235e34584bb11ad05b6558816d153a3e545d0416d8f622e1407f8aaf02da2ac613487b0955f1ec413487b1170a03fc5578f8717112abe13287b0955b30cc13587b0953b1ec460a80ff174125262218e24911306747db416d82da2ec23d8cbf1175e1a6c4448bec8e93079c037403b8e9200ec1358c328c0713142e881a920f900ee301874900761ec454e8aad04d22522556cd6308762ab45f48be512492ab607f88a304d22e2254ecc2518222f9c55c88a28f631d2449987b09253130402591630cc210c2301c74900761ec413d89290c062a7416a8ea0953b252407f8b9a8c071d2413d8d8f00761ec449486f3083612cc4a480ff17422ae416a827923b62eac5c986031b71252660a808f172d24a673a8be0909f18dc82847b1909e1ec47f6484f80761d24379892904f6213c0418bc0909f2ebc34589490be6213a4a4c02b175e112c7a4484f81062eea01dc03b186e1ec40478bb08f63) (ReplayFast.packedGroup 6 0x1ffc5404bd58c7e275a5e7c9eb13da202c4f74bc985a62ed23cac48508ee407c3ca87670d812f1e189873f0f292f0e2428477081e11f477987a5200d2efe5df8a7e9783271c40789d8977f29f44078a28977b116c22a8bbb943e28fc4078a4097733fec73387a517252ede242848306a23b641fe4bb5971a2a14541880f14552ece00c847d05a601c25d5cbab14d629b44058a689763268c4cf880b13412eae5d58a85102e2a225d5c811101a2a0a5d4ca371482204451e4b9b93fa20245044b939726201c40c8a8a972f1ffc4f84b95972a201c4098a8c972b2a1c3fe8a84972728c43ff8a2c972301644c14b8d971228bc4058a2c971320644098a88970f20645354b85970a202c40989a103da28b25c2c9a3151207b440c8a2e97030d340ed4b7588ee103c20687cb23ad2b0e2418ac28b67120c23e919f0b652dce31c863b13b12d5e3b8822095ab006423e8ad496ab11dc00980670506466a5a6ca0b13222c0c1bb906513e92d262bb80c509e52d0e53989d10ca229d25a0c47700260e940334b358eee13da58dc0d701a502f609c80bc9627291c5848a4e817b124c01a80bc9613103420585390a4225d48af8a4492ef147429a897696072644505837b145d2bc67ef91b916c52b8618c903c959b1c343808ee4859f0a841674ac3803a04941cc812a955f01dc68e4a9b892615042dd9170953312ac6dc45038b82378a0a6c2ad205a372a0a3c49322e105162818147029205340a28c6a919f13846ec482d99ba023c78d473d864618a480c471181a61c44733442987621b1a072c0e508511cee14f8ad68e630d4c55746cf8f4a1d943eb46c78afe20b230dc0b116c517661a682e3208515ce3e781c71a99140e726814718be054c64944f58ece1822276c9ef101e27b20a3c4ed1f5e051c66444ed9c9a322a274c731119d0f5601d87730bc613c42b98fb4873b15dc2ec42d781ca03842d942558eaa2fe2120c0db0776222a0edc3cd05ae1002026c351009a1e5a0b7c337015a1d741c18ff682b30b5c56641519b6605dc7634103839e01ac69e40d185ee1b1c7bb404d8e9e1d943b4876b0ece2c245a480d106ae056458d816f15e20e2431781db0cbe2d343bf8227009a1aac581810304120cd417382fb10fe2dcc084404d84120cd459a8b57038207a40f78ac302a20e0c3e780b3110a221c438885b009a09220edc159163603443b28b5716a6076c0f788111681076e5a9816f15e21d3c3b58b090ece2d24068835702b22c6c1c4862f0596082419a810305f622144388249044a457458182d3080105be3b28159163603440b781ef16822d5c8da881116a505be0b78ac301a2056458d835705ba0e248da84010cce2d4c1e683cf169a1ba45818ae10d9607141628e44820702ac081416f82b22c6c06881e90d9d0566068876716921dac584876516ae0f7c199837f02b237ac48480ab04122bc412a810282b303441c4876516ae0564578867910262d4a0acc87f122e056457080d107121d945ab876b16120ccc3b38b490e7a08244098b530cbe2d343bf861b044e106c55d915f01be2cea0acc0d107be0d5c070810903ca0e7207ac1eb020503463b58b090ed22cd454c80b10eca2d5c3a7873d01a22c6c889887f110e3f5c474816f02b203d20b7c1c103b607245a083d515c105661aa8af106321dac5848769166a1d945ab9113110e209c43f89170ece2d2439e81cb167621f420d861b169a05bc5708159102a2d020b7c76b16121da459a876516ae444c44088ad06fe0cdc39d83bb07d6204c15d8b531fa62c0a07ac0d116362a643cd80f504822b840e4816e84831dac5848769166a1d945ab9113110e23a443f8fd701621d3c39e824103b62d041eac1591676147c26780dd0a0613a42c6855b0ba909063b58b090ed22cd43b28b572226221c413873d03962cec0ac83d51681072e28f80dd168505660748a9a81eb1dac3b4876501a207045848b3515322d5c58d9113110222b41bf833702b22c4c1db80f482df1dac5848769166a1d945ab9113110222b41bf83370ece2d2406d83bb07d6204c5a991b50cbe2bc45a6820904821dfc55d415983822c6c1308b03077203d607a83ea81a31dac5848a990ed22cd4058876716921d945ab87390e9e0d4427a8b631052256c0688ae116ea0e941c88ac3162615943d087c50d462d4c8da84ec81a32c2459a8a9901622d8c443885b104e21fc44b81cb1682056406883a502dd034654c8b09166a02c45b1887f112e2b0c06881c3159e367c1c88b1282b307040f68ac30aca2b3c0ac8b13021a0e4488b44f586de0de458983cb0e5a13b60298af087ab2054276439d96822c6c40a881b16ae41245aa435b895a354208fc11f07aa0e7212acb1b04aa2d4c1ad8b5506aa204c276cf9b16ad0d6e12a8b5310322c6a12acb1b04aa2d041ad881b16a90d6e12a8b411636407440a8b5684ab2c6c12a8333067e2c2480d8b5484ab2c6c12a8b0916f62d5c80d880f16a9095612a875d0eae2d5c80e8b5484ab0b7c07a8b1b038209545ab880f236a2d5212ac6bb04aa0dbc1d8839b15862c4c1db84f484ab1f6c656857b06fa2b0a07acb1b05720b1c16082cd15e22c0c5a980f507ca13b45a08255068e0d4c1aa8b0915322d54407875716ae1aec1ad8881128a2e143ed857517012e1658d82c715e20b0458182cd16a6))) (q (q (ReplayFast.packedGroup 6 0x1864343910f1ef60f6c340910704c22dec2c680f5067e206c40c8a691f16167c4dc8a5d01be23b454ec8b3149903d62068a75150629f450c8a05103a176c19983710ec229ac2fa8915105237ac05580f5149e1dbc2ba84f881eb02ac05887cf130203d44d04687861a1a1c5c98a9d0d760b0a54ec5e51505186635f82c2861b1a1c4e382c30d7628ac1868c7717250c3634382c3138e2dec4fa86bf144e1d8435d8a2b054e143434d840f08163dec1ed8a290cb6441c2ed86c30bea243c48b8619061a0c3c54e8c7714592a762c6840d102e28942cf8a2311da2884459c76f15390b0e153868718a6143434d840f08160b0c6408bb50e3619bc33d866317762efc4598a2d1142289c5178c8323521d642ed880d135a16342fa8a25121e167c7eb8a23083e037c292850691671a1c62982c319022e3445985e514ab2a2c3fe8a88916709ac15382c3045a314c3438c81176a1c6c00c83db23520adc13b8275116643b45b048b3998232a474f42c3854e1a1c629850d0d36103c20589c713b62fc45ea8813102a3dec4eb89cf13a61c6c33b8db50cd636248d489c90e7227444d3858d0b3e473c3ac85db139a25a42fa841f01be149c4878fd70a0d0a9e3438c530586271c242801f054e098c13a88b30d7619744eb881913b122ce4ed8bd510262f144eb871b06d519763c1848508ee103c23e87ab1de622ca161cc53090a103c00f847d054e098c13a82c30f0619e43398c811dfe1eac45942c384ea121400f826304e21a1c629850d081e10341618a2d11422f147f98fe306d6163438d865d14563f9c3b7881713ea288451283391f16167c4d69147144522865168b931462295451542c398a61a1c64b82c3172617945458a830ffa1aec54445e5901e200c54686bb150d0b0e13a8485003e098c138850d04d6103c206847d178a3fcc7f1836b0b1a1c6c375865d0cd23f9c3b782c314062a0c51e8a4d103614c453491191f16167c4a189b914ba3f5c2f242c38906206440e82c3140a29ac74f8e6f1f162d8417a88a11b61325e13a8485003e098c23e89df192e27c45e2836b0e3627ac37588190cce27b264bc807100627ac33c89ec99270f7432d4c8998be203c3fe8d891515320e5178a2d0fee20345188d891449320624284770cf219cc3604c7786aa3e6a63ac9df059a27aa639c06b1aa52f0e5b08e9f07d2391a5b0c3e507ce38da4acc0711f811a1e1358485003e1a1c1a6827518251976242847708fa1c6c375865d0d811a1e4ac86bb0d0e27744ac89d70ffe46b44ec46878d0e256413583d1074e0fea343c95918a6102c18d831306a21f244ec86bb13ae1ffc4ee8bc308b21a1a4accc530a1a09ac4ed8c730e3625644ec87f7101a27744e783d10fde1fcc6c4879d0f5e16342cf89a7138a273406f8c75069e0d144b489c30a520de45b0911898eb0f4482183fb038207b41b78ae513112566629826b18e6276c286869b0cbe19ac1a889d313a2176c3ac85f512162564624835106de0e941c88989138a1e843e285651db6272a639c9db090a11dc4eb86c110163cdc4ec461798d2185c4ed4c6993ae0d345154c61901a289262fc80f102a29aa62ec981101e25c2629c50d04d63acc04d8f1a9893121400f8c1381e6304c1fd4c4380323b02609c3cb04c5185e40589d88a1b185c35d850c98231b6c3124bdf862e3ef24bec40f081628a481589c68a1b25f430b850d0c5e103c2058bdf1822189436d8c431826193432a8a7498871ae430b4c11881629f4325865514e2178c51d4bdf8c5e185c4be8c110a1a29f453f87f71502274c5df900d04d60a1c5ef87289823103c2058625081e102c81586db13b2276c3fb89dc92fb18bc207840b12fa18a418b879a97ab276c3fe89dc94b70f941bf8e6f14ee08244ed497d8c2e1aec317850d14fe25f454087fd1f7228a24bec50d14fe185c317826b003211f44be8a29209e2ae414587391b6a30424becff914021d74009840d003a102c199881506fe299c1c491c312fa034c525902f0162221c6d8882707d2072c52d87958b3e143a321ca7d0c8629c230bc26b17aa185a39ec485081e11f4205873c8c2f18bc30b850d04d6103c2058a7b205618a44eb831f062e0c8c3ca8203188628ac20083fb0f922eac0f7874580a625fa286c74518ba314c624826b0a1a2f5638a87131d55095e10d82568a1b18bc3a28c5d18a62dcc309826b14e62a0c515834d0d7e121423e8a8504361fdc8788257150e0c8c116850c8c2f121423e8adf0c2d2dce5b98bd51505314e317879518a60d44515863b138d31763a2862f090a11dc6688c5c8c6f18c431b89d698bb1d146218c498c6618c45414c4387be310c6244c5386aa1e52624cbb50d7e29d2621c3df0f1620645da86bf14e530ee3c28c378f4a425a5f2ca2d0c66289a3a2c6b90c5e102c5f284570e8924261998908981f1b8480681228c6b29dc31a8a4097bf09ac1a682570646424460783fa8e8b2f7c3a28a3897bf18d45ef4be5a36a1ae4317840b17c9190622b8640984b02c46d346418c7e190451f4c23811e32ba609c45b17f930460388aec981f0a2c5764bfd947e29043fb8a4297e713b44ef4bf19782276a5f3c7670c192f965f289d10c82115c51c4be5881618d431b8be388ae27225efc633147d185e205840f0c4a304c60f8c230c2e1bf453d4bdb94fa) (ReplayFast.packedGroup 6 0x2d5e00f80130eda2d5a1d1c3a31f55304e13383fc8d4f014c4c1416b890a11f41e686a682d305a438686f71e3d05a678e87011e5d059e0b3816902d60ff48d383cb229930465d9823497df11dc00980668bff172c2418013003a0ffc8cd839f07220e9c09485ff08020d441a78bb1019a2d0409745ff890a007c2ff45cb8b962d0c5f785cb01ea120c009801d18220ffc60986ab069e0d148cd8391074e04a4066812f134626843fb89a5183b1b7c3934c138b9630441ff83910da9304600c847d05b63026038823497df172c00c847d06a21aac5bac071046a2d0e5a0893b85c20ffa2e5c0a501ea172c1a8865f05c224ec5a0904f01e6048c393493b81ea172c1a882e118920e44242801f04c61c9c1588aec8b97172c07a8b430fb60b84009872716ea310c838826112752dd617080f50b962d0c3ed801320e22bb25a1c5cb05c2029407a848508ee007c0098727168618141e8900d0dbe2bec5ba806702c22ee65e2826296eb1214207801f00261034146916704c6181c7f14b4388ee004c0f682bf00ce2bb22e5c2e101ea1c9c2e582bf16822bb22e5c391074e121400f860504571b7c13140a581ea08ac05285cb07ea1caa416c9a3134220344cd45cb84560e9411582670b963ee41158483003a02348918eb31bfe38dc09889a10f1a3ab22e5c0a504562d0407a8c8d04ce1c8c65780191b7e172a3a4c5a31fe502967dc822b16820dbc07a8483081e004c00e839f074a0e441d3812917562ec43a480ab019a03541a781ef1f9220b47b082dd029a029466e482d9756280c5428a83142e29cc3fb83391bd62a1c43f83d1112e10045678bb3201626e23a4cb41025e0fd42abc2bf15d908ae11582e10aad1a4e207840b1821155e07a872b045703d42ab874901ea102c4168693045520b613487488d271d245d982d305ba03d44168693150a1efc66f8d7300fa3c72416c82d19b91a4e242840f08fa102c3498a7b0c4a1bb43d286cf0fae1db40a6482d8e922ecc1c2474981ea3d841ff8749081e102c5ef862914f62bb462186e10d2620b23a4c0f5002641c484f821d15091a4e31b8b7314e61d9c55c45578aae1c1c3868f1a8aaf3cb43898f1c8407276c5208a7720b2281a0a6c2031685052e0a68692814b395460e8c1f0aae04c40a58e171e4e02945ba84ef212d03d6629827501e91816302874914de1fdc536474990022034546460595122a2c3fd8a6a857f006423e874881eb0afc1358485003e03d41a28c1281eb03d411f860504ee03d460482431d06025464e48a18ffe29d22fcc76f09f117d65018a050ffe2822286ca4f149a1ffc529430d935a169c51142bf84ea331c15f85f91cce2ee41868a2f145a2034512875101ea0d043bd8cc3144e22845da850d0d36098435f83db0dbe282c51487f319060ba411385db0b3e26b42fa8a230782242c06f888e97730c346048bb901e917e61868c0901ea17e45dcc2bd13bd17e628682050d360c34663821f144e17e44878917090a0afc23b86c101ea09ac35f8a29127a1b0c3948cc7043e03d411f840b01ae1b7622c86848d7f103c20586dd16ed0afe6638c09061a03d4286869b081e102c35f86bb144e28ac15f87031772277c10285f9121e245c49e8a291ef62fba663c27718120c3407a823f090611dc00f801313ea331c35f86bb144e08845158209057e1c0c64e89df1d16098485c807b1a91331e18689f501ea08fc2428477003e004c66382210c0a1ae46688bb4998f0c3407a82771986289c1048c9d011e3a0a661c30d01ea103c35c8bb50ece3e7c8e78cbd86d632a602c897097731214207847d05d6399c5da8b930d7e2ee43c28efe992f043c7064c0984d63aac602c08f04ee32ba5f7c0d711411866517840d08162ed451585df10221fe45148a251462107c3ca8a2286d7287c2f2867117690c36286826b07be0c3430c8eb306d62fbc2f2866d176a204c3388a4097df3aac2058a5b97de3aa2336c5e5176a19c451e45e58cda19ac5dd436b84d61864755836b0512308a1b5c30d04d6186424284770d821bcc2868eb30e363aac13a80f5047e3a7c52d8c051812399c1b58a6d151217946c4801908fa09dc657807d00de354a1b5c80f06ea29541b58a189813281c3fe8375141227cc1b5c36b1789301640a89691cce281a5f7c43d1d592fb65c88a40971b2e34546880914d92e3640a87fd14dd25a640a881b15111a1e62f8a89103629b230cc2c701e90c36286826b061a307c60e8eb30f920f94777430d84d6186418682eb0ee20eb434390970f4a0f7c5c985e50d762a0a343cbef07ca3022186c27501ea09ac186868701ea08fc302861904d6121423b840f08fa2d841f28bef1cde3bcc757840d1d5a171c4b48b3f0026103400e840b01a603548af81eb14d62c4c4e2c51d14ad25a67568eaf09e625a46d8461981ea08fc135848508ee103c009840d08fa00743c187651f36035c82483130c0a1f2477984f101a618641f28eaf1d5a36c4737896989be0bd44fc4687858e3a7a30cce9f048639f2302c01f0026181411042c38586273a186cbed07ca3012161c81d1012275c88789dc81eb0b0c07a87650f060c342428477081e004c206847d003a3e6c06b904906260d544b487c91de6270c32e84f1138a272c0698371054f02c46de40f5861a0b0c1538c530a1a1a6c207840d0816)) (q (ReplayFast.packedGroup 6 0xb7c2ea83db0dbe08b46c48c1d80de0ada2eac0a5176a1a9c16f8a8910062a344b48a6d003211f427685d503c201c44de82c118e517560528b07006e26f42d185d48d4f2a244018a8d12d229b40528bb501ea1a9c4c181eb160e2d842768037137a0f7407085a303792d8616a8c1c960f006423e806f00e21b7c6c446a780a6276a0c9cbb507562b9c0c986a713b5064e1d58ae7130611dc0c982df051a3f0c0eb8b611c8d0d5612685cb11a20d544cec3ab1ccd0d564688a0706662c1c1aa85330f2d1c46058841f1b8914ce07a85ff14ee004c00e876914a2310c4c1899d0e2202c46e885ed1b9e19f46e485331481310e3b48a5106aa1034205879b22be13ec3338a61148229fc28d841f1e192c1e50380f50bfe29dc3b0840d0816276c1048e891d0e2c1c1ab88df14a21e6c8af8e8514c2146c26f8a4105f619dc332887f150a29fc612c9170dee24f2583c40d133a2ace3b484f0933b260c009801d14a21c4461245ff881e17fa468c0f5081e23447e6876713b6182433891cf17d9234600f8013003a29dc06b8a0704420d544688a6d1db613ec5288a41133a260c06980b10a6637224cec4fb14821d841998205081a102c0f583890cf2093c333915f150a2d8453f8a6101a2107c3878ea891a320748da8a848bff1d9c30745cb849a155e07a8858849b155c4d0824d01ae2632126c55713420934052899101ea004c206801d05e60ccc2e58965019a17fc4d187db0eca0dbc27c87d5223626543d589a50ec640bc4c78edf10fd17fe179855713420934052899101ea103c20687b50ffa08744d283b3230a3f8c3de87691b9602c44ca45cb8aae268412680a5132203d400f8013071241248e789a30ece204c4cf91850cf21ef4110899d1d0d155e12680a5132203d42418013003211f400e880f1036200c40c89a3133626944cf911b221e3e2c8c2876f0ee201d44c58125130e03542ab4037839a01ac01b455788ee004c033907b00d6312c6948d6f1a3e151c7b3424d814a2644241840f081a006423e801d042a09344d0881b100620644cd89a5133e1e148878f8b0f4a00ec03a898b024a261c3e59097178a1dc44c7898d06e2314a126c0a51322085407a840f081a1e0c126899b103a20244cf89a50a1b00ec3e586ce849b02944c88215209225942ba8995003a004c067848308ee103420581f901ae0c644c6887d0162265c28f8dc8842b120c23b8013081a00744d18589101e268446f80d70ed205a606684f6814b120c23b85cb0bfe02940f6816907a2093428685d1042a441c5d8450d849a17fc05281ed199203d43ed821d134509362e58cc90bfe02940f381ed057e0074241812502d22f1412683d108ee004c03381ef0a1a0fec1a280cd0aae052c2e891068a1b17fc05281ed003a120c0f38125199205a45e28485003e0b4c13142a598f201dc694424d803a120c09284770026019c4cf89b9142e043c63c8d2900f601ac6ff82d313d505a62ff80a503da11dc0098067057e07bc0f38cc90b9603d4241840d00320074205824d0fb617442ba82150a1e033c28680ed201e17d43b182a502d2267c4bf8a5d01660cdc05442a5890a11f456f86ed0dc23f0415c83f7155a2342126c5ff014a07b400e848303ce049423b801300ce07bc66485cb01ea093410e8a8513462a3411e87ff019e2acc544424d83da11dc0098067057e1214241847d0b122acc06081690dda0a8457640c195062a1c3fb8a84814b172c06080a5054a310c1268b0714d22a1c2bf87fb1509310e05282a51992172c07a87db043a2a14536880515192c1e2ff80c103be120c23e80a5054a16bc0f48cc90b9605dc463824d14d226e44bf8a4d14062a1c05885931b99093605282a501ea09340b440a58b9617fc06081e903be33240e080a50c5e03d45d587db02ee15fc8078d09188629ac4fe8979136a291c19c80db0a6a2c1a621c817140a26046218a4e9a1329a44dc897f1506293450180db067214b4583c0b1160d0a962ff8cc901ea1b3c1a884770b9603040f48483002600741528e671db61604069821d150a281c536898314a2310e26580b11b8d0a96664904f014a093c62140c18bfe172c07a8485002611f400e80c11a1205a456f8d3105d60d1407e80cf218a425c15287a51db62eaa152c0f51a1205a46988345054934c607a85cb1a1205a406085ff1992004c00e80cd01aa331c1a7876f0fae1e941524d09818233242ff85cb01ea004c00e8a691a62033406a8cc711be1dbc3eb87a51a1134c62e580c1199217fc0528013003a0d1407e90c103e625fc1e783fb049e34be02989d69a132a1c683c80115050a9666485cb02d60a941fd40c18906030466480f508ee1f6c2c1895d8ede103427b42a588fa0fc2126ccc908fa172c0b5835107e20fea060ccc90bfe172c05280f5090611dc00f801300322eac2c3878306a2231c03380c11a0e05a48ef80a702d60cbc1fd824d054a2572060c99f150a280c1c180c0999317fc2e58483003a0fd4664839f074a0e441d38129198e2d042ab473389061da439945578aae341e24184770b0e052c4d18811133533465e587ca999317fc1fa85cb090600741cf83a507220e9c0948cc71682267c24184770296155c2c34cc78026007406680d503de237c5d545ff8bfe2ecc661c2690469314e0358d609887007c00983510fcd) (q (ReplayFast.packedGroup 6 0x17fc3b6836b176a19bc02b89c6810b05e4006855b049a0294207840d0816289c08a803b010a28bc2bd857f144a28843af809d138e198c80e8a29145a2f94400852d14621e143e5820b13ea44644a286452026139c17a8eea813b02945138085145e09341d880a5049a00340428a2f0afe28843af857b144a05e42ad820b13ea082404e8a2d0a5a192c1aa409d82f202940428a2f049a00342bd8a25041627d4104811501ea121400f87650fae1eac13182d5051a39bc0bd8e2f013a3a0a105c0a501ea1dc473387d7145a1e944008a30810b03d408a918502f2003412680a508161d643df87b704da28b43bd87f7101a28c45128577144202144e38b610c960d044ef8225041639f460185e9041227d4573897117f2250c4a2878915620c32042c24d090a007c16f80850732098c583842187b61b7c43b408585be05e4006824d01ea3a7c1468b0702f635840428e4684db029407a8115230a1efc0bc800d049a09b48da89c684db082c73e8e67041227d2105c17d030625a47178c9d00f2352456a80911cdd04560bc800d049a029407a840b1456082c5178bb50d463c4c7448115138e08244ce89f4822b029408a8a9e841715ec5128805102e28c451683b10d9d05e6126820b02f20ec41364179849a007c0bc8013041648941b780a5144e0eac4fa8761084228b4153c5cb153d082e0528179144e08144b1800d0ab6093407a84050816082c517875904da46143df87b70d421a947738c03180e0a9c516880d144a15dc51084210432271c3258eef09a228a43308a1f0a6219141f144d18de6184c2ed86850bf610cc4878119105612a4268892a8843289c102840f003e004c20589f5044246c433188851452242c319841d8bb617ea153c20b04da05e4006848308ee007c00982a70b021da406b904504410a9e20580a5041628bc07a91850f7e3b9c0bc800d049a004c00e8577144210747fc838913ea25c406982a6883b007c009811516fd09b60528179144e28bc07a840b14562ed440887f90d4628945188f131402288c20e80d704d9107600f80131c4d082e0bc800d0ab6093405280f50af615fc5128a21041628ac402881714621b3c516420b814a289c102801f0026082c20e8a2d1fe232ea20ec75f014a03d4400852d14621e9434987d714521dc431989f506ab191488c420b814a289c3af820501ea18bc1058a2d100214b451886450f4a44643eb877113e9082e3178a270ebe081400f8013203a197c33b82211452287c46385db0a5602ac2fd88e709cd05e6006824d014a03d42078179041615ec3b687d7144a18243d28a31100a2004515866b1459082e05280f5081e082c5da8fcd0ece473c4e38cbd0c11082e0528a2f01ea103c206840b230a1efc3dc8ee7180e082c317860706d619bc3358659138e28b451487f7101a0d04113841f146228945118fe30b3e169c7ba8b471415082e51791850f7e103c77786090ece28b4103c78d1dd505e6102800d0ab6093405280f506de0ec41d5839904f2086c51789f51416271c3ae87a1066a0bdc4408829128a256c3e281790e5628bc1b585cb145a20341f18a250aee28820bcc0a501ea102c5158f610e1e0dac30c8ea8801b09340bc80a5001a155c517400d814a03d41aa800d0216289c39787bd2309003607a835519922ef410e80a5001a17fc513811512d2271a08ac6790cce19f45158a29143e20443fc841f144a28c4089ca011445003607a835519922ef410e87b5014a258c2078405081628b45da87f7230a28c43de84f50cc619ec3378a29143e289c20f841d08421a843528a230b4e0eac1cc8ac3135a27d45058e150416081c0898115001913d60528a2d101a28943fb8a310f6a2ed45e08969144e0dac32c84f5145125a610483ab13e913d621980a501ea10342058613083e1a14511874320490d5607a8bbd043a1ed4052840f003e004c206840b06aa28b45da877b0fee1d444069185146228943de84f50c5e25a49128bc106d6181c32c83411fc628a45058227083e288c2cf85a71eea2d1e4d68f4712e125a633d8a1f08863c8227ac0f50f6a02945da91850f7a28b43fb8a311e4e1a4c514863f17e225a4395435581ea087420783550b9613d407a8355043a007c00991b52449172e00f80130cd619e4912435581ea2ef410e87b5014a28ac40887f9144a28c45008a2301ae029451580f504da09e47b0426d803e004c136836b143e19f4110426d803e004c30c841f0442199c5144179849a03d41aa821d075605e413685ca82f303d410e880f0f6a029462f8bb5230a1ef40bc8fe115aa0b5413f8d6f09da3364035807913760784888417981ea1ed40528bb5230a1ef44078a5518be08741f4911102f22c1c5a345cb81ea33245de881510261ed4207840b0bfe172c5ca8a6914e6280c5008a5d0412275c27d8c73147a40ac6294cc99d121ef47434c7389f6199c51e8c53883e29ea5dec40b1e261ef47874a01881a102c3ca45cb81ea17fc3fe88150f6a103420591850f7a3c3c74391b50b961cbc32f86770baa08245ea89cf13a6272420f879513991756206840b13fa282450089f7083e1e544fd45cb88163c3c2068a6514f227442e5865f0cee29c451c841f0f2a29622e5c2451e4d0d562e583550baa09324b4c40b049e2ef22eaca8910062a344b48a6d014a2ed400c847d0d4e) (ReplayFast.packedGroup 6 0xcc03c837f008a0ebc2bd84f50f4a1e142bf862f040a156c207840d067e206c40c8a69148e00ec3aa87cb212e3ffc5ab820b0cf628dc29886450f1d0ebe102801f00262ed43438577075e2fc411080570bc90ebe5da862f081e102c337867b0cc62eec5df83af122a24144148945080a28144848a88880b203c5288a070a6244621d7c3af101e294453b85db0eaa17ea1d7ca7515121d6420e404586fe01e40198205010a029407a840f075e182439c876d176a01145028a8914aa0ccc48486931b6a22145df84ed10e2101410d8bf0880b102c3208ad8808b03d403c80a5075e103c304876d176a4614042868717121ce43a78fc90bce00cc102840b101e200c5288a8d04361a4c6da86a917e22c1c5df84ed12420b1c31f842b1f263c446b885310a3a01121d7c37f00f200cc042800d049a029407a801f0026088420283af1032206c207840b205615ec1d8820b14d2299c16f86330a663bba202c37f0066007c009822100f20214006824d090a11dc202857b0afe0ec427a8a6b0f4a155c6da82df09a32f0c87d8bb8880b00cc009837f003e088403c80a501ea0ebe5da82df0e550dfe07a8079014a09340068085013a0606205845922922eea03cc03301ea007c009807903020a9e5bf8183881e1d9c335860883030604042800d049a03d40c1857b0d9e064e268881d100e29ba0c1c0790066021412680a501ea103c00f801301ae08844688767102618248e7818280f3035c8da8085047e10145ca8fcd00660814006855b049a2344409881500f10606042837f032606048da8b9483270214126837f0066234440980a501ea103c00f8013244a1d9c30491cf0b96060e336897f00b2275a0c0c033049a0a9c7e68085049a0dfc01980d711a220544098205001a156c03cca0314d229cc3b089090aee280427d8887149a297451e88e9099e146c2724033801a093401980791cce0604462407980660214006824d014a03d403c880f032602762bd83af013901e60198085001a093407a83ab00f215ec04ec771200613d203cc0a515120214019800d049a2b9c62e807900a62f0203ccbb5230605dc16f8bc280670214006824d014a03d4207840d013a179c019850d176a1a1c8c285770ef2181c5448a0514aa1efc7f18b0700f239f4104842117e101e60be818308422f041048e2f193a01e46a44421890a007c2104607806602742f3850d049a003404286870aee1de40528bb5090a103c00f840d101e200c5468fe30d4e2c1c210c2df0842098a286c033010a0034126857b0a1a17762ab8b8714d1155e40e881b150514360428033049a00342bd84f50f0a15fc04e80f5081e103401d87cb0a1a206c502855704120d5416f828d02f62f0a2abc4f508ee39f41f383711c5e286487d8bc48a1b00ec27a87850f4a425c3a7910f13fa291c53589e70a1a273c104864b057610ac29a851d12f2467c52b450da21e279c01d87850f4a425c3a780f5081e102c3318a6704521432299c3e51d6514ae1eb82628a1b103c205866314ce18cc199850d1286245c88f86c305be1c9a286c40b0f1e14c48a98a3689eb13d4537880314d513d640d880915150d564e7881b13b100ce042800d049a03d4019857b0eca0d541bf86cf080a4114273c9cf10122772202c24d001a15ec0428c7708091346543880914d110164eb881d139d0dfe3c1800d081e10343e583131f350d560198765049a00342bd809d010a03d41aa874707621f5a1aac7650f06103c20687cb212e1b3c3d58b9b041239f41b88a1302e3202450e4033813a179c04280a50066281c199876102e229041aa89db04060824326837f0cbe29fc11385db0bf62454414887305ee0f94124437f8816276c10485e7081e2e54542868305923dec1728e6e86ab05c45208761010a0ccc006855b049a103c20683550aee29448da8b9514022984267851b09ca23ac4148533239e3f8c4c18a1b06e240ba1aac48308ee29b42c0881d0ed24114542417182e213ec4ed4171810a0ccc07a82091d1205c473c86770cca2a1453f82c90dee3f6a0b8c707022a2a12019c09d010a003412680f5090611dc40a835506fe461435287bf02e216044fe80330c5e470a0b8c0f5230a1efc04e86a5010a1ff4006824d022a015c4fb8a43041200cc5838e7d1a9218bc0be807f1c6900ce3ac8405081608247408e7d121206040b88183110a369c6fb8033193a242c03080a100ca17ec41985dd10410dfe4098a0306fe082473e817d030638bc0458c9c86ab02743ac8085102a204c006855b049a102c1aa8b95140629a44eb8a010aee13ec52e8a4d147a133c28d84e511d620a4889897f071231cc7864355813a1d640428815001a156c12680f5230a1edc8da89c3139e2f541738577022a28044e589c9139a146c3c084cf09ca238c475882b105217a4484409d810a003412680a501ea103c009801d081609b404e830d0bfe29dc4ff89d1102620543fe8a7314ca29e433186790aee04545008a710712292451c8a5912f6034c388430d976a2fc41868a77101e29d2186c66f021509b6207857b02f2194c105ca65103629d20bcc40f081a1e0c2ff8a65103a2024539850d14f10276042809d14ee204c4078a7314ea045402b8a38822b102c33b8456813b021405280f5021617fc5c480570cd9021605280f5081e05e4042860f0216)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x289c5f285db125a3c4479589190a022192098c0a5145a029c09b80f50bf630ec3b68771144e0524325863312f904be053800d025a004c00e8131029203543c6876f183230ea053c01d001a04b4241822b025202941038a2d14621fdc51782a5025e029c1b6814a814f0294103812f13ea28b451887f7145e11a4006812d002600742ba80d5014d04be0528207054a28b451887f7145e04c409742a5854a0032103c0a5172600341158137080a0eb44018a1d150e0dcc01d83af083a081c777441d881e10343e591590f0e307c53c863315010ebe1d7836d00f10ebe00e800d025a120c1158129054a04c40a543ad880a02942348b93001a08ac50c8a8306e600ec1268397075a02162068b3f01090e5e006812d081e004c206801d075e15d43e58a0501aa293c0598bcc849b003409680f5002600743ed83af0aea281406a8a4f016636f2115c00d025a029407a8013003a08ac234846f080a1eac1cb915701aa01e45278a0501660df4126841d1b7911be052822b08d2003409680f5002600745168a310fee28bc3d5839722ae27d406a80a708dd11a627a846884570294207840d1fc608ac2868687145a3184517450d801a04b407a848308ee1dbc2c1846f87361f6a115c00d025a12e45e2839b001a04b425c8bc504ce04dc05280f50e562ed209bc00d025a029400c81370a1a28b451787f7101a28c451284b904560f5c3d78bc50e921fbc133846f152a2bb2115c00d025a02942868137145e28b44068a250fee28c425c80f5176a46143de87b70f7e121400f8607135a08ac6414607941604b42418477081a043c1af8e0d1c2a22741d9858910b6056c0e1893912e11436006812d08ee004c033800d025a04dc34384050972006428683d70f5e2f143a487ef04ce11bc7e0450d8c0e04dc006812d014a0ecc2864607801a04b409b8687080a12e40528bb501ea2d84202837f05fe1b52286c00d025a04dc3438405097202945da801908fa13946c4871d0dbe2562272c4e5101e286428689ba89cb286c28689bc85ff103c2068bc505fe3f8a25cc483003a04a43a48124880b2954407880315190dfe096848308ee10340a5821f966a162209bc62f001a04b407a8483003a10140a482eb0ee20e5c0948c3b0262087c40184f5054a052c09b8575130a294c29a80af1b910a960968bee843f0bac3b88c3b014a03d45188801144a2dec1d689c70fb60c2c86683410ab615d4102821f12e22884513853504aa1d54322412f814a0bac3b88c3b14622004512801d001a04b424180f5072e04a4206840b029604bc09b85750ba225c4510850f06861d5405780a9144504c607a8397001a02940988133875a1f6a098c2eb0ee230ec00e812d090604a4009837f1462282c4008a250aea033c1d68a25025a11dc48f8131054a12e4646813318f10a9600c847d03ca26b4037810f054904c67068cc1021e04c44d681e51c8d0dfe17587711876007409684830252004c40184f5143a15d41b980cf06920eb4706850d060a0dfc4df4149801a04b40528013003a102c0a480d5019a1dbc81a836d0aea139440d881909ea29a42fcc7850f4a00ec84b44e59446289429088011832306c61b8a3086db00340968013003a03540c8c76f081a13c20a4c00d014a03d4206807913ea0ce43ab80a70fb60dbc0a4894511021f3c2fc8a2082930ce488c84f31442095428e8971233e288a053c0f5014a00342fd812d08ee004c2728a31100228942ba8a21016610746de8377141609843d58191014e36840a4806718c9029e00e8483024a103420581e5014e21f44bb8dc8832336f400c847d1b220db409989ad00ea368468f85d1032237322fdc03b184228ac3878aac89cb1e943c2812d090611dc207840d003a1f2c84b876f1442160c0598f8b1b7a04941bb8bc5141501e62068803103201e43b784f680f3139403c45e5801a04b4241801d0a6604a48e98ff280f300340968477002601e407a87db001a04b4241801d224514ce0968477002601e2272c00d025a120c23b858309ca14cc6de83e706fa0dcc6d08a0913e617447f94533825a120c00e84d11f1604945e284ed0a1a27cc0598a0e8a1b0dcc64b44ed935202cc4d844e5890611dc0968583081e103400e87d1083a13443c28f8b1fc61f2c092803b17ae26e40878a1689a3294c0598a08883b103c2068bcd19a11016006812d014a103c009840d003a28b4022824f0aea293c1d78a0501aa0df40598bcd179610121d7c00d014a28b40228575149e04b407a8483081e103400e82eb072e04a450c8373075e04dc4c080af179a10163e58dbc826f1dc4175840f081a0d2486683090f960a145ec8bcd026e2e621d7c12d002600741d780ce872f1dc43d583970fad0ebe1a48771008a04b4241801d025228641b983ad060a383408789bb06ff07945e18e4704f604c4660424f881a2cfc07a87db001a09343d583ad010b04b4009801d01aa0212126c0f50fb600340968013003a1f543b880d507360216096848308ee004c00e812900f3019c0a54045825a120c23b8013003a13d453587850f4a155c01d90970ede1dc42c180d5149e28142af80338166372a006c0a5090a11dc207801f081a09340068085006601e41bf8045075e15ec2bf84f50f0a1e942028a6b0aae00ec88787cb212e2d5c12784d0880b0294126800d010a) (ReplayFast.packedGroup 6 0x28140668333236e21fc44b8acf137604be1ee81e515f104163bf84050d0e0f7c5da880f081a13c443c8777221a36d45028a5f17e60b9c19991b7077208a443f888b01be26ec052c3dd1f0501e6096880f07be00342418477081601e409880a50b12293c0a585651baa379421c84571775029640784f3014a04bc50240a5825a1a1c20284b907be2ed41c0880f081e103420582e7066646dc43f821918ba40d452f84f70f021ce43b98db514ea2fcc1dc80a517e2198c1a98bbf020a08a4445421987020ccc8db8881115a221c42d84f30ab610141ef8bb5081a07440ae84f70e7236d45f983b902af02341f5414b825a1a1c20284b907be2ed41c0880f001a120c23b8589149e15946e08bef18d604d40a58dad050e379c07f8db700f62c1c691414b98d60f7c5da880f0296379c38f84868297081420283df176a003434d80ff0be636dc53a830d05761d0c6da8bf2826301e40968813003e004c09884f301ae052c0ab82190ce219dc33e8a730442293450189d7041215946d642198c5e035c096813109e60e04409800d0432197c33c866b043a1ef43dd856513f2292c4e58a49066646dc2ed82090826221210ec4770026019c63542198816293451e856508763752103c00d010a291c33581f9882229920dfc00d1f9a19e40c6ca73082229320abc14b00f2035c096813109e60e04006840b1cd606340ab8de51b8631b43de828b1705055e21c84491ba5052e03c80d7025a04c42798813001a102c0a581571baa379421c8e6b031b0e0440a8a3713ee28cc5218389066646dc5008973110e28d40e888270395055e096800d08160a742b2813f149a294c08a84b91466364c21c8d9a829701e4096813109e60e04409840b02960a742b2813f149a294c32f8677097228045258a331b26107c522414b825a04c46e0800d0816375421d808d1b6e0a0401f8de680f301e406b812d101e0f7c006840b0d0e101425c82ad025e052c52784e3015e31740ab877514ea104422c8bba82af0d241ef90cd06120a1410c827917e20b1c65b414b881a04de3bb84f8825f04b42418477081a087a03cc381025a203c1ef800d090611dc207840d081601e42ad85870b1204c45da8405140a12e417383330eba02b462e903514be13dc3c087390ee636d453a8bf3077202945f8866306a62efc11481051116225443f8953123a24242f985ef0f8a24b43d086c31dfa2862082c0d901be04140f289ba814b0ee43c0833305ce082411282bb121221fc440888b115a036406f83eb137607041ee8af680f304b440a8813003e004c205814b00f213cc019804506ae03d425c8a01022a473c1c480a50ece46d43f3865f0aca04ec5228a4913f228cc4e58a4b0412107c6fc40f593fa02cc52340a5808a003420581150712197c05284e10166175479e40a5881606345194079901e281405984f3149d01165ac89f9015a25d2019ca4d0166280a006c0f5001a04b4022803300f204bc09b8131230a029454687bd1b96052e27984d0814b03d40228033026e02945ca8183001a04b4097813100f2120c00e87fd077a281c53b833306fa052c4c181d1015a36846f588871102216c456853307d60434092819d1e9a055a0a5c0f5008a00cc09b80a5172a060c53b8079140e04bc006801f00260d5c46f91cf14a2310c3f380b317aa08246d340a5801a04b40228137025e04c403c80a501ea28bc4fa91850f7a372c05680b312e2237c5104149971a28c451787fb1449050e0c98a31100a28aa09bc24f008a1d940978783001a04b42418477081e004c206801d03f2019c18990970f961eac0948137055a330409c8c78826f36f46c8813d18c904be03c8045001a04b4009801d014d00ce03c8045001a04b4009801d0066029e06a88df019900ce052812f014e27d45178045001a04b407a840f081a04c410e83b31fc61da45108565006504be022800d025a03d424184770eca1e9461d87d5062607e2053c045001a04b407a848308ee004c00e8079014e237c2c480d5025e0034096801300f2007402280a711be035423b84830b12281c52880b31b96157c53684b90a65029e053800d025a011403c8013003a033409880f5025f04bc8c24131890611dc20685890ed213da097c7bd001a0e0407a8e290bca050c729827f07d23f82053c00d025a01e4009801d019a029423b8983140e0744056837d1b7a36841d98ff323a6414c2994085810a2a1440e8a6c810b204c40a8a6880f3035c022c00d025a029407a8483003a04dc1158129014e04c403c8a1905d20edc1b98045176a1a1c54491850d260a943de8bbf0efe02141bf80ab160e074c5b8810f13760f746c485a3228a06fc36f8c5d01b22fcc19e822905822a82042c68714320dcc00e812d090604a420583b309ca3b9c7758e570b46297c27f8cca808b04c4006822b00f228641b980a7003a04b42418129008a09347c589bb021e2f5c61d83970ee2021203cc131014e0524097807905d61dc461d41498262203c0538137014a102c5da8693177e0524319863d14ee178c5dd4149826204dc0528bb50d0e0a940538cdd160e0e12098c0a7003a00340968483045604a409b80a501ea103c2058a2d14161dec1748131176a28bc58191850d261d443db87bd101a2efc5128607135a320c1ee85a70b461b0c36f8a230fe22fcc39c82290c12)) (q (ReplayFast.packedGroup 6 0x6fe207840b044618b45df8229083e2fcc283858d2351065e5da86c30dbe1b6c5f98bbf045224b20b4c6490ea6102c38b878f1306149481a8a60818f0f7c0428079151a1a1c544833f018e05a45f88057177506565da8227044a2efc35f8bf282d32ed4207840b0cde198c5df816904522fcc36f82d90d721c8a0b4ca8917762ed4207840b0cc62efc3378195032e05a452841978c7a14c4205919f032d06565448bbb176a103c2058663177e18f4337877b130614ec0b48a5104aa25340ca81978d6229820cac40b0b3e169c7f989bd161e286a0b4c66f081e1ae47e440c7810a0f7c5da840b0bc5021603c80851f9a1d9c4ed91cf17da19c4735408580f2003453b80c7010a2a140988a510ebe10445208e6b09f618bc33289db01ae29fc19d82c9044e281c2ed8209049243e4612886c8263004c206801d11be1da476d8131069605a2063c07914ee00340ca86790cee276c5208411018e29420cac079151a065453f8ff9032e290427d81bd940e29dc00f801313b6088442741979ff229dc006801f002610cc2088a510ed241141108202832b197c34940c98cee470a063c8df1721030e3b481971ff101e640a80790186031c0ca8b8d010a36d439c90450191065e1a580cb060e172c1844195818e01e4061800d032a065c0de81150d7e06dc50083db0dbe36d46c487f30e721e743d7858d239e41140df810d077607244e58a4b12ea2914507833b044e037429381c6839310444e88a7112f6296450a833b044e037428f81c7883e0ba45b441bf939228cc51c8973146a283451d833b044e1d6c06e8781099e0ba41db86e2837b065c409800d081e102c5ca8a4d14e606345008f7b0eb628f452e8a7b09f61e0426786370bb6275c06b8a0305ce0824484887f110a20ac48587b70bed065e40983df081e10342058fcd0ece177c8e7815d172a29344eb897f14f628047f1875b06761dfc1138a5d142e133c06e851f05d20edc1ba888b062221fc479902f0a0a280c20f866d1ff1031e03c80c3102600340638197032a06f40df8b95022a05740db41bf90260034242847d081628043a48d89014a1ce43ce91cf038e06fc2ef815d0dd5071e23e8e6b022a199487941bf8d8606fc51e89c9146628e451a8a0d0db61d6c26782e91df228ea0dfc1bf0822274402c897a837f272c02c8974837b00347e684fb036e029439c90450f3206fc51e41b7948629e42088a52832f20540cb40c780f2030c40a80c7032f2e3404291b50193273c0cb80c902ba29920cbc0850cee28dc10388df00b225e2064c5e7139e007c0098ff90d2608844fe884f14cd031e03c80c70191065620687690262085427840c98186204c207840d133e2e544f589b9026228041dc8a4d14ba1e0406f80c914e63f343b389d7239e3f8c19d8225057625fc50b81c905d20dd412088aa8193204c0068411147a13ec4eb80d70676089450182091575031e03c80c3001a007c009840d0032007408a80c7042a264c0ae829508222acc4ca40c780f2030c08a80c70191057635c8182826310342bb8ab28193102c8a480c8825f27a420889e2821b26dc20889b08193006423e807507be278401b89ae818f01e406181eb018e04544f0805512d5031e03c80c3022a07ac06389af00aa259a063c079018604540f580c7130a015452140c780d60b041dc81c1090a007c13187af1fe60f5c1cc858d0fde0834361810d052e065c1c3887a8187203c1ef801908fa26845da8687080a03244dd83bb018628643d78ff307ae36d42c6859f0fde2fcc03a8a5f0d861b6c06f8bbf04520e64106810d025e07040ca88630582031a097c3df006d030e06483df101e1e841ba812f18ba04c419d833317e228140618302826306dc34382e907be101409889bb07762ed400c847d02ba0f6c8d4859f14be037c16a835d113622341118c1c82bb1a1c0f589bb07be006423e815c836f1a1c0f589bb080a0f7c5da801908fa1b7c0aecbf300ea00da097c3750f420ba41ef880f0d0e101409880c913760eec5da833d0392036c097888d02af052c36d86df177e08a45f9414b84462ed4207840b0c5a2efc114822717e62fc41ed91a905b2163415b806903322b8c1ae4131976a103c205877f0f022efc52f86db0c5a167c19187f2825f203c06489bb06ea0eec44d8fde8193101434383df176a203c20583dd03c232243a485a30b4e442c36f8a1914be2efc5b28bf315fe0ba41ba82290192260419e80dd111a226c8d5810d020b2c1c0db40c987be2ed434384050b460f740708b07037901e640783df00260074096838100f202ac0a58bb50d0e101425c80c9019a260486280cf05fe074450c83b7025e26ec1ee85a322160412097c40d021e2dc42ad84f0819304b40a58687080a12e41ef8bb501560e04407840b025e26ec0e381570776032481a8a050262297c1738333236e28643c080df10fe22043d78ff3111621744568db50b1a06641f5829117e5055e0e380ab070204b4009801d01aa293c17f856514320edc0878b70829704b4009801d0296237c06b80d4829704b4009801d1da104165df81050efe04b4343840509720f7c5da80ab0702203c207840d0ab613bc7f18a1905d20edc09880c913020cf40e88b71021e26ec6448f6d0dbe297c5f980dd04520c44446885b115e055c0ae413181560e040968013003a) (ReplayFast.packedGroup 6 0x1b7c6ce90530b3e26cc23c420d86f61e84206810f159e036c44e8ae510b616340ad8d9d1f8e156c2b286df0e7213e4526420786f628244df8985015a0f0457842038672070420581e30b4e25e452b80dd0a522c520e3c10f00d631041568d1881f7036403c8a2d15160f4407d8afb00f228b40e38079145a0fd406c8a8b13420b845d581e7057e12e44dd8bc51432043c1bd8d2700d62f245e740fb80f228b4502875d01f60fd40e389a117de0e0c17089a1140a03645458079145a07045d58cc703ce07bc25c89bb13022f1411e8337015a28642ad810f1e75071e0f681e917562604171805313b103ee03c8a2d01b22a2c1e880f3175603ec1b7900d07f627641a781b980a6260207dc079145a281407980fb037226045b180ad13420e942b141b994d601e451680d915160f440e0848308ee004c00e834f03c607a41fd89bb024a26842c380670ac20e4450c83c1021e24c40558b7081f701e451680d915160f4443f889701f626041a781e303d20fec4dd89a1159e0e4450c40fb80f228b40798bab00a601544ec8a3f0cf639aa079c4770026071a06cc07908ee004c3f080d90c0a03c406080f30fee28b407d82e10372071e15f81ed00ce3f020dcc2e103720e441ff41b98fee28143cf877d090a120c00f801d14320f0c17083ff074a268409481b913b20d34355826283732b841bc875d05ce102c19a81c713da08940dc8401079e26ec1af810f11362b04441888d03861f3c06f8981149e40d452f41b985ce0c541a78981015a46dc43f87890372222a0e3c33506f20b9c1e686bf0d5629f41a78227130202b48db887f112e222c1af81b981ba26ec52f85a1037103ee06c807901e61fdc51687e101e203043028485003e0d1407d86ab04c6048e1a283cb071e0ff207dc3450fee07040f381ef03da26ec4c089a101b603ec50c83cb071e0b841fd40fb8f3e1034205837b15ca16342ca850f14bd03ce06c87e10c0a01e42418477002600745178a8901e6048c52881c713060d0c29a82030382079c0f68067137a04942c489a3019e036c057823d01f60dbc1c7884b1436225c3d1835e840703643f080f10182181403c8a2f01e6080c1d082e12075080e06c87e10c0a048c241847703fd071e241847d03de001c16b85d682471f8406c80f3024639ac5fe816900aa260a0a4c48509060c9c1e586b68247102c22c87e101b203cc0b480f10182103c205812314fe198c0a44169881a24e2091c7e101b22ff454489830686048c0a4cbed13b5048e3178079145e03cc06c8a890fc203c406082e30cde29dc0b48943122e2bcc4f783cd15f503ce06c8a8900f228bc3f080f101821814207840b140e0ce43ab80f314a2048c1a682e30cc629fc0a4862f0cde19ec53b8bfd02d2250c4a2891711022bcc4f783cd0dc2076c22f836f03da260c17c80ad1345052606c87e1081600347358148837b102c8fa412381b21f8420584590246276a079c0d915121f8407880c1001a102c07981bd0bc619640a441bd881e102c33189db140e007c0098a770442104432582091482198473c40f381b21f8407880c1001a102c07981bd14ee10448a98a40837b03643f080f10182003420585e30cde05268fa8bfc81e703643f080f10182102c4ed80f30bc6048e02b8bfc81e729fc20586dd037903c63ff87f915110366006801f0026052406c80f30262048c06b81c7140e1d8c7dc8f370c5e29dc20880f11481071e06c80f30262048c3ad87f90292003400f80131f723cdc317818d147a03c627d8665044203c2091ca510ff22932078c7e108fa1214373800d01e229dc5428a0713b629fc19a82090d9224f474e891909c2220417d40f18fc211f424286e70efa1fe43cf8a0314e6275c53d82e7066a08242ed822701e2467c52e84cf105621fc48782f70f7e17da078ca03066a0b9c26c877d00260074069897f01623bec6d78dab10fe1f94078888a81e703cc3fc87fb14d103ce542880514d903660a4904d02ba036453b814906a2003452084111db6294206cc15d02920d443f0848508fa102c3fd80d914ca04c408a8a49147203cc0f783890d56467c32f89e90de2296453886d10a36107c7a040f382ba045451c897b1f7219e402c89d081b3052482687fb02920d4406c80f302463b6c523412382920d443f0801f0026102c09880d713f2071c0f783890d5646d48cf87e70cbe048c4f189cb148a292c3688209083e3a3a0e3c131024f25d48da8059139503ce51b8131146503663fd814906a21df4006840d0816104451b8fb90c5e197c33c8a3b1392089c06b89f705ce0cd410480f3146a21f48cf8e5701b225cc4d78efb07923e3a079c209066a089c3fd800d082228dc3ac879f099e03cc4148873038e0bdc124897306de0ae409340f38bb61df448e873515e60b9c17489e113ee283416d838f01e5071e41488510c36072c1b781c1127505263f08079001a28bc0a487f9026228ac51080c782ba045451380858822287a03cc00d07be01e43f087fd029210145ca8115026205745208a51082229da03cc079151a021434383df15120cfc0638a77038e2eec0e8c40b08b107265da840f0816088c0ca862d17e22efc33d82290e520b645f941c795120034206840b0c92104452881691286253448b8fd7032e36244de90d51436071c3ca8a60838f1dec29280df22f6))) (q (q (ReplayFast.packedGroup 6 0x1d444068a25010a120c23b877703fd021603c80d91462102c0558a21010a2eec5008a2301821ce43ba80a5144e26b406f845700f228b428e8bb501b228c4317867b17e20d043c788ed1286163448b81970fd903065168bbb1402288c28e877b176a0bac3c2840f081a425c7f1879d14160ba4735862f06d619ec3308a2717e22efc2ed834115621a3a042c079015628840068085037902ae20680cb0aee04da042c079001a10445138775010a25c41d59056810b2ed4337805917e101ee2088a20808b01e424184770156011403d8a25102228ac07680850b0e035c054408580f20114055807b144a2044515815d144e00340608ff9018619dc0428a20818301e4055804500f628944088a2b01da030405440ed82ba289c006835711be28842088a1f0cee1e6a054c9f5102228ac009801d12e202a451080d301b7157429780b11bc102a63b480c90151030603c8045015601ec51288111456120c23b858111be1da406489710153411450f80a780b2271a03dc0d900f2011451880ab026228045108a230eb601ec0f58971014e174406b89f5066e02c405440a783d604c4009801d163604c451081eb12e2147c3ad81c101ae27d419b81cb016221346f088810f8240ba03dc04500f202ac0988a2101b228c45008a23001a120c23b8013003211f400e89910b12159405380d7239e07944fa80d50ece01bc03380b3144e348c635841100f620f46db40a793222884009801d12e2033c057851f1bc1011605580d9090611dc009801d06a2029c09881ed03de0afc2c480cf01820fd406d868d0089036e23b801300ce04c4241858901b2035c52989a51412159405980fa808b0fd41f6836f03da007409881ef03ce0afc1a8878300322804076832f04460e4406d80d70089036e09881c101ae26ac4b789f3141e263c50880db0a3e05ba022c01d0026033c2418125008a26a44b6898d13f2043c0578b5e808b0ba400e8013019e11dc03380f3008a03ec2b289751362291419b80db16c60f0407740fb96ba31aa079c2e9132a261c4b2899707820cdc06d861b01df1e047c740c183da007400981ef019e11dc033848303ce049415f823d118e26944c6899512ca2f14058898f06f22abc63140a781560364241840d08fa102c0538325063a0f441e783cb02920fb45378a1d137e16bc3b585171412298c1bc8ea4814f0304055835107f6004c00e80ef074a2bec0538b41074a02ac399801d0722120c094815d01e60304006801f0026006407d8113052a2654208904d03f9044e20585611262413424382ad008a33cc67381e3086a13b40878a0c81f71ccc0ae800d14ca291c208904d146d03ce241847702fa161a077c40b229211645d440c1890a0b4c32380d905c203741fa80ab001a11f400e840b178a3fcc86a8f4b0b3a09ac0608ba90cca116a06eca87102229ba060c0c10f821efc21d8f448183112c08c40ab81f602ac0c080c1025a202c0f782e112fd03060558181001a0ae40b680fb101a202c06e812d0182044c07980db1371030600e801901de0fbc1fb822305c203043c2832f140203b2096c2e11755044e07d8343015606041fa880d10161dec06e80f3175603044dc81ed09722f145d88a17021e0ba43d0837b07822092079c0ab05c2060206ec1e717560b8c02989ce815703ec40681c101b201e40798bb51462289405587af1fe643543a48db50b1a167c36186db135a2fcc5118bbf078a037c114806b0332218c12f829a815703ec406807901e6289406c8a31176a1dec0e0840b14160ba43d080ab190607842d381e50dbe1b6c5818a2312e22fcc5df80dd06860efc114888d0622225444d8957104e25340ad9040815701e40798a0b05d203ec4068a2501b228c43bd81c1135a0f040ab81eb12e20d0c06d812d06f227d4055884b1116088c0ca89c7068e2182055c11301560c0c0298bf0825b0d0c1e087a1101a01e451280d914622ed43bd812d1136255c820814b1096250c0adc11302b601545dd415b868620345128751001a10cc5008e5f14461f14294869b11321e3a089c34320c6044a0a5c0db07820ba406c807914622ed4445814b0dbe1b6c5f98b33177d055e00e8483025601e44d68a0b0f422644581835f021e226c44e888310b6056c2ad8565144204b44b8816913ea13cc19c80ab236d04b61e082e901b201e45188bb501b6055c8aa40f381f6203400c847d025a07cc07986051756266c1e881df00de1b5436f82b7074a2f7a0f9c0d90906007410a81f303ce07b409289a507222f120f9c77b0c0a2eac4fe899b0f5e4354173833903d2077c1c98db50db625e44da8c0f13ce299c06d89cf00d60f1411482bd052504b607d880d025a07cc1e58215043218144fe838304060e448404219825a004c23b8067040d08561e58345071e0fea106c12d003a120c09283cb07222bec1fd872d178a0cc44ee8a09137e26144f88225057a0b9c06d806b078a0a4a0f9c477002604b403380fb101a07cc5098207857e3f020f9c01d025a120c09484770026019c07d880d090a007c206847d08160dec13183cd15f6081c3028bab13fa1b7c1018d9d03e6457c2a9420786f604b407d880b03820364009840d003a079c0f780cd040e08540878acf041a226c44e897f12da220c42d8db5067246dc0ad8739008a156c27c421583de079c09684771372) (ReplayFast.packedGroup 6 0x2e0c3f58c59010633e20a4c40f17cd050e4ed840b00ae116452041378b6a050a096c52d1611049e38c8acc824712644aa41138ec61f3a082c4991c3103ee09d82ae81e700b42e740ef8062344a070c49520f503763b28ab881b713542d240d187a2196a022c7b5008903362498c0c8197150477840c7806a1052061c4932259030624c82b2816312642b740ad838239d201ecab7007902a624a91f8810b10244664059956e42ea026c40f08163c8a022c085009a016430283d117560114241847700260074170919b15f6410c1ff882d0b0e2d0c1a78391019a04a409a405983a20162053c20914f101d616d8b7480b30134042804501b201e403a80a707a202a451f80ad08020d341a7861700b22602056c04d0152021405682dd13b102b6054804d00ae28fa054c075010a011406c804d014e0f4403c880b147a02a4609834f18d201644bf40a99016021406c804d014e0f44022807907fe10041b7834f068a31a44bf8a030caa14ec88c8945074a22045d880ad16c5029e545880b150d01d60268085008a0364241840d003211f400e840b014e0d3417185d903b62b842008a8b17fa0f3c1e589bf00ea04ac8d9851714c614940c540a7810a011405380a88157102c8a440a981520134042804501b22a2c5fe89dd0ea20d0432a80b1141202ac4f882db0d560ffc1a7836f130a14ec3c7894511020e945b180ad134902ae06c80a9009a2ff44ee8a8b0ea200ec0428045044a02ac1a780c105c21002060c3410ef610341e783cb029226fc2d98a1d0ee63dd45298a6307c6037c8bd894c815702ac4ee40b181b200ec0428045090a120c09187750f66425c1968007015502a602680d9001a02a454581b714f22ff44ee80b1141205a405540b18c92102c1048059130a40d45a48a63134a14941c181ba815701644c240a9810a011405340a580a6015c4b9404d810a011406c800d009a04c4052815d022a06dc053cb43160e08d2052c04d026202141a88783008a0364006840f081602945db83fd063a0c8c1e883cb02d6425c06b8a09143a18b43a7876706f206dc27d80a6814b02141a8804501b20dbc0528e6b09f6199433880d70f2e1d3c05382672085029e54389dd150229e450486a3066a082406840a5809a04c404280d9001a029479b81b6814b02145a08045010a0d448218783001a0ae40b680a5081e006420580a71ef602a43418ab9046a1ce47398fc681533cdc04240a7803211f460440a586a2006423e81db00e22d0411a404d810a0294022835101b2013406e83d1014e2b1c39940a7809a011404280d901ba0d441e883fd014a237c1cf8013003a2b1c06640a5809a02945d48045010a0d4406c80dd20860f441fe8281014e09e42ff40a7801a063440881f9148d02960068045010a0d4406c804d01ba410c15c816d07a21e0c2428483081a11f420580a51f72457c3cb86650e723f1c3f785ab0dd6038415440a5810a0d4476d804501b2013406e83d107fa02941cf89fd1022280a052c2f3008a02141a880d9009a037482183d107fa0a042418477002600742c080d3014a291c4bc8a690162029c14e8ac71335029e6f386a30e0e29943388de4814b0bcc009801d01a6204452680db12fd0136042804501b2029c052904d009902961a880a4814f10cc0428351008a057406c800d014e136405440a7886602141a8804502ba036400680a711be02a605281b6814f02141a8804501b202a405380a5130902a63b48126814f02141a8804501b2411402c89dd014b0b84821408580f2003405280ab144a2044515815d01da289c4b88085082228843b49045014d021603c80a5015628944088a2b01da02142418477143e03242c080a88157029403c808513ea1d740558a2b0182287c73584fb0ce218bc33289c7144e28a419a8209044e1a8c2ed90f90e063c02060c079026228840068411144e3f343b389c7239e32a2055c1311442031c00640a580f20114516880d144a175c03c8a2d101a289404289f506721d7417380d9146201142c6859f0b46288c4d680df0182282c3d08379014a02ac4b8852901862eec0659109073a2882065cbb500f228b419c877b01b228c43c2800d0906103447788f511e622048bd894b236240bc0e491190bde28841ea8a26818701e4516852905ce0ce40608a0b01be1dec06188f511e645ec4a58195223218bc31e897c818701e4516852901be1dec5da80d914620034283841f087228a47a386db037d030606f8079145a1dec5da80d91462103c20687af1fc643546da86c30db62fcc5df83c50452223c188891b11e6447c8848a270ee62882055c07901b228c4516880d144a167c51185a3135a037c2c6808513ea0ce43bd8bb505ce02945a48a21221223b447788f50c5e2ac48bd86930c2a2efa052c35900f226b451680c11321021606c807914621e14207840d05d6035c5168751101a28940428991014a425c7f1879d14162c0c0558a23018616342d189ad02ae0d7c06f81c3113625c4478816922122882061c07901b228c402280d7145a1d444068a25010a12e45da80c3020a26b2061c40d081e036403c8a31014a3f8c06b8a2d0ea22034512808513220624060c1c502ad02ae206840f01b201e451880a51fc6035c5168751101a289404289910816167c2d38f75135a055c0e18970814b01e402280d7145a)) (q (ReplayFast.packedGroup 6 0x26041a781ef22c205bc1ca8b4107521e147c5812b037105be0ad804501ca01e431780a7014604445028a8b02de27b41a781ef07f106e64d080d503471f2c09a416f8ec60cd41658225078e1b34124886d10de21d4440829905ee3bec035836f13021bbc4dd4127881e102c19183b5079a05ac1e783d113da18b44dd822502de01ac8ee82488223028c0ad804501ca136406e8325000e06e206ed00f0026007488a83a303de033a051c04502b60394165800d02da01e431780a70de613641a087550ffe04440938771201e1a641a28c3b01ba0c040d181e50446089c1e68bdb222a0e8c3c380a2824f28241e891071f161ea42c681f28223011407287ff02b60b2c03c862f014e1bcc0f5876d0c5e08fc09383d101a2441c3d481110b1a07e44bb834f03de0e9c1fe41f98eaa446418081a3128627941878fd7122507ae3ff800d02da029c3798c3b024f037488c8301128a079444083cd05a63bec093898481bb14d40f540a7881e081434c814d01ba029a0a6c205081e28141048a7501bb1db45ee407982b60b2c02280e5001a05b4379823f01ba036403c82050d3205343b680a7140a082453a40a7840a1a6437983410ffe029c1e891071f161ea42c681f3041226dc8a38a5883e726a48a389fa814f029c2fa414d840a1bcc2078c3b0c1a17d410488a114f101e6022815b047e1bcc165800d02da037406c81f300f10366207840d01b205343c381db0eda3faa03cc6f3008a00340de80dd02da39e45ab8c3b151601e40ed8bdb0d923b8c13d8d15001a2ecc41e41f385961bcc11f86510eaa1ffc73c8b571876076c5ed822700a6068c0f5c9850a3a467c53140e582b60b2c0228aad03c207ac07287ff102e29ba072c7550ca21bcc11f84d9081a034461d800d0eda1dc45ab881714ca27f42088209146e39e43408111031604b428e80e514ad07ae0f0815b05961bcc556823f008a006453584cb03d6034461d876d0ee22d5c0a68a75140a082473c8e71022242ac4f68d4b074e01ac4dd86ef030107ae0f08a6b100a2a2a0edc40f081601e4312415b82b60b740ed41e5972e27aa0b7c1e302de2a1a0f1c6cd0da229ea0f0d1ad0089076e1a68c4903b30e9c0224093968600ec0068045003211f403882db07fe024c3e4800083af00340ae811513a210444e440e981d2164c4d340e98b1a163c07489cc8287015c50f4045808a050a0e4ceb51d9a00040418d5c832b2a0c28e8a5c831729ac21589e682b300046af412783de3e5a01bc9ed145a00dc4dd40d996e6274c53d865114f9024604d80811b0101e62428013003211f400e840b04720084373404d809a275c1638a2a809b0b2c16689c6808b01140264055a056015453d863314e5015632186310c7229d2026c1d10816103c02680551ef603645428079059a28bc0c58a41001a1154048904f19022d04000870f16b5024620584550cfe056202ac04d01b211f42428055045a1b9c04880ab148101e602a80d9150a0134116818b090a11f420580790dce0244093407983160364542840b00f2049e52084c901e3072475c4079809a062c3d880d908fa121402a8adf1cd619f41ed8bab140201e2048c40f0816049a03cc22d0032007403c8b81069a07bc0f38fe480ab0364542804d0316121423b840f08162ddc53f80910d922a341ed887700aa1b0407881498002421c75a40f1950a062c38286fb00023c7202ac04d01b22a14078847d0032062c026840f08162ddc53f80d9150a02443648a8d07b621dc03787850f621cc44c18055148219d422b4091809a103c2058b7714fe0364542818b012205245448639032a3b8c33a8a4109923b3a0cac09101b22a1402680f1859a28bc10d815881230364542804d045a062c24284770026006423e86c101e20b34517834d105e01bc7d48067032a11f400c806f0f0a02440009084812330f468b905d012239b2078c04d081e102c5bb8a7f01b22a1453b8631090a11dc360822d0316006423e87b118023b0c75b8ee51dc617cc73d82510876290433e80f1151a0f6c43b826f00de417465f808b1c8901360268194829319cc0a4404d809a007c242852a809b011402641cb83a2287a0e4ceab086e3b120e1c231024f19a4314410f98ea0b041628a2a809b01e41a689ef01b22a14162847d003201c40c5848508ee10040878a89009a3f343758a7f0d82049c3658ece821f27bc54282c50fc21e2c3bd8bab03da07bc0f38b85097226f4106806b1436043c69240d98386011406c840f0816198c0c58a410396072453085270a4a146c4c18a890c1629420e4c40d003207220e5c0451482103c205866314fe03640c5840d0032072c20f8a610393072425e41cb9482102c79f86350c7a3f3454441c986320ca412e41c5944a279c01b89b4825b2c4c09685350a5e29aa096c979025a2602074c40d081603a428b41c381b239aa0dfc1bf03ae076451241bf92e207744bc40d980f203641e5834d031600340df83fb0e362d0410b40d9831606fc38d800d008a03640008421151906fe03c818b008a03643938a8d04ea40320ddceab0be63b320ccceb9032f111c75d407980f201145174195808a03645464149843605220c5c14300f2011416e8a2e8303102c22c80a4828701140a1416f8d962a020b4c783149d056e2058459229227220abc40b08aa2f8a0a5c40b230a) (ReplayFast.packedGroup 6 0xb0416382c31381031607680b3938e02be0298970814704dc0c98a2481131e2c003804508d2037461d88171036034a03ec12d1626467c29689c48067001c01981bf03ee2f840228483081e103400e807900fa28944cd808901ba30ec3a681930f56407409489cf15820b1c82a40899336001c0fb8045002600743b787650ee24314074836f028901f6003803303ee06fc0228013003a02bc05180cf00fa1d943b880b308d101f6404800700f22f84022807d187603144d28a5309a20222062c48508ee103c206847d05d6231c61d874d20b604d44d240af800e00cc0fb81bf008a06444b88991002600740678a210abe02bc6d240898abe3692019c007008a004c00e803306de02243b787650ee211a406a80e9016626445108a2d13ea157c29680c48167004c00e80d50aae206c8878a4f134228144f6855f01660b046db40e9800e11a40228a251336291c53589fd03a60cfc40c811314d2220488788ad13ce0b0480b4089808a0224071d04901bb001c512804508d229ac61d8819007629a2044c08901a3001c02280d108d228b461d881701a700ec51540d1a0920112044c045209201f600380450aae17e423440798f061e142344033806600740228f9d233e3fec0228191003a120c09480070026035403c8991133626544cb85190e960b04130898a80f3004c0228191003a035424181250252001c0a2819d00f2022403e8a21144614642af80c581663782044c9fb13f214642af8de11e12053c67e407d86fa32b4160885f016609844f140798026007406a8a2513fa01e41be8d1d045e32b2019c0070066100c4c8899b03ba013a019c045000e07d48618483002611f400e8033047a2ffc8cf819101aa1dc461d85a9040201f45098a110b1e287203ec007008a01f45128373195a0b1c5bd89ce80fb001c022808906e601f465640899446163c518407d858e2dec07489dc8067011400381f5218620d44c8899b00fa00cc16382c1059a26244c5899f06a608b435d803b0e820cbc39b87dc80fb121400f83d904c500ce3d880450026006400e919f0322265c4ca85190e9632d406a80770ee2355c61d90ed208e2692003c485003e1ad40ec807d08ee004c0198067000e081c1ff400780fa0ffc03e8007018a291c0448a5307f60d444008a4e811300cc062843f000e265403e80450032441c1fd908121da06840688088818b031403e803307f60346009801d211d03164ae804480fb0b8403e80c503c2034440287ff14d503466838a68818b01f415c800d02da0114062876f187629bc5438817235a2a2a062c07d057200340b68007008a291c1708a4d100a205c5298a4f010f1d9461d407d857200340b68477002600cc0338007008a103c2068019003a0b8403e80a714a626543c283d101a2441c25c80dd215603544fc808707ea068a043d08d047a283c2e88377010d029e0228093881a22ca03ec04501261ffc1d3804500fa029c3ed407d800e01142ba807c814f0ae4006816d000e01142428477081e11f4053857502d23bca053c2b9001a05b423b80130066019c0038045090600740518a4f132a412432e80cf025208f2051c1910089024e0038045081a2a72019c0450026103400e83a90066038c15c800d02da024c2bd820f01462d54062911522c22cfc069409381c60ae4006816d014e00cc02283a9000e291c3b7857f18761f6c5378b55018a0ff41a88a6b046a1ffc0498a6881c700cc02283a907fd03161d48485090611dc207847d064e0f2c1e78ef3229901d60628074814f011401980a7075230441ff40a7808a10340718fbb167e029a07ac98501cb014c4ee40a78066029a071c033008a01d4053c0a7000e2d0c07a40a7806601141d4800714a62d0c5aa80a7102e1b3c52740758ede01d2019c04503da001c0198a470afe01140038191148d00ce0198045000e103407180e501eb201452640e3808a038c0f481ed081a46b409680e58ede15fc27840e3808a001c1d480a7102e132c8d68c29149e2a2c3b78c3a814f293454387a50d8d00ce02281e903da0ea400380330ede1d945238975149e2004529900d00a6272a019c045007607b40038c3b006601d45238a53100201f68d68a4e80eb10342bf84f8806701141d481772011001e0ad8033008a001c5a58180800f0114019900f09b211dc009847d003a019c067800701fa038c11a4033808a00cc26c80a700ea10fc1d3900880f303d44cd40338026136400e807501aa029c21f847700ce01e400c899f006629a40ea855f18d637642438da517a22f4c03e850307ee39cc691407581ca01141d4801908fa040403a83fe8203039402283a90026077c08090712011040623e801900de03941708fc081cb01e40ad8745008a0ea41a781e90dde0ff41e885b307a20f34191847d003201bc0538079081e102c4f589b902d62a1c53481cf0c5a078c7348102814f136402284830026007405383a903da15ec10780a316aa06148458166814f13640228013003a029c80780dd019e0c9400340a788ee004c033807902b6136400e80d503b2029c07282bf08163f048a4845905c228f2072c3ff05c21d12053c34f03de040203cc045235a01e2051c045075207b42bd820f16aa061a03cc0790c5e056c165804501ca00340b686f309b2120c2078013081a007405380a30222281419a812700a6)))) (q (q (q (ReplayFast.packedGroup 6 0x406444589df0cd208944e3406f80f601d401b800d0066011440c82cd02da01f47c58c3b00f21d3c3b28a4f140a29d44dd841105ce0ccc1dd8a3f1402297c3c080df00de021c53e808913da09841688a1906e215cc65683b11341022611486cb1545021e207840b038501be03a8819008a00cc01b807b00fa3e2c00682cd02da30ec3b289bb14ea281423e801900de001c207840b16ae27641048e790d023dec4f682e500d6351a03ec807001a00cc0038045172604c482481b7130a13ec072407b80ea003400380450eda01ec0b68c3b172641247e680b3100e03d203dc0450eda001c207804d04362f7203ac0071456011401980751506200c5438f8b13720eec0e687a5006e280c1998079149a280452e819501be23b488c858d129a3fcc3f888b1142e0f6c1b8810f07d501e6053803280eb00340198045026241244bf8075031a28f427d8d2e80eb0114824897f1f9a34ba01bc007008a0bac3b88c3b006e28ac543880301ae2a0a01bc0450ee20bac61d800701ae2e4a019c075000e00dc0198045081e103403c800d010e00ec3e5807b08d228b43d28c3b221e3ffc3b7877113be289c510807d13ea104450f8089013a271c32582090601027601b8007001a0114043803b00f611a461d876f1442103c0198079081a1f2c3d28fff144e104450f877113ea28b403e910f13be01d420586630cf628a45f282292232250c48b911f0d861c82044ca27145a103c20582b9057a271c331867b14521c8c5f285db04521b0c597911880f701ec043c00d00ea00dc0038a2b010e30cc387816c80f7001c01b8045203a031203ac0370066001c022848508ee103c23e869b0fa61f343e3800d011201e45168ef3178e0bb401d816d175e013408c8fcd0cfa289c50f8b4d085201ea01bc033000e0114242848308ee103c009847d00f201d41b783e5155a021c779803700ce160c3b78c3b08d2035c80e8183015e459a01bc40f090a00cc003807908fa11dc022807507ce0f945568ef3010e0dbc0068013014641c4064827b05aa2b54136809d1c6602bc38e8469192600da064c3e707ca0dbc0068e4f04de09b42f98e2a8147103c2428033000e01e423e8477008a01d41f28aad1de6021c1b7801f0032007405180c9019e11a4887807104c6047c7f98bc51e9600de01b881b0389033e0198045003e004c80e81830442231c0bb8aca8193028c20784850066001c03c847d08ee011403a83e5155a3bcc1b7828c8147103c2428033000e01e423e8477008a01d41f28aad1de6021c1b780a304da0274057846908fa0064022910f00e20034242801f04c6435438e8bf7029502be20784850066001c03c847d08ee011403a83e707ca2ab4779808706de10343b286cf0e9a2e6c3d5837102e203a204ece670139028e20784850066001c03c847d08ee011403a83e5155a3bcc043801f0026028c5ab8c3b054e11a2051c07507ca2ab416f808680eb0034003807900660114207840d00ea15fc05181bf07d207745a5816d13fa1f2c04380e31959028e03a800d000e01e40198045090a11dc207840d08fa102c05187cb010e3bcc66780af195a032472480cf191609ec71685f304d9033e46481188193333c01980450afe0034241801f002644740bb80ff0192231c80e81830d9e139c1108b9b02f2082464d40c9999e003407f8033090601142bf911d000e007c009809d08d21e947ff820b0bd617cc6668ed3193502be0038045019e0b0480e8469221e279c40d89ec814700cc022857f090605b45f0911d02fa244408c4075800e011403a80a300762f8447b80d081470114019848308ee160c3b780071876021c234901d11be032405284e680eb074c0ee899a80a7014c4e34033802611dc019804500ce0ec43ed800700ea011400984770066019c1d880a31462235435d80d08147001c02287e1015e1aec05140af808a004c23b803310b2019a03ac075008a004c23b803300ce0ec406987db010e29a414182cd0f6101d6022801308ee00cc03383b11012206c40e80d3150e2354541403380660114057807501ba03b43a7876f0eda1d943b882b9000e0114234910f20120dbc1cd80fd03ba0cec40d8aff140a05347fa40fd945a289c4fa807d164903b606e8075015e00ec0038045187611a407e867702022024076410180ae290a076c045015e00ec00380dd187611a407e867701da029207ec0070f2611a206ec0af007600cc003804501ba30ec16f84e7138d03760578033000e037416f89c681bb01143b28355015e0b7c0194075815e00cc0038045144a03740df81d313362d2c03a89fd01c7038c16f89ce81c701140718a470ec61db43b28a6514d6082403e80fc81bb02bc019804501ba27f4074874f0ede1db43b28a6514d601f416f89cf041203f653582b90c960b540c540e9800e2894199803b05720114207840d187629bc1de80790e9a1eac509837107d622bc4418469203a05744e78a6504120f8206ec0af007600cc00380450ee230ec06e871f1ff211a206ec133008902be01982b9155a021e00380450146021c06840338066001c02280af01a603462ee8a25145a205c51540af8066001c0228765015e407405187a507621f62057c0450066001c05780d3009902be02287650f6230ec0228765000e00cc06e8a25138e034405740dd8326034e1d89008819f) (ReplayFast.packedGroup 6 0x1f8c07a816f0e02170425b804b098201c41478101099a10cc555842d01b601ba080c4c100961c042e084b70fc6238446c86d9126a234c3098ae9086211c40884095828a0ae404a8277020105e68bf8ea115562b4c0f38b2b06e6098458b4171886a065a0b7d14908b22d4a0aec45922862d4a0a2c15d02d21c042e084b70fc603d406f802902de122c2258a9911b6238445b8935082e179c0a28b5308b2012c26086d900e2184c14784310dae13f4238903082df09ac602415d811e05741358277193105163f990152352069c0a2807282bb023c0b4870101ea037c144826b195e122c015844b1532236c45b9177082e179c0ae8cb7093e05bc6f890150d8105be3af8701195e122c54c88e1126a2e3c5c587e316a6116465a84610096130426d862f00e2066c472415d8e0212dc0ae416782d21c042e087e301be174c0b38b6b07be4054890812682d3037c0b4816b82d6023413b8cfa82d7026c0b4c0df02d209ac767416981be09ac0478277197d03262a88165195a39c406f90770f2203246d990d5029e0bd455a416796d6367458e415d80aa32d20adc55100dd055e8538b0a829b020c62d402f805e21a20a5c14b029a3b2c3818f6881673af46bf80b319a9053637e87151d9d052e38c87130e023b8a0a2c4751edd00ce24c8032828712cc2224055888e0152026d22f00990336245814280f701840664011802201ea018c4970061029624d80a48173126405c404992660122099c443026504be18f812e8287113c55f41378df20d6a066c407019904d624785088267009c2fe413180be235a097c3290655041e0838ca719c504b60108e5882570f94095407b89ae01ec28b4129902204a208fc11f023104ae5868b0506f22ca2094c817103a2cb2093c6d3024e2db440c8b20824f204c408880b163d00c60189032819f033c08c412187ba0f64376411f823e33cc0a98c66823f05540a78dd8819f092c0678cf28167124405941178136020c6a340fd82a603f208ac3dd220d044e7638eab1c823b12088c4fd0b2d043e08e8c56821b020c6254107811e020c62640df81be09ac07440e581b203946aa41038f1a3142080c09b195d03f627180350185037e13a80f5098e0ac40908073033a1af406f40f584d62bf2076c547018503ae1298d6a81d309dc02740e5812e34f2027c04f012e2b2a071c09b1a35037e13a82b1121a36fc5e2909c81bb01a411a40d9810201fc71d40d7810239c206ace4101a725046b540d182a60f943e090a31206021a067c14118f9032624f830b0eee1f342c440c589aa019a05fc4dd018502e62a3895e8167122c2468cd8815f04e408b4049898e42ac7db8017009206740d382ce815731448588d0481531c7415580371e09029e6ab84dd1ab102960aa885281471a5c03a409d8d1201d2049c5d10986152c83784a100ea1a540bf81a50a29003e00790aa81130aac01b400385ea000a043c2f50f820e3203ec06121c5001e00387a680f7001c0754079800e425203ac007220901be0038fa080cf001c244405589ba25442468e06809b0aac26380732156005c577869704c6011c38e8f7307e20bf417287af035e3f1a010c055009e08d4047825b2156005c15584c700e642440268021191a019c64391cb116a3e4c8ec86130556131c34b91c104c62bbc37882cf035e3fca033c265009d015e133812080ab0154041809b04d234d202ac269009a1a6c04d80011c6d014e1398120809b023c0268e77009d0136134809b04ee390a022c00709d500de3c38bfa806705546174021804209a404d8e388043023c647401f82be07ea00ec47f00e500660008d5a802710ec0cc4003817e000c05c400d88323efc0544007808a008400381152092407402a80a503ad001e03c8007001a07440268013036e200c0298a4e802701e40e884770026011401980370af6019c010803b081e007c2068019003a1e147c5910f160e30ec25c87cb0ee22f1406a8057135e27840fe81c71419015e0198021160e01148878f8b00f20034037804d83a2008401d80450eda30ec055804c806f074401b80ab147d00de03c81d1000e00344018057006e06da037c40b021a01bc03583f280df01e4097800c80af0084022910f090a007c804839b04c5015603c80ab146501360268006806f008401d80450eda30ec01b4053947e104453a4037806e290a026ca3f1006290a01bc021008a1db401b866f007630ec02b89dc800f001c022804d0ede2884006876d144e10440e5404d881611640298007004200cc0068045143e01544e3866f009901560038142809b013451340539cd6001c01b8a27001a00cc0228a1f009b10440498a20806f0084022840f020d0086003806f1456011401b805300de2a0c02a862f001a001c0098019003a102c4018a8718760c4c18f816d00420ae4026825708b90156317840f08161cfc3b6805501b101be02980370c5e00340038045081e102c38a8b9302da30ec06c876d20561172029c0370c5e003402287651cd62f1c3cc8c3b037a055c0ed8a3d0c7628ea01bc00d0066001c022807b00de289c01b8131209228844b88411143e13ec0294037800e00dc03789f505ce01ec5138075001a00cc022848508fa2e4c51687a51f161dec19c8079135a28842088a1f1402288c06f88ed0a3a163488c90150fe2250c1da83db0e7a)) (q (ReplayFast.packedGroup 6 0x22d47c988bd104632946868ce919fe091438484a9224e195c290814c818f02a413288a906ce219c22580a5015633bc0868caa8157112c24586f9015631fc1198c7a81571be4345848b080e01842a491e5125622d42de8fa3194102961b3844b194a228c6884085813200f46ef8148807b09a401e4007894205ec8298f910986001a01ec08f010a01540298083046a315401e8c5901be029462b80cb18a2112c2458aeb11b622dc460827d1889029638f8070807b31540a8803d18ae03342de8c50807b3154225803d18b63144132811d188a31340698fa2807b315462886f90d162df4225848b080e08cc2858aeb020e30fc46d88d9116e1b947d18c41007a1842042c08f010a02ac02980a504ca0d9c0418c571f5a22f441185eb0e12112c30882450206195a052c0a50986020c09b836708963e8c45a8f93023a47042898c4c815702ac02940af89c203dc06340ab84ca3e1c308405584d2023c02a80df094a015c11a805500a6020c80880ab02a231540578c4d01aa3142057c0df18b216e4066810e8157037c0418c5920221b0c3de80ab01be3164015844b0b8a13747208147117211ac46e813480ab014c02a80af011e0264135813c829324cc010413d9a16325468b844b053e476c68785b90a8204f4642819d04ce01cc667847f01fa3ba4637413d853e476c687893319da12b4030813d1a0502be02a808f010b020c1358c5880ab09940298367089602bc0428099004201546558cef02fe04367d1817d116901561b3802b095a1be47c38ca300aa3282057c93300a602163088f870149014e08680851d5e060c25080af00a60612057c185021a02147578183015e3aa413b8eb502920264247802120fe3ac41198eac815f04340c28183010a3abc04c8aab1c6e067483f8dff04ee3ad40a4848f1d6215247dd8db101420624756845115d6236c1398855015e32b20c2c10d1621060e0868c2282f31a746fa410d84d20432090c029004e369a086c08f02422ab40868e3f01be337c2479187015242c46698cdd19b61c241198cd682df154403c413784ca1842090c121011e38fc1358ce119be1be42478cd7053e24cc8ed8cd30466336a090c08f021903ee5d68233174d001617a80048197315c37f8c5a8177028409c82f5094d02e668185bd1a1d02160b780cb0306021461180bb0132008430083d31bfe037c75a8eb10e1a16e42e688db11f602e449b40858306032c0b7848d184602ec7548eb7081212a404c802107a637fc030854704ee052475a868b010a04dc61588c3125e16d475891e723b606a427e828f241e16b2065c16f030603ec0b78ead0b8a114406580df1d6a060c758870d0b9a23644698541095613040258aab2322062423081790c42463207dd1650241032e0b78183030a04847568eb707a645946ff8eb100c203ec6d8817309463ad41398cad0282032a0c2c16f1845060e0b78b10812b32fc04a8cb8819716e42ad80cb0ba626620c0c06116dd05fe14f91db1a2105f67c98d6b1a0905e625585b90b3105c6054804882df09a4047816f021a026464681711bbe336a0b8c93319a611040bc88db209605c42368267198105e624685b9095a133437c817184d6337a0b7c08f19c204342ad80df094a015a0b4c7c3092617cc20c8169117a11c49024169892644c420c41679e062ba20aec15d18e105962f98c0a82bb34142858d1082af1cac06f87288297052c6c24151895e12ac62a414f88d6051a0a6c48f095210d48ea91ca81df03bc4678f4e829714dc05b40ef81de137c2718f1481df375c26e8dc680fb1f0c204854700fa224446188f901dd04f62de84ff087a119c20485411856162c461890708461b242cb412b8132020c69a4121813238da05dc17114b5002645d8213108a002405d402d805a067a006c68b0019044e25890d91ad5044625f9238820310dc81b40f5a1a2063a078c541093216dc3e1856680f3131c03c401b8dd604847f4401180360042002c86b000903be05c8ef50ad900be24d802e8193062421240a5811e0532038c27704d601c402740958982012c3f184ab0b82236408086d911a60a3c3098f71227610c2038c071012a09ac052827719e902960468ec8812b026c038808f04ee09ac65c407182d20254381807101be032413a811904e2029407a81690fc601c404a8703023209dc67885bf16d605e40b740a58fe61fd46ce87ed202a0c5405240c9811a0252052c739060a04aa04ac07104d60444038826b014a02540b487e301ea037c13a811901920594433869f1b6643540a78ad2819305a4038826b1c023aac24b80f5012a029406482750232127c06f87e304e239c46fa883711721a4475c80f101de179c360901502b9032624f855b0fc6037c2608275023209c4348806f1ce2153c2a887ed1c0204f4569817702a215c417a81570d810256038811301ea05a40388095014a052c13a87e304d6059c0ce82710191059e75c849700ba046420384b71c0209c42a4813d1ce236ec4198f9311221b14762853d17e9052e8f484c1155a037c135814b0d2201bc2a681458c3e3bfa052c27500e20294089c26b022309dc65940a580e204641358ec7014a23f445c8112812b01c41358eaa80e305a407a80df0e0201c43f98d9d202a46a40d38f71224211648a48b4f16a2203c58c407182ce025424581690e02) (ReplayFast.packedGroup 6 0xd626e8169027a064c01a807a80fb126403e401b806e006a077c02b01dd044e20481128277009c8754131892a06fa024c2f1009102be22680ae810f0f94043404d91260132090c02b024104be18b812e810f054c04340a78102029a03dc68b09ba124c20384bb00be151c03d813b014204c4448884911f2052a053c0a704ca043a098c499026102de24c87c302a615b447c88fd1122210c00580b6837f101c25d805f0d1606fa053c0a700ee07fa106c2670231053624d8e3c814f01dc004cfdd014e3f64106828100123f6405384bb00be081c24c868b0146101c22684dd1c8217cc45a84e9219e151c0a6420d84d60464103868b0f86028c104c44d0b3506fe8d08418829b07f481c81da8007137c24d814d106e210c07b8002801301dc0048fc1026e029c0df8275038603dc26f8003108a22ec72080a2837f029c09b81c30412083426f80f7040e099c3458499023e046400182f50f86211c42185b1114a23f4357838d071615b42f885e9076e151c2a18545113e0d820a6c11f1b75000e08f80030231002603b8008805b1274016414983820392053c023038208d2011c009004609a42c84023813a002601181ff00120392006c6fb001900260cf8009089a0292004c0a50056067c7dd827f04f606fc08c814901ee138417a828303de087424a85f30011008e011814d014d06ee0f2844d03d105360a680cb089a074a0a6c14d089a09a404081e4829b09a45a240a78046081422680a28047008c0534133826635aa011cfbb004609dc13780cd03a6040c01389250175008e13b907104de008c0408269039205340f481bb06c9087624a91248267232c418813281df03dc27080a102723fbc42b893e8033006407740cf8032033a08fc019023d039600c80e481af006406b40d98032036210dc01923c106ee00c81ba8433006422940f9803203e210bc0191ed5085600c8c3484270064616411980320462107c0191741083600c8b9e8417006467d420980322e8a103c01919f1081600c8cf08407006470d4201803239920ffc019192107f600c8c7c83f7006461c41f9803230c20fbc0191d3107d600c8f3883e700647b141ef8032398a0f6c0191bb907ae00c8f5483d3006475541e780323b3a0f2c0191d89078e00c8ec683c300647ae41df80323d3a0eec0191eb1076e00c8cf483b300647a841d780323c620eac0191e35074e00c8d6c83a300646e341cf80323c520e6c0191829072e00c8c16838f00646ed41c5803237620e1c01918cd06fe00c8da2837b00646d941b980323c7a0dbc0191ead06a600c8f64834f00647af41a580323b220d1c0191c75067e00c8e5a833700647094199803236520cbc0191a55065600c8e22832700646fd41918032387a0c7c0191c39063600c8e0083170064730418780323cd20c2c0191ba5060e00c8e8c82ff0064671417d80323cca0bdc0191e61057e00c8eb882bb0064613415980323a420a8c0191d05053e00c8e94829b00647384149803238c20a3c0191d2504f600c8da8826f006464f413580323a6a095c01917d1045e00c8bea821f0064659410d803233da083c0191749040e00c8d2081f700646c140e3803234f2069c0191af9033600c8d4a819700646bc40c9803235ea063c019189d02ee00c8d80817300646aa40ab89fe2cea053cfc104ca006464f8cd50056249470840a580323942051c01919a9027600c8cf2813703dc05d409980323c5a04ac01904d23aaa047c0191e150216271815302d1020e25080a280cf00e40b98ebe80b31564033405581b62aaa029c0f71fa101260ce801f1dd2057c1b4847f046d006604d8018807b460411d402195de0b3a00cc03d00aa3eec02480830042014c02c800103920064071870d0a16355a02cc27700ab0124041808f0042014c225848b188e085c65c80df00aa2a6446c80951f2632c46b58cb480ab00840478053042e037c3808cbe809300f40108053009204ac0228000809300f402484a101060084029844b20fe05ec7c8905304de13643da811722ee22f42d8827703921ab42cd809d02b10126041808f007a00840298c47008a085a023c4310cc210b201ec047007a008402980831dee3562023c02100a6011c0e480010106029c6ab9177117223742e2802b089604d43de814e808f09dc01ec02100a6112c0478cb7196a390445c88dd010639746238cbf01be0002010c26904d600f402a8053155a021404c8933008e00840478ced18de343c015844b0916340c05c80aa8043011c499802100b202941b38049019902961b38d0d19d2382c0248d1080b3099405480a508960d9c454802b09160164638815d19de341426580ab89c22a9a02cc3670896122c34586f9015603ec02c8ad70b6a0a3c3ef84cc814b02a40524047926600842458407008e023c4338d0f19da32140638d03017215240648fb6818f219c6878ced190a345c03085491a06119c0894047926600840bb848b06ce031c06580d3019a0aac8559091056a0054023903f006e1bcc07d40cd8916033468a8cef1a0a1c2411940cd8df203346728e0b1a010336255848b0b7a08cc06640fb81f62e72069cd0d19d22eb47058d112156424415a8015008e40fa065c36710ce00ac225848b0bc2105c45a8f93019612ac055804901a503360668cea81a733bc6b58e028197122c225802b082e))) (q (q (ReplayFast.packedGroup 6 0x81c10581fd03b6137c07b80270d16018425b80b6803f35ac6fe81848017086c08c829f04ca24cc0058217035204d42db8032801722a402e800b03e606440c3868b00bd002e02e821b0b6e007c5b784250d1606240058194803f07d401981828017009402e807300da120400b826306b201944198f890082002c08d401d85722ab4059801d07ea024c048819d003e0d8c1518175042a072c7538106812302448c281b901461a2c02e829f1266476c0478b6f03ad024672088b5053e24cc8ed821b0136081c105868b0121026e203805d1d4e010410b409385020076135829f1266476c8a48093033a0074774409391520464067821b012646140dc80a30336023c345805d00bd024e26e802b018615a42db87c303e500a6014809301d200040f4409381d2025c00080a4810b09dc087407d8c5600c613b81fe805300a4018807d010902460fe817f0302076a042c00104e6028a03ec03100f901067c988a911221a2c02081f2806309d4014c08100520464018807d8002021202fc04300f9016e03181ed000607da018c001013206e405181e9230a0f4c42084990f86066c490892700c2151c0a08fa51cfe15ac04785b722ca075a014c271005205ac0f340298232020401880910052051c09b818307a6128c2218193027a02f40a8402981220464014809d03c605f41e984a30486110c021818f01360712014c05f0122128c087817f0052090c05180430886390426e80d5116a22fc0ed8f93106240e48f3805b03fa033c29180ec8123024413b81368123024413b809c8123024402fc2770232070c08f80a30166017a048c119094647a40518091009207f2048ce4111763e940a0894f22ca076a018c11901020214226862702aa00c2042c08d03d1020606581b70102024404281eb0126035c08c827f040a03fc0e740d781ae09940ac40d781ae24cc0bd868b093a0a7c39d91db040605e40ec40d784d20812049c19f04d202b2048c09102b209940404091810209a404081df036e081404281eb015a067c345849b00ba0a7c49991db02f607648df8833029a0832042c26b0103020400081ce8103020413b8204810302340f240778aaa06c203ac0df03d501a6042814e800f01dc0034009831634b40d140078102001c004826903c9002610280078012001c03b820b00d20a0c03a406980d201d600380090102079a034c269000e03740048069042e06e4105806b81fe3f02003c0df000d00c626e8030808335ac0fa40078082001c03482690121001e040806b0232037402080d701c2001c03a903901fa02543e180ef04d20632035c08100d501d60b984a120a601d404987b50d120734104812a80d7010400380dd04fe035c81c808303d206ec0c680fd092a00ac26e906b0a8e22ec7d2806a800f038406b804101ba040404080950232042c3e180ef000e064c0428198800f001c279811901ca09a40de410b800e03f2080c0d7008203740408095010603f472088bb108a09a40b181bd1526063207ec26903c5038604080e081df151c0a0856881c3035c02080dd01c203bc81c827b031a07a40f18547092a390426e8285117604647d288fe81df03842798285023203bc13281e9037606f405e80e5031903be13d81e280eb128403a40e582c21f6c56240e1850a001a00cc01902d1035e02082690276035c020826901c1035e020826900d22d1402080d704d23eec1398119010206940c680ef0379035e02082690276010413480d701c306fc015844d0102038206bc04104d201a45a2804104d2039434b8e4b01ad0396137804081c3078c26e87bd1535035e04080d7034a04040af40d997ee07542f68150806705347d3803280d71ef4854404180ee01a47e080a3089a081c13282a1026e3e8c45a8f930082043408e817f096a04040708426808311347d188bf106222f441185f300560104317824508c2042c02d8b0100d6036407287070cad039629a85290a722cc459c8f6d1679038649181da81bb01a4072826901b9036611d846117ee042c56e407f8f7e2b6c132813680f7172405840358ab6126c0708206801300d400480d8806b01dc01a405f85ea02ba01ac26900fe07fc004c07700be002414481251fb90026092807b00be00d40e08069001204ec22681bf010215042db84a3037a03f41458118824b017c13e805f038201a4141800880f7070403480770045017e03d814b0262049402f80810391017e03481c100c6008c01a81bf0b6e124c26e840700be1a2c23987c3013d04c603481c100f6018c011814b09ba00d409281bf0a8204c4048c091039104c609880d6837f02040d2414b824a04ee04081e8824b09a403d40a784e6046203dc06900f63f048a78407038201a401a844d0fd6076c01182070a8239043458abd116901ee03b80a2806b01ec13b80810069027e1428118806b01ec01a8269039100d603d827300d2070403d80630046029c24984bb00be101c3458e41116a22442a3844d02321f0c01a9039031a09ec2cd8192806b01a40e0807b00c6008c08c87c3014e124c25d805f080e1a2c72088b5112214fc45d8845089a137401a81a102c2049404f813b037a09ec2cd813c8277054c09d4035823201a40e0807b00c6008c05384930976017c203868b1c8222d44488547031a086413d8034814f02040f4826900f707040348077014d) (ReplayFast.packedGroup 6 0x2c012813f1e4a00fc03b81f2803f086c0ee8549031d006e02f800a802b022c005400f801e0012005c269000a015c005801f001f000c00b400b800a015c0bf8205000607f403981db0a92005c004c9490415000e13480090052000c06f801f005e0014004802904d2000c06f801f0416099c08c81ff07ce06bc0ed85c300e2353c00787e30bae2c8a001c2690012028c001810d089e099c08c82070e0e01fa004c2690006002406f807511120012004c005004a09a413381190012002c039873b0166047c135806510723e9400d801501fe03cc0dc400b80b60012004c005006600840ce808104d2000c00584c102b60022005c005004206740054033800a00840ce80410101008683b8021000a2aac0054021800a099c08c8073009209940104029800a06747db916d00e609a4001820b03b61f8c1358028805f2aac002401583da071c08281c48007001415c8aad00060f4c05480150059008610981f9005e045a00dc1e110a607ca00ac0050e76000a007c0630009000e019800505561c74001804b0c423dc40888fb10dd1000e002871d0556000c2a88035001e24347f981150105003e002803505722ab4155871d006e131c0368003001e154400a8069004211ec37690ad01023fcc3328df30106006c1a8807b01f245242eb8a8f00fa207454b4021800a05bc0014015800a000c2a88079000a00d402682ab0e3a00dc2638003001e154423d86ed01023fcc7e3808300d6169c1a78015010a15f4327803f00420812042cdf31aea161200ac0050af243d400a90aa809b1c742eb804c810747b4002404d824e04a40268815101a2c9a026c1291652206c5bc4003800a000c026800480d700143d682b9155a131c85687e90c4601aa034c00506ae01a415c8aad098e01b4084407d954a2a444098aa88067001c040826b04d200ca03dc00501be07fc01081ee80eb0204004c08b057207fc00481ee80db001418c832503562d9a035c005035a2d9a034c005007a358c04481fa80c70b6c75040579266001201fc075000d00ce00280331d4e017a01accc50009008e2708034800b00141358022800b001404a4023807e001404d802300d500fe002809b004608d2002c06300da037c034826900ae1c3c031806d04d2015c002824304de0212002c06300da09bc031806d007e01ec042808300c601b406f8069015a17cc1398119000a0592031c0631f8202b457a807c81073eec04f403f815a020c0498073012200fc06f8069017222ec7d2812309ba01f2041c1490382330a03bc541015d01ce03980830ab6003406f806900fa01dc02b87bd0b8e02ec05e80a68177083405d807c80ef020c039855b001a037c034807d057201dc2da87bd017a029c7e082730176046205ec0730106156c00680df00d201f481c8163013e04640a98ac9015901de15c80730106156c00680bd014e06840b18077210205847e040bd9f8209cc08c807d0ab6003406f80690f7a02ee07780ac8173390403e408380e6020c03680b900e609ac03480ff015902e60398fc0810701ec0118083013501ae056806900d601b2015c02b0876251a014c20b02fe081c014810c80e74594300800d0172418430084c50366187403940b98c02180c00640b7811a028a058c08d041d02be2db80be80e71fbc0da8072814b02340af40958136008c7e0407387b601ca011c02304d2015a011c6c3004600fe2ad800c8047025c0318022807b47a40ae4021807e10cc01e9148802f131c14f812f12663e640268073002e008200cc01903e50206052808b0146025c04a4007800e0202001c007000500b6003802c815b001c0e940a7800e065a04fc0070205026e00380fa8127001c0714091800e034a042c007019901f600380ca80f7001c064406d800e031a034c0070175015e00380b880830104000807d0082000402b80970109015e3158041800e09a402b80690082081a034c93300ae002c06f805f811607ba02bc2690d36129402b400d800e003202bc26900ae00cc02dc08b12660072029c0070083037c00640298d161bd40a1401983ae01a40e3400d801a09cc016400d805a00340018081023203240e980410206054c01480bb003209ec066402982a6124c05782f5005101060e9811909ba390445d8fa5050602ec3e180f101de034c0cb903900f6038a016c003005a031a01ac44d00a500b6001800d01022bd40e9402985120332006c0290006032404081d3001a040c05c80fb089a09dc05d80c1014d003604080030192074c26e8029017203ec01a80e30b9200b40cb8ad101760034066809f0162419c420402d800603240e98493010203ec014803501c6172426e9209120216c405c8277005900d605c81d30192390445e85b102e644ac016c0bb21a6210404f80cc80533f04001c0810052000c1348213034e0274499817d1ac600d402481c504d6078414f826723b604640ee80eb005900d60be8d63013a01740c7826b03c2127434580271bbe0772013c5490225000e0148269005202040018033004e002a019c1ff015a082a013c9330051007e1058d6302fd00761008d630259002e005808b0259002e6b1808b0401000e133826b003a002c8b68ddf023e00d400181c303b640840bf400384ca009408f805b234a20cc7c9801f038e000c0a7400b803a047c1358ddf023200d410d800b0386)) (q (ReplayFast.packedGroup 5 0x9dc00e8013004a022c01480730066010422c80aa80070014004800b000605fa005c0050012002c2518001011d002e0078005800a007c55640058042005c04080010036002c00480050d2201bc016854d00d60512016c021002e02040008015803600540374021802e02040298000802f008406f800100ee002c0108073002e04447ea832101be0004004800500aa00e40b9806501ce134c0334021801a01d40158177001601cc00b801b00120014010803b008e00b418c832506520162016c49f09a6144435980c4804301cc038401f80c600e4058400f80124294012400b80420024001801f0016003a010c01f001600240bf800f802e016c016400b8016012c000849f0012003c012400b8016007c004909a8017007c230802b093e002a00fcfbb00a6000401880810132012c0ea803d00e6015c123870b003e075c0cd806100da09bc0dc80350042036425b89d51ef100c6000808f0013002401f8031003a09dc021c001010100c60048097006100fe00480688057000402a400980f2000434d841b00a200fc03a807d09fe01cc06f88a9008601ec26c802b08ca002203ec073006602340ed407b80a201e400081770d3600fc24f807500e6002429f85890d7601c2004c00101be01ec04680730012076a03dc07300662524024407980a201de02a8075807241c202ac0b700950146039841b001a450c22c805501be174c0288001039e075c27f8075166d00f600091848063020400080690061001601e80048007000c052407581ea0012036d1f70009013e001804e8027000c009406b92520012034c0030c5501967518004808b0114002406385de001202fc69f00090006002800300010176231800480b736fc00240599aca001202bc3d3000901562638004809b000c0ab404b800607a2024c00303cd010600181e4806f000c0de403580061c92019c003034900a600181a2804f000c0c640258006057a010c00304b10076001810e8037130400240178096001200ac0550009003e230800b800a13048b1842f1d422aac06d8058800709ac00b801500e6003c0d480030322002c00d849d04ca053c13381191bea20ec2d88210802b00540024017800a008400ac0570006005400b801c8043001400d800b01fe015c01082b9155a127402e808f039e009c345817103710086001801b0016080c753819a80374614005805f000a00fc0018195042a006c15c816d00e63b7475181f303ea085c2a489488037001401f801b00160ae40b6800306360c5c18a819503c2008c0f6801503de01cc1fb81771f0207cc89781f10a9216d40c48425126607d200dc01b0042000c0ca402180e6) (q (ReplayFast.packedGroup 3 0x1e00780070085003e00790ff000e00aa007c007000201cc02a8fbb04e6015c09081d702a2073c0058119033603dc09c82f5014202d441f8f891f26432c6b58189005e023a003c277001a037c00380110026037c10586f3001e0056039804e801f05fc00281db001e25246b582bd08e2059a009c013002200540354013809a00460228070801f00240ed813302fd000e0018018801b0234002400b80060742004c00303850016025800101be0034025800104ee00740018037000a009c0118040800b012c0008551000a006c03740058096000413b801d01be0124045802900e6017c02e80330fea00443f1804b0002) (ReplayFast.packedGroup 2 0x28007001209dc137800104e6010c01e800b02a20464039849901a2000a004c00d001200040514009800e003400a80df04ea04641388008800f001c00782770021003e003800e8023003404e40098f8200141f2800903b6082c09b85bb0e061f8c043881f114e2582007c0010131)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31716 : (runProg 6 (evenMask 217) (s31716,get4 s31716 0) p31716).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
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
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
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
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h4 h8 h64 h68 h85 h86 h98 h104 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s31716 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3270 64),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4452,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1657 u128 128),Z6488,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2571,(R Z7335 u104 104),Z2571,Z2571⟩⟩,⟨⟨(R u8 (R u4 Z359 4) 8),Z3564,(R u8 (R u4 Z359 4) 8),(R u8 (R u4 Z359 4) 8)⟩,⟨(R u86 Z1136 86),Z4708,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R u101 Z1896 101),Z6926,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2695,(R Z7522 u98 98),Z2695,Z2695⟩⟩,⟨⟨(R Z612 u68 68),Z3747,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1353,Z5545,Z1353,Z1353⟩,⟨Z2181,(R Z7018 u108 108),Z2181,Z2181⟩,⟨(R u64 Z2867 64),(R Z7707 u104 104),(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩,⟨⟨Z716,Z4112,Z716,Z716⟩,⟨Z1516,Z6038,Z1516,Z1516⟩,⟨Z2376,(R Z7149 u104 104),Z2376,Z2376⟩,(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3317,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z933,Z4520,Z933,Z933⟩,⟨Z1775,(R Z6558 u98 98),Z1775,Z1775⟩,⟨Z2626,(R Z7373 u104 104),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z411 1),Z3598,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1178 85),Z5029,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1940 101),(R Z6952 u108 108),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2758,(R Z7635 u104 104),Z2758,Z2758⟩⟩,⟨⟨Z660,Z3810,Z660,Z660⟩,⟨(R u91 Z1385 91),Z5736,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2229,(R Z7045 u104 104),Z2229,Z2229⟩,⟨(R (R Z2906 u104 104) u128 128),(R (R Z7748 u98 98) u108 108),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨Z754,Z4180,Z754,Z754⟩,⟨Z1538,(R Z6070 u104 104),Z1538,Z1538⟩,⟨Z2415,(R Z7192 u98 98),Z2415,Z2415⟩,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3413,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z995 4),Z4584,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R u4 Z1825 4),Z6885,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2657,Z7429,Z2657,Z2657⟩⟩,⟨⟨Z488,Z3642,Z488,Z488⟩,⟨(R u8 Z1209 8),Z5155,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z1997 101),(R Z6982 u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2800,Z7657,Z2800,Z2800⟩⟩,⟨⟨Z681,Z3854,Z681,Z681⟩,⟨(R u27 Z1403 27),Z5773,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2278 37),Z7076,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2935 121),(R Z7780 u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z777,Z4260,Z777,Z777⟩,⟨(R u27 Z1565 27),(R Z6130 u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u64 Z2443 64),Z7242,(R u64 Z2443 64),(R u64 Z2443 64)⟩,(R u64 Z3174 64)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3463,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u86 (R u85 Z1070 85) 86),Z4644,(R u86 (R u85 Z1070 85) 86),(R u86 (R u85 Z1070 85) 86)⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),Z6905,(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2679,(R Z7464 u104 104),Z2679,Z2679⟩⟩,⟨⟨(R u91 Z544 91),Z3694,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u86 Z1242 86),Z5276,(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨Z2132,(R Z6999 u98 98),Z2132,Z2132⟩,⟨Z2845,Z7680,Z2845,Z2845⟩⟩,⟨⟨Z699,Z3892,Z699,Z699⟩,⟨(R Z1473 u21 21),Z5820,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2345,(R Z7118 u98 98),Z2345,Z2345⟩,⟨(R u57 Z2955 57),(R Z7808 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z807,Z4384,Z807,Z807⟩,⟨(R u64 Z1615 64),(R Z6318 u104 104),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u121 Z2525 121),(R Z7272 u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u64 Z3274 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z898,Z4468,Z898,Z898⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6496 u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2588 u98 98),Z7340,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u8 Z363 8),Z3570,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u86 Z1140 86),Z4724,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6934,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2700,(R Z7528 u98 98),Z2700,Z2700⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3754,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1357,Z5616,Z1357,Z1357⟩,⟨Z2207,Z7023,Z2207,Z2207⟩,⟨Z2871,(R Z7712 u108 108),Z2871,Z2871⟩⟩,⟨⟨Z724,Z4128,Z724,Z724⟩,⟨(R Z1524 u22 22),Z6046,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2380,Z7167,Z2380,Z2380⟩,(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3339,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u27 Z954 27),Z4536,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1799,(R (R Z6602 u104 104) u108 108),Z1799,Z1799⟩,⟨Z2644,Z7383,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z450 65),Z3613,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1183,Z5040,Z1183,Z1183⟩,⟨(R u37 Z1959 37),Z6956,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2775 u22 22),(R Z7643 u98 98),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z669 u69 69),Z3816,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1390 91),Z5748,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2233,(R Z7058 u98 98),Z2233,Z2233⟩,⟨(R (R Z2910 u104 104) u128 128),(R Z7756 u98 98),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨Z759,Z4204,Z759,Z759⟩,⟨Z1542,Z6080,Z1542,Z1542⟩,⟨Z2429,(R Z7207 u104 104),Z2429,Z2429⟩,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3420,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1011,Z4600,Z1011,Z1011⟩,⟨Z1830,Z6890,Z1830,Z1830⟩,⟨Z2661,Z7435,Z2661,Z2661⟩⟩,⟨⟨Z501,Z3649,Z501,Z501⟩,⟨Z1219,Z5171,Z1219,Z1219⟩,⟨(R u8 Z2030 8),Z6986,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2811,(R Z7662 u104 104),Z2811,Z2811⟩⟩,⟨⟨Z685,Z3862,Z685,Z685⟩,⟨(R u91 Z1423 91),Z5778,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2291 37),(R Z7085 u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2943 121),Z7788,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z783,Z4276,Z783,Z783⟩,⟨(R u27 Z1572 27),Z6158,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2448,(R (R Z7250 u98 98) u108 108),Z2448,Z2448⟩,Z3193⟩⟩,⟨⟨⟨Z300,Z3495,Z300,Z300⟩,⟨(R u86 (R u85 Z1124 85) 86),Z4660,(R u86 (R u85 Z1124 85) 86),(R u86 (R u85 Z1124 85) 86)⟩,⟨(R u37 Z1878 37),(R Z6910 u108 108),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2683,Z7481,Z2683,Z2683⟩⟩,⟨⟨(R u91 Z557 91),Z3713,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5376,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2140,Z7004,Z2140,Z2140⟩,⟨Z2854,(R (R Z7689 u98 98) u104 104),Z2854,Z2854⟩⟩,⟨⟨Z703,Z4060,Z703,Z703⟩,⟨(R u85 Z1487 85),Z5848,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2351,Z7124,Z2351,Z2351⟩,⟨(R u121 Z2975 121),(R Z7813 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z815,Z4400,Z815,Z815⟩,⟨(R u64 Z1626 64),(R Z6370 u104 104),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2548,Z7295,Z2548,Z2548⟩,Z3252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3278 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z906 u22 22),Z4484,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1726,(R Z6534 u98 98),Z1726,Z1726⟩,⟨(R Z2593 u98 98),Z7347,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u8 Z367 8),Z3577,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1154,Z5005,Z1154,Z1154⟩,⟨(R u37 Z1909 37),(R Z6938 u104 104),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7539 u104 104) u108 108),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z622,Z3776,Z622,Z622⟩,⟨(R u27 Z1377 27),Z5668,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2219 u108 108),Z7029,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2875,(R Z7737 u98 98),Z2875,Z2875⟩⟩,⟨⟨Z739,Z4148,Z739,Z739⟩,⟨(R u86 Z1528 86),Z6056,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2389,(R Z7178 u98 98),Z2389,Z2389⟩,Z3093⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3359,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z971 91),Z4552,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1817,(R Z6612 u104 104),Z1817,Z1817⟩,⟨Z2648,(R Z7403 u104 104),Z2648,Z2648⟩⟩,⟨⟨Z475,Z3619,Z475,Z475⟩,⟨(R u85 Z1190 85),Z5072,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1969 37),Z6973,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2779 u22 22),(R Z7647 u98 98),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z673,Z3822,Z673,Z673⟩,⟨Z1394,Z5755,Z1394,Z1394⟩,⟨Z2237,Z7064,Z2237,Z2237⟩,⟨(R u57 Z2917 57),(R (R Z7769 u104 104) u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z766,Z4220,Z766,Z766⟩,⟨(R u86 Z1546 86),Z6094,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2433,(R Z7228 u98 98),Z2433,Z2433⟩,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3439,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1030,Z4616,Z1030,Z1030⟩,⟨(R u4 Z1836 4),(R Z6894 u108 108),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2665,(R (R Z7445 u98 98) u104 104),Z2665,Z2665⟩⟩,⟨⟨Z508,Z3665,Z508,Z508⟩,⟨(R u86 Z1228 86),Z5180,(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨(R u57 Z2070 57),Z6990,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2824,(R Z7667 u108 108),Z2824,Z2824⟩⟩,⟨⟨Z689,Z3868,Z689,Z689⟩,⟨(R u91 Z1427 91),Z5784,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2311 101),Z7107,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2947 57),(R (R Z7798 u104 104) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z789,Z4292,Z789,Z789⟩,⟨(R u91 Z1586 91),Z6210,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2465,(R Z7254 u98 98),Z2465,Z2465⟩,Z3203⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3512,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u86 (R u85 Z1128 85) 86),Z4676,(R u86 (R u85 Z1128 85) 86),(R u86 (R u85 Z1128 85) 86)⟩,⟨(R u37 Z1885 37),Z6915,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2687,(R Z7504 u104 104),Z2687,Z2687⟩⟩,⟨⟨(R u4 Z574 4),Z3719,(R u4 Z574 4),(R u4 Z574 4)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5381,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z7009 u104 104) u108 108),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2858,(R Z7694 u98 98),Z2858,Z2858⟩⟩,⟨⟨Z707,Z4080,Z707,Z707⟩,⟨Z1501,Z5854,Z1501,Z1501⟩,⟨Z2365,(R Z7133 u98 98),Z2365,Z2365⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z824 u72 72),Z4420,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1643,(R Z6462 u104 104),Z1643,Z1643⟩,⟨Z2559,(R Z7300 u108 108),Z2559,Z2559⟩,(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3282 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z920 86),Z4504,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1737,(R (R Z6542 u98 98) u108 108),Z1737,Z1737⟩,⟨Z2616,(R Z7362 u104 104),Z2616,Z2616⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z3591,(R u8 (R u4 Z371 4) 8),(R u8 (R u4 Z371 4) 8)⟩,⟨Z1173,Z5020,Z1173,Z1173⟩,⟨(R u37 Z1913 37),Z6947,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7543 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z642,Z3786,Z642,Z642⟩,⟨(R u91 Z1381 91),Z5713,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2224,Z7037,Z2224,Z2224⟩,⟨(R u64 Z2879 64),(R (R Z7743 u98 98) u104 104),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z749,Z4163,Z749,Z749⟩,⟨(R u86 Z1534 86),(R Z6064 u98 98),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2404,Z7182,Z2404,Z2404⟩,(R Z3102 u108 108)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3376,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z980 91),Z4568,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1821,(R Z6624 u104 104),Z1821,Z1821⟩,⟨Z2652,Z7425,Z2652,Z2652⟩⟩,⟨⟨Z482,Z3635,Z482,Z482⟩,⟨Z1201,Z5146,Z1201,Z1201⟩,⟨(R u37 Z1973 37),Z6977,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u86 Z2792 86),(R Z7652 u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z677,Z3833,Z677,Z677⟩,⟨(R u27 Z1398 27),Z5762,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2242,(R Z7072 u98 98),Z2242,Z2242⟩,⟨(R u121 Z2931 121),(R Z7773 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z773,Z4240,Z773,Z773⟩,⟨(R u27 Z1558 27),Z6112,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2437,Z7235,Z2437,Z2437⟩,(R u64 Z3169 64)⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3446,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R Z1038 u68 68),Z4628,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),Z6898,(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2674,(R Z7453 u104 104),Z2674,Z2674⟩⟩,⟨⟨Z512,Z3689,Z512,Z512⟩,⟨Z1234,Z5192,Z1234,Z1234⟩,⟨Z2117,(R Z6995 u98 98),Z2117,Z2117⟩,⟨Z2831,Z7673,Z2831,Z2831⟩⟩,⟨⟨Z694,Z3877,Z694,Z694⟩,⟨Z1447,Z5789,Z1447,Z1447⟩,⟨(R u101 Z2322 101),Z7112,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2951 57),(R Z7803 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u8 Z795 8),Z4304,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u91 Z1596 91),(R Z6256 u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R (R Z2487 u104 104) u108 108) u128 128),(R Z7266 u104 104),(R (R (R Z2487 u104 104) u108 108) u128 128),(R (R (R Z2487 u104 104) u108 108) u128 128)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3540,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u86 Z1132 86),Z4692,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u101 Z1891 101),(R Z6922 u98 98),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2691,Z7508,Z2691,Z2691⟩⟩,⟨⟨(R u4 Z583 4),Z3742,(R u4 Z583 4),(R u4 Z583 4)⟩,⟨Z1330,Z5408,Z1330,Z1330⟩,⟨(R Z2168 u98 98),(R Z7013 u104 104),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2862,Z7702,Z2862,Z2862⟩⟩,⟨⟨Z711,Z4096,Z711,Z711⟩,⟨Z1507,Z5869,Z1507,Z1507⟩,⟨Z2370,(R (R Z7145 u104 104) u108 108),Z2370,Z2370⟩,Z2998⟩,⟨⟨Z830,Z4436,Z830,Z830⟩,⟨Z1653,Z6470,Z1653,Z1653⟩,⟨Z2564,Z7311,Z2564,Z2564⟩,(R u64 Z3266 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3271 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4456,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1658 u128 128),(R Z6493 u98 98),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2578,(R Z7336 u108 108),Z2578,Z2578⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z3566,(R u8 (R u4 Z360 4) 8),(R u8 (R u4 Z360 4) 8)⟩,⟨(R u86 Z1137 86),Z4712,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u101 Z1898 101),Z6927,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2696,(R (R Z7523 u98 98) u104 104),Z2696,Z2696⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3749,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1354,Z5550,Z1354,Z1354⟩,⟨Z2193,(R Z7019 u108 108),Z2193,Z2193⟩,⟨(R u64 Z2868 64),(R Z7708 u104 104),(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z717,Z4116,Z717,Z717⟩,⟨Z1519,Z6040,Z1519,Z1519⟩,⟨Z2377,(R Z7150 u104 104),Z2377,Z2377⟩,(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨⟨Z35,Z3326,Z35,Z35⟩,⟨Z936,Z4524,Z936,Z936⟩,⟨Z1786,(R Z6564 u98 98),Z1786,Z1786⟩,⟨Z2627,(R Z7374 u104 104),Z2627,Z2627⟩⟩,⟨⟨(R u65 Z434 65),Z3602,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1180,Z5033,Z1180,Z1180⟩,⟨(R u101 Z1941 101),Z6953,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2764,Z7638,Z2764,Z2764⟩⟩,⟨⟨(R Z665 u69 69),Z3811,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1387 91),Z5737,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2230,Z7047,Z2230,Z2230⟩,⟨(R Z2907 u128 128),(R (R Z7750 u98 98) u108 108),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z755,Z4184,Z755,Z755⟩,⟨Z1539,(R Z6071 u104 104),Z1539,Z1539⟩,⟨Z2418,(R Z7194 u104 104),Z2418,Z2418⟩,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3415,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z1001 4),Z4588,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R u4 Z1827 4),Z6886,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2658,Z7431,Z2658,Z2658⟩⟩,⟨⟨Z497,Z3644,Z497,Z497⟩,⟨Z1210,Z5156,Z1210,Z1210⟩,⟨(R u101 Z1998 101),Z6983,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2806,Z7658,Z2806,Z2806⟩⟩,⟨⟨Z682,Z3858,Z682,Z682⟩,⟨(R u27 Z1404 27),Z5774,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2281 37),Z7078,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2939 121),Z7783,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z778,Z4264,Z778,Z778⟩,⟨(R u27 Z1566 27),(R Z6138 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u64 Z2445 64),Z7244,(R u64 Z2445 64),(R u64 Z2445 64)⟩,Z3178⟩⟩,⟨⟨⟨Z247,Z3464,Z247,Z247⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4648,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1873 37),Z6906,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2680,(R Z7465 u104 104),Z2680,Z2680⟩⟩,⟨⟨(R u91 Z546 91),Z3707,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1245,Z5341,Z1245,Z1245⟩,⟨Z2135,(R Z7001 u104 104),Z2135,Z2135⟩,⟨Z2847,Z7683,Z2847,Z2847⟩⟩,⟨⟨Z700,Z3930,Z700,Z700⟩,⟨Z1476,Z5822,Z1476,Z1476⟩,⟨Z2347,Z7119,Z2347,Z2347⟩,⟨(R u57 Z2956 57),(R Z7809 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z809,Z4388,Z809,Z809⟩,⟨Z1620,(R Z6320 u104 104),Z1620,Z1620⟩,⟨(R u121 Z2529 121),Z7278,(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u64 Z3275 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z903,Z4472,Z903,Z903⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6502 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2590 u98 98),Z7341,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u8 (R u4 Z364 4) 8),Z3572,(R u8 (R u4 Z364 4) 8),(R u8 (R u4 Z364 4) 8)⟩,⟨(R u86 Z1141 86),Z4728,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u37 Z1906 37),Z6935,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u37 Z2703 37),(R Z7529 u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3756,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1358,Z5649,Z1358,Z1358⟩,⟨Z2211,Z7024,Z2211,Z2211⟩,⟨Z2872,(R (R Z7733 u98 98) u104 104),Z2872,Z2872⟩⟩,⟨⟨Z726,Z4136,Z726,Z726⟩,⟨(R Z1525 u22 22),Z6053,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2381,Z7173,Z2381,Z2381⟩,Z3052⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3341,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z964 91),Z4540,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1801,(R (R Z6604 u104 104) u108 108),Z1801,Z1801⟩,⟨Z2645,Z7399,Z2645,Z2645⟩⟩,⟨⟨Z459,Z3614,Z459,Z459⟩,⟨Z1184,Z5052,Z1184,Z1184⟩,⟨(R u37 Z1960 37),Z6957,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2776 u22 22),(R (R Z7644 u98 98) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R Z670 u69 69),Z3817,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1391 91),Z5749,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2234,(R Z7060 u104 104),Z2234,Z2234⟩,⟨(R (R Z2911 u104 104) u128 128),(R Z7759 u98 98),(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨Z761,Z4208,Z761,Z761⟩,⟨(R u86 Z1543 86),Z6082,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨Z2430,(R Z7208 u108 108),Z2430,Z2430⟩,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3432,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1019,Z4604,Z1019,Z1019⟩,⟨(R u4 Z1831 4),(R Z6891 u98 98),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2662,(R Z7436 u104 104),Z2662,Z2662⟩⟩,⟨⟨Z504,Z3651,Z504,Z504⟩,⟨(R u8 Z1220 8),Z5175,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2031 8),Z6987,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2813,(R Z7663 u104 104),Z2813,Z2813⟩⟩,⟨⟨Z686,Z3863,Z686,Z686⟩,⟨(R u91 Z1424 91),Z5780,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2304 101),(R Z7087 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2944 121),Z7789,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z784,Z4280,Z784,Z784⟩,⟨(R u91 Z1580 91),(R Z6194 u98 98),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u64 Z2449 64),(R Z7251 u98 98),(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3194⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3496,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u86 (R u85 Z1125 85) 86),Z4664,(R u86 (R u85 Z1125 85) 86),(R u86 (R u85 Z1125 85) 86)⟩,⟨(R u37 Z1879 37),Z6911,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2684,Z7483,Z2684,Z2684⟩⟩,⟨⟨(R u91 Z558 91),Z3715,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5377,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2143,Z7005,Z2143,Z2143⟩,⟨Z2855,(R (R Z7690 u98 98) u108 108),Z2855,Z2855⟩⟩,⟨⟨Z704,Z4068,Z704,Z704⟩,⟨(R u85 Z1493 85),Z5849,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2353,Z7125,Z2353,Z2353⟩,⟨(R u121 Z2976 121),(R Z7815 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z816,Z4408,Z816,Z816⟩,⟨Z1627,(R Z6372 u104 104),Z1627,Z1627⟩,⟨Z2553,Z7296,Z2553,Z2553⟩,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3279 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z908 u22 22),Z4488,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1733,(R Z6536 u98 98),Z1733,Z1733⟩,⟨Z2594,(R (R Z7354 u98 98) u104 104),Z2594,Z2594⟩⟩,⟨⟨(R u8 Z368 8),Z3578,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R Z1169 u21 21),Z5012,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1910 37),Z6940,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u101 Z2738 101),(R Z7540 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z630,Z3780,Z630,Z630⟩,⟨(R u91 Z1378 91),Z5671,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2220 u108 108),Z7031,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u64 Z2876 64),(R Z7738 u98 98),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z745,Z4152,Z745,Z745⟩,⟨Z1529,Z6058,Z1529,Z1529⟩,⟨Z2392,Z7179,Z2392,Z2392⟩,(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3372,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z973 91),Z4556,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1818,(R Z6618 u104 104),Z1818,Z1818⟩,⟨Z2649,Z7407,Z2649,Z2649⟩⟩,⟨⟨Z478,Z3620,Z478,Z478⟩,⟨Z1193,Z5116,Z1193,Z1193⟩,⟨(R u37 Z1970 37),(R Z6974 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2781,(R Z7648 u98 98),Z2781,Z2781⟩⟩,⟨⟨Z674,Z3823,Z674,Z674⟩,⟨(R u27 Z1395 27),Z5759,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2238,Z7068,Z2238,Z2238⟩,⟨(R u57 Z2926 57),(R Z7770 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z768,Z4224,Z768,Z768⟩,⟨Z1549,Z6096,Z1549,Z1549⟩,⟨Z2434,(R Z7230 u104 104),Z2434,Z2434⟩,Z3155⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3441,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨Z1033,Z4620,Z1033,Z1033⟩,⟨(R u4 Z1837 4),Z6895,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2666,(R Z7447 u98 98),Z2666,Z2666⟩⟩,⟨⟨Z509,Z3666,Z509,Z509⟩,⟨(R u86 Z1229 86),Z5189,(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R u121 Z2093 121),(R Z6992 u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2827,(R Z7668 u108 108),Z2827,Z2827⟩⟩,⟨⟨Z690,Z3873,Z690,Z690⟩,⟨(R u91 Z1428 91),Z5785,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2316 101),(R Z7108 u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2948 57),(R (R Z7799 u104 104) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u8 Z791 8),Z4296,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u91 Z1590 91),Z6212,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R (R Z2482 u104 104) u108 108) u128 128),(R Z7257 u104 104),(R (R (R Z2482 u104 104) u108 108) u128 128),(R (R (R Z2482 u104 104) u108 108) u128 128)⟩,Z3204⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3515,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u86 (R u85 Z1129 85) 86),Z4680,(R u86 (R u85 Z1129 85) 86),(R u86 (R u85 Z1129 85) 86)⟩,⟨(R u37 Z1888 37),Z6917,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2688,(R Z7505 u108 108),Z2688,Z2688⟩⟩,⟨⟨(R u4 Z576 4),Z3722,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨Z1307,Z5403,Z1307,Z1307⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z7010 u104 104),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2859,(R Z7697 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z708,Z4084,Z708,Z708⟩,⟨Z1503,Z5857,Z1503,Z1503⟩,⟨Z2366,(R Z7134 u98 98),Z2366,Z2366⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z825 u72 72),Z4424,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1644,(R Z6464 u104 104),Z1644,Z1644⟩,⟨Z2560,Z7301,Z2560,Z2560⟩,(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u64 Z3283 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z922 86),Z4508,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1765,(R (R Z6544 u98 98) u108 108),Z1765,Z1765⟩,⟨Z2618,(R (R Z7370 u104 104) u108 108),Z2618,Z2618⟩⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z3593,(R u8 (R u4 Z372 4) 8),(R u8 (R u4 Z372 4) 8)⟩,⟨(R Z1174 u21 21),Z5021,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1914 37),Z6948,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2753,(R Z7544 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z643,Z3789,Z643,Z643⟩,⟨(R u91 Z1382 91),Z5716,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2225,Z7041,Z2225,Z2225⟩,⟨Z2886,(R (R Z7744 u98 98) u104 104),Z2886,Z2886⟩⟩,⟨⟨Z751,Z4164,Z751,Z751⟩,⟨(R u86 Z1535 86),Z6066,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2406,Z7184,Z2406,Z2406⟩,(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3378,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z982 91),Z4572,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u4 Z1822 4),Z6656,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2654,(R Z7426 u104 104),Z2654,Z2654⟩⟩,⟨⟨Z483,Z3637,Z483,Z483⟩,⟨Z1206,Z5148,Z1206,Z1206⟩,⟨(R u37 Z1974 37),Z6978,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u86 Z2794 86),(R Z7653 u108 108),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z678,Z3835,Z678,Z678⟩,⟨(R u27 Z1399 27),Z5767,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2243,Z7073,Z2243,Z2243⟩,⟨(R u121 Z2932 121),(R Z7774 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z774,Z4244,Z774,Z774⟩,⟨(R u27 Z1559 27),Z6114,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u64 Z2438 64),Z7236,(R u64 Z2438 64),(R u64 Z2438 64)⟩,(R u64 Z3170 64)⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3456,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨(R Z1039 u68 68),Z4632,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),Z6899,(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨Z2675,(R (R Z7461 u104 104) u108 108),Z2675,Z2675⟩⟩,⟨⟨(R u27 Z518 27),Z3690,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1236,Z5268,Z1236,Z1236⟩,⟨Z2119,(R Z6996 u98 98),Z2119,Z2119⟩,⟨Z2837,Z7675,Z2837,Z2837⟩⟩,⟨⟨Z695,Z3879,Z695,Z695⟩,⟨(R Z1468 u21 21),Z5793,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2329,Z7113,Z2329,Z2329⟩,⟨(R u57 Z2952 57),(R Z7804 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z796,Z4308,Z796,Z796⟩,⟨(R u91 Z1597 91),Z6272,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2490 57),(R Z7267 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3542,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u86 Z1133 86),Z4696,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u101 Z1892 101),Z6923,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2692,Z7510,Z2692,Z2692⟩⟩,⟨⟨Z588,Z3743,Z588,Z588⟩,⟨Z1331,Z5409,Z1331,Z1331⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z7014 u104 104),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2863,Z7703,Z2863,Z2863⟩⟩,⟨⟨Z712,Z4100,Z712,Z712⟩,⟨Z1510,Z6030,Z1510,Z1510⟩,⟨Z2371,(R Z7146 u104 104),Z2371,Z2371⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u65 Z859 65),Z4440,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1654 u128 128),Z6472,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2565,(R Z7312 u104 104),Z2565,Z2565⟩,(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3272 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z883,Z4460,Z883,Z883⟩,⟨Z1659,(R Z6494 u98 98),Z1659,Z1659⟩,⟨Z2580,Z7337,Z2580,Z2580⟩⟩,⟨⟨(R u8 Z361 8),Z3568,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u86 Z1138 86),Z4716,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u101 Z1899 101),Z6929,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2697,(R (R Z7524 u98 98) u108 108),Z2697,Z2697⟩⟩,⟨⟨(R Z614 u108 108),Z3750,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1355,Z5604,Z1355,Z1355⟩,⟨Z2194,(R Z7020 u108 108),Z2194,Z2194⟩,⟨Z2869,(R Z7709 u104 104),Z2869,Z2869⟩⟩,⟨⟨Z721,Z4120,Z721,Z721⟩,⟨(R Z1521 u22 22),Z6042,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2378,(R Z7153 u108 108),Z2378,Z2378⟩,(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3327,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u27 Z941 27),Z4528,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1787,(R Z6570 u104 104),Z1787,Z1787⟩,⟨Z2641,(R Z7375 u104 104),Z2641,Z2641⟩⟩,⟨⟨(R u65 Z437 65),Z3603,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1181,Z5038,Z1181,Z1181⟩,⟨(R (R Z1957 u98 98) u104 104),Z6954,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2770,Z7640,Z2770,Z2770⟩⟩,⟨⟨(R Z666 u69 69),Z3813,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1388 91),Z5739,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2231,Z7056,Z2231,Z2231⟩,⟨(R Z2908 u104 104),(R (R Z7751 u98 98) u108 108),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z757,Z4188,Z757,Z757⟩,⟨(R u86 Z1540 86),(R Z6072 u104 104),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2421,Z7196,Z2421,Z2421⟩,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3417,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u4 Z1005 4),Z4592,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u4 Z1828 4),Z6887,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2659,Z7432,Z2659,Z2659⟩⟩,⟨⟨Z498,Z3645,Z498,Z498⟩,⟨(R u8 Z1211 8),Z5163,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u101 Z1999 101),(R Z6984 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2807,(R (R Z7660 u104 104) u108 108),Z2807,Z2807⟩⟩,⟨⟨Z683,Z3859,Z683,Z683⟩,⟨(R u91 Z1421 91),Z5775,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2284 37),Z7079,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2940 121),Z7784,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u8 Z779 8),Z4268,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u27 Z1570 27),(R Z6140 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2446,(R Z7248 u98 98),Z2446,Z2446⟩,Z3183⟩⟩,⟨⟨⟨(R Z272 u22 22),Z3465,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u86 (R u85 Z1122 85) 86),Z4652,(R u86 (R u85 Z1122 85) 86),(R u86 (R u85 Z1122 85) 86)⟩,⟨(R u37 Z1875 37),(R Z6907 u98 98),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2681,(R Z7466 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u91 Z548 91),Z3708,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1252 u72 72),Z5352,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2138,(R Z7002 u108 108),Z2138,Z2138⟩,⟨Z2850,Z7685,Z2850,Z2850⟩⟩,⟨⟨Z701,Z4052,Z701,Z701⟩,⟨(R u85 Z1481 85),Z5829,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2348,(R Z7120 u104 104),Z2348,Z2348⟩,⟨(R u121 Z2973 121),(R Z7810 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z810,Z4392,Z810,Z810⟩,⟨(R u64 Z1621 64),(R Z6362 u98 98),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2537,Z7279,Z2537,Z2537⟩,(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3276 64),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z904 u22 22),Z4476,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6504 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2591 u98 98),(R Z7343 u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u8 (R u4 Z365 4) 8),Z3574,(R u8 (R u4 Z365 4) 8),(R u8 (R u4 Z365 4) 8)⟩,⟨(R u86 Z1147 86),Z4732,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u37 Z1907 37),(R Z6936 u98 98),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u37 Z2712 37),(R Z7531 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z618,Z3763,Z618,Z618⟩,⟨(R u27 Z1364 27),Z5659,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2214,Z7027,Z2214,Z2214⟩,⟨(R u64 Z2873 64),(R (R Z7734 u98 98) u108 108),(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨Z728,Z4140,Z728,Z728⟩,⟨(R Z1526 u22 22),Z6054,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2382,Z7176,Z2382,Z2382⟩,(R u64 Z3069 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3351,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z967 91),Z4544,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1813,(R Z6608 u104 104),Z1813,Z1813⟩,⟨Z2646,Z7400,Z2646,Z2646⟩⟩,⟨⟨Z471,Z3615,Z471,Z471⟩,⟨(R u85 Z1186 85),Z5065,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1961 37),Z6971,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2777 u22 22),(R (R Z7645 u98 98) u108 108),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z671,Z3818,Z671,Z671⟩,⟨(R u91 Z1392 91),Z5750,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2235,(R Z7061 u108 108),Z2235,Z2235⟩,⟨(R u57 Z2915 57),(R Z7763 u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z764,Z4212,Z764,Z764⟩,⟨(R u86 Z1544 86),Z6084,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2431,Z7209,Z2431,Z2431⟩,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3433,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1022,Z4608,Z1022,Z1022⟩,⟨(R u4 Z1833 4),Z6892,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2663,Z7438,Z2663,Z2663⟩⟩,⟨⟨Z506,Z3661,Z506,Z506⟩,⟨(R u8 Z1221 8),Z5176,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2032,Z6988,Z2032,Z2032⟩,⟨Z2815,(R Z7664 u104 104),Z2815,Z2815⟩⟩,⟨⟨Z687,Z3864,Z687,Z687⟩,⟨(R u91 Z1425 91),Z5782,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2307 101),Z7091,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2945 121),Z7791,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4284,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u91 Z1584 91),(R Z6196 u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u64 Z2451 64),(R Z7252 u98 98),(R u64 Z2451 64),(R u64 Z2451 64)⟩,Z3201⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3508,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u86 (R u85 Z1126 85) 86),Z4668,(R u86 (R u85 Z1126 85) 86),(R u86 (R u85 Z1126 85) 86)⟩,⟨(R u37 Z1880 37),Z6913,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2685,Z7486,Z2685,Z2685⟩⟩,⟨⟨Z560,Z3716,Z560,Z560⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5378,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2150,Z7006,Z2150,Z2150⟩,⟨Z2856,(R Z7691 u98 98),Z2856,Z2856⟩⟩,⟨⟨Z705,Z4072,Z705,Z705⟩,⟨Z1496,Z5850,Z1496,Z1496⟩,⟨Z2354,(R (R Z7129 u98 98) u104 104),Z2354,Z2354⟩,⟨(R u121 Z2977 121),(R Z7818 u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z819,Z4412,Z819,Z819⟩,⟨Z1635,(R Z6454 u98 98),Z1635,Z1635⟩,⟨Z2554,(R Z7297 u98 98),Z2554,Z2554⟩,(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3280 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z909 u22 22),Z4492,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1734,(R (R Z6538 u98 98) u104 104),Z1734,Z1734⟩,⟨Z2598,(R Z7356 u98 98),Z2598,Z2598⟩⟩,⟨⟨(R u8 Z369 8),Z3579,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R Z1170 u21 21),Z5014,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1911 37),Z6943,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u101 Z2740 101),(R Z7541 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z634,Z3783,Z634,Z634⟩,⟨(R u91 Z1379 91),Z5695,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2221 u108 108),Z7032,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u64 Z2877 64),(R (R (R Z7741 u98 98) u104 104) u108 108),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z747,Z4156,Z747,Z747⟩,⟨Z1530,Z6060,Z1530,Z1530⟩,⟨Z2401,(R Z7180 u104 104),Z2401,Z2401⟩,(R Z3100 u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3373,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z977 91),Z4560,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1819,(R Z6620 u104 104),Z1819,Z1819⟩,⟨Z2650,Z7408,Z2650,Z2650⟩⟩,⟨⟨Z480,Z3632,Z480,Z480⟩,⟨Z1194,Z5126,Z1194,Z1194⟩,⟨(R u37 Z1971 37),(R Z6975 u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u86 Z2788 86),(R Z7649 u98 98),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z675,Z3824,Z675,Z675⟩,⟨(R u27 Z1396 27),Z5760,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2239,Z7070,Z2239,Z2239⟩,⟨(R u57 Z2929 57),(R Z7771 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z770,Z4228,Z770,Z770⟩,⟨Z1553,Z6102,Z1553,Z1553⟩,⟨Z2435,(R Z7231 u108 108),Z2435,Z2435⟩,Z3158⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3443,(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨(R Z1036 u68 68),Z4621,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u4 Z1838 4),Z6896,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2667,(R Z7449 u98 98),Z2667,Z2667⟩⟩,⟨⟨Z510,Z3668,Z510,Z510⟩,⟨(R u86 Z1231 86),Z5190,(R u86 Z1231 86),(R u86 Z1231 86)⟩,⟨(R u121 Z2102 121),(R (R Z6993 u98 98) u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2829,(R Z7670 u108 108),Z2829,Z2829⟩⟩,⟨⟨Z691,Z3875,Z691,Z691⟩,⟨(R u91 Z1429 91),Z5787,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2317 101),(R Z7110 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2949 57),(R (R Z7800 u104 104) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u8 Z792 8),Z4299,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u91 Z1591 91),Z6252,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2484 u108 108) u128 128),Z7259,(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3536,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u86 (R u85 Z1130 85) 86),Z4684,(R u86 (R u85 Z1130 85) 86),(R u86 (R u85 Z1130 85) 86)⟩,⟨(R u101 Z1889 101),Z6920,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2689,Z7506,Z2689,Z2689⟩⟩,⟨⟨Z578,Z3724,Z578,Z578⟩,⟨Z1324,Z5404,Z1324,Z1324⟩,⟨(R Z2166 u108 108),(R Z7011 u104 104),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2860,Z7699,Z2860,Z2860⟩⟩,⟨⟨Z709,Z4088,Z709,Z709⟩,⟨Z1504,Z5860,Z1504,Z1504⟩,⟨Z2367,(R Z7137 u104 104),Z2367,Z2367⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z827 u72 72),Z4428,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1646,(R Z6466 u108 108),Z1646,Z1646⟩,⟨Z2562,Z7308,Z2562,Z2562⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u64 Z3284 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z926 86),Z4512,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1771,(R Z6554 u98 98),Z1771,Z1771⟩,⟨Z2621,(R Z7371 u104 104),Z2621,Z2621⟩⟩,⟨⟨(R u8 Z373 8),Z3595,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u85 Z1175 85),Z5022,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1915 37),(R Z6949 u98 98),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2754,(R Z7550 u108 108),Z2754,Z2754⟩⟩,⟨⟨Z644,Z3792,Z644,Z644⟩,⟨(R u91 Z1383 91),Z5734,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2226,Z7042,Z2226,Z2226⟩,⟨Z2892,(R (R Z7745 u98 98) u104 104),Z2892,Z2892⟩⟩,⟨⟨Z752,Z4168,Z752,Z752⟩,⟨Z1536,Z6068,Z1536,Z1536⟩,⟨Z2407,Z7190,Z2407,Z2407⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3380,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z985,Z4576,Z985,Z985⟩,⟨Z1823,Z6702,Z1823,Z1823⟩,⟨Z2655,(R Z7427 u108 108),Z2655,Z2655⟩⟩,⟨⟨Z484,Z3639,Z484,Z484⟩,⟨(R u8 Z1207 8),Z5150,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z1995 101),Z6979,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u86 Z2795 86),Z7654,(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨Z679,Z3839,Z679,Z679⟩,⟨(R u27 Z1400 27),Z5768,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2245,(R Z7074 u104 104),Z2245,Z2245⟩,⟨(R u121 Z2933 121),(R Z7776 u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z775,Z4248,Z775,Z775⟩,⟨(R u27 Z1560 27),Z6122,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2440,(R Z7238 u98 98),Z2440,Z2440⟩,(R u64 Z3172 64)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3460,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1040 u68 68),Z4636,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),Z6901,(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨Z2677,(R Z7462 u104 104),Z2677,Z2677⟩⟩,⟨⟨(R u27 Z522 27),Z3691,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u86 Z1238 86),Z5271,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z2128,(R Z6997 u98 98),Z2128,Z2128⟩,⟨Z2839,Z7676,Z2839,Z2839⟩⟩,⟨⟨Z697,Z3881,Z697,Z697⟩,⟨(R Z1469 u21 21),Z5799,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2341,Z7115,Z2341,Z2341⟩,⟨(R u57 Z2953 57),(R Z7805 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u8 Z797 8),Z4312,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u91 Z1598 91),Z6302,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2497 57),(R Z7269 u104 104),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3209⟩⟩,⟨⟨⟨(R u8 Z357 8),Z3546,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u86 Z1134 86),Z4700,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u101 Z1894 101),(R Z6924 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2693,(R Z7512 u98 98),Z2693,Z2693⟩⟩,⟨⟨Z592,Z3745,Z592,Z592⟩,⟨Z1347,Z5412,Z1347,Z1347⟩,⟨Z2170,(R Z7016 u108 108),Z2170,Z2170⟩,⟨(R u64 Z2864 64),(R (R Z7705 u104 104) u108 108),(R u64 Z2864 64),(R u64 Z2864 64)⟩⟩,⟨⟨Z713,Z4104,Z713,Z713⟩,⟨Z1512,Z6032,Z1512,Z1512⟩,⟨Z2373,(R Z7147 u104 104),Z2373,Z2373⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4444,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1655 u128 128),Z6476,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2567,Z7332,Z2567,Z2567⟩,(R u64 Z3268 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u64 Z3273 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z892,Z4464,Z892,Z892⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6495 u98 98),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2582,Z7338,Z2582,Z2582⟩⟩,⟨⟨(R u8 Z362 8),Z3569,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u86 Z1139 86),Z4720,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R u101 Z1901 101),Z6932,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2699,(R Z7525 u98 98),Z2699,Z2699⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3752,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1356,Z5606,Z1356,Z1356⟩,⟨Z2195,Z7022,Z2195,Z2195⟩,⟨(R u64 Z2870 64),(R Z7710 u104 104),(R u64 Z2870 64),(R u64 Z2870 64)⟩⟩,⟨⟨Z723,Z4124,Z723,Z723⟩,⟨(R Z1522 u22 22),Z6044,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2379,Z7159,Z2379,Z2379⟩,(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3337,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u27 Z945 27),Z4532,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1788,(R Z6572 u104 104),Z1788,Z1788⟩,⟨Z2642,(R Z7378 u108 108),Z2642,Z2642⟩⟩,⟨⟨(R u65 Z443 65),Z3604,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1182,Z5039,Z1182,Z1182⟩,⟨Z1958,Z6955,Z1958,Z1958⟩,⟨Z2774,Z7641,Z2774,Z2774⟩⟩,⟨⟨(R Z668 u69 69),Z3814,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1389 91),Z5747,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2232,Z7057,Z2232,Z2232⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z7755 u98 98),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z758,Z4192,Z758,Z758⟩,⟨(R u86 Z1541 86),(R Z6076 u108 108),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2427,(R Z7205 u98 98),Z2427,Z2427⟩,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3418,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u4 Z1008 4),Z4596,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨Z1829,Z6889,Z1829,Z1829⟩,⟨Z2660,(R Z7434 u98 98),Z2660,Z2660⟩⟩,⟨⟨Z499,Z3647,Z499,Z499⟩,⟨(R u8 Z1218 8),Z5165,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z2000 101),(R Z6985 u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2808,(R Z7661 u104 104),Z2808,Z2808⟩⟩,⟨⟨Z684,Z3861,Z684,Z684⟩,⟨(R u91 Z1422 91),Z5776,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2285 37),Z7083,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2941 121),Z7785,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z780,Z4272,Z780,Z780⟩,⟨(R u27 Z1571 27),Z6148,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u64 Z2447 64),(R (R Z7249 u98 98) u104 104),(R u64 Z2447 64),(R u64 Z2447 64)⟩,Z3192⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z3491,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u86 (R u85 Z1123 85) 86),Z4656,(R u86 (R u85 Z1123 85) 86),(R u86 (R u85 Z1123 85) 86)⟩,⟨(R u37 Z1876 37),(R Z6909 u104 104),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2682,(R Z7469 u108 108),Z2682,Z2682⟩⟩,⟨⟨(R u91 Z554 91),Z3712,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5371,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2139,Z7003,Z2139,Z2139⟩,⟨Z2853,(R Z7688 u98 98),Z2853,Z2853⟩⟩,⟨⟨Z702,Z4056,Z702,Z702⟩,⟨Z1483,Z5847,Z1483,Z1483⟩,⟨Z2350,Z7122,Z2350,Z2350⟩,⟨(R u121 Z2974 121),(R Z7812 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z813,Z4396,Z813,Z813⟩,⟨(R u64 Z1622 64),Z6366,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2541,Z7280,Z2541,Z2541⟩,Z3251⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3277 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z905 u22 22),Z4480,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6512,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2592 u98 98),(R Z7345 u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u8 (R u4 Z366 4) 8),Z3575,(R u8 (R u4 Z366 4) 8),(R u8 (R u4 Z366 4) 8)⟩,⟨Z1148,Z5002,Z1148,Z1148⟩,⟨(R u37 Z1908 37),Z6937,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u37 Z2714 37),Z7537,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z621,Z3775,Z621,Z621⟩,⟨(R u27 Z1374 27),Z5661,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2217 u108 108),Z7028,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u64 Z2874 64),(R Z7735 u98 98),(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨Z733,Z4144,Z733,Z733⟩,⟨Z1527,Z6055,Z1527,Z1527⟩,⟨Z2388,Z7177,Z2388,Z2388⟩,Z3076⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3352,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z970 91),Z4548,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1814,(R Z6610 u104 104),Z1814,Z1814⟩,⟨Z2647,(R Z7401 u98 98),Z2647,Z2647⟩⟩,⟨⟨Z472,Z3616,Z472,Z472⟩,⟨(R u85 Z1188 85),Z5066,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1962 37),(R Z6972 u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2778 u22 22),(R Z7646 u98 98),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z672,Z3820,Z672,Z672⟩,⟨(R u91 Z1393 91),Z5754,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2236,Z7062,Z2236,Z2236⟩,⟨(R u57 Z2916 57),(R Z7766 u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z765,Z4216,Z765,Z765⟩,⟨Z1545,Z6090,Z1545,Z1545⟩,⟨Z2432,Z7213,Z2432,Z2432⟩,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3437,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1028,Z4612,Z1028,Z1028⟩,⟨(R u4 Z1834 4),(R Z6893 u104 104),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2664,Z7441,Z2664,Z2664⟩⟩,⟨⟨Z507,Z3663,Z507,Z507⟩,⟨(R Z1223 u22 22),Z5177,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u57 Z2067 57),Z6989,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2817,(R Z7665 u104 104),Z2817,Z2817⟩⟩,⟨⟨Z688,Z3866,Z688,Z688⟩,⟨(R u91 Z1426 91),Z5783,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2310 101),Z7092,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2946,(R (R Z7797 u104 104) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u8 Z786 8),Z4288,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u91 Z1585 91),(R Z6202 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u64 Z2452 64),(R Z7253 u98 98),(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3202⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3509,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u86 (R u85 Z1127 85) 86),Z4672,(R u86 (R u85 Z1127 85) 86),(R u86 (R u85 Z1127 85) 86)⟩,⟨(R u37 Z1881 37),Z6914,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2686,(R Z7502 u98 98),Z2686,Z2686⟩⟩,⟨⟨Z565,Z3718,Z565,Z565⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5379,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2162,Z7007,Z2162,Z2162⟩,⟨Z2857,(R Z7693 u98 98),Z2857,Z2857⟩⟩,⟨⟨Z706,Z4076,Z706,Z706⟩,⟨Z1500,Z5853,Z1500,Z1500⟩,⟨Z2355,(R Z7131 u98 98),Z2355,Z2355⟩,⟨(R u121 Z2978 121),Z7835,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z822,Z4416,Z822,Z822⟩,⟨Z1640,(R Z6456 u98 98),Z1640,Z1640⟩,⟨Z2557,(R Z7299 u104 104),Z2557,Z2557⟩,(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3281 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z914 86),Z4500,(R u86 Z914 86),(R u86 Z914 86)⟩,⟨Z1735,(R (R Z6540 u98 98) u104 104),Z1735,Z1735⟩,⟨Z2600,(R Z7358 u98 98),Z2600,Z2600⟩⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z3589,(R u8 (R u4 Z370 4) 8),(R u8 (R u4 Z370 4) 8)⟩,⟨(R Z1172 u21 21),Z5017,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u37 Z1912 37),Z6944,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7542 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z640,Z3784,Z640,Z640⟩,⟨(R u91 Z1380 91),Z5704,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2222,Z7034,Z2222,Z2222⟩,⟨Z2878,(R (R Z7742 u98 98) u104 104),Z2878,Z2878⟩⟩,⟨⟨Z748,Z4160,Z748,Z748⟩,⟨Z1533,(R Z6062 u98 98),Z1533,Z1533⟩,⟨Z2403,(R Z7181 u108 108),Z2403,Z2403⟩,(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3375,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z979 91),Z4564,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1820,(R Z6622 u104 104),Z1820,Z1820⟩,⟨Z2651,(R Z7424 u98 98),Z2651,Z2651⟩⟩,⟨⟨Z481,Z3633,Z481,Z481⟩,⟨Z1199,Z5127,Z1199,Z1199⟩,⟨(R u37 Z1972 37),Z6976,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2790,(R Z7650 u98 98),Z2790,Z2790⟩⟩,⟨⟨Z676,Z3830,Z676,Z676⟩,⟨(R u27 Z1397 27),Z5761,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2241,Z7071,Z2241,Z2241⟩,⟨(R u121 Z2930 121),(R Z7772 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z772,Z4232,Z772,Z772⟩,⟨(R u27 Z1554 27),Z6110,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2436,Z7232,Z2436,Z2436⟩,(R u64 Z3160 64)⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3445,(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨Z1037,Z4624,Z1037,Z1037⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6897,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2673,(R Z7450 u98 98),Z2673,Z2673⟩⟩,⟨⟨Z511,Z3670,Z511,Z511⟩,⟨Z1232,Z5191,Z1232,Z1232⟩,⟨(R u121 Z2106 121),(R (R Z6994 u98 98) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2830,(R Z7671 u108 108),Z2830,Z2830⟩⟩,⟨⟨Z692,Z3876,Z692,Z692⟩,⟨(R u91 Z1430 91),Z5788,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2320 101),(R Z7111 u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2950 57),(R (R Z7801 u104 104) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u8 Z794 8),Z4300,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u91 Z1592 91),(R Z6254 u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R (R Z2486 u104 104) u108 108) u128 128),(R (R Z7265 u104 104) u108 108),(R (R (R Z2486 u104 104) u108 108) u128 128),(R (R (R Z2486 u104 104) u108 108) u128 128)⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u8 (R u4 Z354 4) 8),Z3539,(R u8 (R u4 Z354 4) 8),(R u8 (R u4 Z354 4) 8)⟩,⟨(R u86 (R u85 Z1131 85) 86),Z4688,(R u86 (R u85 Z1131 85) 86),(R u86 (R u85 Z1131 85) 86)⟩,⟨(R u101 Z1890 101),Z6921,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2690,Z7507,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z580 4),Z3726,(R u4 Z580 4),(R u4 Z580 4)⟩,⟨Z1329,Z5405,Z1329,Z1329⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z7012 u104 104),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u64 Z2861 64),Z7701,(R u64 Z2861 64),(R u64 Z2861 64)⟩⟩,⟨⟨Z710,Z4092,Z710,Z710⟩,⟨Z1506,Z5863,Z1506,Z1506⟩,⟨Z2368,(R Z7138 u108 108),Z2368,Z2368⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z829 u72 72),Z4432,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1649,(R Z6468 u108 108),Z1649,Z1649⟩,⟨Z2563,(R Z7310 u98 98),Z2563,Z2563⟩,(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u64 Z3288 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z927 86),Z4516,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1773,(R Z6556 u98 98),Z1773,Z1773⟩,⟨Z2623,(R Z7372 u104 104),Z2623,Z2623⟩⟩,⟨⟨Z406,Z3596,Z406,Z406⟩,⟨(R u85 Z1177 85),Z5026,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1939 101),(R Z6951 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2755,(R Z7633 u98 98),Z2755,Z2755⟩⟩,⟨⟨Z647,Z3799,Z647,Z647⟩,⟨(R u91 Z1384 91),Z5735,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2227,(R Z7043 u98 98),Z2227,Z2227⟩,⟨Z2898,(R (R Z7746 u98 98) u104 104),Z2898,Z2898⟩⟩,⟨⟨Z753,Z4176,Z753,Z753⟩,⟨(R u86 Z1537 86),(R Z6069 u104 104),(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2414,Z7191,Z2414,Z2414⟩,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z88,Z3412,Z88,Z88⟩,⟨Z989,Z4580,Z989,Z989⟩,⟨Z1824,Z6884,Z1824,Z1824⟩,⟨Z2656,Z7428,Z2656,Z2656⟩⟩,⟨⟨Z485,Z3641,Z485,Z485⟩,⟨Z1208,Z5153,Z1208,Z1208⟩,⟨(R u101 Z1996 101),Z6980,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u86 Z2797 86),Z7655,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z680,Z3841,Z680,Z680⟩,⟨(R u27 Z1401 27),Z5772,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2276,(R Z7075 u108 108),Z2276,Z2276⟩,⟨(R u121 Z2934 121),(R Z7778 u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z776,Z4252,Z776,Z776⟩,⟨(R u27 Z1564 27),Z6126,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u64 Z2441 64),(R Z7240 u104 104),(R u64 Z2441 64),(R u64 Z2441 64)⟩,(R u64 Z3173 64)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3462,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1041 u68 68),Z4640,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z6902,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2678,(R Z7463 u104 104),Z2678,Z2678⟩⟩,⟨⟨(R u27 Z531 27),Z3692,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u86 Z1240 86),Z5273,(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨Z2130,(R Z6998 u98 98),Z2130,Z2130⟩,⟨Z2841,Z7679,Z2841,Z2841⟩⟩,⟨⟨Z698,Z3888,Z698,Z698⟩,⟨Z1470,Z5818,Z1470,Z1470⟩,⟨Z2342,Z7116,Z2342,Z2342⟩,⟨(R u57 Z2954 57),(R Z7806 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z806,Z4380,Z806,Z806⟩,⟨Z1606,Z6304,Z1606,Z1606⟩,⟨(R u121 Z2516 121),(R Z7270 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R Z3210 u128 128)⟩⟩,⟨⟨⟨(R u8 (R u4 Z358 4) 8),Z3563,(R u8 (R u4 Z358 4) 8),(R u8 (R u4 Z358 4) 8)⟩,⟨(R u86 Z1135 86),Z4704,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u101 Z1895 101),(R Z6925 u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2694,(R Z7514 u104 104),Z2694,Z2694⟩⟩,⟨⟨Z603,Z3746,Z603,Z603⟩,⟨Z1352,Z5529,Z1352,Z1352⟩,⟨Z2175,(R Z7017 u108 108),Z2175,Z2175⟩,⟨Z2865,(R Z7706 u104 104),Z2865,Z2865⟩⟩,⟨⟨Z715,Z4108,Z715,Z715⟩,⟨Z1513,Z6034,Z1513,Z1513⟩,⟨Z2374,(R Z7148 u104 104),Z2374,Z2374⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u65 Z866 65),Z4448,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1656 u128 128),Z6486,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2568,(R Z7333 u98 98),Z2568,Z2568⟩,(R u64 Z3269 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31716 ok31716)

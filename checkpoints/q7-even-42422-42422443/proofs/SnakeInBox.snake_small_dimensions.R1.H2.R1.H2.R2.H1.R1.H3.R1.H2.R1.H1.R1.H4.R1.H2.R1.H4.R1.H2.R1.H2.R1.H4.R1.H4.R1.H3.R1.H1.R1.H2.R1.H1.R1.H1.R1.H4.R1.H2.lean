import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s38501 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249067201) (lf 8707836068278599090208) (lf 57349)) (node (lf 11476967587) (lf 1116999920575774750) (lf 11476967587) (lf 11476967587)) (node (lf 1135012671697354924) (lf 8486403077401597247512) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 128108474425509) (lf 792718200033984524) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 110512261243017) (lf 3260715) (lf 9445705836725881471018) (lf 110512261243017)) (node (lf 128104984289417) (lf 963869285632622644) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259986953) (lf 8412616113201252728878) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150634525732254580904) (lf 1044956066809085964) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14429642887) (lf 3457381) (lf 9445777909713082318918) (lf 14429642887)) (node (lf 131403384971431) (lf 1144031962425442390) (lf 131403384971431) (lf 131403384971431)) (node (lf 52232641470535) (lf 806237802793877540) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007733) (lf 8707556838504631844884) (lf 1007733) (lf 1007733))) (node (node (lf 121506840682651) (lf 15436636262) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564839) (lf 138549740404776) (lf 1564839) (lf 1564839)) (node (lf 16980353243) (lf 1062924286097981448) (lf 16980353243) (lf 16980353243)) (node (lf 136905641107641) (lf 7305676349792728727578) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1335435) (lf 3383707) (lf 7305703376888051138596) (lf 1335435)) (node (lf 99517413531813) (lf 963862688562855976) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575599) (lf 7822194193255813709854) (lf 12953575599) (lf 12953575599)) (node (lf 108203214782563847118798886) (lf 972865486348091404) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1215997190170861574) (lf 3522869) (lf 8191291214212866113584) (lf 1215997190170861574)) (node (lf 129205167038635) (lf 1116994971498381370) (lf 129205167038635) (lf 129205167038635)) (node (lf 972891882211819656) (lf 12013600776) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16980484331) (lf 84671925010446) (lf 16980484331) (lf 16980484331))) (node (node (lf 119307280507017) (lf 3252619) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737416605737) (lf 1144052853146370172) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076770979996205891734) (lf 1112497971423395888) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023603) (lf 93468420816916) (lf 2023603) (lf 2023603))) (node (node (lf 52228882915343) (lf 900803497686532120) (lf 52228882915343) (lf 52228882915343)) (node (lf 8120639529) (lf 109962840309806) (lf 8120639529) (lf 8120639529)) (node (lf 17114587351) (lf 87970057289736) (lf 17114587351) (lf 17114587351)) (node (lf 17114816731) (lf 129752707727386) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 90169886703749) (lf 3326223) (lf 8707800041680603316260) (lf 90169886703749)) (node (lf 6912598055) (lf 878307491996762156) (lf 6912598055) (lf 6912598055)) (node (lf 11806492703664302850080) (lf 9150485872852442087464) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 1908841) (lf 1153014971685486604) (lf 1908841) (lf 1908841))) (node (node (lf 29139004497941) (lf 3522881) (lf 130855172161606) (lf 29139004497941)) (node (lf 59926672416805) (lf 1135014321366990912) (lf 59926672416805) (lf 59926672416805)) (node (lf 892941) (lf 135802974158860) (lf 892941) (lf 892941)) (node (lf 16040911023) (lf 7969786151448175050766) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269787) (lf 3383707) (lf 1269787) (lf 1269787)) (node (lf 483379) (lf 92369446043676) (lf 483379) (lf 483379)) (node (lf 119311441764553) (lf 16577708126) (lf 119311441764553) (lf 119311441764553)) (node (lf 7852564565) (lf 122055723565076) (lf 7852564565) (lf 7852564565))) (node (node (lf 122606218043535) (lf 878294296783290396) (lf 122606218043535) (lf 122606218043535)) (node (lf 11585104749883086422042) (lf 139650460008506) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17248805025) (lf 108860778528776) (lf 17248805025) (lf 17248805025)) (node (lf 16980599005) (lf 8560027928508030550048) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 13355901063) (lf 3359007) (lf 118758665027626) (lf 13355901063)) (node (lf 57727112224777) (lf 878307492130979886) (lf 57727112224777) (lf 57727112224777)) (node (lf 1468220762355195910) (lf 7896107278036934131756) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 136904835916005) (lf 15972810764) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7822230220957885309074) (lf 3359063) (lf 127558113624156) (lf 7822230220957885309074)) (node (lf 26941189349391) (lf 963886877818667092) (lf 26941189349391) (lf 26941189349391)) (node (lf 102762974726248130400632852) (lf 1112477078823108628) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248919785) (lf 8117504219226196017166) (lf 17248919785) (lf 17248919785))) (node (node (lf 1286173) (lf 13087653934) (lf 1286173) (lf 1286173)) (node (lf 16443154581) (lf 95668115193886) (lf 16443154581) (lf 16443154581)) (node (lf 16711884953) (lf 1153057309057876060) (lf 16711884953) (lf 16711884953)) (node (lf 974951) (lf 9445777882225291624468) (lf 974951) (lf 974951))) (node (node (lf 1297071879269629976) (lf 1134992877333479452) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 12550840477) (lf 138552693194836) (lf 12550840477) (lf 12550840477)) (node (lf 6913040483) (lf 9529573388) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099734106302) (lf 114359947362336) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 286727) (lf 17249050817) (lf 8707854082677108604960) (lf 286727)) (node (lf 15235113123) (lf 878296496611885096) (lf 15235113123) (lf 15235113123)) (node (lf 1135012671294636188) (lf 9297915703657241051164) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 134705812644005) (lf 972862187813158924) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7379454317793297612932) (lf 3457327) (lf 114361021104176) (lf 7379454317793297612932)) (node (lf 8560081976655523119240) (lf 1035926879670681652) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57730333745161) (lf 9371900848231422787630) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726059) (lf 1062971565098647564) (lf 15906726059) (lf 15906726059))) (node (node (lf 48930482233365) (lf 3457383) (lf 8707836094666878156880) (lf 48930482233365)) (node (lf 131403384938639) (lf 1135032463510175844) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215052822) (lf 1112510065246175268) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1007699) (lf 87970862596116) (lf 1007699) (lf 1007699))) (node (node (lf 10805813397) (lf 16913031292) (lf 10805813397) (lf 10805813397)) (node (lf 2023591) (lf 102266124582956) (lf 2023591) (lf 2023591)) (node (lf 14832803997) (lf 78074452492296) (lf 14832803997) (lf 14832803997)) (node (lf 9445854497302812229816) (lf 7674638252865355120666) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1597603) (lf 3326217) (lf 8191147092427720228900) (lf 1597603)) (node (lf 125906229502117) (lf 1035920282600914984) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325087) (lf 7822194198753371848744) (lf 12819325087) (lf 12819325087)) (node (lf 128108608643271) (lf 1153009474127265804) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 95668115988618) (lf 3473719) (lf 8707836077074692112432) (lf 95668115988618)) (node (lf 8633859947400709554314) (lf 900827140743299136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874766045320) (lf 98415820259340) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16980484269) (lf 87970459942926) (lf 16980484269) (lf 16980484269))) (node (node (lf 101715094446217) (lf 3449251) (lf 101715094446217) (lf 101715094446217)) (node (lf 1369129474381430824) (lf 92369177608216) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 48934106603593) (lf 1062947930162167856) (lf 48934106603593) (lf 48934106603593)) (node (lf 1859795) (lf 96766955749396) (lf 1859795) (lf 1859795))) (node (node (lf 88521357615247) (lf 1026904287253135384) (lf 88521357615247) (lf 88521357615247)) (node (lf 12416622745) (lf 136351119769646) (lf 12416622745) (lf 12416622745)) (node (lf 140202699612319) (lf 90169080578056) (lf 140202699612319) (lf 140202699612319)) (node (lf 9372081034554964132026) (lf 8560226083593100328986) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 4764803079) (lf 3277077) (lf 9445705833427346587684) (lf 4764803079)) (node (lf 15503532199) (lf 1026927928967725100) (lf 15503532199) (lf 15503532199)) (node (lf 12953526433) (lf 9150611973642008690728) (lf 12953526433) (lf 12953526433)) (node (lf 66527500755017) (lf 972874282441244684) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 83417800140907063963435012) (lf 3260743) (lf 122059750096976) (lf 83417800140907063963435012)) (node (lf 97318390292645) (lf 954873085252239432) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 135805256138764) (lf 1728595) (lf 1728595)) (node (lf 140203773452463) (lf 8781442890692871716878) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1270046982634954770) (lf 3342721) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1466515) (lf 102265050841116) (lf 1466515) (lf 1466515)) (node (lf 14564384921) (lf 16577822828) (lf 14564384921) (lf 14564384921)) (node (lf 16712114405) (lf 140747421515796) (lf 16712114405) (lf 16712114405))) (node (node (lf 8191210140627843104918) (lf 878297595318222876) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16845889723) (lf 138551351017536) (lf 16845889723) (lf 16845889723)) (node (lf 17248788689) (lf 122054918258696) (lf 17248788689) (lf 17248788689)) (node (lf 139104664527069) (lf 7305676353091263610912) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 40134926082057) (lf 3277089) (lf 129753781469226) (lf 40134926082057)) (node (lf 89464347826474012186542088) (lf 1035923581135798318) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 127008023044231) (lf 9371846803936382615596) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257865) (lf 1044943972181000204) (lf 15638257865) (lf 15638257865))) (node (node (lf 1237015) (lf 3178841) (lf 127558247841886) (lf 1237015)) (node (lf 61026049810447) (lf 1035944471856726100) (lf 61026049810447) (lf 61026049810447)) (node (lf 134705007239381) (lf 1112518860265586708) (lf 134705007239381) (lf 134705007239381)) (node (lf 17248919729) (lf 9445705821332718682126) (lf 17248919729) (lf 17248919729))) (node (node (lf 15944730714125) (lf 13087752250) (lf 15944730714125) (lf 15944730714125)) (node (lf 466967) (lf 138549069316126) (lf 466967) (lf 466967)) (node (lf 14832853203) (lf 1112519965682810988) (lf 14832853203) (lf 14832853203)) (node (lf 2023655) (lf 87971265249306) (lf 2023655) (lf 2023655))) (node (node (lf 10805829789) (lf 774706006654812190) (lf 10805829789) (lf 10805829789)) (node (lf 16980074653) (lf 136353804124246) (lf 16980074653) (lf 16980074653)) (node (lf 15772475619) (lf 693635708220506124) (lf 15772475619) (lf 15772475619)) (node (lf 2105473) (lf 127554087092256) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1204357) (lf 2105537) (lf 9445804910420125663264) (lf 1204357)) (node (lf 55528357437477) (lf 878300894658461736) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592287) (lf 8412616103305648078876) (lf 4362592287) (lf 4362592287)) (node (lf 1062977070778040484) (lf 1062934181702746124) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1269899) (lf 3260721) (lf 127555160834096) (lf 1269899)) (node (lf 1400875) (lf 1144021519816441908) (lf 1400875) (lf 1400875)) (node (lf 128107668906183) (lf 9298113886230101524552) (lf 128107668906183) (lf 128107668906183)) (node (lf 15772442795) (lf 1153051255569743884) (lf 15772442795) (lf 15772442795))) (node (node (lf 84628054252200188107210772) (lf 3211631) (lf 8781650099156684619868) (lf 84628054252200188107210772)) (node (lf 8781442908838841073806) (lf 1135033559263707238) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122610110881943) (lf 936847140192911402) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023669) (lf 8191075026037589147668) (lf 2023669) (lf 2023669))) (node (node (lf 990879889489084564) (lf 711652313336627224) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362543157) (lf 117659287601196) (lf 4362543157) (lf 4362543157)) (node (lf 69825364418591) (lf 81372987424776) (lf 69825364418591) (lf 69825364418591)) (node (lf 8523849851) (lf 8560081968405024210970) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1409359877) (lf 3260685) (lf 118758262374436) (lf 1409359877)) (node (lf 8412526040113757855906) (lf 1135014319756378152) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325151) (lf 9150359772062875484200) (lf 17114325151) (lf 17114325151)) (node (lf 128108608413863) (lf 990882084149297164) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10134659219) (lf 3440955) (lf 8707908134668730171440) (lf 10134659219)) (node (lf 1417261) (lf 963877535526600768) (lf 1417261) (lf 1417261)) (node (lf 1794187) (lf 135800423710732) (lf 1794187) (lf 1794187)) (node (lf 201219084509286) (lf 7969732108252646506510) (lf 201219084509286) (lf 201219084509286))) (node (node (lf 119307817394313) (lf 3187075) (lf 119307817394313) (lf 119307817394313)) (node (lf 11879702697) (lf 102264782405656) (lf 11879702697) (lf 11879702697)) (node (lf 48934106505241) (lf 13960110160) (lf 48934106505241) (lf 48934106505241)) (node (lf 2007157) (lf 8117360107336654782484) (lf 2007157) (lf 2007157))) (node (node (lf 122606352326807) (lf 1116999920173121560) (lf 122606352326807) (lf 122606352326807)) (node (lf 16711688377) (lf 126455917625396) (lf 16711688377) (lf 16711688377)) (node (lf 14967087313) (lf 6494019600652427411464) (lf 14967087313) (lf 14967087313)) (node (lf 70926889492573) (lf 8560280126788628873242) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 4765048839) (lf 3490073) (lf 96768432144426) (lf 4765048839)) (node (lf 15503581351) (lf 1116999921515298860) (lf 15503581351) (lf 15503581351)) (node (lf 106115288670369) (lf 8486285994806401679404) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500738601) (lf 1062946276330831884) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 117110136283283) (lf 3211601) (lf 140751448047696) (lf 117110136283283)) (node (lf 130303739125925) (lf 1026930679290298440) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916691) (lf 720654009127665678) (lf 14295916691) (lf 14295916691)) (node (lf 16040960209) (lf 120955809267726) (lf 16040960209) (lf 16040960209))) (node (node (lf 120407194837147) (lf 13087506460) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363716797751741530132) (lf 117658213859356) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14564368585) (lf 17181892736) (lf 14564368585) (lf 14564368585)) (node (lf 16980549845) (lf 9445669795834234535956) (lf 16980549845) (lf 16980549845))) (node (node (lf 1318945) (lf 900805696709787676) (lf 1318945) (lf 1318945)) (node (lf 105015911211163) (lf 125357748158536) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564335777) (lf 140746616209416) (lf 14564335777) (lf 14564335777)) (node (lf 9445872513900345131228) (lf 8191120068630932701216) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 79791760605869319544422404) (lf 3227941) (lf 8560181056392919564330) (lf 79791760605869319544422404)) (node (lf 128104447402121) (lf 1135014320159031342) (lf 128104447402121) (lf 128104447402121)) (node (lf 8486466154191170060422) (lf 9150548925446248644652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241481) (lf 1153035862406725644) (lf 15638241481) (lf 15638241481))) (node (node (lf 10268893331) (lf 3244383) (lf 129757942218856) (lf 10268893331)) (node (lf 97318524510375) (lf 1144030866671910996) (lf 97318524510375) (lf 97318524510375)) (node (lf 1098999269854716114) (lf 765699901006102560) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 15638077617) (lf 5903651739295679725588) (lf 15638077617) (lf 15638077617))) (node (node (lf 51129505521685) (lf 13423370312) (lf 51129505521685) (lf 51129505521685)) (node (lf 1515699) (lf 102265856147496) (lf 1515699) (lf 1515699)) (node (lf 16846151899) (lf 738665108095467528) (lf 16846151899) (lf 16846151899)) (node (lf 70926621024313) (lf 8707583863400931000346) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 106113677893785) (lf 864777999202385950) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953428125) (lf 138553766936676) (lf 12953428125) (lf 12953428125)) (node (lf 1876069) (lf 936830091722391564) (lf 1876069) (lf 1876069)) (node (lf 70926889590849) (lf 7674737335355692335136) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 7969759141945038684196) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 900812293779554344) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341883) (lf 9372062967922403770396) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 765699900402040844) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3391797) (lf 7969885249331675054128) (lf 1171471)) (node (lf 1342104577746755618) (lf 963872584167505978) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 119311039013001) (lf 9150611991234194735176) (lf 119311039013001) (lf 119311039013001)) (node (lf 8389501029) (lf 81373390077966) (lf 8389501029) (lf 8389501029))) (node (node (lf 88520954929301) (lf 3309935) (lf 88520954929301) (lf 88520954929301)) (node (lf 1450033) (lf 1135043454868357240) (lf 1450033) (lf 1450033)) (node (lf 118211661586583) (lf 1071955129014272042) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007219) (lf 6493992585651732906004) (lf 2007219) (lf 2007219))) (node (node (lf 18144022421519) (lf 810731505138958360) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362543145) (lf 138550008840236) (lf 4362543145) (lf 4362543145)) (node (lf 1576329145188270110) (lf 8707529810309797806088) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 16980599019) (lf 118757591285786) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 2483200005) (lf 3211535) (lf 129753378816036) (lf 2483200005)) (node (lf 8412526040113757855876) (lf 878297596391964716) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 70922862469153) (lf 9371729708147047514152) (lf 70922862469153) (lf 70922862469153)) (node (lf 9076870068535266394278) (lf 11408850956) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14161207443) (lf 3350935) (lf 120959567364166) (lf 14161207443)) (node (lf 24741897609229) (lf 1035935129564659776) (lf 24741897609229) (lf 24741897609229)) (node (lf 893009) (lf 417804) (lf 893009) (lf 893009)) (node (lf 16040943847) (lf 7969759129850410778638) (lf 16040943847) (lf 16040943847))) (node (node (lf 7969822190145161576596) (lf 3416479) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12953460905) (lf 136349643374616) (lf 12953460905) (lf 12953460905)) (node (lf 66526426767385) (lf 16577658968) (lf 66526426767385) (lf 66526426767385)) (node (lf 8121131061) (lf 108861583835156) (lf 8121131061) (lf 8121131061))) (node (node (lf 87421577519247) (lf 1144021517937393688) (lf 87421577519247) (lf 87421577519247)) (node (lf 9150449853405299277976) (lf 116560715481146) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 17248805081) (lf 96766150443016) (lf 17248805081) (lf 17248805081)) (node (lf 14020088513050675347548) (lf 90170691190816) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13355786375) (lf 3277083) (lf 8560081977201117233194) (lf 13355786375)) (node (lf 57727112241161) (lf 810743599766863918) (lf 57727112241161) (lf 57727112241161)) (node (lf 1859779) (lf 9150449846254446313516) (lf 1859779) (lf 1859779)) (node (lf 13282128667113555558440) (lf 14764703756) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117110136316053) (lf 3342673) (lf 129756868477016) (lf 117110136316053)) (node (lf 15906250925) (lf 1117002671837872200) (lf 15906250925) (lf 15906250925)) (node (lf 8043744303020015894674) (lf 1062947927880466446) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040927409) (lf 130851414065166) (lf 16040927409) (lf 16040927409))) (node (node (lf 8043492070650799079562) (lf 13087604776) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 101716973625493) (lf 138548935098396) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307448473) (lf 1112516665268830288) (lf 119311307448473) (lf 119311307448473)) (node (lf 16443416757) (lf 9445705824631253565460) (lf 16443416757) (lf 16443416757))) (node (node (lf 35736342732825) (lf 1026906486276390940) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953542829) (lf 139651399532616) (lf 12953542829) (lf 12953542829)) (node (lf 1153043565163249824) (lf 8560262102494514708488) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 115457138711704186634616894) (lf 7969786161343779700768) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 110511187370119) (lf 3506473) (lf 8707800044979138199594) (lf 110511187370119)) (node (lf 101716168319113) (lf 878307492533633076) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874311) (lf 9150620983040286703660) (lf 57729796874311) (lf 57729796874311)) (node (lf 16712016073) (lf 1062968266563715084) (lf 16712016073) (lf 16712016073))) (node (node (lf 10671546515) (lf 3342687) (lf 140753327095916) (lf 10671546515)) (node (lf 97318524477583) (lf 1035945575126450262) (lf 97318524477583) (lf 97318524477583)) (node (lf 1098999269653364884) (lf 12013797408) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1071986469257216176) (lf 7674539170375017906196) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 10478164982626875818004) (lf 14362894422) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 2023609) (lf 117659019165736) (lf 2023609) (lf 2023609)) (node (lf 9224371956933029675162) (lf 972852292208394248) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643491687329514818043960) (lf 8117306067439661121562) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 864779649745649816) (lf 963857191004717086) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 16980025517) (lf 139654620758136) (lf 16980025517) (lf 16980025517)) (node (lf 13134568226422340206628) (lf 1153002877057400844) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 17249067261) (lf 8781587015776552484896) (lf 17249067261) (lf 17249067261)))))) (node (node (node (node (node (lf 155653) (lf 17249050873) (lf 8781623044573571514400) (lf 155653)) (node (lf 15235063971) (lf 1134993976845107230) (lf 15235063971) (lf 15235063971)) (node (lf 1135012671697354908) (lf 9372062965723380514840) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 130307497681061) (lf 10334978060) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 756688309476966532) (lf 3309867) (lf 8560280135584721895466) (lf 756688309476966532)) (node (lf 128105521160329) (lf 963877534721294388) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333810761) (lf 8486403089496225153070) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040960235) (lf 1062970465587003404) (lf 16040960235) (lf 16040960235))) (node (node (lf 7895918115861830975622) (lf 3539301) (lf 9445795924111591833670) (lf 7895918115861830975622)) (node (lf 105015105904783) (lf 1035953267949748324) (lf 105015105904783) (lf 105015105904783)) (node (lf 103367511432038939215151174) (lf 806241101328810020) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958563) (lf 9445426601454356086804) (lf 958563) (lf 958563))) (node (node (lf 10537361557) (lf 16644137080) (lf 10537361557) (lf 10537361557)) (node (lf 1564823) (lf 139649252048936) (lf 1564823) (lf 1564823)) (node (lf 14832853149) (lf 1152996279987568648) (lf 14832853149) (lf 14832853149)) (node (lf 136904835801273) (lf 7674611231267590848538) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1597579) (lf 3178761) (lf 7674638258362913259556) (lf 1597579)) (node (lf 125905692598437) (lf 963877533915988008) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575583) (lf 9150359766565317345310) (lf 12953575583) (lf 12953575583)) (node (lf 108203214755541699262988326) (lf 990879885126008844) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 96217938911367) (lf 3359031) (lf 8560226095687728234544) (lf 96217938911367)) (node (lf 129205167055019) (lf 1116999922454822970) (lf 129205167055019) (lf 129205167055019)) (node (lf 1044949476249747592) (lf 16577003528) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726061) (lf 7969687072256372719630) (lf 15906726061) (lf 15906726061))) (node (node (lf 88520954912905) (lf 3375481) (lf 88520954912905) (lf 88520954912905)) (node (lf 11215908654132681343016) (lf 1144052856904466556) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 9076798002144061472918) (lf 1112507867028193328) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056419) (lf 7305676346494193844244) (lf 2056419) (lf 2056419))) (node (node (lf 86441664369572614550798358) (lf 900827138058944536) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8120639513) (lf 116559910174766) (lf 8120639513) (lf 8120639513)) (node (lf 14967038111) (lf 7674566185375712411656) (lf 14967038111) (lf 14967038111)) (node (lf 17114816699) (lf 130852219371546) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1105927) (lf 3178773) (lf 8117540260117842952228) (lf 1105927)) (node (lf 11342766243) (lf 900827139401121836) (lf 11342766243) (lf 11342766243)) (node (lf 12953575601) (lf 9298059825442386935848) (lf 12953575601) (lf 12953575601)) (node (lf 66527500755045) (lf 11811553292) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46731190542357) (lf 3547567) (lf 140750776959046) (lf 46731190542357)) (node (lf 59926672416781) (lf 1144019867797536832) (lf 59926672416781) (lf 59926672416781)) (node (lf 1712209) (lf 114361222430732) (lf 1712209) (lf 1712209)) (node (lf 17114718383) (lf 8117360104038119899150) (lf 17114718383) (lf 17114718383))) (node (node (lf 32437673631771) (lf 3408255) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482931) (lf 94568469331996) (lf 1482931) (lf 1482931)) (node (lf 119311441764505) (lf 15570722920) (lf 119311441764505) (lf 119311441764505)) (node (lf 7852564533) (lf 127553281785876) (lf 7852564533) (lf 7852564533))) (node (node (lf 122608365592719) (lf 774704907143184412) (lf 122608365592719) (lf 122608365592719)) (node (lf 94905178124557991190806554) (lf 109964048269376) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14832836817) (lf 114358336749576) (lf 14832836817) (lf 14832836817)) (node (lf 141304224653533) (lf 8707601881097975398432) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13356032135) (lf 3440927) (lf 120957688315946) (lf 13356032135)) (node (lf 57727649128457) (lf 900815592314437678) (lf 57727649128457) (lf 57727649128457)) (node (lf 1468229558448218118) (lf 8412616112101741101100) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 128108608659657) (lf 17180917772) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7822230218758660702340) (lf 3408215) (lf 129757136912476) (lf 7822230218758660702340)) (node (lf 61026184060971) (lf 963886881576763476) (lf 61026184060971) (lf 61026184060971)) (node (lf 12544308436063486623764) (lf 1112482576381329428) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 15906709713) (lf 8191327224318187470862) (lf 15906709713) (lf 15906709713))) (node (node (lf 18143888236565) (lf 12080734260) (lf 18143888236565) (lf 18143888236565)) (node (lf 134702322458773) (lf 109961766567966) (lf 134702322458773) (lf 134702322458773)) (node (lf 136903761928345) (lf 1153057309192093790) (lf 136903761928345) (lf 136903761928345)) (node (lf 974935) (lf 6051252716781923729434) (lf 974935) (lf 974935))) (node (node (lf 1297071879269613592) (lf 1144000076588236828) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 16980074677) (lf 139652204838996) (lf 16980074677) (lf 16980074677)) (node (lf 15504023779) (lf 972855590743293964) (lf 15504023779) (lf 15504023779)) (node (lf 9445881521099733975230) (lf 118757993938976) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 286739) (lf 2105593) (lf 9445723845626832846880) (lf 286739)) (node (lf 8338730055520019054755) (lf 783718703467708456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1564735) (lf 6420241642551826022428) (lf 1564735) (lf 1564735)) (node (lf 134706081079461) (lf 990876586591076364) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 900812294652502150) (lf 3178801) (lf 118759067680816) (lf 900812294652502150)) (node (lf 8560118005452542083208) (lf 1116999922052169780) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119311039013063) (lf 8486529190285791756334) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040943843) (lf 1153043558988234764) (lf 16040943843) (lf 16040943843))) (node (node (lf 48929945329673) (lf 3228009) (lf 8560289163674697580624) (lf 48929945329673)) (node (lf 131404458745999) (lf 1144039659006836836) (lf 131404458745999) (lf 131404458745999)) (node (lf 122610110882003) (lf 1062947929356861476) (lf 122610110882003) (lf 122610110882003)) (node (lf 811091) (lf 7674566191972782178324) (lf 811091) (lf 811091))) (node (node (lf 121506840682645) (lf 17046790270) (lf 121506840682645) (lf 121506840682645)) (node (lf 2023575) (lf 105564659515436) (lf 2023575) (lf 2023575)) (node (lf 16980353181) (lf 5682263782215928414216) (lf 16980353181) (lf 16980353181)) (node (lf 9187586568371679461560) (lf 7969786158045244817434) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 7158066364012550996100) (lf 3178765) (lf 8707655926492527198244) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 1035935127954047016) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114325179) (lf 7895981175048344272936) (lf 17114325179) (lf 17114325179)) (node (lf 128108608643239) (lf 792723697592205324) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 783713206178758790) (lf 3506487) (lf 8781623053369664536624) (lf 783713206178758790)) (node (lf 8633913991695816810634) (lf 954868683447631936) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1794243) (lf 135799618306060) (lf 1794243) (lf 1794243)) (node (lf 1135037413930598572) (lf 7969714093854136991758) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 119307280490633) (lf 3473785) (lf 119307280490633) (lf 119307280490633)) (node (lf 1369129474381414440) (lf 94568200896536) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 66526426882133) (lf 13289021510) (lf 66526426882133) (lf 66526426882133)) (node (lf 1859763) (lf 7305703368091958116372) (lf 1859763) (lf 1859763))) (node (node (lf 105014166282395) (lf 1026927927625547800) (lf 105014166282395) (lf 105014166282395)) (node (lf 16711622837) (lf 138550143057966) (lf 16711622837) (lf 16711622837)) (node (lf 140202699579551) (lf 7674584199774221926408) (lf 140202699579551) (lf 140202699579551)) (node (lf 2072701) (lf 8117540254620284813338) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1543626759) (lf 3375385) (lf 8191345250811324891172) (lf 1543626759)) (node (lf 11745419427) (lf 1035922481624170540) (lf 11745419427) (lf 11745419427)) (node (lf 12953460897) (lf 9150620980841263448104) (lf 12953460897) (lf 12953460897)) (node (lf 66527500754985) (lf 990888681219162124) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 83418980732527781374738436) (lf 3293511) (lf 127557308317776) (lf 83418980732527781374738436)) (node (lf 11879686315) (lf 963880280748900424) (lf 11879686315) (lf 11879686315)) (node (lf 5839167571) (lf 129754385448972) (lf 5839167571) (lf 5839167571)) (node (lf 1144045712696983726) (lf 108861181181966) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1270046982769172498) (lf 10201686040) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1482805) (lf 105563585773596) (lf 1482805) (lf 1482805)) (node (lf 136903762043081) (lf 15973376110) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712114389) (lf 7969930269934786052116) (lf 16712114389) (lf 16712114389))) (node (node (lf 8191210140627843104910) (lf 810733704162213916) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12550758555) (lf 139650862661696) (lf 12550758555) (lf 12550758555)) (node (lf 14832771233) (lf 127552476479496) (lf 14832771233) (lf 14832771233)) (node (lf 16980549869) (lf 7674611234566125731872) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 9740061028098481635332) (lf 3293473) (lf 130853293113386) (lf 9740061028098481635332)) (node (lf 89464347826477860678582280) (lf 1035935128356700206) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1035945575462789314) (lf 7896161321232462676012) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257833) (lf 1153030364848504844) (lf 15638257833) (lf 15638257833))) (node (node (lf 2080579607) (lf 3227993) (lf 129757271130206) (lf 2080579607)) (node (lf 61026049777679) (lf 1117009268907638868) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510599237781) (lf 1112477079225761818) (lf 121510599237781) (lf 121510599237781)) (node (lf 15906513073) (lf 8560280120191559106574) (lf 15906513073) (lf 15906513073))) (node (node (lf 51129237069845) (lf 12886040640) (lf 51129237069845) (lf 51129237069845)) (node (lf 417815) (lf 94569274638376) (lf 417815) (lf 417815)) (node (lf 16846135515) (lf 639585914816921608) (lf 16846135515) (lf 16846135515)) (node (lf 2023639) (lf 7969714100451206758426) (lf 2023639) (lf 2023639))) (node (node (lf 106113677910169) (lf 783713205909569566) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953493677) (lf 138552827412566) (lf 12953493677) (lf 12953493677)) (node (lf 15504007331) (lf 720657306387382284) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841401) (lf 129753110380576) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 6494019616045590200356) (lf 1335429)) (node (lf 55528894308389) (lf 837761898996252712) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523358271) (lf 9150485866255372320796) (lf 8523358271) (lf 8523358271)) (node (lf 1099005867797004452) (lf 1071941381091704844) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1400971) (lf 3309873) (lf 129754184122416) (lf 1400971)) (node (lf 32438747504683) (lf 864793392365174842) (lf 32438747504683) (lf 32438747504683)) (node (lf 119310502125705) (lf 8486466154184659615816) (lf 119310502125705) (lf 119310502125705)) (node (lf 16846250155) (lf 1153052355081388044) (lf 16846250155) (lf 16846250155))) (node (node (lf 84628054252196339615170568) (lf 3244399) (lf 9445777921807710224476) (lf 84628054252196339615170568)) (node (lf 8781505959783715651726) (lf 1135033563021803622) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311441649815) (lf 1112503468578963498) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056437) (lf 8560009907512451268628) (lf 2056437) (lf 2056437))) (node (node (lf 1302559) (lf 756688309610414104) (lf 1302559) (lf 1302559)) (node (lf 3825639465) (lf 125355869110316) (lf 3825639465) (lf 3825639465)) (node (lf 192422991355990) (lf 7674512142180183867400) (lf 192422991355990) (lf 192422991355990)) (node (lf 8389615675) (lf 8707655920994969059354) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483101701) (lf 3293453) (lf 120957285662756) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 1144006673658003496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581121) (lf 9371720700947792756776) (lf 1581121) (lf 1581121)) (node (lf 131407143526599) (lf 999889283538255884) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10403094675) (lf 3473723) (lf 8781695110963702595632) (lf 10403094675)) (node (lf 26941055131685) (lf 1026926277485690944) (lf 26941055131685) (lf 26941055131685)) (node (lf 1925259) (lf 98417296834572) (lf 1925259) (lf 1925259)) (node (lf 201218077802542) (lf 8117306060842591354894) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 119309428007049) (lf 3219847) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953460911) (lf 105563317338136) (lf 12953460911) (lf 12953460911)) (node (lf 66526426882073) (lf 13959618640) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389599349) (lf 8191147083631627206676) (lf 8389599349) (lf 8389599349))) (node (node (lf 105014166282383) (lf 1134990678310223896) (lf 105014166282383) (lf 105014166282383)) (node (lf 12416524441) (lf 138550545711156) (lf 12416524441) (lf 12416524441)) (node (lf 17248805085) (lf 93467615510536) (lf 17248805085) (lf 17248805085)) (node (lf 14020102025499227619436) (lf 8707854079378573721626) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 9597689991) (lf 3162395) (lf 7674638261661448142890) (lf 9597689991)) (node (lf 15503515783) (lf 1135014320024813612) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933327044768) (lf 9150368781461153497132) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 57731139051561) (lf 13288128524) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 99516339658901) (lf 3244369) (lf 120960775323736) (lf 99516339658901)) (node (lf 15906218155) (lf 1035937874786959432) (lf 15906218155) (lf 15906218155)) (node (lf 14698602707) (lf 806237801317482510) (lf 14698602707) (lf 14698602707)) (node (lf 16040960177) (lf 122055320911886) (lf 16040960177) (lf 16040960177))) (node (node (lf 102814874558611) (lf 10604339230) (lf 102814874558611) (lf 102814874558611)) (node (lf 93091568007182266614972436) (lf 125354795368476) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711885013) (lf 936857586157355078) (lf 16711885013) (lf 16711885013)) (node (lf 16980549813) (lf 8117540251321749930004) (lf 16980549813) (lf 16980549813))) (node (node (lf 18144022470681) (lf 900827138327379996) (lf 18144022470681) (lf 18144022470681)) (node (lf 138001260044443) (lf 126457259802696) (lf 138001260044443) (lf 138001260044443)) (node (lf 17248755873) (lf 8560181037701221892104) (lf 17248755873) (lf 17248755873)) (node (lf 2089087) (lf 8560054950105794822176) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9740205152083657170950) (lf 3375401) (lf 7969930282029413957674) (lf 9740205152083657170950)) (node (lf 101716705222821) (lf 1144021519413788718) (lf 101716705222821) (lf 101716705222821)) (node (lf 1035945575395639430) (lf 9371909854331165917228) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241449) (lf 990910671452045324) (lf 15638241449) (lf 15638241449))) (node (node (lf 10671562903) (lf 3277151) (lf 130857453863016) (lf 10671562903)) (node (lf 105015240155307) (lf 1026938372113596502) (lf 105015240155307) (lf 105015240155307)) (node (lf 990910679573217428) (lf 1112482577186635808) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 17248690353) (lf 6272586620770541846548) (lf 17248690353) (lf 17248690353))) (node (node (lf 51129505521677) (lf 14228217940) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564857) (lf 105564391079976) (lf 1564857) (lf 1564857)) (node (lf 14967070875) (lf 765686706262343688) (lf 14967070875) (lf 14967070875)) (node (lf 113643749955258445950943320) (lf 6493992588950267789338) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10805813401) (lf 878307491057238046) (lf 10805813401) (lf 10805813401)) (node (lf 16980123821) (lf 136354877866086) (lf 16980123821) (lf 16980123821)) (node (lf 59930430971941) (lf 972858889278226444) (lf 59930430971941) (lf 59930430971941)) (node (lf 1729453183866961984) (lf 7969930276531855818784) (lf 1729453183866961984) (lf 1729453183866961984))))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 8117333094534983532580) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 900827139132686376) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228243487) (lf 6346436652957855711262) (lf 4228243487) (lf 4228243487)) (node (lf 57731273482311) (lf 792721498568917004) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 148436083138566) (lf 3424565) (lf 8560181059691454447664) (lf 148436083138566)) (node (lf 1342104577880973346) (lf 1026922978950807610) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 128107132035209) (lf 9150620998433449492552) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792429613) (lf 7969660050658608447502) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 84122774184073) (lf 3342703) (lf 84122774184073) (lf 84122774184073)) (node (lf 26941189365801) (lf 1135043458626453624) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976533143) (lf 1112519961253625898) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056439) (lf 90169885884436) (lf 2056439) (lf 2056439))) (node (node (lf 52229017165847) (lf 837753102903230488) (lf 52229017165847) (lf 52229017165847)) (node (lf 4362543129) (lf 139649520484396) (lf 4362543129) (lf 4362543129)) (node (lf 14967070935) (lf 5903651732698609958920) (lf 14967070935) (lf 14967070935)) (node (lf 16980599003) (lf 120956614574106) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 10000343173) (lf 3244303) (lf 130852890460196) (lf 10000343173)) (node (lf 1368103) (lf 878300894926897196) (lf 1368103) (lf 1368103)) (node (lf 11806208975238511067168) (lf 9371783751342576058408) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 9076843046387410583718) (lf 972870983906312204) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161240211) (lf 3375425) (lf 122059079008326) (lf 14161240211)) (node (lf 59926403964965) (lf 1116998270033264704) (lf 59926403964965) (lf 59926403964965)) (node (lf 663565) (lf 1466380) (lf 663565) (lf 663565)) (node (lf 17114718443) (lf 8117333082440355627022) (lf 17114718443) (lf 17114718443))) (node (node (lf 7969822186296669536392) (lf 3441021) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 864788446912544936) (lf 138548666662936) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12691760790363645214744) (lf 14765416540) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 8389566565) (lf 114359142055956) (lf 8389566565) (lf 8389566565))) (node (node (lf 105014032031887) (lf 711654512359882780) (lf 105014032031887) (lf 105014032031887)) (node (lf 1531963) (lf 125356808634426) (lf 1531963) (lf 1531963)) (node (lf 14967054497) (lf 7674638242969750470664) (lf 14967054497) (lf 14967054497)) (node (lf 14020102025498824900700) (lf 7674584212968361459744) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 10134610055) (lf 3293467) (lf 8707655929791062081578) (lf 10134610055)) (node (lf 31339370061861) (lf 837765197531136046) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630279) (lf 9298023798844391161900) (lf 1630279) (lf 1630279)) (node (lf 13282196222757367775272) (lf 14898937868) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 117110136283269) (lf 3375445) (lf 130856380121176) (lf 117110136283269)) (node (lf 15906218149) (lf 1135017070347386952) (lf 15906218149) (lf 15906218149)) (node (lf 1744981) (lf 1071955127135223822) (lf 1744981) (lf 1744981)) (node (lf 17248936145) (lf 140747018862606) (lf 17248936145) (lf 17248936145))) (node (node (lf 8043618172539944263818) (lf 11543863340) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 134702591025317) (lf 139648446742556) (lf 134702591025317) (lf 134702591025317)) (node (lf 136903762026649) (lf 1153057308252569680) (lf 136903762026649) (lf 136903762026649)) (node (lf 9298276040562678857908) (lf 8560280123490093989908) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10625612834976808796184) (lf 1026927927893983260) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953542813) (lf 117661971955796) (lf 12953542813) (lf 12953542813)) (node (lf 1153043565163184288) (lf 693632409685573644) (lf 1153043565163184288) (lf 1153043565163184288)) (node (lf 140204578824415) (lf 8117360113933724549152) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 92919001325701) (lf 3162411) (lf 8117540263416377835562) (lf 92919001325701)) (node (lf 128105521160357) (lf 900818890849321012) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120453641) (lf 9298276000423524368428) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712016041) (lf 1071975465952673804) (lf 16712016041) (lf 16712016041))) (node (node (lf 14429642899) (lf 3514795) (lf 140753461313646) (lf 14429642899)) (node (lf 105015240155279) (lf 1117010368419266646) (lf 105015240155279) (lf 105015240155279)) (node (lf 1098999269854716052) (lf 16577200160) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 1153052362329948336) (lf 7969687075554907602964) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 10478164982626875817996) (lf 15301959780) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1564851) (lf 125355600674856) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 990866690986311688) (lf 1810525) (lf 1810525)) (node (lf 113643749955258445145505848) (lf 8707601877799440515098) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1335331) (lf 1026907585788018718) (lf 1335331) (lf 1335331)) (node (lf 16980025501) (lf 139654889193596) (lf 16980025501) (lf 16980025501)) (node (lf 13134604255219359170596) (lf 720660604922314764) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 141304358969537) (lf 9445669802431304302624) (lf 141304358969537) (lf 141304358969537)))))) (node (node (node (node (node (lf 286725) (lf 17249050873) (lf 9445705831228323332128) (lf 286725)) (node (lf 11476983971) (lf 1144001176099864606) (lf 11476983971) (lf 11476983971)) (node (lf 1135012671697289372) (lf 7379454319987958022172) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 134706081112293) (lf 891797393312530444) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 900803497552822404) (lf 3326251) (lf 8707854088174666743850) (lf 900803497552822404)) (node (lf 6789194545579406164104) (lf 1026919680415924276) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 48933703852041) (lf 9150485876150976970798) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726115) (lf 1153042459476590604) (lf 15906726115) (lf 15906726115))) (node (node (lf 1253401) (lf 3359079) (lf 9445804931310846591046) (lf 1253401)) (node (lf 131404458746027) (lf 1035953271707844708) (lf 131404458746027) (lf 131404458746027)) (node (lf 103367511432038939215151126) (lf 12013830180) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958547) (lf 6272613642368306118676) (lf 958547) (lf 958547))) (node (node (lf 121506572230805) (lf 16644595832) (lf 121506572230805) (lf 121506572230805)) (node (lf 2023615) (lf 95669054717996) (lf 2023615) (lf 2023615)) (node (lf 139103053766869) (lf 5460875831733246869512) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445854497302812360920) (lf 7969759136447480545306) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1335443) (lf 3227913) (lf 7969786163542802956324) (lf 1335443)) (node (lf 125906229469349) (lf 1026913083346157608) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114341567) (lf 9150485867354883948574) (lf 17114341567) (lf 17114341567)) (node (lf 108203214782563847118569510) (lf 1044923081459761164) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 86871016292486) (lf 3408183) (lf 8191327243009885143088) (lf 86871016292486)) (node (lf 129205167022243) (lf 1135009370007896122) (lf 129205167022243) (lf 129205167022243)) (node (lf 1044953874296258696) (lf 1062947927477813256) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16980484325) (lf 8117261024846317568014) (lf 16980484325) (lf 16980484325))) (node (node (lf 101715631349909) (lf 3408249) (lf 101715631349909) (lf 101715631349909)) (node (lf 1369121227842879528) (lf 85772107743256) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 9076798001593970114710) (lf 1112511165563125808) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056403) (lf 7674611227969055965204) (lf 2056403) (lf 2056403))) (node (node (lf 86441664369572614550765582) (lf 954846693215076376) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12953526453) (lf 125356003328046) (lf 12953526453) (lf 12953526453)) (node (lf 17114587295) (lf 8560009900915381501960) (lf 17114587295) (lf 17114587295)) (node (lf 16846250171) (lf 140747824168986) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1006706695) (lf 3195157) (lf 8191327236412815376420) (lf 1006706695)) (node (lf 11745435815) (lf 954857688331354156) (lf 11745435815) (lf 11745435815)) (node (lf 12953575585) (lf 9298122875837170237480) (lf 12953575585) (lf 12953575585)) (node (lf 57731273498697) (lf 891809487940616204) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 46732801155093) (lf 3162439) (lf 118761215164496) (lf 46732801155093)) (node (lf 59926403915789) (lf 1144021520621748288) (lf 59926403915789) (lf 59926403915789)) (node (lf 22549241928) (lf 135804450734092) (lf 22549241928) (lf 22549241928)) (node (lf 131407411994799) (lf 8191147080333092323342) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1270031589472165906) (lf 3539327) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1532083) (lf 95667980976156) (lf 1532083) (lf 1532083)) (node (lf 14564384969) (lf 16577790056) (lf 14564384969) (lf 14564384969)) (node (lf 7852433461) (lf 129752305074196) (lf 7852433461) (lf 7852433461))) (node (node (lf 7010483411371519295630) (lf 878296495806578716) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325099) (lf 126456722931776) (lf 12819325099) (lf 12819325099)) (node (lf 17248788697) (lf 118756383326216) (lf 17248788697) (lf 17248788697)) (node (lf 17249050861) (lf 6494019613846566944800) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 7305658333200028598407) (lf 3178785) (lf 122057199960106) (lf 7305658333200028598407)) (node (lf 89462576903014139050622984) (lf 954858787842981934) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 127008023060679) (lf 8486403088396713525292) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608659625) (lf 936857579513495564) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7822230220957683957892) (lf 3490135) (lf 130856648556636) (lf 7822230220957683957892)) (node (lf 61026184060943) (lf 1026937272601968724) (lf 61026184060943) (lf 61026184060943)) (node (lf 121510599237843) (lf 12013699092) (lf 121510599237843) (lf 121510599237843)) (node (lf 15906709681) (lf 8560262105793049591822) (lf 15906709681) (lf 15906709681))) (node (node (lf 18143888236557) (lf 13087703092) (lf 18143888236557) (lf 18143888236557)) (node (lf 9002839869819446395028) (lf 117658348077086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9150562459341049888920) (lf 1062977067421630568) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2040055) (lf 6272613645666841002010) (lf 2040055) (lf 2040055))) (node (node (lf 88521357631641) (lf 756691608145297438) (lf 88521357631641) (lf 88521357631641)) (node (lf 12550774941) (lf 125358687682646) (lf 12550774941) (lf 12550774941)) (node (lf 15772459235) (lf 990869989521211404) (lf 15772459235) (lf 15772459235)) (node (lf 9445881518900173848766) (lf 120957017227296) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1106053) (lf 17249018049) (lf 8707908125872637149216) (lf 1106053)) (node (lf 1351717) (lf 878297596123529256) (lf 1351717) (lf 1351717)) (node (lf 4362592315) (lf 9371720694350722990108) (lf 4362592315) (lf 4362592315)) (node (lf 1099008067021611234) (lf 999883785980035084) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 900812294652502148) (lf 3211569) (lf 120958090969136) (lf 900812294652502148)) (node (lf 8560118009301034123400) (lf 1135014320561684532) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035271) (lf 9150611976940543574062) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846282987) (lf 1071984262045827084) (lf 16846282987) (lf 16846282987))) (node (node (lf 31338296188937) (lf 3309929) (lf 8560280160873489334360) (lf 31338296188937)) (node (lf 7010555477762724118670) (lf 1144039662764933220) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441748167) (lf 12013879338) (lf 119311441748167) (lf 119311441748167)) (node (lf 811059) (lf 7969714097152671875092) (lf 811059) (lf 811059))) (node (node (lf 14832378013) (lf 17047249022) (lf 14832378013) (lf 14832378013)) (node (lf 9076653869361316282518) (lf 109962706092076) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1135028616763703452) (lf 5903624711100845686792) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445854497302006923448) (lf 8117360110635189665818) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1089541) (lf 3195149) (lf 108862657576996) (lf 1089541)) (node (lf 125906229436549) (lf 1116999921246863400) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819226783) (lf 8412490009113151242280) (lf 12819226783) (lf 12819226783)) (node (lf 131407277777095) (lf 11006148620) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1204243) (lf 3359035) (lf 8191345257408394657840) (lf 1204243)) (node (lf 8633913990596238000266) (lf 954870336271843392) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1925315) (lf 98416625664012) (lf 1925315) (lf 1925315)) (node (lf 1957999) (lf 6493992582353198022670) (lf 1957999) (lf 1957999))) (node (node (lf 119309428007061) (lf 3506553) (lf 119309428007061) (lf 119309428007061)) (node (lf 11879702701) (lf 95667712540696) (lf 11879702701) (lf 11879702701)) (node (lf 48934106603545) (lf 16577511494) (lf 48934106603545) (lf 48934106603545)) (node (lf 1728691) (lf 7674638249566820237332) (lf 1728691) (lf 1728691))) (node (node (lf 122606352326811) (lf 1035911486507892760) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953526441) (lf 139649654702126) (lf 12953526441) (lf 12953526441)) (node (lf 1144036915530088606) (lf 8560027915313891016712) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70926889607277) (lf 8191327230915257237530) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 2617368583) (lf 3408153) (lf 8707854084876131860516) (lf 2617368583)) (node (lf 15503515811) (lf 1035935128222482476) (lf 15503515811) (lf 15503515811)) (node (lf 17248559281) (lf 9298194933431208296488) (lf 17248559281) (lf 17248559281)) (node (lf 57731273269289) (lf 999895880608120844) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 83418980840616371454885892) (lf 3342663) (lf 129756331606096) (lf 83418980840616371454885892)) (node (lf 130304007577771) (lf 963880284506996808) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430150867) (lf 130853897093132) (lf 14430150867) (lf 14430150867)) (node (lf 16040960233) (lf 114358739402766) (lf 16040960233) (lf 16040960233))) (node (node (lf 87421711769747) (lf 13087473688) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363446580124630417428) (lf 109961632350236) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 119311441666201) (lf 16577839214) (lf 119311441666201) (lf 119311441666201)) (node (lf 16712114357) (lf 8191291198819703324692) (lf 16712114357) (lf 16712114357))) (node (node (lf 8191210140627843072142) (lf 837755301926486044) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16845856939) (lf 116561655005256) (lf 16845856939) (lf 16845856939)) (node (lf 17248788641) (lf 129751499767816) (lf 17248788641) (lf 17248788641)) (node (lf 16980549853) (lf 7969759139746015428640) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 9740205143286557491204) (lf 3326241) (lf 140748897910826) (lf 9740205143286557491204)) (node (lf 92919941079177) (lf 1116999921649516590) (lf 92919941079177) (lf 92919941079177)) (node (lf 963880284776317062) (lf 9150539918246993887276) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835915945) (lf 972891874627551244) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5838675991) (lf 3162463) (lf 130856782774366) (lf 5838675991)) (node (lf 61027123585039) (lf 1135023667417153620) (lf 61027123585039) (lf 61027123585039)) (node (lf 134704738771093) (lf 16577151002) (lf 134704738771093) (lf 134704738771093)) (node (lf 17248886993) (lf 8707854072781503954958) (lf 17248886993) (lf 17248886993))) (node (node (lf 51129237069837) (lf 13087801408) (lf 51129237069837) (lf 51129237069837)) (node (lf 516119) (lf 95668786282536) (lf 516119) (lf 516119)) (node (lf 14832853147) (lf 666607512983797768) (lf 14832853147) (lf 14832853147)) (node (lf 2039929) (lf 8117288053041151606810) (lf 2039929) (lf 2039929))) (node (node (lf 10805829785) (lf 810734803673841694) (lf 10805829785) (lf 10805829785)) (node (lf 12953493661) (lf 126459138850916) (lf 12953493661) (lf 12953493661)) (node (lf 15772442787) (lf 792714901499052044) (lf 15772442787) (lf 15772442787)) (node (lf 70927023841345) (lf 130852622024736) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 93469494558756) (lf 1597573)) (node (lf 55528894341157) (lf 864783496760524840) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228341807) (lf 9150611967044938924060) (lf 4228341807) (lf 4228341807)) (node (lf 1099008066820260004) (lf 1153006175592333324) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 3020136461) (lf 3326257) (lf 130853695766576) (lf 3020136461)) (node (lf 1342097980676988962) (lf 878307492936286266) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 128106595147913) (lf 9371909869724328706120) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234498218) (lf 5903624714399380570126) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 84628054252200188107210760) (lf 3260783) (lf 9445795936206219739228) (lf 84628054252200188107210760)) (node (lf 8781505959783715618958) (lf 1144040758518464614) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609976631495) (lf 1044933531249999914) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007267) (lf 8707583860102396117012) (lf 2007267) (lf 2007267))) (node (node (lf 18144022454287) (lf 878294296514854936) (lf 18144022454287) (lf 18144022454287)) (node (lf 3825639449) (lf 126455380754476) (lf 3825639449) (lf 3825639449)) (node (lf 192420910907422) (lf 8191020976244990836744) (lf 192420910907422) (lf 192420910907422)) (node (lf 8523833403) (lf 108861986488346) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1409392645) (lf 3326221) (lf 122056797306916) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 1144021519011135528) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738356162593) (lf 8486285992607378423848) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143297191) (lf 1153011673150554124) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161191059) (lf 3506491) (lf 114362497499206) (lf 14161191059)) (node (lf 26941055131661) (lf 1026927930309902400) (lf 26941055131661) (lf 26941055131661)) (node (lf 128657491771530) (lf 98417699536908) (lf 128657491771530) (lf 128657491771530)) (node (lf 201219084509230) (lf 93468018163726) (lf 201219084509230) (lf 201219084509230))) (node (node (lf 6789122479188201341064) (lf 3375485) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11879686313) (lf 109961363914776) (lf 11879686313) (lf 11879686313)) (node (lf 66526426865737) (lf 16577593424) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121131109) (lf 8560081965106489327636) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606352326799) (lf 1135014318682636312) (lf 122606352326799) (lf 122606352326799)) (node (lf 16711622825) (lf 139650057355316) (lf 16711622825) (lf 16711622825)) (node (lf 14967087265) (lf 7674611221371986198536) (lf 14967087265) (lf 14967087265)) (node (lf 14020102025499227619420) (lf 8707863086577828479002) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 10134560903) (lf 3195163) (lf 7969786166841337839658) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 1144008872681259052) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630403) (lf 9371729710346070769708) (lf 1630403) (lf 1630403)) (node (lf 66527500509225) (lf 13959299084) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 117108525703317) (lf 3260753) (lf 122060286967896) (lf 117108525703317)) (node (lf 11879686309) (lf 1035937878545055816) (lf 11879686309) (lf 11879686309)) (node (lf 14430134419) (lf 12013649934) (lf 14430134419) (lf 14430134419)) (node (lf 17248936169) (lf 127552879132686) (lf 17248936169) (lf 17248936169))) (node (node (lf 120409073901723) (lf 13087522846) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622757) (lf 126454307012636) (lf 12416622757) (lf 12416622757)) (node (lf 14564368537) (lf 1112503470458011718) (lf 14564368537) (lf 14564368537)) (node (lf 16443547861) (lf 8707836061681529323540) (lf 16443547861) (lf 16443547861))) (node (node (lf 35736342749213) (lf 954848892238331932) (lf 35736342749213) (lf 35736342749213)) (node (lf 9224227823600260169882) (lf 136352864600136) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17248690337) (lf 8560226073697495678984) (lf 17248690337) (lf 17248690337)) (node (lf 70927023726687) (lf 8781415878990712094752) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 9740205152083657170948) (lf 3408169) (lf 8117504234619358806058) (lf 9740205152083657170948)) (node (lf 97318121808009) (lf 837768496066019380) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 8486529189186280128556) (lf 1646665) (lf 1646665)) (node (lf 136904835899561) (lf 999917870841004044) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10268893319) (lf 3293535) (lf 140753058660456) (lf 10268893319)) (node (lf 97318524510351) (lf 1026938375871692886) (lf 97318524510351) (lf 97318524510351)) (node (lf 9003002018649834406036) (lf 792721498770374688) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153052362330144976) (lf 6493947549655459119124) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 51129237020685) (lf 14228676692) (lf 51129237020685) (lf 51129237020685)) (node (lf 1515687) (lf 109962437656616) (lf 1515687) (lf 1515687)) (node (lf 14698569883) (lf 792708304429219848) (lf 14698569883) (lf 14698569883)) (node (lf 113643749955258445950943288) (lf 90170288537626) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12953329821) (lf 900806796221415454) (lf 12953329821) (lf 12953329821)) (node (lf 16980123805) (lf 138553901154406) (lf 16980123805) (lf 16980123805)) (node (lf 13134604257418583777378) (lf 990873288056143884) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 1729453183732744256) (lf 8191291205416773091360) (lf 1729453183732744256) (lf 1729453183732744256))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 8707628904894762926116) (lf 1597575)) (node (lf 99517145063587) (lf 954855489308098600) (lf 99517145063587) (lf 99517145063587)) (node (lf 8523341855) (lf 6420223629252828135454) (lf 8523341855) (lf 8523341855)) (node (lf 61029942616135) (lf 10737680396) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 148437156880390) (lf 3473717) (lf 7969930285327948841008) (lf 148437156880390)) (node (lf 102816082665643) (lf 1035930178205564986) (lf 102816082665643) (lf 102816082665643)) (node (lf 128107668906121) (lf 9150621013826612281444) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315693613) (lf 8117234003248553295886) (lf 7315693613) (lf 7315693613))) (node (node (lf 119307280507029) (lf 3482023) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737416622125) (lf 1144050654123114616) (lf 35737416622125) (lf 35737416622125)) (node (lf 9076798002144061571270) (lf 12013928496) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023651) (lf 7674584206371291693076) (lf 2023651) (lf 2023651))) (node (node (lf 52229017165839) (lf 864774700667502616) (lf 52229017165839) (lf 52229017165839)) (node (lf 8120705081) (lf 102266258800686) (lf 8120705081) (lf 8120705081)) (node (lf 17114587355) (lf 84671522357256) (lf 17114587355) (lf 17114587355)) (node (lf 16980598971) (lf 122056126218266) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11074084997) (lf 3260687) (lf 140748495257636) (lf 11074084997)) (node (lf 3154452519) (lf 837764098019508268) (lf 3154452519) (lf 3154452519)) (node (lf 11806492703664705568816) (lf 8412616109902717845544) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 9076870068535266164902) (lf 990885382684229644) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7748434236364146507923) (lf 3408193) (lf 127556637229126) (lf 7748434236364146507923)) (node (lf 59926403964941) (lf 1116999922857476160) (lf 59926403964941) (lf 59926403964941)) (node (lf 893021) (lf 974860) (lf 893021) (lf 893021)) (node (lf 16040943791) (lf 96766553096206) (lf 16040943791) (lf 16040943791))) (node (node (lf 7969822190145161576584) (lf 3539325) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1466419) (lf 139648178307096) (lf 1466419) (lf 1466419)) (node (lf 12691900403601495359512) (lf 16577691740) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8389566549) (lf 118757188632596) (lf 8389566549) (lf 8389566549))) (node (node (lf 122606218076303) (lf 878288799225069596) (lf 122606218076303) (lf 122606218076303)) (node (lf 11585104751532957909034) (lf 136351925076026) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17248805073) (lf 8707655911099364409352) (lf 17248805073) (lf 17248805073)) (node (lf 139105067180253) (lf 7969732118148251156512) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 11208351879) (lf 3326235) (lf 108863060230186) (lf 11208351879)) (node (lf 26940786647049) (lf 878304193596047406) (lf 26940786647049) (lf 26940786647049)) (node (lf 56630687899719) (lf 9371810775139363586092) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282196222757233557544) (lf 15570108428) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 6641530511650192507012) (lf 3391829) (lf 140751984918616) (lf 6641530511650192507012)) (node (lf 1062946280693907620) (lf 1144024265844047944) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 51133264076821) (lf 1153057303823384590) (lf 51133264076821) (lf 51133264076821)) (node (lf 17248936113) (lf 8117459183229922230286) (lf 17248936113) (lf 17248936113))) (node (node (lf 8043618171440365453450) (lf 13087637548) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12148056213) (lf 92369580261406) (lf 12148056213) (lf 12148056213)) (node (lf 16711885001) (lf 1112518865097424988) (lf 16711885001) (lf 16711885001)) (node (lf 991351) (lf 8707854076080038838292) (lf 991351) (lf 991351))) (node (node (lf 1297054836638056472) (lf 1035913685531148316) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 16980123835) (lf 125358553464916) (lf 16980123835) (lf 16980123835)) (node (lf 1153043564894748832) (lf 738668406630367244) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 140203773386943) (lf 8191147090228696973344) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 110511187370117) (lf 3195179) (lf 8191327239711350259754) (lf 110511187370117)) (node (lf 128104447385737) (lf 900827139937992756) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745223) (lf 9372062976718496792620) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638012073) (lf 1153040260453302284) (lf 15638012073) (lf 15638012073))) (node (node (lf 10671546503) (lf 3375461) (lf 9445669823322025230406) (lf 10671546503)) (node (lf 131403519221903) (lf 1135024763170685014) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761367) (lf 1071944679626792992) (lf 1761367) (lf 1761367)) (node (lf 1153052362061512880) (lf 8117261028144852451348) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 88521223397525) (lf 15302418532) (lf 88521223397525) (lf 88521223397525)) (node (lf 1466535) (lf 126455112319016) (lf 1466535) (lf 1466535)) (node (lf 68725718556701) (lf 999873890375270408) (lf 68725718556701) (lf 68725718556701)) (node (lf 136905641238745) (lf 6494019610548032061466) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2885984291) (lf 1035914785042776094) (lf 2885984291) (lf 2885984291)) (node (lf 16979959965) (lf 7379409281792660979736) (lf 16979959965) (lf 16979959965)) (node (lf 13134604257418583777316) (lf 738675003700232204) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 2105599) (lf 8117540257918819696672) (lf 2105599) (lf 2105599)))))) (node (node (node (node (node (lf 155655) (lf 2105597) (lf 8560280130087163756576) (lf 155655)) (node (lf 15235080355) (lf 774711504212951080) (lf 15235080355) (lf 15235080355)) (node (lf 1135009372759752860) (lf 8486258964412544385052) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 130307766132901) (lf 936833390257324044) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 900812293645844612) (lf 3457325) (lf 108863462883376) (lf 900812293645844612)) (node (lf 8560118009301034123428) (lf 1026927929504596020) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729796874249) (lf 9371846805035894243374) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846266603) (lf 1044957166320730124) (lf 16846266603) (lf 16846266603))) (node (node (lf 18143619751945) (lf 3408231) (lf 8117540284307098763344) (lf 18143619751945)) (node (lf 131403384971407) (lf 1117018065000661092) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511405016791359471638) (lf 16577232932) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1007715) (lf 6493974571253223391252) (lf 1007715) (lf 1007715))) (node (node (lf 14832345243) (lf 16912572540) (lf 14832345243) (lf 14832345243)) (node (lf 1368215) (lf 98967589650476) (lf 1368215) (lf 1368215)) (node (lf 16980353237) (lf 6493893499862860808200) (lf 16980353237) (lf 16980353237)) (node (lf 9445854497302812360888) (lf 96767358402586) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1597587) (lf 3293449) (lf 8117360116132747804708) (lf 1597587)) (node (lf 125905424130181) (lf 1026927928699289640) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819325103) (lf 9298059819944828796958) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777123) (lf 1062937480237678604) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 95667109314694) (lf 3424567) (lf 8560262124484747264048) (lf 95667109314694)) (node (lf 6862972516324592599178) (lf 900825487919087680) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8560262142083443769480) (lf 1071955126732570632) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676909) (lf 6493974567954688507918) (lf 15906676909) (lf 15906676909))) (node (node (lf 119307817394325) (lf 3424633) (lf 119307817394325) (lf 119307817394325)) (node (lf 1369129474381430828) (lf 86871619387416) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1777753) (lf 1044933531652653104) (lf 1777753) (lf 1777753)) (node (lf 2056371) (lf 7969759133148945661972) (lf 2056371) (lf 2056371))) (node (node (lf 88521357615255) (lf 963853892469833752) (lf 88521357615255) (lf 88521357615255)) (node (lf 12416622761) (lf 126455514972206) (lf 12416622761) (lf 12416622761)) (node (lf 122610245099679) (lf 6272631650169745866760) (lf 122610245099679) (lf 122610245099679)) (node (lf 16846119099) (lf 7969930273233320935450) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2617319431) (lf 3227925) (lf 8707836070477622345764) (lf 2617319431)) (node (lf 11342766215) (lf 1026915282369413164) (lf 11342766215) (lf 11342766215)) (node (lf 17248559295) (lf 8486529186987256873000) (lf 17248559295) (lf 17248559295)) (node (lf 57731273498665) (lf 936845484885409804) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 46732801187861) (lf 3227975) (lf 120960238452816) (lf 46732801187861)) (node (lf 11068532859376786292748) (lf 954873081494143048) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1712329) (lf 127555362160652) (lf 1712329) (lf 1712329)) (node (lf 140203773485231) (lf 8560081961807954444302) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1270046982769180699) (lf 3309953) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1466531) (lf 98966515908636) (lf 1466531) (lf 1466531)) (node (lf 16711885015) (lf 15839158380) (lf 16711885015) (lf 16711885015)) (node (lf 16980582645) (lf 130851816718356) (lf 16980582645) (lf 16980582645))) (node (node (lf 8191075032088930599054) (lf 783712106397941788) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325083) (lf 136352327729216) (lf 12819325083) (lf 12819325083)) (node (lf 14832836769) (lf 120955406614536) (lf 14832836769) (lf 14832836769)) (node (lf 17249050845) (lf 93469226123296) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1122313) (lf 3211553) (lf 127554758180906) (lf 1122313)) (node (lf 89464347826477860678582308) (lf 954870335063883822) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 118210990497927) (lf 9150485875051465343020) (lf 118210990497927) (lf 118210990497927)) (node (lf 16712016103) (lf 972886377069330444) (lf 16712016103) (lf 16712016103))) (node (node (lf 7822230220957885309060) (lf 3539287) (lf 140752253354076) (lf 7822230220957885309060)) (node (lf 25841409253391) (lf 1026937276360065108) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510330785941) (lf 16577101844) (lf 121510330785941) (lf 121510330785941)) (node (lf 17248919761) (lf 8707836058382994440206) (lf 17248919761) (lf 17248919761))) (node (node (lf 51129505521691) (lf 12483387450) (lf 51129505521691) (lf 51129505521691)) (node (lf 466983) (lf 136350046027806) (lf 466983) (lf 466983)) (node (lf 14967087323) (lf 1071986465699643500) (lf 14967087323) (lf 14967087323)) (node (lf 2089207) (lf 6493974574551758274586) (lf 2089207) (lf 2089207))) (node (node (lf 106113677910173) (lf 878294296917508126) (lf 106113677910173) (lf 106113677910173)) (node (lf 16980074669) (lf 126458199326806) (lf 16980074669) (lf 16980074669)) (node (lf 15369789603) (lf 1044913185854963724) (lf 15369789603) (lf 15369789603)) (node (lf 9408965512754617893054) (lf 122056528871456) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138821) (lf 17249018049) (lf 9445795903220870905888) (lf 1138821)) (node (lf 29140078370853) (lf 810740301231980584) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592303) (lf 7896107269240841109532) (lf 4362592303) (lf 4362592303)) (node (lf 9003074085041039229092) (lf 1044919782924828684) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1171595) (lf 3244337) (lf 122057602613296) (lf 1171595)) (node (lf 8560118009301034107016) (lf 1144013270727770164) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912455614601) (lf 9150620984139798331438) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943787) (lf 1153049056546455564) (lf 16040943787) (lf 16040943787))) (node (node (lf 48930482233353) (lf 3162479) (lf 9445795934007196483672) (lf 48930482233353)) (node (lf 8781505959783715651750) (lf 1117019164512288870) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610110881991) (lf 16577282090) (lf 122610110881991) (lf 122610110881991)) (node (lf 111830139851395718072385586) (lf 8117288049742616723476) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14832345237) (lf 702645114081869848) (lf 14832345237) (lf 14832345237)) (node (lf 1515577) (lf 116559775957036) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 6051198663690790535176) (lf 1826911) (lf 1826911)) (node (lf 2056315) (lf 8191147086930162090010) (lf 2056315) (lf 2056315)))) (node (node (node (lf 872488965) (lf 3244301) (lf 114360215797796) (lf 872488965)) (node (lf 6641602578041397330052) (lf 1134999474403246120) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325167) (lf 8486276985408123666472) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777063) (lf 972867685371379724) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1812111379) (lf 3391803) (lf 8560289146082511536176) (lf 1812111379)) (node (lf 8633913991695749628042) (lf 963875882702389312) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1925339) (lf 135800021008396) (lf 1925339) (lf 1925339)) (node (lf 69826438291503) (lf 90169483231246) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 101715631349897) (lf 3539321) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751783081) (lf 98966247473176) (lf 106114751783081) (lf 106114751783081)) (node (lf 66526426882121) (lf 13959299123) (lf 66526426882121) (lf 66526426882121)) (node (lf 9224480056518695862450) (lf 7969786154746709934100) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88521357582479) (lf 1035935126880305176) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953526425) (lf 109963242962996) (lf 12953526425) (lf 12953526425)) (node (lf 14967087321) (lf 8707601867903835865096) (lf 14967087321) (lf 14967087321)) (node (lf 70926889558109) (lf 9445705827929788448794) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 4764852231) (lf 3424537) (lf 9445723847825856102436) (lf 4764852231)) (node (lf 11745419399) (lf 1116987274916986924) (lf 11745419399) (lf 11745419399)) (node (lf 17248559265) (lf 7379481350381815316524) (lf 17248559265) (lf 17248559265)) (node (lf 66527500738633) (lf 1044931877552914444) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 99516071190675) (lf 3178833) (lf 130855843250256) (lf 99516071190675)) (node (lf 11611234469) (lf 1026930675532202056) (lf 11611234469) (lf 11611234469)) (node (lf 14698586323) (lf 140754065293324) (lf 14698586323) (lf 14698586323)) (node (lf 17248936173) (lf 118756785979406) (lf 17248936173) (lf 17248936173))) (node (node (lf 102815008792731) (lf 10470121500) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363716797751741530148) (lf 116558702215196) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 136903762043033) (lf 17181335680) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980549861) (lf 8560226080294565445652) (lf 16980549861) (lf 16980549861))) (node (node (lf 8191210140077751713934) (lf 864776899690758172) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16845856923) (lf 117661166649416) (lf 16845856923) (lf 16845856923)) (node (lf 17248755921) (lf 130851011411976) (lf 17248755921) (lf 17248755921)) (node (lf 16980484317) (lf 8117333092335960277024) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 9740205152082650513412) (lf 3195173) (lf 8117459198623085019178) (lf 9740205152082650513412)) (node (lf 97318121824393) (lf 1135002772938129454) (lf 97318121824393) (lf 97318121824393)) (node (lf 1035937878814244998) (lf 9371900847131911159852) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16712016101) (lf 1071971067906097164) (lf 16712016101) (lf 16712016101))) (node (node (lf 5838725143) (lf 3211615) (lf 140752387571806) (lf 5838725143)) (node (lf 91277957943850287122169894) (lf 1144030862913814612) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134705007206549) (lf 1112510064575086618) (lf 134705007206549) (lf 134705007206549)) (node (lf 17248886961) (lf 8781641049076476379150) (lf 17248886961) (lf 17248886961))) (node (node (lf 18143888187405) (lf 13422911560) (lf 18143888187405) (lf 18143888187405)) (node (lf 93696104730989123072213014) (lf 98967321215016) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967070931) (lf 693629111150673928) (lf 14967070931) (lf 14967070931)) (node (lf 70926621024345) (lf 8560009910810986151962) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12953329823) (lf 837756401438113822) (lf 12953329823) (lf 12953329823)) (node (lf 16980123829) (lf 136354743648356) (lf 16980123829) (lf 16980123829)) (node (lf 8634112179769926238370) (lf 9932275724) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023808577) (lf 140748226822176) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 7674611236765148987428) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 878307491728326696) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341791) (lf 9298275991627431346204) (lf 4228341791) (lf 4228341791)) (node (lf 1099008067021611172) (lf 738678302235164684) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 1206988891270258692) (lf 3375413) (lf 140749300564016) (lf 1206988891270258692)) (node (lf 1342104577880981547) (lf 954865384912748602) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 128107668971721) (lf 8486529204579442917448) (lf 128107668971721) (lf 128107668971721)) (node (lf 1941613) (lf 6272559595874242691086) (lf 1941613) (lf 1941613))) (node (node (lf 84628054252200188107194376) (lf 3285391) (lf 9445804943405474496604) (lf 84628054252200188107194376)) (node (lf 8781505959233624260750) (lf 1144040762276560998) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609976631447) (lf 1062947929759514666) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007251) (lf 8781370836397368541204) (lf 2007251) (lf 2007251))) (node (node (lf 52229017165851) (lf 783709907374686232) (lf 52229017165851) (lf 52229017165851)) (node (lf 8120639541) (lf 136350985551916) (lf 8120639541) (lf 8120639541)) (node (lf 192422991355934) (lf 8559955857719852957704) (lf 192422991355934) (lf 192422991355934)) (node (lf 17114833147) (lf 114359544709146) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 2483134469) (lf 3162383) (lf 127554355527716) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 783720902490964012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35737953509409) (lf 9297942731852075089960) (lf 35737953509409) (lf 35737953509409)) (node (lf 9076870068535266394310) (lf 792726996127137804) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10403111059) (lf 3522875) (lf 118760544075846) (lf 10403111059)) (node (lf 59926672416811) (lf 1035933476740448320) (lf 59926672416811) (lf 59926672416811)) (node (lf 761937) (lf 135801497583628) (lf 761937) (lf 761937)) (node (lf 1648386740300070958) (lf 7674611224670521081870) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 7969714099905612644488) (lf 3391869) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953460909) (lf 116558433779736) (lf 12953460909) (lf 12953460909)) (node (lf 66526426865689) (lf 14496981080) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121131093) (lf 8707655917696434176020) (lf 8121131093) (lf 8121131093))) (node (node (lf 122608365609119) (lf 1143997877564981272) (lf 122608365609119) (lf 122608365609119)) (node (lf 16711622809) (lf 109963645616186) (lf 16711622809) (lf 16711622809)) (node (lf 14967054545) (lf 8707628889501600137224) (lf 14967054545) (lf 14967054545)) (node (lf 14020102025499227553884) (lf 8781650062872800903194) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 11208302727) (lf 3244315) (lf 8117360119431282688042) (lf 11208302727)) (node (lf 1384489) (lf 1144021519279570988) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 7822257251347178405932) (lf 1728707) (lf 1728707)) (node (lf 13282196222757368004680) (lf 14496235532) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 99516071190661) (lf 3293521) (lf 127557845188696) (lf 99516071190661)) (node (lf 130304007577765) (lf 1117002668079775816) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569875) (lf 16577052686) (lf 14698569875) (lf 14698569875)) (node (lf 16040927441) (lf 129751902421006) (lf 16040927441) (lf 16040927441))) (node (node (lf 6862900449933387776138) (lf 11275427880) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416622741) (lf 136349911810076) (lf 12416622741) (lf 12416622741)) (node (lf 136903762026697) (lf 1112516664597741638) (lf 136903762026697) (lf 136903762026697)) (node (lf 16443547829) (lf 8781623037976501747732) (lf 16443547829) (lf 16443547829))) (node (node (lf 35736342749209) (lf 963856091493089308) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953542837) (lf 138551887888456) (lf 12953542837) (lf 12953542837)) (node (lf 1153043565163249872) (lf 9445669789237164769288) (lf 1153043565163249872) (lf 1153043565163249872)) (node (lf 115457138711704186634747966) (lf 96767761055776) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 92919001325703) (lf 3457321) (lf 8560226092389193351210) (lf 92919001325703)) (node (lf 128104984289445) (lf 864790093830291508) (lf 128104984289445) (lf 128104984289445)) (node (lf 48933703852103) (lf 9150611975841031946284) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108474212521) (lf 1044953867785797644) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14429659287) (lf 3318163) (lf 130857722298476) (lf 14429659287)) (node (lf 131403519221931) (lf 1035945571368353878) (lf 131403519221931) (lf 131403519221931)) (node (lf 1098997070630109332) (lf 1112485875721568288) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1153052362330144944) (lf 84672327663636) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 10477894764999764770828) (lf 14362435670) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1515671) (lf 116559507521576) (lf 1515671) (lf 1515671)) (node (lf 16846119067) (lf 9126903816) (lf 16846119067) (lf 16846119067)) (node (lf 113643749955258445950812216) (lf 7969732114849716273178) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12953329817) (lf 954849991749959710) (lf 12953329817) (lf 12953329817)) (node (lf 12148121757) (lf 138555109113976) (lf 12148121757) (lf 12148121757)) (node (lf 107598678076773038304280612) (lf 1044916484389896204) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 17249067261) (lf 8560226086891635212320) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 96768029491236) (lf 1204363)) (node (lf 125906229436579) (lf 954870334661230632) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575611) (lf 7379472335485979164702) (lf 12953575611) (lf 12953575611)) (node (lf 61029808365639) (lf 936836688792256524) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 148437157003279) (lf 3506485) (lf 8117504237917893689392) (lf 148437157003279)) (node (lf 129204361732267) (lf 1035935129162006586) (lf 129204361732267) (lf 129204361732267)) (node (lf 1044953874766045382) (lf 98415417589768) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 15906726117) (lf 6493947546356924235790) (lf 15906726117) (lf 15906726117))) (node (node (lf 88520954929289) (lf 3391859) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737416622121) (lf 1144050657881211000) (lf 35737416622121) (lf 35737416622121)) (node (lf 9076798002144061571222) (lf 16577331248) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023635) (lf 6494019607249497178132) (lf 2023635) (lf 2023635))) (node (node (lf 52228882915351) (lf 878307490654584856) (lf 52228882915351) (lf 52228882915351)) (node (lf 3825541145) (lf 105564793733166) (lf 3825541145) (lf 3825541145)) (node (lf 14967070879) (lf 8117261021547782684680) (lf 14967070879) (lf 14967070879)) (node (lf 17114816747) (lf 127553684439066) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11074183301) (lf 3293455) (lf 8117459195324550135844) (lf 11074183301)) (node (lf 6912548903) (lf 864785695783780396) (lf 6912548903) (lf 6912548903)) (node (lf 11806492703664705568800) (lf 8486403086197690269736) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9076870067985174806694) (lf 1044928579017981964) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1220629) (lf 3440961) (lf 129755660517446) (lf 1220629)) (node (lf 26941055082509) (lf 1135012668542779456) (lf 26941055082509) (lf 26941055082509)) (node (lf 761869) (lf 2023436) (lf 761869) (lf 761869)) (node (lf 17114718439) (lf 7674638246268285353998) (lf 17114718439) (lf 17114718439))) (node (node (lf 7969822190145161560200) (lf 3359103) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 434227) (lf 86871887822876) (lf 434227) (lf 434227)) (node (lf 14564384981) (lf 14899634270) (lf 14564384981) (lf 14564384981)) (node (lf 8389566517) (lf 120956211920916) (lf 8389566517) (lf 8389566517))) (node (node (lf 122608365592731) (lf 756690508633669660) (lf 122608365592731) (lf 122608365592731)) (node (lf 11585104751532957909018) (lf 138550948364346) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14966988961) (lf 8781442887394336833544) (lf 14966988961) (lf 14966988961)) (node (lf 16980599021) (lf 8117306070738196004896) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 13355835527) (lf 3490077) (lf 114360618450986) (lf 13355835527)) (node (lf 57727649128485) (lf 864786795295408174) (lf 57727649128485) (lf 57727649128485)) (node (lf 1468229559387750471) (lf 7822320301741961707564) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 15638257893) (lf 15838576652) (lf 15638257893) (lf 15638257893))) (node (node (lf 7822122132367603810436) (lf 3424597) (lf 122060555403356) (lf 7822122132367603810436)) (node (lf 1433647) (lf 1144024269602144328) (lf 1433647) (lf 1433647)) (node (lf 12544308438262711230546) (lf 1112473780288176148) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16040730801) (lf 7969930266636251168782) (lf 16040730801) (lf 16040730801))) (node (node (lf 8043618172539877081226) (lf 11678081070) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16443154597) (lf 94568603549726) (lf 16443154597) (lf 16443154597)) (node (lf 14564270233) (lf 1112519964609069148) (lf 14564270233) (lf 14564270233)) (node (lf 1040503) (lf 9445723839029763080212) (lf 1040503) (lf 1040503))) (node (node (lf 1297071879269629980) (lf 1116978478823964700) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 12550840493) (lf 136353669906516) (lf 12550840493) (lf 12550840493)) (node (lf 1153042465383121056) (lf 792711602964119564) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 9445881521099734106334) (lf 108862389141536) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 110512261111941) (lf 3244331) (lf 8707836073776157229098) (lf 110512261111941)) (node (lf 101716705222793) (lf 954862086377865268) (lf 101716705222793) (lf 101716705222793)) (node (lf 48933166964745) (lf 9372080991117006307372) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835670185) (lf 999920069864292364) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14429708439) (lf 3391845) (lf 9445723866517553774662) (lf 14429708439)) (node (lf 96218744414351) (lf 1135024766928781398) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232775721031) (lf 1153057305031344160) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153051262549885104) (lf 8191048004439824875540) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 10805813403) (lf 15436177510) (lf 10805813403) (lf 10805813403)) (node (lf 1466519) (lf 136350717116456) (lf 1466519) (lf 1466519)) (node (lf 14832853205) (lf 1044909887320064008) (lf 14832853205) (lf 14832853205)) (node (lf 136905641238713) (lf 93468823470106) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11208532131) (lf 1116979578335592478) (lf 11208532131) (lf 11208532131)) (node (lf 864793395117523100) (lf 7822257240352062128152) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 130307766132963) (lf 765696601867108364) (lf 130307766132963) (lf 130307766132963)) (node (lf 17249067201) (lf 8191327234213792120864) (lf 17249067201) (lf 17249067201)))))))
set_option maxRecDepth 524288 in
private def p38501 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x472c49241cb884607120e3c1c70706072a8edcfb102ea36c60b58dfa9b1b02446c68db0a3b31d3c352860d23671c8c3e849a188622682838c81f118136c604890709b1b36346d850719b1a3bf27d8c0911c463c3c0b48f6c95e73ec47408165200d213e21d884f02292686048808f01fe46ca189c31313052666149907086270c4c4d08af312ae363c27e8023002e003c2b0855d011211b44cc8a7b00d2374c54491c7228a2a128e3c7650e9247441ba8786a28b194c6e54d8f8eca1d341d5878693431d944ab83130042007c00b800f069645143c387490e9608d42b0855d01c602246c789a11352471c56749a1842647644d080c51e3547663299036a3af24e442651458aba45128eac6a50fa1474e44c8350a28b154c8a251d18bc618ea6e9c64d08ba374a8a2caf3002e003c1db80890762255c1a587650626007c07191451295473e45e91cb927222628e2c37706e6024404781c50b76073a8a2c02309fa005c236837307260cfc3b1852701da45145638aab00d247148e5811510962084451836f082610342088aef152e27dc2d291cd8f461f8a8e5c37706e6024404781d103ae07144fb51c5847e08f457491c314c9451606291c512dd09661c9833f04c209648a28352a3932084451836e95e71d944ab8313003e005c0078af30f0e0edc1d585530a8e15740718ae11502269c5658089238f03148e251b7917636b64a0890495e71d34579854715012bce2a38af29b1f26945728ac7042601a43298dac8a23008400b87e10fc61b0c35f8511236d2bce4ab874915e6084c3a58ae100421d340078235003e005c2b0855d01c6269c0448acb018a01a46c751c580d236428e1c2510d8218f2427c84f125222fa8e0c7470f0d46fe0b98ef0a37325cc4a5801f001e253c06f91b9018616ec0f78d8512a536563ab8dbe9b17024400f800f07da038c0c84d858122023c6c28d950342362a8dec49d026202228ddc103071946e6061839ea36f09541c64db19de205cc6f44d8d9ada37ac0b38df49adb05b40b28f0e873f02446c58d8d02ca35b2189c39f0626257c36c8db0a36b20744284db19b62260a8d9c5ab039d46a61a287670f461cba6d8cdb112ad46960498e55219a0af482f519b812611ec72990bf057a41726d8cdb1001e005c33c919b0112024c0478db31b120ba46e7519b9b6219e4333854f2336005c8c2800f010e46a26d8c0170cf2199c8c291af1b62153c8cd8093011e25dc4bf845d21823b2c174905c9b6336c44d04dbf86860d921cfc313073d36c6034894a9b0f024c0478d871b620ba46df505b8256022258ec093234a2c6658c905b058a38da58cc2b90576394255dcb19163a1fb455d51b1882a0a4c8d5c793077b0d041de51a5812640ae8158e2b057a404a8d1c2dd07d608d21cfd1a3073e4694049808f002e003c041895f1b1236cc1708db8a34b005c00789830cf2153c8c291aa873f024c04780171306255c4af86670cf225fc8c2896f00d2252c2a7897708ba3b2c82e82e1210d0c4e18986ad234a1b34360839f12ae46b44c1894b0cf246be034896ea35b15844c1439f930619043378679235a255c4bd897f0ec208fc88c8905104221cc8d7839f129546be0498269041a084416e895aa35b005c8c2800f0a9e46ae043896f235325fc4bb845d1b81469e48289411095469636c8312a34313046e64313a3420c4c8d1c667130546864c1919b8cf225ba189c093011e0c448cd8312a33f2504470519d8f2e1f828cdc66f13050c4e23a83190c821a04196833312fe003c010823308ea005c043831312ad369e6bb80931b4e0b1415c8db69b4f024c6b88da7057a36ba189c23f0ec225ec4b5895b073208441338873062617844108977120a117431143138a9e252c0348da886230c441c08312a3331a248cbc09304020aa28cac1ff04a9212648b8848a327133427b51918ada056230bc76b01ee133428f46118ed209342f58638827f184438a8616826f04fc1bb8136a31f0dcc1c0828aa31b1d54306518b900210943f1518987660a32486c50f08d9205640a890c8a131d8c284518787621e328c2c45508dd460e3b284fb876a1e32279c4f30e2e13ea8c0c7130e4a13c2444c91d11110a3e124863c85130a241ba828ea2ff036427b517d876e1e328bdc08f014d45e63248655145145de12885e30c7145d63a48784a2e728643258ad2a2e320b4499888ca2df023c05280a7010e021407f842d076644a28a9c48122a521f6498887a9027204c43e8294a2db06548b5c04f013545a62608e7ca2cf00cc130806e9107205444151658d0612d28b1c56f0e5d45868988294a2bf24cc43e515d808a02728adc04f22b30b9404e5157813a44c6898887ca2ab15cc25a5153809201ba8a8c2e30529453e3a38788a29b0a04043514b810e02148a4c3b3050d451e1d78452918b24c4462514586de225c4a088a2a28709d4043514190f624c4415513f809e027289ec27d010d44ae2188797225544ee4159139926220da89bc11f071944d64988852a2672154898c933107121c64908870a25f10341a08293077944b62658504a2571d9c2d287f90fc544a63b48249071907c61d781f102711b263b386c9224f094431f5125849218e2891c54d223d44861c8833f042a0d3a88fc0f70a3d44760308472a2370e4421e51198bc218823b9c75d0ee5) (ReplayFast.packedGroup 6 0x18960e983658186144219ec993003e003c1fa83ef137e283c06e91f685cf476c6c6422994fe47f44e541a58f2e1d9c29381a503a2171c2dd918b0fc61f7c1bd840b086210bc35f822906ca0b9c19e875313ca27f44f6864b23c227a41fe81f886cb1d744c9899d132e26944d683a1063e1cdc32591f4867b171c11486ad03a21d7429383a301d60b9c3a9874f067a282c50e8a29144a283c06282410bc2190c08891a70c410cf63a9874f03f20ff48f5895a85cf08a425984b10046008400f8017001e1f4435286cd0bde1cbc26c8545011225bc4ab897b00d24512114c023002e003c3a885510a7e1f44044846d0d9a25bc4bb8957129625fc0348dd2834b1e5c0488017001e46ec19e81a50e621cd439b873904521f443528ab3144a27ec4d48ae5150a075c2a883fb07c6022456789d9153601a40a18d9a845346ec3cb87670126024400f800f0b5e162c2c387e301be2b9455589a513ee275453f837306f610ac21781d706ca2a5c53282290286478c52241a5867a46ec3cb87670122007c0078527034a16bc2c585870fc61f7c06f840b085610bc35f82e70c4a26744c889971336263c4d6831f028607543258f670db23dba312c62513e227ac4fe89f713760c7c32581d901863c1c36c8f128c4b18940eb81d3139d18962888625139a030c54b462581d6024c04883410c4a050c06180c11eca299453f83f905262912312c3a10eba271c4ee823d0c96206a288c091011e3a5478881a11de10b9e00f800f01be02444c98a15142627944df8a1d03ae050c0618ef0834b0cf48dd87970ece1db43ae80930a4e1444205842b085e26cc3ef858f0b6e16843128993142a284c50589e507462bf41a081d7034a2084491870d0ef1069643088a3034a0dbc17382eb1fa918963cb87670eda14444d987df0b4216dc217842b08160cf48dd875d0a4e0e8431289090ef2248c41088a3134226444cb89a7047a03bc1b749a18f2e1d9c3ef85a123762bf44d049b387061e5c3b380170fba1afc2ed84c70da246143e887170ea214942b249a1874210bc20587970ece1d7429387df0b6e24243bc89231042228c1b7823d12bd2426217870d8c821bf437a86a906751896049808f067e0d04549899b14b627bc53a831f03ae1d4c67a8cf119a21f4417486d319f9144619e91bb0f2e1d9c3ae8527235e1f843f186ad0d7e1b0c2c785a10c4a0e8c57e851113420cfc1a089091526296c4f78753063e075c3e886d319e914460488a151426282c4f28a29068210340eb824106de228c45388211032212c4318111034602fc0a18191129d0cf68dd87970ece462c2d7870d12ae1d9c8c585a10a4e47a421291af0b1e1f8435f862515fa0e8c35689a1067a0cfc28883a5121126863ae8527134229a454e8af7047a10541b788a31156208440e892311ca1de4896865515d215448b949a18eba192c11f87791246208445188e1120a0dbc310870b0a0a2a6420b89f892131d7452c8a8914ea08f420a864b0682206e1b7877911461e3e4a089228e1b1cc439a87390fa20fbc3528a848c4b1d744c98991132e26b44cd89a7074208f420a864b068203bc1b788a31156208440e892311ca1de438285048c371d9c189875d0a4e48042128fb1235e15ec2e385af2376462c3f287250e4e1e3c35691e90d7e47c440d87330c36264c4c88997135a266c1d0823d082a192c1a0877912462084451890506de189407480ef08b614944d3461b8eba186c4f289eb13fa27bc484823d082a192c1a08821134224140748afd0c4a116c292461b8eba03ac30d8a1314b62a74484823d0836192c41089a1120a1c34310461b81d60e8c3ae85270682105c4d08a0b145209041b788a3114a22ac4108817103a248c48f88e50ef245e450c85510a8a287451084cb0e1e186c28349a187461d74484882111460dbc11f823d14d124261d1875d003e005c29388db12461de432a864b22e615442a28ae902062bdc26584e1071a03141d28a8890371d7451789b3134229bc5528a0316220e841a084170c960dbc45188a91042206c491890923dd29be049808f047608fc11e8b1114de1afc2178316a3cf0e843ae91e6a4030c4c8fdc9870fe225aa43bc91d10ed3ec67d8895b23f647a44af51ff88a60dd418651fb862647ec4a551fd818636328fdc425235e0e8c3ae852712ae261c4b3823d0e660d043c98293082a0ef445688af1042205c49188a50ef20dbc32a80ed12de15144bb51bb8122023c2d281c68a231d9c00f80170fc21f8c28891f10b4a46ea8d7c09301220d143d183d49c33386471e81671bfd3ec64a58313001e007c1f583f101ba0f64212809123d20cdc4ab91af08a647148fd8a7513da272c0e981431b1a3ec40ba8dfaa3f70e8c3ae8527067e1ce48fb89c7139a26ec11e841501d60dbc4518821112e248c1a88779018a47e632a89d50aa227428fbc0c11b1946be007801f01ba10943b38017089216ec0f787e30fca020c39391f1071a253c4b18953020603046c28545235d2bf607680eb13f1268607680eb15fa268450151f588761de48f9c8bf124f24a449351e98126023c19991e8a3e3008400b86bf0d8609528f7c7790e0618828f6d1b5125947ae4bd89630ca247828f4c6c30621479e135877923cb21dc48e892aa3c70a4c7b251e187421d7419f8739041e477e3bc834f23bb)) (q (ReplayFast.packedGroup 6 0x25ac40d89829353260c4c587ef135225aa4d3c0230966005c23688e70962024c04787d10e361c8c3cb85ad153619ac50c86fb0d9610b44d34a1986720cd413b828114d2293c50c8aa70fde2b5a527ca3f0fde293a534ca6915b92a6e37f86f506621b2c54cc2490c7529ee35286730fa21bfc37a871b0f2e0cc453d86ca952f007c007812701bd284e2108a1295131d4427c4a8581ba0c4a53dc24923a129d61f780e514df0c4c4a74a6994322952531c3ef01c9296e7848def02ca3bda52cc5912175291640b8860946717fc3974a2f818a3d0a514c0ef0996141a512d1dd06d528863b28a20943b02442d785bb0c362872510c3b523812876189819113bd28666d3919b2349284e122832f0619283e3b286750f0d27963b291c093b31cbc35285ee8e13139439745058e1214124dbc74f23a926b61498fd09353108c22949a7848a0c324d2c75d072e477a4d0c017001e04c4042499d885e1b0c122831691cf1d941da87470cf61e1a451c67b1b1d228633982368f1f1d7439b912d0ef21e3c470484b8da61f421b4c7531b7d0d4640b8899067e0d440638972862706946c641cb8da6183a074c0e9062602442af81cb03e60da40c8858b10960fb48fd484b8a4e258c4ab896f23f619541f891e112b5144621591ae86d302440f9808f06d2071c2a4855f0aaa149c05f80d30256144439b873914fd1446425875d0122144450e8a191442283c4f284cb01de218440b88e3124a44b42838779090236740cb8da090c30cfc8e945119096258c00b802308da1d7419f8351112e22644108817114624943bc86410caa19448b98acb13ea2b3c3b491d101de470c11d836f0836298a1b4c1f30a92157c2aa875d0122149c2d78191017e034c08e884b06d228745638a7f0caa0cfc39c877923ba0d421b4c84b0eba1cdc43088a10a2219543bc8923104223841b4836b15012286430873710961d7444b88991042205c470892506d21de432a8aca90c31cdc4258a21141e0da419f88e706a2207e40f88a090970e841cb8a0e8a23286453d83a106d70cfc1a843698b1e1d74048808f225a0da41b580ef0a2227d42d281c515ba108c42545118e6e1d74048808f12a6071421188610caa1de4492881711320d444b141cb839603a42a4855f0aaa1444189499b8ece1e5c3ef49978ece1e5c3ef86d10fa1144629389770a22255a0eac1d512d514464b7851112e5264e57787ef155521864f28a150b4a1fbc519484b8fde2a9a288c3a109961cdc3ae86550a2118960b28efe8a231de4492881711ba138a1cfc93911b9072e07481cb129d0966265875d04b211744ee8769073e26ec077912d0b1e16444f187970d7e1f7a1cfc091011e071c07985a5038a278c21187ef139d0966048808f0a0e140c077858f038e26ea0e5c1cb034a16bc0488259073e05bc7b4439f8122023c0e38dfb1c1a376c19ec19d12a509660b181691c39072e011855f0a92005c23685c70ba204c40e58259067a05a472c433d81223e6a12cc09102d605d47028e0708f625ba0e5c091039635ec0b58d6e839705d40b48d9e834b02fc04891db0122265a074c1a501d2262a08bd1ed022503a618980e90fd6261a074c94b10c20fd40d283130eba149c1d180e907de045c0e881ef12c61ce44ab894f1316254c060841d01d6096408891ed0ef1045e430811707de0fd4048808f129e072c2d781c712c603042888952839721841fa894f022e0fbc0e591f70451072e430811707de03a41fa84db0aa2266c0348a7b23ee274208bc86107ea007c00780dd07de2182074c861003e003c1fa80e907de0372074c8610a4e0c4c1d18625022e0fd4048808f07de0cf408980e901d60e7c0e589ba873f02440478017001e36341cf85af0112071c2a28afc867b218429383130746189408b83f50122023c42581c7084616bc0e280e907e60cf408a8993132f05bc0b181711c15264e29389cb138603148fc91e090970e8c293894f018227b407581d30229045e0e881f503de045c08a80eb07de26ec382c0c113d918961898861002e003c426881711321c1426d862503ea020c8dc46258e6e0e8c1fa83ef09b6007c00780df0122023c42585af038e1c344e5862513d914460e985109097136c114870d867e03141a8470590c2264c38283f5003e005c00780df13aa0fbc53f80c101060e7a382c99313360c4c43081a50b0e0fd41d1870513c61c341f791f7151d1c161fa83ef0aa2214440e892d07461d7429387051396274439c86550ef11c1629f85510b0e214440e892d1096208447083a30eba0244047801f001e149c1f780dd23ee2a0453d80ed0caa1de438289970a0a163c0e3499b90c228742c3833c9327255c43081a50626005c007808303de07d42dd85c710a22074496884b104223841d1875d003e149c4c9899b0ef219544b9855107de29ec4fa89d101ba03046c2499b83de1d743828739132e0fbc53f49978a4e14fc1f78afd13da2a042c885049327264c1f78739151d264e3ae852710a2207449687790c8219444c7d1d9161524263b4865f23a121864b581a50626206e3f7898a8e1b02fc3ae85270aa214fc56e8b010caa01a4076811310962144410881d11c224b43bc87050e6a141c585845d23b2197c58a461b803e003c06f83fb01c50b9e04881910fde26dc4f181d905cd069618981a50c35) (q (ReplayFast.packedGroup 6 0x13ee33f84fa903b000c0a24819809e118c04d8817918e248441d461b9182230c49e450792a6075c4a544c982560212173c941115906960d2896f01d213240d2822905ce16ec2e381d111ce12c4011801f0a4e157c2a2867d09b2141c40d83350632008400787670f2e44ac4cd86bf10961f8c40b874f081608dc8c78067129625ac1cd8afd109d141e2648023003e12c42a284d901d219f411485d10b76171c010800f0dfa1bfc35286a90a0e1d9c3cb86bf0fc6205c1b98381046e0a1a283c22901d2069417388188a0b09141868373050d0c4e5278a5485cf17442dd84b30042003c1d6833907de25bc33e86fd0dfe1a943548237050e0e2412282490d961efc8c54229834a08a4263896e8453069426480e911ce08a4189850505ce157c4b745058122023c0e385db06cb162c0ea42e7812216bc173861b032606440ea4229896612c41fa83ad0672114c40e84250846176c11485ad0a8a2742189c0e9034a13244738023002e149c1b2858f0b5e0b9c1898aa715ae2b1c48682590fde0e745678add0b4214145658ad301de190c3c743138b5e02442af861b032229ba173c5af01220c4c2af861b03220b9a189caa715ae27d43f7912b15b90b9e2d7861b143a0c4c4e789bb22560b9a1b2c08f0122071c4a985db0b160694264801f001e253c4b9896f0abe037c1b2894a834b03a42598091011e06942e385c30b5e162c0e3881d03aa141c4a941d583aa253a40ec3ad0672114c21284210f9e1bfc37d866b0d9507560ea89528a0f20747f341a581d2239c0d2898286a305b477b4229803e003c5318312834b1324007801f034a0e8c1ce8397045225ac1fa83ef01ca0c4c4e542598ce64762114c96b03ee252a0d2c4c901d2007c0078527034a152412c850707ea0eb419c80df07de08a40e881ef12e6258c4a9894f0e6e0304075811106a22132114c3ef012602440478453062608a42118421083e0fcc4ea80c51376271c4e689c305263c1477981951d2d141e0d285490ed6132407488e70122141c30d83130322273c17387970b421f8c4d9899a8a0f06940748507103120863358a989033239c40d45078b761dac23a80170f2e1f8c4cd837307020e0c35f91850a4a1c5c3e8884b0d9a26841464259834a15244a541a588ea132407488e7003e003c2938565034a0744283825914ea206a12cc475002e008c236801f0962136400787670fa61e5c282898f1246205c41080e511c20c4c4ea825913ad205e259802300420d0c3a989d90fa1141e07484c911ce11d42b281a503a2005c011846d0122023c29383f503220fec1fe83e9017e04742838905225607144c9840b085a1cdc40b87ef149e29dc5498a5f06d61e54149889b077a206445848178e6e02440c880bf07f6263c5128a8e8a0f07440488191017e0fec23a8017004611b44bb85070fde263c4b98963124a1cdc522450781de02440c880bf07f61d745558a770e6e218440b88e3124a44b42c8898e834b11d400b802308da132407488e70aca024429381a507ea07cc0c883fb017e24b44828507155e2b8444c8a80920b11d400b802308da2412496d12b103524160488191017e0fec4f889f713da22663f78737144a263a283c475002e008c23684b1032603bc40e8fe70b5a1f4c282898f0a0e24943c7881714fe226439c836a903b02440478ea90a0706847b441a581d2132447384750aca0ecc2588093003e003c0d2833903ee114c21284230842107c1f783f30b5a039418989d713c626ec4e389cd138616444d641a588ea005c011846d099203a447385650eba149c0d28aaf139e2aac39b89050a0e2adc3bc845d125a207447284cb0122023c514850313e2163c0f681c6920b02443b4866b049247444d48ab2834b11d400b802308da132407488e70aca149c3f7898f124624944108817120a23744d3899715de2c044f18a050e6e132c0f681a509c5265e23a8017004611b400f84b109b21d74049808f0f2e2674895850513d626ec4fc8507132e27f43e8845d04821d3c31185e113f5269e4708475002e008c236875d0a4e269c4ea89d713c628a4282845d13b9263e3ae898f0f2e141428387790e621cd439b87d10d4a2b92283c64123b2141a4c7c75d15de1cdc3bc86410c9e263a4d3c75d0122149c47089a715de2c04514845d162a19ac8ec8b0b1353193c8708f9f02da39724d3c8e108ea005c011846d0eba149c282897312ee25fc22e8a28932f1e5c3b3875d001e008c2598021003e1a9435485ef0a0e265c4cd919d0b760dec189872f0ea603924cbc6ad0da61b3484888511496291c51b85e104821882428c31d12bd14163b3866b0d7e0a3a264c0e911ce12cc01180170a4e1d442aa85870aa214fc236850503a2174453d84c88a0f19243278b028993260c4b78977129625ec3ae83a301da193c39a8779124624b4410881d11c2214408a8111017e13e4264850708ba11ec4bf866b2195212e3cb884b133514162c385550ea203a428285db132e239c00f800f1306262c3f7896b07ea0fbc542894e8a0b14fc00b80230aa211b42c385550ea203a447384b30126023c293858f0b6e29ec4d386a913522674288912b130625ec4b7897712b6254c4a5895f12ce1d74327873501da105c1d182930ef2248c41088ad11c214141de49a981d214fc47384b10b5a47144d483391037) (ReplayFast.packedGroup 6 0x1c140b080eb0122024c0db89910e321c4c1b083d508052676373899d1c9612dc723499d82da12ec84f499181aa1ffc47088e513221d942dd85c10f11265e04d899380da20de41b89311045264606a87ff11c223944c885c1212d2646075894091cb386c0b68fda91c31c140b080eb01aa12c42c684eb09de23942da85b30b4a33dc470909691cb12c40b0858d0e0a13bc27580eb0122023c0e385cd212e23940e7838508622382472d09701d60e2c3c489408e0b1ffc0b080eb01aa12c404788e51c3632dc6ef8ded02d6392c2c685c70b6a1734726909703421c144a0497786ee0dcc0e747058122023c3a5878906ee0dcc1d581cf076e1c124a0d1fb130524fe4f88a030fe227fa472c7ff01aa05b40b48f311e0e172c25d8f2c91c31e2440d47ff812238043ff84bf1f191ffe0488e0101aa3d9c2e588e48b731d943c487870cf603a2075c0eb0122024c2dc90970ffe261c0fa81f703de253c4a98449088a23842e3893f12ce0d1428883d513161c6c38987eb0f12260a49fc091028624b670088e589763e22470c94f0122003c049801f11c215f44b988e512ce050c7be8e0102ea3bd406e835d07d63dcc482c2b912b52396048800f0126007c1a2851107aa0f5c4c587250e2603743f584f50aa6260a470c94f0122003c00f8e4b1f1a05a40a18f3112ce0f5c06e47058e0a264220dc41b13d522b60378809924220923c6c765076219e43c647ff81d616e44c385bf0ba220240fa85cb03ee07bc048808f098e1ffc7618f8d215a22ae0d089528fff003c00b8085212e1ec445588ad0da21b8c4af896f1b0e075424487fe915b02447c9816d129d22ae84b8093011e0c44210830d0da21b5c1c490b12152461c3b789829013261c2dc909701d602440078093003e023c7008ddf1c6e07d42df85cb03ee07bc7268e4b03421ec44dd8e5102d637b406e83d707d627bc4f482930da20c444f5467f8eca1e322dcc44f01d50d96455898681d73f5c06ac0eb130e0d9406a81d1101219fc4a9441b93d20a4c4f7436581aa03ac0e8800f003e23841b2894f03a624b44c3894b0b5e16cc2c383af08a60fbc1c180e502710d9606a80eb07ea261a0f8c4c121610756049808f11590356075898701aa02440e8808f038e1d140f881d506ca201c84b43658fd2206c114c765229d07562dc81a5212d03560f880d512d6425c07584b103aa23842d6898b0fde1dac2838983130e152447141d583a2281450187ef045227fc3b288e30a0d03564b585070fd203ac0e880910836254c0ea89870b6610440c88805017e0354069898312e6258c1ce8737120907c63fe81f103a246ec283896a83e3425c0758987034a07448dd876701d6254c4c388e103e21684471836511ca260a1b2c1d106ca177a472c4c712ee14bc4b748e3876e453a456d0591d8e0ba485947ff8126023c82a8ec105d242aa237c4250ffe114a20dc1d10122023c0e388e281d703ac237896a83e302440478ec1032a3e2a075c99311c2250484b893f08de074425880eb08a60e14212841f0b5a106c45681f111ca16dc4c5894f0fd6362c4c1874b0f1123962ef894f0a7e362a0f8c98f012607c44af8967129e0fc41f6818f0b12256c4b189730526031478f48ad83a6252a20dc93f0962264c470894103a203ac22984250b5a0e141c190970f56152409c841b02c224b42c684ef0f1222ae4c187eb1315106e4c988e112820414237809103e2106c0ca88ab1f1907c60f8894e9157024425f8e008837023c75e40eb9282425c1d680e9074a0ec41d7838f03a2263c4c988e1115a265c2ef898312ae257c4a589630eba1fac11e841b03a603ac19f898b06de253c2d088ab0b1225dc47d89730a6623948964997875a0e94010800f012616c4496895712be258c4a783f107b6256c1178967041e0a4c8094993927e254a4c7c093011e10848ff494188de2502496c091125a38040b98f8c877f0d040a183be92ff0d041df493f88de24fc4a0c81112d524fe0e8846f0cfe25aa3a2c091011e0ddc1b981c48cff0244047867e88df074423790970fda1d1445dd1bb13151d163a289529097103420989ef0a222812237c7e90e8a11bc0e88091011e254c8dd81c70b1e16e44c5875f0f22212c20987d9129624fc1cd8941117610f2425c98b0f221d7c04881d1011e071c2c780f3038a0dcc20584290272259c42587d90682253c4a18939115e0efc496c16502ce392a425c091011e03cc0e2840b038e163c4c5884b0ebe1e443ec88bb1133250449f474588de10cc0e880910326104444c87e90a0e07540c880bf01a603544b1897307221d14482c36b239e10f244cc46f212e1fb43f888e1113216dc0c9843303a2024401180170a0e07544c589830322131c3b385a101aa25bc236917d12ee25cc29490990cce11744bf4899832607442ef91ad0a0d11be0118021001e005c44c89050b5e16cc84b85070fda1fc44c589830ece16841db917d12ee1e2433d866f0cce19e43a68957046a25ec237897f12de258c109845d2041241644c88e392a62386048808f115a3e3c0ca8ec4915b02440478197033a3a7a44cc1d10122023c8dd81c70b66425c3f6898a90c31d941da8786909f06840a241f1831a063c2d7896b12960ebc0f8884d8706114a425c091011e03cc06981c512c6108c88d896a8cff108c22983770389)))) (q (q (ReplayFast.packedGroup 6 0x292e31782549407000404e49a58342213c003809a928f009406e493985ca1ad249bc62d230924ce137827f071924c602f80a49253024c02c845515492486029916e923b1c6c52548fb8e7226923c7c52b0f1d22fe04988be918300ec46048df82d235b23ecc75922fd1d863b091188c471d8431146218ec218821e1c34107851d8e3b1912c8eef1d743bb477b8eba1dea3bac75d0ee91de63ae87788ebf1d7c3ec47d78ebe1f5a1e0c34107810d3619f834c869f0cfc1a74353867e0d4a461c093140522de46188b6914f24a445348b99252237a442c8b91109217645c885c908322e4420486f926621ba42fc8fb10bd240648e8900910f2474443470f92721c3a487c939126d23fe49c88fe915f24e445748f791ee251a485c921121523ae49088ea918f248446348ed9262243a454c93111d90dbe454836e914f229c1b748a5914a0dba574c091011e071a471c76511c51e36406878c89f71d9427d4a998ed22a62410c76910411d1626a874495cb1d9c8ce4a0f876a283a570c7692385198633091c695bb1da48e84ad78ece462a569c09123212b3e3b2917c95971d948ba4ac78ed245da147c769051d056e048815a82af02440ab415d812205720afc09102bd0ab604982ac854f024c153447388aa11ca235c45508d502ae04780aa9587115488e47df8ece1f7a1eac34507a91f9e3b387e68fc31d9c3f042ab81260aaa157c093055d0aa604982a882b302440ac44d988ae13623c5c7650f151e1e3b287868f0b1d943c247e58ece1f9205ec34901791e263b287888c771da431d4abf8ed2449a31fc7690c7d18de3b4863695771d0c89049dd8ed2449231cc7690c7118f63b4863c88e31154238446d88aa11b22f7c4590bdd082e1a3820a8153023c05440a5811e02924d0c76b2245239e3b5911e8a3b1dac28e45258ed6149228fc76b0a3d148e3b585229097024c4ee47218e422682401c80311cd06963f481a48c2f104442540e98fd203a22a1c5430c2d2ade168919895671ad4557c597122f2454479c91711e52aae1649196954f0e34092835901b92a3e2b58a8e954b00f4100802a95430be41c6491991ee246254ec7d50d692a6e02a8057071926b604989ac905300c4085806c811b22e4414408b811600340464a9781261a3c17b82a894ff01244ce4239809229fa118c239002608c2053c08f00ba0c240534a9383720e32547c5690e5d2a16141838c90ab24cc42a49dd8d222772540c03d04fa08e253bc08f0ae606f453b482d926620b253fc10f08fe01b253dc02f123d26a604889a894ef056400c80a494eb1e842e94a6f86060e32534c05314c700ec0414a55821e01b2527ca0914820c7c51c4a4b8e461a3431d86ca8a431dac26685410a41291e3b58520948b1cbc4f784590969214e42980cb1262210a44ac8b9112928660068a18923f098c8a9470f923e1c3a514c10503b5287600d82329433006c117489b81e6226a422c10f03b92096499884480eb2484412807380ea000403948479242211a501c4590d2212d24fec69313f71a4439749f990a624c443249f780a645ea436c8b910d927be346868b0e5d27b611a8359071923768eb88dc93c7009c25a49dd84120aba4ecc4590e5d275e34784b493ab080411749d18246021241ac8b9106921a648b886890f721ec498888a939b0c1c34791969397024405991909367023c02980a4935b1a3c15749a9816615cc0ac49a78ed61d9c2d649a186fa1cac31c499d805e01ba42cc91710b126461678201046525ee16a833a91cb0d241a3802a912723dc44948c1850604a404448bf8d1212d244dc087010a0ecc09c47ff835e06cc1c647e38f421d9c3fe859d0fbd1aee35d84b48e8b03ec28f47058ece10ac8e645d38ece1f8a220c3b505190756075800f003e05843ff870503aa0d5c20180dd0a2204941db874511c2425c472895283ab07542e984411136202c4ff489b8ba623943ff44418ba607543ff80eb1136110447289f09137174c0ea87ff11ca280a220c5d30fd203541ce84411182230c49e88bf1252226c0ea8705017e1ffc399836b12f6144447289ed140a0d741ef879113d21ecc34b8b1c91cb035404789911d4e23940d085b31fb9264604785c10b9a26440b68ec3034242b24c8c08f1bbe0684726497b8ba61fa40ea87050ffe058407580d50126023c202840306ba0b7434b87bb0f6615ec0b6879311ca377c4f781a10b8239322e9c1d50ffe03ac84b85d3127e050c470851115262a943f88aa091c32aec4d38abf0fd62b0a2e9c70502c2003c00f87650ba61e241b0874b01c9174e38287ff02c203542dc88e50aa62a5a2dcc4b109d616320eac0930e0a03ac0b080d50ffe2384472899113420d744ce8429080a0b742168381070a0d8435385b90dc21b3c14381d50ba61e2a0eac95f1306255c4bd865103a916e607581610e0a03543ff88e111ca26444d083610b71269e3f787f11641267638280eb02c203543ff88e111ca26444d083610b72024c38280eb02c203543ff88e111ca26444d0835d134e10144ce82dc934f03ac0b0870501aa1ffc47088e5132226841b089a70b73425c2dc8940934f03ac0b0870501aa1ffc47088e5132226841a1809301220f5400f800f011e073c08c80df0ba646024d0c091001e007c047840301ba10a408c81ce932303543ff88e111ca) (ReplayFast.packedGroup 6 0x4bfe4168096a5d700d497552fd8972395297dc0fb00554be61a38209151d4bde100803d04694bd625d90c8a5e71304978c4bb21994bbe25c8e78a5db18cc23952eba16205a442c8831012d4ba625792e78ed21d9c36552e58eb236fa971c0f900554b8625d90caa5bf10b421489aca5bb1e4493387b5121e250a96dc4bb1ca54b6696992d789724b5625d8e5e987b17cc61e52d3a19a4b462608e548143013c05052cfa59a370c24090b4a59b11e42438dc0a567120c95952cba192068476652358e7248d2964c81f12794b1e86584bb1cb94b1623c847d21894b0e022806ea583004c15652bf80c2461295ec4c119754aee01f80dca57313046f7422b845604fa95bc327249e44fa95ac4c11a8d4ace23c90b6a56342fc8498a7b1b994abe0de89b2a55b017c48652ab80b211b24ebc09313ad488e1729222a55312bc0aa82ae81fb03f40798084a54f0214043889b048a483a952c01d01494a8e3ea8596906b20d448d52a183022b4a230c4ff009e118294fc68905594a7616f917aa53706a40525299835226ca94bc551093d4a56094929386ae0372948c15d251f0094156528d80921182945c2bd16854a26059928787960572942c4930112153c2365283845e08cc3378d8ea5031cd43b9527f8d8249f61288638a4f7119429083870c7549e62b9815aa4ef168456b872511cd1e6e01588e504960e323ccc7990f3612d293ac00d003608da939c30b036602a2938c2e3052d24de24a8059126d49be39c8778a4db1e544bf526b8e7a15f43da526980be45ea933c7910fad499602c846d0a9202123fbc7f7085e1b0c57251ed8e6e14dc08891ed0eed498e3f69261882610fa64cc6bf0fc9325e35d87e098831c4438f84f6987f325c6208c3f0c8630f264bcc990ca2192c64b4c999936191c64c4411882247ce3f8839d0eee47cc21f525f8f2e174a92ec5670969496e43b889ca45b48b4581487591fe21d28ccc031233149662b6815c9c8f391c4115257836a029292ac7290d29494e42088d8a4a30c9404f924fa272222a926c19d013d492e318838ca49315cc0e652478d1e4552922c2e11bd926a60de89a8a2431a3c8904d8788fe361a921c611055949060e080a4a47f1274045523d9082470a90bc10f242d48ee172809ea4730eec14c492180b24614490846ca46f016422a8493121948d61cb8774a4670ba489f51ef832a013c05791eea46302bc8fb522f8ada0734916c42902b948ae8ab8cfca453243c3d9522783260772912c049006212045908ec72331488e0ca9221813e487e359921d923220fa44dc89b0109486e0ca8afca433474c04f5217808a475a42bc8c710ad484e0298aa11266484a90ac38d242704a4534521181fe148a542c2711509483e0998121071948360b281970b2a23bc4788855118e0514003846095430294550917aa417139c8a0520984020b44119520780a62c2a537c2ff14dd2a862168aa0a40b00f40299142a40713545235201830a02cc0ae4d878472012427f8d86a3ff145426c51fd843e00aa8fcc373039147de0cb8144a3eb144c1c64a9383762a4a8f8c195028a27e40ee51ef9c0a05128f5c129153547a6102838ca3c7006c11a51e1825a04741c651c189ba47028efc2e9225a476e898809ea3b311548b251d7833a470c8eac1dd23a721a441e505b8076416a577c18515dd474601e8084a39f018c1c651cd826e2c928e3c1950135471605780caa387067404d51c18212032a8ddc0b3237300ec275812b01bd142e28584d8a35f08041648232a35b0ba404f51a78f9213bc2c651a58d0645560489154a33b08242f7519b84c2454a8ccc10700d94646122830ea3170aa41568245230f109c18a517f85c202728bec849106145e63a683ab0f113b0e01e8ec2a2ef13fc8a24c938c3a324a8bac3ad050d45ce0d0809e843b0874015516f81ba1d6406f5161836a26ca8a7c0a70ffe26ca8a2c61d08bd450634386850e5d44ee0578169109d44de1048612a25b0ae467e512789fe118267ec1fd19f9449600d8082a2472a3c39786870969448618382ae8f871aac3e186fca23f35ec41b806a81cf009411940e181ce0044070511d8d120b34154511b8aea1cba88cc307156d42ce48388ff0bed42c60b48dfaa157068404d4cf1832633c2854c4ff179d427e4998082a13300dc0fe80972282454274bc2e11fba20e4416915f1d2e025a42dc85b11060a5282ad13b012d1f9e21587a30fcd28ce3028a32a043178c31c4fdd85c244fa7eac2e922b93f4602f82f522f53ec6052805b07193e4e266851e9f1f1b943094f8d85ea2ada7b7c12f226d3cc628d81029e0f144c0814eff84020ab277bc8f311913bc632d82110cad3b1e46288229d8709f40414e9f80b2021274bc00505293a561c68e5181f203f40154e47a272026a702c859107a026a6fdc0af028937b68b080a09bb71d5427c4dd3803202126d3c1fd0529367e316846a9b3701640154d8d8a8611b26c5c3bb0559361e41188c508c1361654d80829af701148ac4d6d82fa2c0a67ec2e9052933de21f8cf5915e22f2678c2df015533460ff802a928b22dc4a24cb7823e24ca553c03f154d2c8630e8462963b118c58ac6b3162324644654b0b807a09d40414b0381660562531c12314c52c0617e917a95fb011404d4119823204941c64af780be02aa577c0b301bd)) (q (ReplayFast.packedGroup 6 0x158456741c18de21bcc36f90f121f243dc0e08dcd098e48cc4518ed705f64bdc9bf90d90ede4d442df8feb021e2f545678b34a6a343e49a890f6a6ff43dc87c85b726a343ac3f287d517b14bde2408489217e436402f85b721d61f5455948a38382373436f90f70de643e437890f1008a228c24490d90ba216dc9bf8fea914707046e680450dbe43dc919832d05be131c37986f121e2228c5ba809d04c220fc41d90391232231c59090bf18622dd487c90f10d661ad432587d517aa4bdc8755233898e07046e686df21ee1bcc87c86f121e2228c9cf939d066e4e3c76b8ba124662dd417490bf04c241a4618903905520a9c349841f0fc22f643ea90eb0b6e4bdc9c590d8a46743dc878845b0c3a4d44466884127062f4c91982610c6e41a481c85e915554e3e87b90f124d245ec85f805d0c3a4e3a9cfc481091242fc86c92690ba216dc76b8feb21d601149be539d867643dc878939d217e49a476b8b7517420984174939ea73b0cec87b90f108b618749a888cd10824e7476b8b75246609849cfd069059240e29ced17b00ba4e3e31e8bd2a5ef11546c79283046200344868aca943b003450e519b907e246435a4c31803618448c24c2f890218749a88b1591962464358478d8066466a231cb1526a1070636f90f70de643e437890f11146351c6a493990f1a0b7c1968e5f271e41a461784750932123c97b90d9217e3b5c3b7805313661acc488891322be231c485846308be195c00484ff0be20a5487582b9038240e45508b0b075208c2617c78d0de243c436f90f727321bcc87c88a3011630bc3b790d9273a2f4c878865516f930be451808b271e41a43c6832d1cbe1bc487886df21ee4e643798c3121b204cc9ce8bd317e643c46c787870e9208c481c82b9185e194c63a539d95c201649c8c54908d930c60458e5f21e243dc9cc8527159e30c464d8c6715c20ae402c9039007a021a618ce5f21e211f485f8059010e461401e8ac720720ae463b865318614e3e3c686f121e21b7c87b93990de643e44518d471a920bd417982f11dae4bdc045920f159e43643b78bf316fe2f545639390a5ef0b7c9ce90f08f1b1bc487886df21ee4e6437990f9114627dc76b8e5f25ee022c23a8499091e436485f876f009e2c8446588150cae17c49cf82e920d21e3481c8c79807a46ba3c6c4751de20b2c36f86f106761e3463c938f0c6d4e7e4fb8ed711461b7c87b86f121e2397c97b808b273b123c85f804f08ea2c84466884101394e6e3598885910a246a9ccc6190c3a42fc9c9c48f263701648c252f793ee3b5c36f90f70de243c437988a327264e6424c813317422dd4174906925ee2f54328864b17a22f4c09f803d05924c6c04352f796ea363c3c38baf0e922f4497b821320714e6687c90f121b22b3c9cbc76f098e2f529c9c4bf21c6170c9c953958bc618da9c9c47521f243c486c8acf08fa1dbc85f8059010e00f45bf813f2723194c5f7538f8c2217a415448a391464e3687184bf1cbd4e2e3b78bd491474b5486688a32713172c7f55387854e00940ae48a39cbe228c978499d832a051a451c3350662095c37886f30dbe43c487b899d217e0a3c30e8b952706373413a9039027e2fb410a8bb111462fcc3279385898e2f4a9c1d153005e397a9c0c9f71dad26769348ed721ee43c44ce8dcd04ea123c02c813f230a277430887150bd22184154906905d22e845d2864f175126769348ed704ae01149c0899d1cbd4e0602290f721f243c424490d90b6e4dfe875937da3861f540ce883d11e6165a4ced0f7005e391c0ca8fa103262674411913923863f5487590690ae64dee1e5815f004a0a9a8a9c0490902454c7638b20a6f3014c13f826f0ffe02aa9bbc1952432077a0d3c0b7034e05629bac03b05620afc81c820104fa4dce1ae822ea6e30b3c8cb49a9830626a29b7c189089e10229b6c26d03fe08ba9b5c2db0d124d529b4c60b0c061cba559c0a522f6064c16f8ab2a6cf235c46789191152165c2c9819309fa02ac23982df26cb186435b4353872e0d4a9b1c3a901b204ea9b0c23f0c471784311535f80be18cc8c2535d87960aaa4f1c0910aee0f3c4f1535b85a23bfa9acc2330462080c1af872e9137014c44d89b2a47b1184027923d11994d5e0b38144a6ab08041e582aca6a712bc350858ca6a30124231534f8872078a9a6c201054d14fe29f851ea697197c5635349836a24c29a3c567117d1d8e0778762a68b0e5c3bb51cf80c2473a9a1c0250026038a8f2c26723ca1de29a0c201046d138626584e0a67f4b54866533d88aa12d299dc05f08d94ce607b8a46a66f0124893533591fe24924f1c9e302b94cce5ab8b4f0a562d428f1c00d23c54cc60128234a65f478c041532d8cfa0a22995cb25168e03145a7532983422bf2993c7cf0f9a1832992c18f01c14c8e29b87370eed4c862c387510fa1238e2b088e2a63f169421887e4a63b092404344a7810219f4253531b807a006c02b805915ba08ca723c0451c8e01ba98cc4bb1a614c5e0c68404a62b121423f90b4a62742dc988c47b21894b9606c92e4a61f11fc85e40f181ea03c4015530d8c962f4a64fc4c1193d264e022899301394c2e3609184a6130c04182838ca60f4bf472f4aa5895612c455253058be63972981ced721d63e844d2d1352272269246ac85911a94c0612f825d1b2d) (q (ReplayFast.packedGroup 6 0x4362910d33f0db643dc0238dcd0dda43c49cc93b71fd6067491053b7a76e4cfa9e2c25106294f0e87890bf08fa2e845708bd2a7834cfc0238dcd0382424c23a848f093642fc87893bfa2b6013c40b8b20a77b1adc48bc9170b254eee143808aa7732b3c8c1808aa767210447c53a9898e4cfa427c17f02b102860d0884f226602829c4c4fb26ff2b3c04152b1813e493c193528786ba4aea4cec855133937ee01e835504f208ba4e6c0850cfa020a14bc1fd22a1011e72f804725e1076e2b69286808f0704849938d052e011c83482e31bf643dc36d938921f1011e4e681db0382019c1448047212643c4131938d0b864ea24e6c29705be070484981db21e2098c72f802f04020b3c154868f21ee454c17290bf24d23b5a14bd38d052e07048498e5f03b643c4131832505620afc81c82b520d24ac476b89cd26fd4ac672f81c121260a5c0ed90f104c60c9415a9069057e40e410082b106524e349d990f70db61a3c87c82a9055a4d5421c86c1060a0c041dd8fa11fd6063495885b521d54ed63e6872ea563424c131802f00ce351c6a49329034220e441d8e4710aa202423a913b02964ac47a280ad257e2a9a9d9c1c103b64e349d7c6ad26ff172437b41db8dae43dc0e0909303b63b5c17280450dda43e49c6919b0faa4cb62d890eaa54b15b40c393ae83b71bb487c92a5271a0a5c0e090931cbe019c9db8feb087237ec83493bb03264ee48bd82df064e0ac404a93b30022005401f8f45020e076c433885526fe4ed49968fa1095e0a8c0ae53b38382424c14b86ed21f24edc7f58439277245ec16f832705620ca412b93bb085a37ec83482ff254a0804047822f27660d5407c845312da00aa9dcc6ed21f24a940e09093276e3fac21c8dfb20d208049dc53bb8dda43e495281c121264edc7f584391bf641a410080a52773003402d805d27654ede2e5938ca54b4e3414b8e5f0382424c81c92a5271310e49c453b3852e397c0e090931a8e35246fd9069254a40e416793b7275b0e3453783c5054d4a9612e82bf065537ee14b81c12126397c15a8dfaa513060c944527180be00aa14bce5f052e1a2e25f90e2852f4eb44459139111a457c72f81c1212612ec86693b31dae4a9414b8095277205840478d471a9215b40d48feb02de3d14059835d007e057407283bb07960f3c27784e720d21cbc938845921ee1a2c25a4297a54a0a5c0e090931cbe2234416888b22724eb49d98ed710aa00bc0338d471a92025c15882b520d208049da86930d2212b4257932d26fe3e841e5815d03720a9c05d8a6f0e5e0d543e68406a6ff080404790b1028e05147a283bb015a00fc15380a300554a9614b8e5f111a12ec8668855254a4cb60c781871e8a42c47d052a59cbe2cfc0b085cb1fd605bc0b2937f1e890a5e72f84bb219a0704849888b22724eb49d98ed703264cb414b92a50ada4ee67d0816527114a9604792a509690a5e72f80950382424c4468193097643344459139275a4ecc76b888f1012457c03384af277241a49dd9271052e43dc16f86d7015643c402f92b0a77705840c983bb0286056c7d053b9895e05840c982cf01520a8c0ad8fa102862e22996c1c12126397c017888d105a064c25d90cd111644e49d693b31dae223c404885500ce351c6a4809705620ad48348201276a4cb405582a7001a017c02d805d078a4ac41c690f1276f0d5413d822ea65b12bc15185b121d64edc0c68187265a3faa9dbc19302b63e840cb9388a76b08040e0919726aa0ab417f8fa10776052405680af1e8a0d740c7803f01ba08bc11b867323114ece0228d7b22ba45fc87b82df20d21a3c9b853ad911a20b40e090931cbe00bc81c82bf0976025c86684bf21c64eb49c453b18a2618d41c653af8796056a9d6c16122be05bc0b28f451f4202cc2b6815d07760f2c834829983fa0a629d5cd7b05ca4e929d4cb75091243629d3c2e122fe4e969278324a7471f548cd4afda3a62bf29d0c2e106494e7e25686caa65b065c7d052ad88aa4ab28dbc433081137ee0e0909306560c9c13182e321e21b5c87b44638c3a0b8c2314bb1815e21540a4406f82c637ea023c1c100ce4cb49c1903908ea00cc0e0909304ba2dec26390cd098a235c4698893101201bc0398045008e012476b90bf24d20b7c1948bb1073641a418386f90df619042488669100e1ff486c8b7d17022e0c0878623236e498a5d8c25d27412dbe02f81c11a8e35249348931085a2dbc249846d230a144c3608251071a483c04582830dee173c37c4b6fa4d224c4216819305be017c0e08d471a9243649cf8475092a123c87890cd0df20c1c05386c120d211cc27e80ff071a4e8c9d29039007a020c0828f6f075204a47f58f45098a234c46c88eb10da14f429d81dd018e2dbc3258bb0a74b070484982b304be204a9d1d0690382424c12b827920724e86159881383fa0c94409888ca73f49a4498842d0326017c0e08d471a9211b48c2892101fe1b04128802d007600f41c68e5f1e8a40e49cf808b0506277437b86f90e5216f428f539f8382424c15f8d471a9204147b78feb02de025c418886903b94e760fe82b90d66221414a536780be4d9a8cdd19b01394e3e02c8086a717013c59041c18382397a9c1c671027d4dfe4e58fa0a6a312b401552f785fa49a20ccc04b0332026a919c12b011507060e092f09147) (ReplayFast.packedGroup 6 0x27860a48091145124fe15c835d1eed22ae20880c902da24fc15c89bb11560d7482149bb86ba3ef2455c0c9011e07b42da88ab12a524fe0b6814906261eba421c9670f8f050c4a947af8976441a189c4110192034c06c83a9096216343a983e30f8e0fbc1fc8789147a050c4f4912b03da0c4c802441b8122024c7c281651c75104674d8149012210440b28a2888233a6c0a480c901a6036425880911cda38240b38e730b1a1f3c977433d9c7612ec83941498192034c048808f02920cf47048411038e3dac2d88fab02e6253a208c1ed02910cf60a4833d082207b471044119d360cf40a4816d03da024404781c70b623ff219ec1490122023c07981d1038a0324069842d038e16c419e8165129d0cf6049808f1c76378c7398167138e0b841748e490dbe39ea0a4c0c901a603642588093011e0524208833d1c76378c0ca89bb02ce39cc1ae858d1c5e1f3c1fc8e79057627a219ec411067a052406480d30752023c42181651d2e26ec58185bd1dd2106c4f0836106ba1e2475889df05721fc44f8441b8192034c047835d07f2106c7584411867a052406480d301b212c4049808f1c423f34208816d1ffa0d742d8858d1f7a2c0c1fc82b913d11046049833d1f9a38840a480c901a60ea404789bb160616c42de8ffd200a24fc4f087af06c20d743c48fbd13be0ae420889f193860fac4e7493f81263f3471080c901a60d741fc8fbd08370ae44e14149812238240a4809301223e1470480c906ba3ddc15c833d1ed6023c75180d301b212c42d8858d1f5a0fe40ce89e8867b032406980d90122024c2e5833d1c123e147d5894f12e615f44c3835d1eee0ae46a3433d81920cf41b0808f1bc6024c71d83a90baa16fc0fb8e7d0f1239d40d089f1127e27fc1f183f90fde106c3fb8a049d370324069894e867b172c19e48ab85720d7475881a120890cf606480d30126253c19e816d20f60d7415c9042867b253c4ad895302860f7c4b34149897e3eaa064c0911d363bec064833d115605242e58fab02ea253a74dc14901920cf445585cb129e2dbe0b4816d1ea5032619e88ab075204e40798b6f01923a5c7868169129d03260a4834b020a22ac19e83a902720e0c1c380f316de032404784c10dd63b9a064c8430126023c18680c89087024c0478fcd1d2e3ae2064c08f10863a6c7608035015e05a415a80c922fa025a421ce971e1a3f640b488429d2f05940ca89ba96df024477d8f6b02de253a421c2e1138d0cf60a483a90122023c4218ea303e604e47b5819101e616c419e8fac935b0ad44ad484382920ea4049808f108607cc09c8383070e26b2421c3f707c222ac0a483a9069607cc0b081050122024c0478139032203cc2d88b0308363c9c83e8eb9006a02bc4d2884301912c0e5818eab032e3b8a581c1a1032a3ffa455c14907520244049808f1be638ec6f18e09115604e47108383070e03cc0b1819513760f841fb841b135b0c3436f8316915702447048df3029222ac0b585cb1ce522ae0f9894e82932c0c04881491c1237cc4d68b6f02d639cc2da8e7503da22aa6a3c3f912b52dbe58181491cda253c0c684b71ce52c0e04881491c1226b41d481391c4203cc0ca8952829302440a48a2989763e9a501c78912810526049834b020a26b40a484bb1e95052601a80af02d203244218849226a20c404b82b1098212ec25f90b1029244248399107032a0eec15a8ff3213a112c3e79316935b023c6f184bb1dbd224615a8e96903b115422b9338838304042338520808f351c6a480471b9a4cfc9db82171dae014c4d989f70382131c07ec42d010a021c07e92a7025209141c641c19cbe011c6e682171dae27dc16f81c121264edc7f58b6f21f210e4016803b007a3d1481c816f057e0c9c8b88096842f397c0e09093042e41a417093b71fd62dbc87c8439056a4ac41938193032a0674446888b1f4243ac41691390ae620740b0816f16063d1240eca03012d085e04c81c121264edc7f58b6f21f210e440e90eb033a397c10b8fa102ca077c9818864842f085c40e93b71fd643ac0ce8e5f16de43e40e0909308720f2c44892b1013e0afc41e903910d24d540ef84af02de4a247a2489185be0b94155868f21ed085e40e93b71fd643ac0ce8e5f16de43e40e0909308720ac495882df05ca43dc99f86d721e20ac40e09093276e3fac5b790f908720f2c16789ad207200940fd8013006e097c195888d112220b44378869012e085c0f0816102de0d2c08280dd1e8920760e09093276e3fac5b790f908724e045148fa1103a43dc37b82e5013e4ac441c88551cbe011c6e681c121264dd48588f44903b28a47d081c121264edc7f58b6f21f210e43478e5f02ca207415882bf2072465c16f9376903b28a47d09381276e3fac0b29247217e013c04d8839105a215440e8096a48f4cfc0238dcd08aa016424789d70b3611b2514d3810382424c9db8feb16de43e421c80471b9a491c87b86f705ca4f04958809f107e20f444988691cbe0ca49ba82571e8a022c0b78a28a48f2dbc87c933f008e373436b90f1275216dc92390d927721dbc4c25381a76e3fac0ca8fa103264a949c6522185ca466a5b7d33f0db643dc0238dcd0382424c5b782df05ca4e025b7d33f16de16f487544c9807613225b7d33f0db643dc0238dcd0dda43c49cc92211dae2dbc26385cf2786))))) (q (q (q (ReplayFast.packedGroup 6 0xbec0d980aa80ff01fc0454a69a00e05d4789412980fe49a417d82f912621154029808f007647c453488e50252484c923827f8ed211ca03fd26905f624c45808053050209fc7e9807f230a11b439080ff22513f4e13f828124d20bec17c893108aa2c04029808f11ca248492384730ed218448f9453f899a14fa7e0cfc105723f4a9a2c23124ea0cc48bd427384e649b29a0c68905ea0aaa991c68905ea4d72989c349068a05727b1cfbf02da3d8a988c1bd01494c3e0c081a926072b4c977c01901494b9613c8082a5c702cc0c1803f06ba0392953c57722354a5602989d0a51f0f8c3554ffd8d123ff2944c02502ad4a1601f835d268149de25786aa99a306ac6688aa6a4df0054014822ea4db0d5411852658166057a931c7130e46184a7d8c7ff1f61491e3b580ff0719053e200814f081148c647688cea3e7014c047893300fe4b8a8f8c11b14d147b60798138a3b70d74118461b8fda186a5b7c16723e1266e4cd8b6e940b1cec502450785d2141a21fc7f1087d471602c9284a3770e8c8f651ab8926499284cc2b52131453624d914c99fb0e5c67e48439596210a8ced315262545f623f93109e6312249874f2780764a5247dc0611e610cfe19f88fa8bdb0b4479342a58bda0a92607c2d3181d25fe1cb897ea2e300f49b6439b88320e6a8b7c64726c10d4e39c8352a2870b3c9aa51098a9249da883c39724dd427620c926c8a1715bc28550818d124d6a471c80511c51a46348919ca0ff0ea497247458ed61d12507c749141d41f6899814aa0f72fe45e587f117f541ce2b6933ca0b701642478f58a09306148dd504581e60732812c439064d40662108314a00b0e942294fff8f9e3eaa152c7a5054a1a527fec3cb251e055a7f9c7570c19243622a890c929700f44a54fcd8bc619944ee4fbd8926416a7d6c03f26e5272e0c289ca9f5715b40c3858c9f0b05fc1e381ab02ad32de7c28085196e021a7c2c05700aa3dbc499808a835b06b47c24fa785960f1417982a69f0b15cc4274c0f8d120f1415541e583ca303a433c00710ce20940654f7789fe16524e8c03b13a13d6601e91429ea726cc4fb8f4b885a0c3a793c03d04fa0804786c60704653bee098849e9dd304240ee4ee7924e22c2771c0cf005516062c084b49dbf01148e14ec1896a276622b89d89d73058c9184eb18d1e0aaa755c1071d37058c8e24e978e961e12739c689055139b60f680849c8312045904b0180a62c026a3c2bf012d25162a488e68faf10643ca83bd128a1f5a67ec97f23ba48d267bc0b302ad334622a806319a12dbe3f28705084a101230dc7910c36498a51ec7930f6928a63a1836a940b1a6c3d94a038e6a19444ffc3a10ee927c61d19322822303b408849e985ce46aa4f0c2e7112d26ee39f836a887f0e743998793087e186e30d87b2935b19ec8c1497f8e720d3a4b9c2bb1c4d254e39c9344929709d4119493f8e8e1e12482ce411d220aec71a48bd885e1f923afc7910ebd22ee20188ab884e0f52421c021001e45e48c182348f8f0aec71747af82ce4dda3c5c90f1249141e8ed8cfc8193032472b443b85720af4823441b8e6647ca208c42f24bd0e6e3ca875e867b06747d641d5897e434a0a4c3a70eae08946df40d38e9a034a026c04b009a229a069c3ab0f150326069894f019212cc049814907ee0fec1f683e112b6261c4b589670f2610341de88af117a075416182bf064241fc80c8957044a1aaa0eac94b073610f421d87ed03a222ec283414981a6253c0a483f712b50526069894f057a0ad415c8149208e40941fd83ed0dd2261c4b590490fe21b946c7898282930ad415e80d3129e03244a5835506ba0fec1f683e106be261c4b589670f260e6c2068149087a22f448787b70f6615ec39e84f312e505263f48a0281a70324048800f0126007c0b080d3029207547c28fab02ea3bec8b7893f06ae252c4ad83f907d60f7c4c387c712d6259c3c4839b081a1e4c3f48cf712fd0756069809302da41ec5b7835d20860ae41ab800f0192007c0b0916f012207540a4895b07f20fac3e387890baa1eba0eac1491ed605b47fe414982ca05cc7d540d38122034c0a483eb03aa106c0b2893f12b507560a4833d07d6034c0498fcd120a26ea0a4c33d01a603240498149129625ac0ec8fcd057226ea0a4c0d301220cf41ab81490eb2023c2c381d51ed610445748b0312a510462d987890f8d07560b281d4867b0524069875902c20324048808f03a20cf40fc85870b6a17344bb878908221f1e4b5898712b6260c39983df23e610344b344118126250484082b906ba412219ec3d703de210c0eac0911f31034e0a48759019202440698313067a0fbc1f5844b135a075219ec0910626058404781f90b0e16d42e689770f120cf40b489411f5d0cf64a08f588293058406484b10122003c00f80df0b1a1d4c1f7814906270c4c0b281691e190c4e77d816f1ed505260b084b10b1a007c00780df0122023c0fc85b50b9a44ac4bb8789029205a440d8fae8293206c7ac40d38122024c79381691f0903260a480c901260cf2064c4110192256c06c897301a63a6c0488e0907f20c4c4c3857d1ce510460698e9b082238840488e0901920ea41ae8e2f05660aec7248e790f8e1ba473e47c78fd20d8422587891036260c28891fb12ce44ac3e340d38192034c4f088ab129d) (ReplayFast.packedGroup 6 0x4e6e16f939b295552e625d914598ea4bf40298b01011e433472a8fe11e76451422a8fd1126249a482f819305be0be46d3888110b223cc25f90c700de3e5c988856d219212d4342863908e613f42ca5145a5fa014ca5c917a9def13fc7bb8ef7228952e686590b50c3a0b7c17a905f296f4e6c6d3465988f2196263acc7513ee0bd4a5ad4b11c5a52ce15e9014a9630b1415d8e3898eb31d419889f698eb31d4a49c4b925a131d697e8b0113ee26cc17c82fb28f631d42479492a8f71264a3d4c7598ea52be263808a98eb26cc8f683b725fa27dca568b0105f218f434b813f065a52bc2f98c74a95f130472e54ad898238b2a54ca3b04262922a53c0f70a454bf6a5386f129524bf2a55c2df05ea369c71c54a98982529e37894a58dca4cfa01cd4a51bde00e471654a5806e00d478d54a38c3a1acaa50c2f905f6483a657c71d0c2532b66578cad0719526e17a911ca8af2154477859684e71b9416b9205093e49a417c82fb04e53d8e3ea8e3480ff124c03f4c7598ea30b43258c769ad305cc7b14d679ace35a41c6543d8352515a90ac07d287946e60c791b8a3e347c490a4f0182ca05bc78053759a2e0ae468542738dca09d401e945b240e127c139949a8aa31f3c2a88faa84e7490437292071602127c09c82730d3e4dd2a4dd213126203cc0e4949b0719527e02980a51602023c2d78567093e115425a86850c7252762d18472a93709cc1aa83af0d4a053aa4ccd950801525e07981c8a687184c3ab87552685525628f87290c71524e03f933b272603cc31c8729276b168c28f47c18f824ed2a29c7650ed21c4438e9452a9230b2c154548f8e2a1a52a46c3af0271522e0c4948986ba0ffaa43c4e7016a037aa42c75509e21ca43094fbd80b23ef2668c18b19a1520e924815ca9030fdc071547f80b2123c236547d870e0dd409c547ba41e022a9c3c3cb270d51e60c992a493f715b40c683cb262e05743e087cd004a02ec4fd82aca8ef4cf4252547585b25192a39c4af0b1951c62b785aca8df421415c904ca8db1254236546b8c0e35b2a34c7cf0d55519e0d092a2a8cb1f3c80351eb8076021c8f5808aa8c70edc2b08138a8c345e43c48749046948ce24e9232a8bf10a40e6545d89323d62a2dc343068e08ba9c7c48f271d076e0c381da93db00fc8ee801b00b627b2a11c343284520164029178a8b31fac67e4efb81063bec043545782fe07e2946c8c5251951561a28347055d47961d091e492f7112c4bd54538c2a1a02a28c01b00260212a27c91905be2a72a26c05908e1512e39287d08d231d3c3e846298c521a4263cc27518f1512629b8778932f01144cb5447898e1bd2a20c35d28815116012801301c9510e90e8a9ca883503c7d6543f85920ab2668c56d034e33426b6c2d523b533460c5803f012215b46b680b319a150f64728f6ea76311b49d891848e134a9c0af44619076231c23046018c12180439744e989d21c22a1dc165032e077aa1cc03b01f94ede1ae93b681fb014c4fb80fd13654f2e0c293ca86970d2c11746778cee12a23ffc05325ca00f48b08455242646fc3ff543782ca0772a1ac053227950ce02992e5229d50c61e592009243124c490542f893a44f2a16c427053a0c3aa15c26322a550a622c820300554fde29285649a274fdc689542784a218f2a12c16523ed4f4609593d0a83306a4a0c5423874a0e3289ec03d2279407615f82b5203950860b281691e29507e02f9185283b49a41288f4aa83702d427841b5836a02aaa0cd143079605fc257815a8c6346144988631036606bc5428f6f0115196630e8658a82f049c0c4835d01c150560d492a08fff023c22a9269126206cc3ff879b04a21d1423952e5807a04bc9725413848a0a1aa08c1931395198e3318472a81f009495d540d884a1f929e8c4eb27a1502e0cb8596a81318d4239540781624eb29ffd3ff0951501610185eea80711cc27e93c0a803064c0a353ff8a1e11ca9fec7db0f5142ce11a802501c918862f090b30c414fee2489184a7f308041678355046d4fde3b38769060e1a3c36553f587ee08d29f9c383070e0c3a9f8c375061d4fbe05b802a83c310e40f051dd86860d1c11a4353a3ba0d4a9f6c61d27314fae1a183470e321cac3068234823700ec08d80b101bd4fa613c826d07194f9e1dd829aa7cb0c1c8bd53e389de1cba9f0c18302b94f7e27f93c0a7bb03cc1c6524b8402492a9edc02b016229ba9ecc11b0162040a925c2cf1f59230624a88c1249646129ebc427061d4f5607f8f92a78f00f413c93c6a7a700941175285859e4a129e8c35d26494f3e18389f6a5df06f4977815ea79b0c2c0e180aa83bf10e40ef53c984024f229e5c56d0b194f261e582cf054d4f1e1ac822e90a7041c75c8163015e214a9e1c7d527794f060cb8594914b22bc45253b78166060c95d53a98ada056a932c57324c93d2e4988f4b24d14e6617186b2865710e419553818d6623b444552018ada48028dfc08f00a600f44724f6d80a6017c2524efd91be3bf40b781751ed93bf646f91bf1df947f611691fc81cf0044073537786860d1c11b5375811e115402f893124d212d456385a708e54dce0af834901764502920c05b24814db622a84a312e14d862258408a6b70174550535580be24c40d78aa0a4271da43b591f380be11ca803d3530d553f4e26684f09e27)) (q (ReplayFast.packedGroup 6 0xb4c94fc347068a4a7a540c2db0c0e2a02682c25d1a09527e0b18ee8a6270df41bd8347068a0a9c156868f06292ece0628bb2a4930dec1bf83450692055c9249312a8f712ec65d4d9b868e0d2422a8d9aa5df15cc977546b830e515aa2ec55f0279515e2b69312a82b037c1d480e48c0b181489153e19b8a120c6e5539d890e121486b4f639ec638ca9cdc86503b94bf605983cf27c1495628f90cd8e4a4952858c5a32675427e07f851e8a7f14fc2c645e98bd218e2720c1711cb129fe07381588c130b2c858435b86b61824118406d94fe12ec03f806d1aed29fe036807f1b850a3e14793950c2208ca036c06d14fe12ec23d8e5d1c822c5646388d3098929fe03686e525ad251e25b8e58919b12e472f4277807e0b5413b835d128d023630e8e410faa2c52036d09f25a6433416b8e5514fe4e6c8658e41119a023425f806d031e431a53fc48125f9251e07280251f5901b6017835d007e012453f806d04ae04144a38faca73709dca3542a580520a9425a5307896e3cfa912c56d05320572866d0cd205d427e9838e55260e01fc6e1909f260e3f8479d92252195427e98386e5213d4c1e03f84bb270e4c1c6bb8e5d244a37ba983c4bb0dca4c1a9c3c4bb1c3939060248e40a6f3065ca2b8eb8a6af12ec6bb534189fe4cdc3ea88c9919223cc2c9429987760a62957c573037a0562866c07f1b864abc866920725fb1b9486552078066481a968c4bf218d4b1605993e0a55f52b4968807f0de245f426080331cba481e1309152a40b13048f8c4bd1cb145f62608d76a16315b40c393869def12f48694b01897a40ca550c4bd1b8d244e8be8dc28243116c798847d1b9501fe090807f1602215e25d8e608243048403f8b0121ee1bac867412180fe2c042608e6080ff01fc0908d49197e1bac79c4273897e34f2090c07f098232fa03fc07f024209d401e920504e64774338891284e701fc903811f00a64b9455041218242215c858807f024232ec77b84c3240e397c13994a113ed42c625c8ef782423874090807f10ae3bdc72a905b1ca5215e4fb8cbb10ad3bde090807f240a11d485891f113ee26cc16f81931cba37bc72b8ef70c3a396c35992af1222380c037c85500dd47c603f805328ba3952858c07f007a014c8a68e54824312ec0904129a28251a2090c12100fe04a482d86eb098242fa094c07f240a42d4094849304e6427e26090cc9227516c16b93ea8243130403f920700a6427c489945d026604846988aa09227190422d807f240a244c24f509fa13e15463788550a13f432c37290cc922701fc263920480ff2c0403f89131a99196e40a865a98e71f54639491380fe32fc03f89131e7312ec69a491380fe484c69689f705ea343c37882df1a0e35144898cbe9e2752ac75c407f960201fc730807f1e262c0426086eb21ed3c4e580807f110312ec867407f960201fc4408d2b19764c649c986f10e4122064408d3fa63232ea440cd05197627dc17a8d0d1366064c16f82b91b4e220447984bf1a761bcc2e18d4f1a6e30042d88d3e98031f5427f859897cf0b349a0485b897642d203fc07f13ee215e17c82fb066247c20f2c8f31eed01fe029807f1e2607944fb89b325320b7c17a82f9032606bc7b789330116123c42b902d1e72394c7ca905d03fa0ae442d90b090af014c03f8f1303ca27dc17c89b3035e24cca3d91611ede022c247921116024bf431e819305ea0b7c94c88571cba395c72d861d09fe2f9a42bc4c10aa21874600939d1e4241848328f7f22ee215c85841e580fe079442c8e551de312dc2e38e5890b312ec25f85c7218d07960f288591fa2389e96d90b490b32164710cf3b097637ba42cc859228933c625d8e2c90b3079403f8859097212ec8b080531cb6397c55987d518eb1ba473148599caa417c42c92692169216602982b9097e3c4c16f82f91b4e3dbc440885918ea427c1bb8fb098eb004485a90c7126250540c990b11f2d079663a807f22c24bf40298cf10976079479d4cf18c3a396c72b84ff22ee232c464891911e61acc678859483cb116c24f9299258a458402984bb1c4243247cb90c501564de40b484ff242207940454e2180a63c4c17c8f6f1c4131d697e92c698031bac81c49138c3a4e7203fc07f18ea242e375804690e31bac83445518dd643c203fd39b1c5a4e6c2a8807f24d2394a03fd39b0aa20be417d8871241e01fc729487185be4bf49cd85511cba39544388c7500a630040528e531cae397c37484831cc61dbc48586192939242e3598ef11216244a600d39b18ea397c590c6e90bb915464fb92fd18ea21c49cd8e551cba11e430e805305be0be417d8c01241e37bc70e8e5f0d6624444898855118e2c8400385511cb6490498880a51266380c0c9808b26ae527c72c455190aa12dc75c8e591c061544710c3310115300616f8e551cba11e430e8c011c4e3884359891312163bc43b786e91c51300622d8b0105f218f472a8e5d08f2187472b8def1cbe127c0848c010dd2228c731876f193552ae9e0885d90ba23e29cdc4bb205e12ec438805322f60ae417a905ea2ef11f48bb487190e24516716887f897640ba438c03925fa014c8a294b91fa249a425d8def1cba387471c94ab03fa21fc9cd887111d618648c2847308ea124c27e8e57021214f4321864b043152e697e805329723974729861d22f6) (q (ReplayFast.packedGroup 6 0x1b1c21785bd0fc1103e34684b4851713f430c944c839706748eb88671dd1044602f930b24d103ee0cb8b6281b7067491d40d18a66044205bcb57016e2d4c39a8a030eee1dd45a086410c9e190c5a68b550a4e103c592853303962d4205bcb5712a2253c0688b4712a648d4293864101b602dc5a7933313e214d45928b4d01f62d043258b550bc6119499c863709a60a2a05bc951129e02dc5a6852f0a7219543248b51164a2d045aa85431f9a166c145c6b9096902de10686410a4e2d1c4a8894f016e2d543258b41051617948fe951c881f149c07d428b8eaa08345a38739129e463434b86a50d3e2d644bf881f127a1eec2bd84f309e2134426792bb010251da05bc527016e178c5a2927b231a2d44353853316862c94263897f09522274033808110ee2d0411e831b04c9036e5ab80d1168e48d432080db1682192c5aa85e305161d54309428b96ae03445a3923501b62d043258b550caa2d3432089530a4e4ccc0e5c4650383131c24f40db96ae03445a392350c82254c29380db169e27c429a8b25169a03ee26380810951036e320875501f62d3429c8649164a2d541d980da81f7149c4a8894f2706521434f91fc81b709247e685e303960a1a068cb570eae0344a9a95330c820e9c0a4941303821ddc145907f18e2036c07d8b248517149c1d38b5712a2253c5a7933313e214d45928b4d098e020425380cf01ae0a2c2338243848600aa0e0cb450e021ccc5ac83ef07c60fe45a58b49081e2d0c18e912f19ea10f207dc951129e14e42998b4d16a2070430985e7005503463ab8b57044a2d0407d87750ef61ccc39b852716b22d3c35280d12a6e2d342978b51099a161c27a55378ce2463439484f681f72d5c4a8894f0c8219543258b4d16aa178c07d918d0d4a1a7c5ac87330eee149c06884f323fb15fc25a40fb96ae25444a78b4f0e6e1ddc293933308ca2b7407d825323f954ce3ab8b4116ae54d4320864b2a6554d63ba877b0e661cdc5ac8b4f0d4a41fc592853927062d32068c951129e03640688b2523fa14e42998b4d03822d42a99cb550bc6184aa98c79f0fbd54be0c79464a46709f4919552d86ba45c28b2c24506293dae3ac82369d47023c8b24b039262029402d8522867b2c0c7b5833d1d4554ae9148924aa531a241555527806601aaa92c2e929f5548e22a84a4973b2e747f455218bce082aa8fc7290e4615e2a8dc7132a355476394871509e12e767f585f31f71103e206840f1739546e3918614aa33435c7988dca88d31d1401584690202148aa8bc24d0bd6082aa8ac6532a27084c81b551187020dcc14254bd85c245fc15994bcaa1f0684723550d897a403a760c7bd0d421f24760550b836206dc9f4513b939648040c2806128bd361e0178d86a26744ec8999328aa13067477455078116021c02b920eaa0b194410994d28f6f1edc38087baa9af199c93f53e186860e9c1c6502b884607bc0e64c7181a23652611cc2318fa16446384a258e72289491a4b19963240aa32dc65b119549c612e8263206d24869388920a73b4e749f048538062214a7fec2d31ff94c8e1659322a6ab484c9aa443f881a10fa14bc2b3052d218e3018862a9a30ec4a6b543f8a925342916c0b324591e5620c879486b709ec1ad52d189764b429fdc201287d4f6602a93d8a407017c9fd40fb81f6480a98ec25326394d668ee9358aa071e7c25a5501a63e22f4054521f9af60b9490f4827902a209a03ac83b04c601d299bc47f266d53fe23e93be992711f464954fd835224c2956c5490b59132624984c8a4e7029c9398fb09183016446043d189164ab20dfc1bf07a24992a64c059227918162ff860490c7080c31994c88347218c0d1534b8582086280ec61d16f901be0378838816f1b049a5406180c202dc23680ff15a5374e0088dd29dff0b0c80e4c67859e3bfa62fcc5f18ce14ac6304e6d9366014c73654fba7162c4658894a2a7eb4fd411954f98d8610bc3f05305a60a38b2a7bc409053a100a8d9c74f23661852a7ac0110032021aa79c01b0026021aa78c2bf05864132a73d4e7008d53be72c84dd1bdd53b61888427055953ae39488e6a9d3394c0278de0a9cf0b14161901ea9cb011c72182c11c594e969d2809ca8270cc4a09549f833a265a763c47f00924cdc76388288d8b1b1412885e8a5fb15dc97e49f9832e527c4fc8eb8a9c715cc048933ca9c34c440de92ef00ba4f5c05454df805e025aa6ec0530155536e12685eb0c754f6e047820127b553661b5817910be227aa6bc80d0cde1e1aa6ac56122f1534e3f88cfca9a307dc1d780f70271496e1a7925b04d1533e33387850cfe1c541ba8638a99b19bc56540f5807e0d7411b40f381e603d405254cb8fd62f22a64c6850bdd3d6e8ac8e81a4a613126fbd17b085a0292534cdf714d238926fbcdf71d0205bc7ad4df782e205cc6fb47958f2a0ef2a63c59d096921160cb8844a98b135407d80bca987014c1be837b068a4204187917aa983017c8c254bda262369a693c2db2979345669382b51a2949c604783470692115493854578302515a19dc68324b90c5e18b833aa97f121c8b354558d125152a5ec34506861f3c0c68406a97745441718d1790f60c9266dcccb056a345a669ccdb05c60b9466954b985b61002a56c1651121346603d80770055336e66d82e11a3152ae2b3858ca943) (ReplayFast.packedGroup 6 0xfac1e181f707da01f41eb83a900ee009406781390b8a170c2d782070c56056c05e87171b7e252c37f462b884640ac2f5c07f08a5081e2b68569017901de1f683ef00ee081c2d8894509a614fa103c1f700ee152403e82070bd620442ee45eb8b661bfa103c3a907de0fb40fb9391094e01dc3b58549103a50fc06b9109078651cc03e8343089a110ca118a9b16a21e6c36586f480ef0ea41f781f727220fb41e182070bd60e14253858d0956159c31087650e3a1c441c4876903ee0ea422685dd0256157c6df944d00ee30446a245eb870a07dc2e484531a8a131c3b28769067230fa103c1f727220fb41f78207084a20042f585b114ea16322f5c1f7040e10941f683c30752200422985eb068624cc63183eb07de4e4425383a906862a6c315813923d6127c22a8b5108e518ae1d4812b0abe54f2103c2070bd70d7c1d4807d03ee0f0c38a874d06c204e42af85c50b8617ac96346279fd205bc7a145eb87d60d0c37f8443153624cc2368c3f0c6e536c54b8c2d0b7316e402394b1296516e671694b1008d081e1f783ed03ee4e4425383c328e601f41f583d707520d0c2a684590b7236fc06b812b22d2189c10384230842111c22182ab096a159c2f589b300f201643158c2d16ab53943afceff163118ae72e94e721ae18ac5ed8b968bd7116401585eb0d961bda315d0d71fd243a485e923d1da9081e22c834328462a6c103802a8c4f090ca118443050d16e639184590e5200f49ac8077094f12c42c643c387de0fb40fb939128e601f41eb83a9068604d4609813d019e0d741b085610a9217142e183c3094e114c1c284250a9a1bfc34086270df515365478c76894f0d0c1d481f707de0fb49c88c13026a033c1ae813d0ac215242e285b90b5e0f5c1e1836128e601f422184a70d02514c64c942316a218ac2558c76894f0fbc1f681f727220ea4609813507ae04f42b085c30b5e0d0c067835d0a9217142dc83c308860d84a3984a707124b1c61f8b51193212ac89744a7a8461da461f8d59097633221e1c3392a22114a10ec26d246901de01e8077043901f61f583ed03ee01f49c8946480fb0ea41f783d707da0fac03e81f724ee2044a6a83c30272177c1ae92c50da21bac37184c7050e1aac2f48c3f26b50f0e1f783eb102253541d483d707da01f4631854d03ee4e4493b8697020a04ac2af85492a7e0e1421184210886056c3af89b30b5a1b4437186ab0bd21a14343939307860a1c608954087870d0c106835f0e5e136405684a71dfa2d5c5a9819f16aa2d6c5a282410785129e7018e1d16de39fc6fa84a71bc92dbe5b78de0aa7f157c2a6812b00fa0fac1d494230c421c4419c953da55a36fa9c8c3a901b2155409c475f8ebe177a956c03d143a021a7b3c27d143a44f2712d081061d15360fb854c901b1a24187475fa55a176a2a6c3a9026a15341f783eb24ee03641b080cf027a0d0caa183850d5645042a484d88a9b0ea403e84430dca1bac19c9423101a1da49638c13187d01f61f583a91ece112c03e835d03fe252c09a407d87523d9c19986e50da6112c3af854d001a004c06b8255026a04e46df807d0e2a4e4431b454d87d60fb483f946507520fbc7b386e5101a1bac225875f24ee54f4a9b83d71c4a04f409a8b51258a4d6c61f84a30a9a018c239535ba06e2bcca9f51c987124d6a712c75f07020e241d483431536021c7b383eb07da41fca3286eb08961134712812b0bbd38961d48f670896157c09c4af395e63e7c0b3816d1c493d7e02e91c89c9f35d472782611c553a16742816d02d637e2742ce8502d23d7aaa2cb57177a050c5b3554387521882aa0d03714d254fe5a08b5304222d0aa9ec4b30d5547261c08389239154ee72c8f9b02ca3f92a9cce1d02e237baa9bc4ad0d554726047879b22f53d9e1d483810c411d7e1c083a9067218860fb881108a50f0e3218620877f105c1df419f969e1cdc5ab419b8f260d043ae823d074227fc49182e7113247243af92670336067c7b382e3078554d65ac8b5b0fd62d5aa99c31b1681305634d8046980b2d0460286550ca63052a8ecb8d172e193c5c9548597e22fdc3278bd6a90712f40234c118c8218ec61f4c05980a3042a3bc0a5061951760f5842303915026210824f28454e6e0f58c46a667131c93d530b80c6502293dc5dd2956177a91ac1ff04652f6e29a852f17b520364068d8e984f33dc0f5935b188d309634d8b5891b7138446d839f233e24943b18c25184e1fac3b947638b221d8a914d39d219547f649991eaa2d3203c3c4478f874203bc2c8878ea25f12d422c8c76a21f372c85e847b2195311e2118c469dc745a48874c9d8b1a177a032c0a908d6019263bc4d90f521cba631c767084a508a625c4210ed20944a114c4798e20712609c1f728b930166028651182530fe6238c3e989318d438084a2988f311c32286530c9e312a623cc470c9219346244c47988e195464e4c2d9dc631dc616865518c53b8e5c6865316d533d60b28b4298e3520c0ab4b51849a094c1234a4b80ba45ea4d0ce5912a712ec86346218d5e1882433c05d01490be602e82f901551f5e90280468f77130472c470184aa292c31a8efa8d8f130472d468d93424614292424781ae3b8a121c247048510663c9841924ce1f5c4a182b72451166e93e8472894f058c233c195134a4e6a232c4af0b5a)))) (q (q (ReplayFast.packedGroup 6 0x318c884823b114e03bc2708c608ec707dc00983eb075231a42af813906ba4e0a27ac3a10a6a19543bc439b8e7a15f440881f727220fac1f784f50ec60e6c5cd4763916e24f451e87eb173513d640883eb07521c2c5af44e1898e157c2ef85dd0b3a16321cdc7930e7a07dc3f5926b127624d4493889913fe13d41cd84e10caa163c60f84c70bb9071640881f7272203641f583d707de30a46368c5707421e4c3b18c6f0fd607142bd877b213a059c0b68e288ef722c44578927128613d41cd858f0bb11d8e0fb939107ae0fac62b834101b231b43ae88110752318c884870b047631ac6108417077e03bc45241c583ee4e441eb83eb18ae1e4c06c8c6d0e6620441f683ef075228f449d8935124e0b9c27a83bf027204f461080cf0c5607144d4939a8e1710940fb85a50c56174ca2e92fd026913d61d085270abe1ddc3bd87370e66195464843bd852610541de44e1a13a0e6c0a0858f28b9137e26f8e311c960acc71e44df89be0afc15a901a89bf409c15c9056889f38047be82b91ee5111e6b4817302da0ae47b2439f888e0e7ca3744478ec638c221dc4250ba509c621287fb08a5093e1e08e1d1c8237ba0b5cefd09c2382c6fa81631c450366009875729a1034e3d0916280ef380c72c816b1bdd004e00980d307d6004c83f80d90eb201dc1a1821d272211140988f6f0e3e13d210ec03d0439034e2aa936280fb4b3c887401389be004c06b80cf01a601f41f583ed07ae0fbc1d4834304e210ec65f820b1c06397c0b38c25049d10ee1f684df07de2d4c5ee857d17e109c60fb80d31c39082e67b92c527362a4c2558f5e8027034c03b8e5907da0fac1f7824f075207dc09c81350876004c211862107da0f5c1d4820b00fe00449cd4013875207dc1f6844f01a60fbc009831904e254e45ac42718d361ec431084471c5237e40b88b5280270ea421d80d3089e07dc09a813904e21c2c3d88013088e110c84b4013875207dc09a813901a610ec03e8e43089a004c667942280270fac1eb844d0f1e082c482801305e20a9a385c3eb1c861e3c6df87110886508c11d852707da0fac03383d707de0d0c3c7820b126636fc008873102ae13846028c1723ce3022270c4e11b6237aa270c17102ce37a226fc0d300ee3962227c0d300fa397a1e0c3c11e7e05bc7f243c182e605d4784439f87d60f5c16282bd0f8e342480d8443040e508a069c4bf01a5093e5cc8b430afa2e3a105c3eb0686110c3c78dbf0e2224cca8340d383ee034c21d807707d60fb41eb83ef0752082c1cf8bd116a62fbc5ee8bbb17e21ccc29a8793089e0b0c16282bd049e50fc09a88df17ca0f0445888b909c205bc7e78fdb18f23efa127c07700fa035c1ae90430f8e04ac127444f80ee01f41f683d72012113c0b2816f08463ecc67b8f5c873f0ea41f783d707d610ec069820b00ee01f41cf8bf70d36438a1cfc3a907de0f5c1f5843b01a6082c0fb8077073e149c09c835d0f160b14819439f87520fbc1eb83eb0876034c105807700fa137c1cf94850d36204488a439f8e6a0e7c94044df8e6a0ea41f783d707d610ec069820b03ee01dc26f878b05860b1434d8be1211a193c38583390ef20e845c0478b80ee01f487144df87da0fbc5eb8b4d0d361fac227842517b10e7e492890f073e2ee45f087930d361ee21cfd0e3058a1c2a105c1f72a3a2e5c5c68b9317322e3c39a853504161fac5cd910908de2e4419c84cb16d6137c1d0839f124a1de2105cb9704161e2c94047c78816409a3c7c27525591c2e495892512020e7c2fd870b09bd113e03b807d07d60f5c6ae9009284605bc7ae80d7019e0d74103946e81a710ec2b080d284e30ea43a6812b1b7e1d941f5834304e24ab46c7844727d109c61d4812b1ece36fa069c74d0eca0ea41a180d30f12113c2238139027a508c13891ea8877157c21d47639d060aec71e45eba3924e6a127c44b075204d41ae80cf07d60fb4221807700fa0f5c1a18fbf1a1241347189423184e081c7bc901b02ca4a2a103c207040a093c153443b83ee204403b843a89672e0418d8baa881753c4205443b898e177a205ce83058238c21e1d2c525fa446a103c205040e0ab2105cb9917122e5c3998a3c840f12cc9a8419b896212ac015407790220ea40fb93910786081c09583ed06c245a41ae80cf0bd615b42b3945d0ad62b5c2b48945095601dc1f583ef094e51cc03e83d70bba126c4d9819b05023464229838525f2082a19ec43b1c75082e5aa8b5f04162e5c5ed833c8337177424d86410d021bc462584530556102c5aa819a8417307c62f833c840f0ea41f581f70272157c03b946307ae0fbc1f6939128e60f0c25385eb0956081c2e2820b0ada159ca2e868118964ab46df87310556149c2b58ad70ad22514320806700fa1e3c11d838108a60c643b1478f98961da41f583d707de508c20584430f1e1d7c0cd420b875201ec13e8243050234646df84530e2a1084155820a8bd70fbc0fb939107da16320cdcb8517322e245cb8b5f17362dac39987eb0335071621185eb038910ee21d87c71cf11e6e4b98e168ee730ec1498c388ec71dcc5cc8b9717361fac3b147738ee6479c5c08c1516f51dce5fb8b7f17de551434d82111ef51d8e3b18c2321dd1d8e3b991e71246306c6148c331856467c3b1478fa9ca2e5c5af8b9117362dac3c78b8e80ef) (q (ReplayFast.packedGroup 6 0x12fc6b0419f9e8a397c0b78fea8337066c82882bd1c85066e15b82c31c71035e79c8cbe80cb2d14a998b428027004c1d481f71022019411280d681b30e04137845281af0ce4339845307020a1a032c81103ee4e441f683d707de0ea41a1821f01ae033c19e841504160cf41d483ef07da0fac0fb939110220e6c10f80d705260d7406783d72a52004c34f820705de067c0e2875706860364229846f0702108ca90839f0c26197c371927b0a9204ac63b806503350e7e0fb84530702178c2ff839f206e105c72e81651f81105e3c982bf089d0e7e32a930c81b3087c06b8013052607dc9c8833d07520fbc1f6881107360d7406780bf040e0bbc0cf80d90eae0f5c1a1844309c21f1c26f86e50dd6508c40085270a92178c2f385eb04aa473c03e8bd717b22f4c5e68bcf0e66192c2be88da867b0ea40fb8811067a087e0098293075207dc408839b033e4e441f683d707de0d0c6ca813502721cf411686070abe087c3bd838507123eac229878b073e05940b48ce0873f337c0b78cea8527067c40881f707da0f5c1d48293073e04d409c855f0ef50e7e06b83ed075207dc408839b06ba033c149819f038a004c3ab83d70686105c105854d073d105e1d481f710220cf61c283890ee6114a149c3a903ee20441cd82ef040e0e840cf81c52722004c3ab83eb07da0f5c1f7947305560a4c06b835d24020cf409e85270b5e517430a813f2a36178c320843b0d96025420b444797ae2fd422e8bea882f241420b8bbf17f62da40a18446882f1ccc3f58779175a105c5e0433d83ee0e6c09594ab03ee1774263938f294e04fca8d86f108761d7c58c8905067a0c6c25987eb17b6321a149c3eb07ae0ea40fb881107364e441f783ed28e60aac0cf81c500260d0c6ca813502721cf4116855f0b5e170c31593a9010e0a4c02b8c630f161b2c37d44479c2a38343ea8e1285270a4c15e86d885270a4c0b281691e090a4e7b2816f1de5081e0cf81c5102207dc9c880130eae0fac1f683d707de0ea41cd870b06ba1e3c09e8c130a92129c1039473240216bc15584df28ba178c2358b7116ba2db45ba8b7916fa050c149845d1f01081e253844303ee0ea43c78c130e16035c1f583ed10220d7406782ef033e071400983d706861dcc1c48c27040e1f8c400839f873e111c70c879b02ce37f415d8e1090031b9436992630fc11f8e1f583d7040e0e24221835d07361d5c1a184df0bc6179c12a91cf0fc61b9437587fb80fa2dd23f1c3ef073e111c4828b810f731fac5c1477388860d74009875728461c7426fcf8f0c29129e0fb83a90f1e04f42a48c130e16035c1f683ef272220441cd835d019e0bbc0cf81c500261d5c1eb834308a611bc1c283810846082c25384df181e1536425861489bf114c1c084df088e38643c9877302ce38a470d87eb0965129e06780130eae0fb41eb83ef068651cc253854d08b2178c2f38065048d1e3e1f783ed03ee4e44408870b02564ccc385812b01ae0fb41f781f72722204406782ef033e0f5c043805700a6318c9cd8cf70f1d1e4e6fe8dff195a0acc2218e008f1f2dc45ae8b8116ee2dd45c181430a6a1fac7d7470b875207dc408839b05de067c0e2939100260fac1f683d707de0d0c6ca813502721cf4116934d0abe1deca3985af0b8618aca7a808715a6015c63186cb0f1e15ec3c5870b16e11e3e37e86070df51e2e22187c7195a32c40b18caa8ef705ac3c7857329ea0572385d43f03ee04d409c855f289a0e6c385877b0e662db43c991b1052622dc671893d0f8e1ee41618f1e8ef730dc6218c4d188a0a4c22e8f228e17157ca2681f7073605bc0b4877b0e1630dc6218c4d188a0a4c22e8fc88e171ccc3c987b9126a0b9c8d8909d077e30e43858c1c8ef70af41618cf30f8e3f12177c2ef01b22dfa177c0130eae0bbc2f1865f0e7a0d74309473d8026197c2f181f707523654a1f8135027208b42af931d255618ea36cd4211e023dc2177c81103ee4e441f683ef05de10562af933285df1dec0cf81c5102207dc9c880d900260f5c1f786d906ba1e2c5ef8ba917e62fdc5de873d047a15f43c98415052646c445988b7111224f417787b90d5a1abc34b8bf9084a546c3f046d987ae0fac3bd83a9002636549a6822d03ee04e409a81c50db2204406c83ed06861f1c229842329ea1e2c5d48bbd2a8a055c1498f7c8f8f110ca83478b86362ea210fc19f102207dc9c8801307da0f5c1f783a90686365409a8139043e08b43c5816b0f1e15cc93c815d0846006412a94228f1f18aca7a81568f1751cc2e19507084a110c36586fc8db30ea440881f7070a114c3b3871d0ed21dec0cf81c527220364009875707d60fb41eb83ef17ee1b645ef8ba917e62ef45fc857d0d5e0a4c6af8d1b28e60aaa36cc6d30db218323bdc3a9102207dc1cd419f875207dc408839b07da2d140e2881103ee4e4406c83ed07ae0fbc0cf476385ce46c2270c13923fa04f20cfc1f716822d3c5ac819f16ae2d24a9983a1047a105414991b1116222cc493888909ea02dc1778b4d0fd61ab4263855f16b61f8c64e44179dce46c20e2c3eb07da07145a1439b88420ccc22941c587d60fbc5cc80d907d62e5c1f583d7171207141f58b6b0f260d043ae873d0afa20440fb939107d60fb41f783a10736105c1df88b1116e249c49e8a3d0f721fac34b84f50ec6) (ReplayFast.packedGroup 6 0x2b1c62d87eb18b12b1e3f787ed18f52a9663f8c5d0fe231f251ed48101bd12c62b484b10c0928964a182db2a6d25ce16d80f492970e5c51249438f7e1f2c4ec493d840a0bfc739478b85661e2a482c25d00661d7a46fc38106e60a322d3c5a7213d1a3612086af0ec103de07b868c91b708f418f8266900b154c40248b982fe3ff245bc1850ada272c91681cc9167016424a808891630b0412e93aa915f0eb41228284914f068483e9328816f0b0c05b8fea820304049ec48a58d260f346334801816a200243dc4bb1fc1200601f818f06ba139c07240b78562200494f8689012602dc15f8fb9232e181c840860b0c060b7c7f483bb19f6450c1e68f6926d227644078fe7096a2a3c26b84d31fca21ec75491191fda2b1c4448da1005e50ac8f98fde9113014c552487b82da45cc0d0883910aa051a407c56f0969200615a8fc6816f0ad41588801016e12fc7e7480d9bee0c3a05bc2b1057e0ad440080b7097e3efa19ec3cb055a08241e140b785620afc15a88010d120c648cb8201250a42049b58efd032220341188237048a00f440783dd0fee200c19e828d071e2d4c5a58b57168e2d6c55d87ef2396249405b433d8c821fdc4018b4716b62d2c19e8b56901f091420483ad07361b84146480d85624204344928e90033f1c34494688fc712bc8d3920a8f8f098c9d546b785ca1f5435b479b9bee07223c9c0630c6a46123c7c61d0f170b8ca5b477b910a45423b9cd17052d1d7e02292c3106e456239ec91915391cb624184c48e5712a499d4727807e4f6a20dc1eb23d90db629981d90835030e0ec80c30a6e1fc420d836d23751c661d887868e170ec440784b28db3109453a465f86ba00fc859462b885a3a52307c42d27b917fe39f834e8aaf155c74b45eb8aa63a5a2adc74b076e156c3c445e3807602122a6c3b70a9916ae3a683ab1b7d14b639a85390ef1040608092fa89bf03c400944b38e96154c3c4411381da14b408944a785ea2bda20bc48b23090d1e23f934083bb2bf40ee42c582ca065459f42bb8faa4de2153c1ef0149087e1538d1d043e0ac41a3929f28f60aec3718cc3056a344215dc2bb054e0b1410f4347843e137c1618046858b345466342bb843e0ac415d8cbb253e0b1415a8d0c858b0a9c68e42bb99761904153821f05621cac38c837d06e20aec69482c51a06129c146803d0c1a4dda15dccbb0c820a9c10f82b106fa0dc41a3834505860afc6858cdb26260ab425384ad237e0a32153c21f05621cac38c8371068e0d1469f86df0de21bac37987210f0e105c106860f096616ac66582bb054e32d22d5c21f1a7e1bc4375841709661c64395820d0c1e0dc437987870dbe1c841588347068a0b149ba82a7854e0cc42638c3e8967331c1628d64882f34fc37887190de61c9c375821f05620d141a184171a16129c19c840107fe162c3e844179a7e1bcc37587270e32105c3e8821f0562105c1a38345068616ac1538333096516ae20b8d3f0dd61bc410f82b10bc6129c19c85aa8bc732cc15e8d008b57087c1588345068612ce2c583fe882f34fc37586f1043e0ac41a28343082e129c19c8400894f1cac38c83430c1a08c220bc21f05620d1c1a2834319660af42008d0106660a9a1bfc619296d0cf63f78cfc85df017c99d866908e50a4e89691311fa9087ea3d829305de1bac10f42ef85de0cf4253926885df0dec10f82ef067a0df420b8d3f098e34fc10f86e306e20df4146837b0dce0dfc22987190f0e0d141a184b30d4e1a9420044b38e560df42f5437f9a7e087c37183710e321b9c3c3833d05de0df41bd8345096616ac146837f01520c3c84085fe86ff0dc41be86e30b560a342df85cb0e321b9c3c387270e5a06a42bc85e306fe17fe395871906fa184c2f5cc111a85178e047837d06f6003400a917b101a12d22d5c37d06e226cca6181ed2775105e20b89f68967131c69f437f86fe4772253c37d043e0dec1778417a9420c3a20ac02f28550cf619e8d1c86ff1a9ca2d433d86fa0dec17783151a7e1c641b8837f0bc617ac3208cd50bfe4af419e85ab1acd0cf695e82ef1a7e10542f185eb082e4e4c66a85ff06fa0dec18a8d2b0c821c641b8861d186a314412f833d0dce1a9c3c38c8b0ca2323a19ec641067a342a20bc5e30bd619041be837b05de0c5469f871906e2105c3158cd90dce51543c384b3094d18ae20b85eb082a0df41bd82ef062a0dc41bf862b04c601141cf8d6728aa12cc5b6462b882e178c2f5864106fa0dec17783151a7e1c641b88ca7194a0b942d5c6e70f0e129e26384a6882f17ac17785ab193e098c022839f082d17fe1728d4a8bc70bbc69f85e30e4117ae69f8d430bc71b8c10f41cf839e07e22d5c4c1195115362b0878889c30a5c441883f22b5137e95e8cca8967334c68e44a7894e12cc6278c850d4e190c64044b38c8a192462986a71919129e6418c51191e1a9c3278c8a882b0bbc69f8257082a0dc41be828d094e4e4c259441585de352c68e82ef094e19f420a91850086095c1cf8cd4882b347412b8414896734746a5841599aa105469544a78cd61c82227c6a90fd62b0220bc4c119990c8e43d8322882b013c1cfc2e527490cf601e93ea85df087c3688d3e85274c64661421fa57a087a137cb7f16fa190c5bd421fa56a332a105c649160d081e2d5843101fe174c3928524838b))) (q (ReplayFast.packedGroup 6 0x417430e906a9403128c2af8082934f1164014801525061d2430948818ac6020a43cc64315b10fd601480151b1e0bc6507822e822b1b941a281151a8a0bc43698d4c85e3115469687670eca0e2c3b484ab004e18745878b170dd61fac3f787d516262ae46a0844b07ba0fd44d3806d188d045616c86e5068a12b422c8029003a115410f86eb0da6250c31b86ab022a184c3a482f106620ce4a48917b10f20e649638455189a220430e885a87330e64589487988aa116431b8c4f10f22804629ca510c922932627ce5d206e419c15c895c85e311543758015003a0bc423a808700f928065008e5308f2395243cc455205e11e481642f185b212b410f89430d56116430987490eae115436986370dd621e424f84a300fe4b1c1788c4d189e280443f4c4f94a229343258a08989b11546f08e531c723984a7482e90c3a2c72500c2b90976417a178c21f095a00a400a801d05523e9c178920f010521e65218a1b15b229f456a864b041e40da08ac2d9095a1b9410f89430d561b4c3758029002a115c9b48c4d250608bc1aa88a508aa116431b801d189e045423a8f588887285c3f88a2c87332c3c3f88ab883af117485e411580fe115422c8637068a04545898b1b15b628c424f864b088643cc85e90671daa2b0402782e90fde466a08ac067041a115422c863706320d146298ad9161e28b424f823f0a4e110c55e83990fda099458f931f0a8a157c43c8a0115f626c48da80ef03ae0452629c20d06320d1422a87330fe2314c24f852708862ae450b823f0c964792221c21f00520074225839b088609549078b0a98a700747ac4c4f88aa128c03e8a1b15b22b5432592c6989b0d1422a8275141e0ce4251807d188b2aa456c87f115b52fee8ce8dc11b8a11dc6e14ae1897e418a56bc4bf1fc90d161a28c4f21f22fec37590d0868b398c1a28dd1189e43e463690970976434437186d121ea105487d499d897e43fa1a2c455218631a41a2801d002a453463d845908aa437487a8499010e1b7c4108c52868b2b8456b84ad005231fc15482ad05be0eec1a28fef1db644fc1e58c4d107226747d2434598d232142568ae1005231fc156834515ae00546a88c44990b31ec86e4c7f98f6437484b8e6318d22b5c00a8d4f1aa231348368c4518fd31ee6348e6315c2321423a8c7b003a00548a686e3227a539c4ae4c85898e25c263dc47d21e931de91e8e8a988b126407e4c4388b2115c3e08faa95c3313473182b115c2025c260803721f20b6c81e4ae19cc631ec6218edb18ee425c62682b115c20b6c169903d20da426487d86d117e92b8622a90c321ea398c4178809212e29ec6e88833112635446a78ad7002a43e425c90d101fa27dc24c82df15c2311419289811907192c4c24c81803a45ea621cc4d1cc6310c6404817902e45b263ec4ab0b5a152440e4c4d9cc6354456b8fef1a9e05cc0b2816f18fa439c7d28f4913b231342778faa988711548618e63112241b41698c42990331dc84b4c7f91223b6a63ece6315ae3fbc256816102ca278c7d24c7b9cc612ec8688e6309821b8c87c4c7785b2310a4c9c02f132531be260900e98db11548614c6b897639aa634cbfb21a1318e3b4838507121d9c18686ca98c31d6427b4c5da6d208ca62dc4dd12e92b5e56b8e6298b3115462bc07d26d92b5e56b8bf498a743ec30e898098a343e4627c4c11cc52b5e73185cb15ad313622c84571a9e35443e04c4b8982440a622c015003a4e22621c4c121f1103e2638e6c822f023c2b8840e81db03b41d18533022e1dda426c377109930ee02c946c9693063c5a44c39812215b48ec48e98a764a344744c3787960b4c9484c3581c2506c06e4c33869202ec9b44c2d9cb212dc72a4c2b8c0e3972614c4bf21bd309e25f90e4984b12fc6e34ad7897e439a03bc07706a32b5c1a88f3e84e709cc65f4c238a8a11ca610c4bf21c1307e25f8d76983b12fc6f74c1ba5a23952286c00d0a1a11b260bc56f26d130562b8936898274e74608cdc309124312285c4e90a15302684a8b6f1db12fee25d8e6297eb12ec8684305860a1a3c1e282ae96d30ecc5b44a05875a0ce42374a038fd61e44935470784221a6c39d8651140624ac4928901121e17dc3838a0497e308041678dfa97df29c43f88a6c97bf09e401e808b29e60ea41174055812201549f74bdda14e3b9403f8dd8899f133c27848dd8846108405444e38e6e5122265c7552325044e265811311ba138a197c421065e114a3dbc7b725920d3a5edc0ff27692f3625e87b297830ecc8f640f1876603c468c813a86a7043c08383530ef12efe3a494d0977b473c2394bbbaa06325a0bdc179163205ea52dca5b163238740b18e029773030439f94d8975b131c338849e948b139c2778a448e07088c8cb45fd857e0acc71c45f98bf21c0c2fe4ba9a1220b848334b898b8648125bbc9f7048a3d4a5b7c2e105ca41aa563c4c1008d2a965638aa485ef0bdca484b6d8f8a0d7416d936e96d309143074b5d84be2d125a9c2e3153904a616d812896a315ac2c64b4986ba51144b94633892618cc98d4b11962245da129c63d15c2094c8bd4b478faa2e0a5a2c2bf05c2204a235c76b0ed211aa58ccad7097605bc0b48f690b963e5a258c2d30d1222fc258946895fb0afc3e34ad782d205d47cd4ad38e4a1c4c3d384f70b190dae063836a958f) (q (ReplayFast.packedGroup 6 0xd1422b86fd036a195433082db144a39741fa9369154a229415a90668cab045437e80a121e606d432a9091068a504c14485d113ee26b476a82e514e229cc3f58a6c8cc302848798655022a42446a18d45095a12ac22b82db144a172c72e936921c21ea445283cf07b6419c7cf82b502da271232ac0a1022a42446a18d45068a12b425584571fd210e432a84530702107c14387a926d2289232ac345158a2b043f587d5157a43a42db867e836b0284879811521220d1433081b51fd2281421c8a6105c60b948338ed5156e27dc14441b5822a198405090f30dfa424432a81150142424422a90bd095a00a400e8027084a50342da81ad0fc206d472e90e11f3e1e8c76a816d055e22448334661a9f210bca0982450f46389232ac01d0cc20b9432a4661868a31fc2e8867e8c9f0b4c154457d88b2115454c864f0c76094450680a11a86351408a8345003a15f43308771175219568bd8ed48c9f028406ccd431a8a250a050c11508b2115432080a101b2195435486a5140221e438086510c9e2b5454c8a1a94031164014801508aa2c3c5838a510c6e2a643608a2d046629b4108831b203d1c0632a821f0142190408a88790ca21c043b3894293831afc31b47018d4a1aa410f834513821fbc4d5870114562804263939f0df928061d68029002a0fbc11b94129383116422a8b17153228d24d5c45908aa2ae454c8a1690f31a9410f8b050e031da44a1465581b202843208115068a116422a887904ae26ac31b863b0d821afc36889c10caa313425187010ca22c243f58b0c8e030e041ba83450052005400e8b1b163e1fb43808abc8cab194c32a8b06938311543208459022a028406c8879135618dc36886bf0d8218ec12b83450d4e280458d8a6d163e294418d87ed210e422455e847913822b62500c4550c82116405080d910f226ac31b863b07020dd436886bf0ed2095c10f8345002a1954626849f0946157c6c249db9c86274e25f908c93831154251838106ea00a400a801d0e031c0422949ab84ae190400a801d08aa2c3c3288655160a2b542638a01175921e606c80a10c820d144c0857d88b2115431b845908aa2a6435f8a2d14621fac51a40d98c82045425684ab08b200a400a802708aa363c06c8637153218eca6b86bf0cc21b4411a8375070227943c3867f0d561d2c43c89ab08a6171c1ec83f102ba03944ed857d1422287c4e989c08afb194c2be8adb151a2bb42b18af51369276e00a802701ca2b9c54389db13a70d440638dee8afb0054320845908aa18ec54c8637005200743298c4914fa2b244e982130afa40ca4d5ca17156a194c2ae8aa890f319046c78015005208d41a2855710f22c24538831f203e084c5464879868a1fb4586855d0ca62f622abca310fda28d206cc981014319041a28029002a087c050855701b221e4a9b823714421d4c4d589e115a2190c3f78b0d17631d9c3cb89d895a302842ab864110f254dc510898493c32af43218ab49357028443c953701b200a400a83ef046d21e616d80d88bff0e442ff4771895a250c16986aa81b3028406c897d0c862612325c4ad041728141d6839b0d9504c6098820b15a104c6322887881b304543208557051202841a284ad100626b41da86ab050e04c436885d1093231ec06c864b08722ad43228aa88c9711547ef861d1fd904c632083b5050e0e041c39413135a21843a587131b1e0a2430c8015004e1bf49cf85d30b5e1dc44f08bb1150e04c451e864b13552ec63228a7d15ea268c098c1310256518a57ac015004e041451e864a93c32b243228ae68ee31904430874b0b5e363c1448015004e020451e894d12ca25d4325c0c5260e3cea2abc0a10c8211543b886a913c2191c325864d16122c1c5688d8f0aae2a1c57383930e7e2ec424f84a30a4e152c2b1806715ea044c4d54bb18c8e19342638ad093c3190400a801d144e19143218a1b145a15749bf95228ee3028410f811500520054a9b82330ee227845138643145a1d944a149e18c82191c3258b071b1e279454383b1041e2ad4190901e8ee329243238a088143190435380a1134e31b2089c0c5022510ee325864d15b10c2e843905d056a394a050c0a1044a182c1068c47141e1a943538619068a116422b830b273e46a44ae8989130a25944b089690e661dc48d889e1069d0c2e1a286c3131a26243f589848143311c3688455014242d422a92da829f26244c287f112d9028632084590c261d5c9318115188e1b4450786a50d4e18641a280a1029e1b0c1858479068a11544c4898512e21fc424f896d140a16ec21d430b803a4224817905f056628e4170917b1d99053e32084ad003a1b2c282824528260c2c1d6840107aa053ca3b40a18c82116430987550eae1b4435286a7095a00a400a802708aa0aa415682df060e1b0c180941307760f2c8a483ad01c610240b08bb121123af47c38f2908f202bc62680a1093e423c2d78c53a5a2390a5d8cbb11549313656c8adb0fd62b7a5d8cc4d1c0637846f7913f176220e2626c2bf10fd311e50786a7043e18643208115095a00a422b84550dfa314c63d8c4d057e0ad462382ad079a32149b4902d0c3a40ea642c4551a5a18746a64c8385120a341bc936898ff2fbc5304c7b88aa425430e908698a7314c2638a428887110c5184c6d99062562626c4551ca618747304c4788aa) (ReplayFast.packedGroup 6 0x3bc36681b50cde54dc18f8115263e0074052896105a60c420dac3230689044e1a2843901de0c7c06c8433014204547f48113036a31fc21786c30fca16fc37e41b59b1e228c4b28d8f0bd6028400a802701c63d0c4ba80c51299044e050834501de0c8406c8015004e0d9c3808d8f02261fb454885eb1146038c5788a2f1371044e5298a8d0d4e0b6ca898b0881b3028406c80ef022a06d408943678fde15f452b41b5868610cc12b84ad00520fe41f18943055a0e141c48d1f0d9a0c841878a4e822703bc12b8115068a044c0da836706f6250c68e843919f10dee68f843919f50d9e12b8015003a0d9c04141b5836a250c68f8ca304ba341a1b3c5210f9e1f2c12b8457089e048c278850912860d9c1bd837d1a3a34fc69b94a109ba0c7c36b830f14cd14863e78d3b1a7a250a284cd3918b6339a227c015003a46f21fac4bf1c8506d668e8d051941044e01480150c0e08d2077c11301de06d43b289430dc634fa1b3cce5128506d607785210fee0d9c0da80ef0a42044c0508697068a116422a821f0d9a1aa455f83f5145a2c3c33e8ad9128611543b58d2d08ba2bea1fac457073a1fbc51a8b0d14ae2c5c33e87350bc22b7c2fa890311fe207c4928abb07ea1de454889b90a4e14d43ec8af086cf1a9407741b581de06d408980a1142e19ec55e869708b2115c22a86a50cfa208455a8aa915721cd42f085f511fa23fc6d6892506ce0fd44cf93391562117429790b687eb0e8c29643678e6a149c3bc83670746188c4cf845d0a922ac2077c521036a044c0508697068a116422a864b07ea19ec36686730cfa208462283990d922af42278ab51582103c45e873b0bc227cc2c785f511fa16848cf8ab108ba03bc29785088d930d14089864b0cf60fd4364857d0e032c7c3f68b1a8d930454290864b02261b34339821f0ece10bc3b891908cc3422432ac4bb1c85192e29081b50226028434b834508b2115450b8a310886155c3648a2b0d9a19e4a7c866f263e22f450d8713144e279c2c785a10a9a1cec2f08a23132a17d422e80ef0a6223f48cf85088a4306d40898115068a00742908a17141a193c32585570d9a4c7c32a464b868a045408981b50a42193c33087650c9519865068a17003a110c51687ef146a44ac366865581560cba290c64f0a41113e55e844f158915f63f887ef0d522c8a290c1b502260d142908a610afa19ec63f457d868a15f453987670c97087c4a1457d8fde19ec5364521836a044c08a83450a4215f433d864a8afb045400e87670afa250c0558d1d1a1a0b8466a464b88b211543258ac5043e1b34410894315721abc6a6457d8d9a15f2325c6550fde087c35489430c96294232ac21f0d52250c52b864b863a347a2bec43115c914860da8113022a0d1400e86cd0cf60cbc055840f0a422c6c3f7931f164514861a287f10fda4c7c58f440f868a2b0455e87eb263e2b12197cc09065e2dbc1749050865f3ad41718ebc864714844c441b5822625640da83f505b60c8c71686e310fd0c8e2078027022625640da83f507b212ac1f8815d05a60b6c158811508aa0c8c68e908720a23e1c0fe832f0d9a42542be8c811d7915f602782e91bda29740a189c8865f0eb421082450caa0cba191c40f004e044c4ac81b507ea0f6425583f102ba0b4c16d83ad022a0c8c6868e391efe15f4222864b048a195618688af229e4642325c45520ba0fd41588c811d6a013c366839f20d515f61d6801d1f8e114c1978165084626f405581951d690c8e0898959036a0fd415883ad0866045400e857d08a60cbc21180ab0d9a0c8a2bec6cd088a0fd416982b1086646446408323864639845a28ed886470a5c1718322881f044c4ac81b507ea0b4c16d8115070a0e2468f86cd1a0e343c1878cbf19022d1466b43f58ce654da0dac113043e1b8c06b8942822702846a18d4512860fd420795370226283c4d34113868a028408a81b5131254dc1c783751a86116422b8443074e0ecc32a8521157a29e439987eb158a100438291a90f4616843aa8c8315622ab4033852b022514863f88984881f0fd40da838f06ee15f40508697068a1154353864b076a0e9c1d98399081e2c6c5848a8d136a1ce42f085f5120623fc40f89250e1a441c2968aed0a6631142908afe881f0d141fa81b50d4e192c1da83b3081e19564d887f1133d103e1a283f50afa06d4353864b076a0e641d380a1022a424434b82db05a640dc14490671cba2d1476a840f156a178453c8abd071e0ddc22a873f0bea240c47f881f124a1c34883852d155a14cc62285211561103e050811521220d1400a801d08721fc43f68fe9163e103c8bd86c30df9192e0da838f0afa028434b83451456110c5188a271b1e0edc2f0873b142226542fa85eb1206287c40f870c87eb06d41d68958836b02846a18d45128615f40508d431a8a04544ac81b50caa192c33086c328260914146914f07e919862198455217a42446408ed5009e193c8338ba922fe493c194465592b206d432a86c3014204548488455217a0d143278c811daa013c5d493a518fe0ac450795368c9f12b4014864e8cab02844ac81b50afa04548488d431a8a0d149cf9413048a0a341fa94331fd210e44b643f585be115485e90911a86351425684ab08ae3b5402793a5056254dc9b487a907920f3418641b5814204548488d431a8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16aa290c0ef09f625441a2834f930a1fc41fd898884e3148452840ef804615f40778271069e168458d434f8c4e09c64a8858b041d03be0778765041e116422b833683831d9422c84570f8103be2be85f109f6193c54683910e86070456d8271146203bc10986530cce2c4c2f085fb1206207c1a7427183822b6c107845908aa208433d82711626085432290368c9f15f401185a084e3008c0238029002a007422a867b135a070445185c30dfe1bd419a8a9704e2290c04292cd189d15f610789510b1615f2325c45908ae1d9419b457d8afa25f20e0c4550cf215740e0457d804615f44c28627868a188e27d86218fe226222fac42f0d8645922f5c3932306170c37f45a18d32011a2b1cab5041a1164014801508aa29e411a897f1042227455c89010c86153e2f085fa841f083c27dc0d912d90e4e01480150cde19ec9fa420f868a008c1078259808e1ec43dd420f92a200a400a898907f60ff4107839304b208da1c9c4ad00460ff401483e9055a16e44ae420f895a26244a8802307fa00a41f482ad07f60e4c1a28015045e46cc2dc8a5114762824524839d0fde1ce4107865114ae0d3c3fb889d147221dc46d4393872626220ebc74b15da116422a84fb0efa158c2a78a9915b62bfc589864503ad13ee1da845708aa19fc99c84fb0cda2bfc56d8b130a52117485b457d88b21d2430a4521855a16e21c9c951004612b401480150e8e1f443ce83fb07fa0ab41c982370a4216e4524452187f60ff401480150e8e0e4c11b80470d3a200c504820f16010e4e22c860d0c2a19d49374337843e1f02191cce50f810a9e0cd909320d20ad472f427180522a5c82f8e55057a2572133c4bd21250366191802301b209c413383450956009c2d083f10af9099e0238641095a00a418c833706660ce4154895d130a25644b094b529620e8411e926f04ce0fbc1eb887313121d8c4b442718646008c02380d9095a00a400a83b10cf60e6c138833725060aa41534271864600741d8839b22f6036433d86670cde008c02384ad005200541388453273e107c157819b065e468c51c43238bd6148401480d90cde005433d83eb046a0fcc33386790c820c8c1c98958864712ac1f885cb004e0f640ae80150e1607dc51e832287270e4c4be45eb81b2008c2f545218046036429085eb889616864ae8047095a00a400a81eb0336319c1eb88a1045d14b60f5895c8a4307440118047068a0fac1f883d907e607bc0fb898512a226244b48965129a25543d8839702862ee206cc0230956005401380d908961bfc0fa852107d60f640ae85cb03ee037419145218046036422586f70dfe112402384ad0052005400e895d03d6066c1548c6706020f5c4ea84c703ee021414640d98046011c256802901b20fc41ed82ad0a42066c4ae4521895a0fc401483db055a0fb4023833924de0a9ea5a895c81b3008c02382a7095a00a400a852d066e0ccc19c949101b2148411994b514a228243288a488a5b008c02382a7068a12b42d0895d03d6066c633914307ae0f7429645a18956009c2bec3eb07b20fcc0ae852d802a009c4c2898912a21fac52d898d01ba0ebc2374521a1e2397483380a1057a2712284c5a50e0902860508e5c884b01dc2e38a5a8843005401380dd0aaa0392153c3b113ca0a9c1f887190e9612ac2c6802707b2057400a8d8f01ca0c8e03b8950854f1c643a48d8f004612b40148015046e257402394b505520ccc0f5d4e729c9045622c8455138103f6636898081df28c456d8b092a2a2a3206cc4590052005409f860d06be08ba050cfe91a863514313816502e63e7c87092fd188613bc4ec402381fa1b441a280a100460364153842101fa350c6a280ef04ae04544a189890d8626343f58985076207ac22942a78046028408a801d0c9e45ec4b08ba91da907ae00a801d08aa3bec62b40fd804603f419180a121e607ac76a82e512c107ae00e917b01fb02840118d431a8a036419180ef04ae0454210842501fa0c3c833837508a6397415a81eb1b9649c416d895c83d700544d981eb1b0903f629084250046045437e829d01b202840118d431a8a0c8c0778257002a0f5c4ea92711b960a9c26380fc884b036421080a100460c8c0778257022a005400e8311062a0dd4169852107ae1bf44ea92711b96188426380888047036408a8457043e1b3401184250a121084188831505a614841c49537079a28ca284c4250d9a04543278508884b109401186cd043e036419180ef04ae045400a8457004e14b41ec841f07b654dc153845306f20dd41d78a3301ba0f3c1e68a5b27ae0192296c6cd01b204541538521190210849f8839a8a4312b401482d305590a9e00e82a6884b008c366821f01b2045425684ab0052115c00e83eb074a0f5ca9b82ad084a114c2848c81061e0e2451987a924ae5032212c4ad0956115c1c28425083e1ea4519444f88420c3a011c6e3043e036407782570956008c35486a5089e0fbc1078d07205e3b0425b9032872726244b28971130208fc1c9450986220cbc4b0439388aa0e4c39f8213205a40bc23d925a889f00a400a8f0c842312fc81940d981b225b2107d4a9041e0844543437b847e479a1b3c6710cde3112191c1150645036608a80d90647028484886e30cc106d625d9088822721ec70e40d981b20d1408989890fda2632089c0d90226) (ReplayFast.packedGroup 6 0x28408a80d9004e050c0a7804702ee2c8c3d88f3f0646154c2794177804602841a2814309f60e4c02380ef02c2009c0a780d90fda2a34584839102f626d40ec80c11452227c42f8077028213040bb417b804602841a28115028613ec1c98b0901b22a3401380ef005200541db855b0a9a158457681d728c2031c2ab82131e35050e0a1864b0141050e0508747004e03bc0b08023095a1f444f18076804f036405080ef02c20054013814281b3028407781610956009c06c83e302ba05ec03b8015004e238c40280de82f70364050834303810366050876506861d344ec80ef02c212b44f180d8828703942ad80dc822b0454050874706d5045605080ef02c212ac00a8027022a05ec2ad858d01ca050a0bdc0ef02c2028408a8015004e03740a1814f8956115c2c6874b0aa613da0a1c1ad01dd045605080ef02c212ac22c8457004e1d348d4815d01b302841d580ef02c2005401394d50966037c1de40a1930a02840bd80d903a6083c1a18753176103660508621068902860bd802701de058425580a102ba053c06c8023068a116422a8abd152a1d741a082151582011c08a87330f5a1ec41cc814313e6103c21882070b4a1ab43618ab10ba631fc38982410c1a2ad44f085e10ec242f487489070a021c3a10ac0d9157a05ec0a7821f17621d3c3a98ab5067e194432189aa83a705ec0778161068a0054013839706ce0cfc072876f0ea213ac69b8bb082f7009c0778161095602840ae80d9068a05ec55e8ac50fd62b040e9821506ce01da10ac0d902f6074c53c8abd068a2b143f58ac101de058400a80270b0e039419b41d3868a03640bd8abd158a1fac1388ac082f70d140a7842102f61fbc10f81d308b2115c3e093270ed235145868643162d074e0e98367041d074e01380ef02c212ac050815d072e01da0bdc3450842009c0778161095602840ae8023043e05ec0e9826500ed074e0b0845704461d441a784f882f703bc0b08459002a115c01382770b0e1f0454580e515d6031c67340a181de05840118345002a009c050817b08421e741f1932101ca083c5758a8b018e0bc411a417b868a036405080ef02c2008c00a8027157a2b143f58ac10f3a0f8c9908a7901ca2ab439c8337018e26dc1f38563156a085452040a188ae11648d487a301de05840118015004e10ec05083e326421f340728076814303bc0b0843b095a00a43d1842b0fc20f5417b8705029e03640118345022a53e437f839926e2131c2df813f026202820a1ca9502c212ac22b8143077e3e6c45a84030b1a217c0bd81d3133e066e2aa87d8829f0d140cd80d9029d10ee255802702ba14240ac44218e021fc43f78b22877b0584255845700ee1094630858c833719040cd833f04e30e5c01380ef02c212ac1f1815d04e201da1cbc02307c603641a284ad00520fe41ae8397055a16e43f78a40872f0d0c3a98bb1095a00a41fc835d055a16e452b433f81de058400a8027067e03942c3836686d71d9c3cb821f13b10d9e0778161002a009c072875108ae0d3e21084f0867f03bc06c8457041e29e41cb8739066e0cfc49291cb06d62a24556433f872e441c29384f3155a138c295899f103a2ac219bc0d901de161c55680c705e1083e1a284570fde083c3a8858709f1083e077820f066e0c8c0d6c24f01de0584255802700ee05740d68704866f03bc03b80231e8a03bc0b084ab004e05741e583c707ce3c841278def035a0af492f8a56841f03bc22c845705e2083c191caf1018e2a42178c45908ae0bc20cdc0ef02c2116400a8457004e066c2c38aeb04ee2a2c07280c705e3339c191427781de058401184ab004e0f8c0ae826504e30d0c22c84570f8233b46738169197d0996256802904c9066e0778161004612b4014845703361d44278932109f21e74210826587f20d74138419b804603bc0b084ad0052011c11a879d13c6088c1fc8a51055a01dc0cd82770b71088e0b08015004e0394111423595d6008c07781610052005401387d1136e1d4c5838a8b01ca031c11183e7046e294410ac2151e35088e0b084ab004e057403b420f8ece0cda077c34501b2254410784fb01de0bc41a782230b1619041068029002a1624132823506ce26143f88aed151a14d419f42658c82116422a86730cfa2084622839904ca240c47f881f124a0ef454585ff16350ef63f88aed151a14d4883426584ca1fc45768b090bc21cdc2fd4265960e2c6c39d854e84470d3c17880ef041a13ec107895101b2008c1a284ad08b2148430687130e9e011c2be8a8b16361c041c887ad0bfe0454a7c8897113a0e645f782e710ee099422182230e0629441de8aa30856061c1ea42658482115418f88db04ca10ec03384c7094515f601183450a421164306874f0c4514861a782f101de13ec107895101b2008c1a284590052005422a8235046e2a6429087f107fa0e6458483350c861bfc84885cb08723fa2290c34f01de00a400a823712a20ff422c845501de00541a78029046a2a641788b0f160e17845458743046e083427d802316360cd42ff86ff113a131c48081310bf50d3e1a282f112a20d3c27d439388b21d24337860c85e30bc44a880ef00461164014801527ea1d241c9860c85e303bc29082f105aa083c4a880230bd50bc6014801505e208da290c95101de0e4c6c740ef841e25440778521031e)) (q (ReplayFast.packedGroup 6 0x16d46e445a191aa13122c4ce812385160609f8c3c8afb15c420640238f9e0b6c5a49469031e158c1ae86e108121f8c13d80228ac70b6c8ed455b84ea492a00ac20117e24f2400a8a6e8ab307ec9f345578dc245e22a7c54f0aab12e472e86cd1cbd153e25c8e5f128e39842a7947b1c5a39742aa86e51c8515568ad883922be0a5c65f84b11c71153e7168e5f1bc2251c7309387098601b47218e5d0a9e51ec65f84b08a9f38e42fe829705c621f444590250a9b1b8473142778ada09da2a0c68905a651a213bc18704ed14d62618e6100da390a296c8551d7114862f78a8e8a13221454e450185964dea27dc19329b913d623b84c489e3013ca5e44e3860e0aa21dfc04f077d0f361e682ac80ab1da43b28680802b005402a4117802a045a258c0150961137e00a8bba81e3005407844cb802a160225ac0151ca112ce00a862a895b005426f4243802a090a123c015048d12ae00a8ea288d300542344463802a469222ec015298d0cee00a833a88b300543934457802a181203cc01500f1115600a91be88870054891443d802a4d1a21dc01513ad10ae00a88e4884300543cc441b802a4972209c01522a9103e00a86ba881b005425a402b802a00aa0b6c16d1ed10f161e2830305550f9e02793a6877f0ba458e43bd802a014c10082d1156e4f1c3934281850248fa1d1c477162a449a1ccc3bb1d610c0600491588203005455b8201278e0c04984862b02010e5e702814687270b8c12e82b30ee50dee0be8cf686db11fc27f84dd021623a21b5c2490cca2b721b3c015117d0d3e845908d09ba3ca21a2c7ed0fde2fda1a1c5890b0e10221a0d25301b50cde3e793ca866b005453a95030ba50bde24384c484ab015c12a429d8982424a135c3cb02fe4a24157423f8b5229d211dc2af07be0aa20ebc2a9232e44da0b8c08f01260c420a4c0e50ab20372098d0e5097e398208ac4bb1cad03f62608e5281ef11ec6bb40d98f6a4b244dd4029a002041c7aa40278e7e17fc96487b280470e14229401d8e660e74a958774802b008c403802701fa00a400a801d0106157c04340298046202c4c28027002a007407e8083103a008c04384551022131c5d6849f0c821b54334802901ee25b4011898907420c844bc897d12ba04c4a82895107ee2592014c02712b2262439980230fd203f40338029074227fc495892f10ee41c4135823b047e045406c8ab9160a0bdc3838a9f053a293207ec023101603f2098c7e90e661dd44979071124a243c22b87fd131a1e442098a0324c21ed41b6897502e225342aa894b0fb2259207ec02712b203f44c489850ffa26343f4873307421dd43c88925121e2f343da40fd8262116422a864101fa31644c086db0c6d04c601186e10dce316207ec02712b2191c636839312f903de013895881db07dc8a340d9803a0cda040c08105ca0b8c75b40819d7e0ba48294027931203f422c84551042095c22b802301021b9c263880b0b9e17242de851d004e26144c089710c92435a013c023101603b407b89850046202c3f4845903ae009c566852b159203648c684f314fa04c40a441d780461fa4297853515f22b8c32480d909e62a0c0a4c0bf129503de00a801d08aa02144d789b113461924a8c40ed81da2b642988afa81db14cc29c8acc81870ddc1c3828c814309148bd4081866a075c4b6841301fa03dc040894d08aa128c033849f00461fa401484ad10161514050898512f225d439989f1018603b44918951017e031444c896524ce0fdc0a486ad0d561be207bc33501fa116422a8821043e03da19fc311084e420207bc7d3095a005400e8455130225c462c8085067e03dc5b486cb12c21abc87990c108f2433a07bc9810fa6115c00e845512aa31f407b897908ba296219fc4550ed61d944bc898508ba19246ab408188aa02042514335866a008a07ec0fd03af204401140fd8052008c37080fd03ae14b219bc80d0621075e07e80230daa1b843f4867b005200744b681d722f637dc1229191285a0a444c48641066e26144b4839d0eea10344f4892283af25b407e80230daa1b843f486730cf6190422c8455104200a44c48981130a25f419b839d0eea248c6d682e703ae258434683358ffa26320ebc24503ae0c541888427131a0a443ca896881fb19ec32080fd044225b44c48965041a534c4c240fd841a19cc33d864108b2115441080230fd226244c0898512fa25b44ae8733073a1a6c2f08775266a17da014c0fd004612b401486ef0dd21bcc198833518b20aa44ae82750b7103f600a801d08aa008c07e86ef0de6316424f808681fb008c19f80fd130a0d043798c588683005400e834081fb262419f852700461ccc3b689590632116422a86dd0de618dc62c898101fa019c1bd43419102021a19fc6ef00450cde22c87310e761ccc30a8b0686470e1c1ba813c85ef103421e42f19cda226a13bc689186d09c603f8b7684cb115c40740d38ece034a120c2ff149508f6240846281a30e8c06842358a82132a111c3a309c508561d7841a841f1cdc27a420789a6169a0ebc3310be901e603c921483a7515c4fd41c180ba27b20d6c1712381066e2f3934282f7515c6684177a52a50e20a7c4af26e5050e0ae816a822b08f411f8a6a81df168c0e440d988ae066a050c455098e4a5a013c45908aa2b544108a1a80470d1401180ef02c2) (q (ReplayFast.packedGroup 6 0x3e5c01b82bf02ca065c04b92eb10563cec89a91f7015a46e229ac4ab0ad615a434187cf05b617dc36793690bfe16aa07dc6130d9a03ec106853481f701446e18687097e191c028845b0c9e1a0c3138fe100fa432c2518f9704c625bc5ba841b11be030c0e480fb2191193e341864f0bee40ba343c67d097e191c028845b0d06128448990c50d9a432c53d8823118a4cdc864896f083519f625f85c70c8d19d6303867385b60efc01280f48cdb2a148f546679fc2470c8644101a05e040482f4665897e191a327c607205d118623090aa8c9700d40b790552385191e02890c6872f06841cb461380a24222302c2bf056a405a278d05f09e240ba29ac0510a6917fe361917a8b570de43b28d131ab64ba41cd82b5154915f6931951f0af21c5c3094547812202cc015453b8ff2497a29ac49d0512116c25187fa89eb135c05e449d893a370a0abc01902ad1366a778e56893b49c48518261204511ee9388e4e822f12ac08b8c1688f3390c2fe8e2c88ef014472a43e78f821cbc1c683c9080d0f4e13a897a877f0d740c492ba877b04ac9e893b72a7509a68a0840c80a312ec028423da54a2c6207bc80d22f501560c4897306ba048ca0740518972014402a83bd047a013c72b8e4308ee3d6a02ac4b900a2015407b823d077a013c7ad8e4280ab12e402a80518b56397c13484c3258e0ef411e804f128e014430e83bf0b1217fa02ac479128e51ec1f3845b1cbe01541348e5d077a08f49df8e42877b11e4730423d9bc212e429a847900a207441f384c31cbe398472d806d1c8608f41de857d1cae35dc27a85ed11ae38e448c82e3153a15321dec3e70c0e11e4730894728f6116c370853b11ae131423d80551aed08f623c8e61098601440e8806d1c8632fc047894728f60f9c1348e5d098a08f446b8d77123200f402993ed1c720ef4100908105a21a246f7802b0f86168470183d31865015624e860704fa01543e782db150217dc10e927701ce0d7c3438685025213a431f84d90a8e1a0229ac4b91bc2191c3258641128e159c2c784790af601440e8947b07ce397c3278c2b1cc2395c29a860508ee0b8c26288d711b2224c43682db00461b846f78e63021210e40f0832903c6064c12b816114fe296a32cc4ef2415192e25c82690b1e11e44a3857b00a207442618e5d1cc2397c6f0806d098a48c4325464f83a2130c0368e608c97398430293ed1c85191e2d7894689f7200497192fd27c511e6466894707ce191c028847909f6013c2c48e5b098611e4320894708b60cec4b785af093d13ee1f3894709f6191e61586830bed18de2b4936889f70f9c4a384fb0c4e378488c84ab0ad618ae3e7818f05b60d742038409083e0f52313c6830c4702442b6840c89f7116c1f38051128e11e427d8e5b1bc212ac2b68def0b42380a30fd3690bef0b6ca3444fb8d060cec4b787cf05b61aac2d78bac877b32fc1de8e3887471f6c48e40518972014427d8e4309720e8c72f45bd9de24e1a1d1c3a300a21b341348e810b7a0f9a1d1c4b9128e014472f85f70092187c6f0808f06760e8c72d46218676396a30fc947270e18562e38e568bef35dc9c3947b00a20f9c65f94331bc116f67ee8615227d040601e809305a20402028c8cd1cc24e1c02885f7128e1b941f386071bc2013c72191590dc220fc29d85bc8bef01449c384c3128e17dc963804908f60f9c30e8de1163a0efc30ac2df0bf72adc71c45f79cba171c1f384c308b611e430e85f705ae127c6bb803d051e2f4a2fbce4308f24efc6f0426988f23972028ce61128e4e1c02882690b7a15f623d84c5119e231499b8e5684d3251c13486e500a216bc72d83e70c0e1b8423d84c50a76235a29ec011266114ee48c8e431cc615045a98e3888bf1a1c2be43a18d0a5012134c051270e130c96389470b7a08f6730804908f60f9c30e8c2f163a1f5416f8e63156e1ba471c823d1c85014604c869708b64e1c1f38615185635dc8b0807f00a6397413e85ed286a12747618475020a529c37085fb1cc2131472183e7041a235c46788d312322314475862109fe0e8c29d853d16f22f9422f80510e820e8430f85f710ea09a2310ce7d16a638ea30ac9470c8235dc03f93870986173437e43e789760f9c71644fb8da6397a1f3c3e709f61e3440488d305ed0f9e25b83e68c1b1a24169935c8bf737848b08e5a87cf12ec6bb85fb25ae183436984fb009e12ec23c8e4304be0f9c30a93870b12155472c46158976390c72c84fb04be0f9c25d86150aab396c2aa8e3887cf0acc1f3461589f6097c25d86151c7217f41f3461589f6013c25d8479098a233c89c916b2156064c45c8e028c1b13ec2fd84bb08f2398458a938a8bf712ec2fa85fb097613ec6f08e4300a64f3c12f917b05be38e42fe88128c0b39642ffce39087a396a2fdd2d70976398427d84bb1c86097c23c85fb0be2196440a88d7098917ee25d8e4309f618743c584bb1cb2150471c45f580fe37822f7cdef2822380a2f5c4b90b571b9472f44b5896a07322aac093067513ee25d84fa8a9f06a445c44fb8aaa153c4a38e610b8e395c23b85ab0bd635dc8b08e5b098a173446b88cf1cc624644548a9d18020b7c27d45eb80920e8c2de45ab8b5637822f3c3030bc306cca6e4555897615522d5c5ab0b7b16d472d45ab809e0e8a2d3c057062916862d08eb88b47) (ReplayFast.packedGroup 6 0x168607491fb0b411d86341818105b61aac367933d001e00844b982370e860fec4a7450b83020b6c43186830122450c8ec86990aea15dc69f92a726d2142a3aecd8f0f0e10041b987a707a91d4e3d087a70e0e363c200474d9b1e218411847278e4e2e5a3a1ce851c2a2c64781474191be030c1469129048a1b2a319c4750f2611d43198621182248a239dcf3b1d9a39546e190c922663e5a310d1cf0c411cde50791c52999104e02c827f0122366c209473592b603ac4ab831b12bd14d639a85348b43283c4c14535807e039429a92bb0f264624117801b0b42363239ac01127a51cc65a58b570fde2d6a2a5c44123064c2c2a587928e171c2c5c0472797161fc45cc470f801e0084119470da98a00aa241c05f22f61b04a60848309511556868855521e91c2e5b8843f16e51c1e83d834529962f1a381c27f043e07e436e83d70daa1cba380cb810f722dfa377c4730a8a4612218c43106691b7628a856f08e61afc2d646d58ae24ff2332c6130cc91b265ea87eb17b113b627680e084ff1dac13f4699a426318a333c20105a208da209c091082519969688e708c67473c23a93b1273918868fa846c8bff008411745a1921a3f4c2364555890e374229ac1490951142e3e586aa88331fac20c448380be308ca60432b80be4ffca60418183020cac817447b8862497a195c18101f642d4366832a88274a9c8ec432b83023954195847b0da60a240c0849d1872370c7cb9089057e104c7668b6b12ae0114169833b20be4b2c0fe92448827060423d8c391f2e34c469a832b011e12ac19d856908262c640b28f3b1fc2171c254935f26762a3c473836109de4c92209c1810da6422415f832b093a104c419889300be06043699089253a0c9223dc181183511de2418da68303060467844619ee64ca4756418183020cac9ab41818cca1b3425d84770302118430984bb187200cc72e82611bc2543c7014181897611ec97b818108f111ee19584bb25ee11ec72184c511ae224c192848385be49a223bc4871cb9118625d861306561b4c144847b12ae18821ccc72f0a161454254846c865716842aa8535073211dc241893708c201fc7cb9089205e432c0b28037057e097c04b883311260cac2ff45a188c23952241c5550a6a0e6423084831fc115562308c1a8a6b118434c4483811e24dc02989b322f6171c2414505a06612fc716446189761182274c79b0149120e8ec8207090511861cc808f08c20cec4a344618a0a0e642308665096e396404791d91cb6380c2b5807f242624dca3d80530a6a124c319846d0f2613a427e8f131bde3ef40958287074e4c9229ac1d10d9e1772282c3990a0a458470e45058cca0e6425b8e1d126e014c04789b322f606bc72c91d90ad2120c2e3851e89074bb493f847288c30e6425d8477128d0e661cc8667126e120c23090ca8907120c333853518720e647cb81651ca911861cc850508c240ba282c3991d991186333853508c210f419d8483073224dc36980d504be417c4ab82e10a0a257a230c399205e0e6476686670a6a30e41cc86d31f2e39548649089134a0afc23045358732306a241c3990a6a3f821ccc4bb1bc212ec33389371cba199c3098399087a1b2461c858f1c5a380c2aa81950da6390c23c825f05c249421ccc667126e39743338059073211d423684fd09061b243098c391c06396c72b8f130da90e6636486670c2630e449b86d30732380c72d85a10dab13246f746c9897614d470e44c980b2132235dc4bb1bc11a7601d85468d3712fc729469981f642d2346c2e10d0f0674958467da56642f229ac5350cce24dc33e8c390da616d48178ecd1caa432c7cb90892596097c15f92eb168a494479d905f05be048c1698541033639ca33ecc1b0a6b12ec6f086670c2624dc2e384bb0da616d461c83999cae396c7168e5d1c06390c24181a104be131446888d7119e215444991390a6a45cc8558e3905be001c16983990295199e07d90b50ccb03ec96d464f998212ec6aa464781f642d4309c4bb128d14d615993a08a471c4465743cd85a60f32121c243050d140e16d926c88ef15b425540fb8da603ea230c82b0827025c01b902e83bf182c39741818d064f94169801b09c503ee07d84768203067428140fb81f6014476686650202104c29a86cd08b611842b68181034e148c0ef446180a243147cb86872192013c23045aba766165229ac67d0201104e08085b50cc903ee07d86650202171c255856922c2116c4d981af0a4a1b340efc05108b6431424f90c9219611f4854410181f6199430985350b56083432380511fc23b3420990c9009e06748e18839107a215443481011f2e412479d816f03be17fe36790d0820334d469f81651d7222440808f3a8b5701447f0864f0b5614d40288ecd009e17fc0ce91c3107a23cc7bb90c48c9f14d4309866500a2104e2098ecc8c8f14d4309866500a23f848628ecd009e104c864866703cb06740f2883c88271a0c209843d1f2e52b482f45ab8a6a184c07d866500a240bc76682bf009e1b3c7f090d10b5e4324333864b107a3cec434904928763e5a29ac61301f6199402880530b56115429a45ab80a23f84309805101f619942d586cd0c8e4314327868788fa432a327c4ab0ada014427f920d1f2d191e341808f083617fe02890c88b5712ac2b68683011e106c7f0902f2192)))) (q (q (ReplayFast.packedGroup 6 0x3ec0d8c0e90349030e0c080550da6030c16d81b08187060402a86d305b61a0c061402797ae2ebc5ec8bc30f221fb401341b19b1e1d34118871311be174a0d2cc6b21f9030e6c7835f0e9a08c43c0874080ab03ec01090c300aa01f425180c301d725bc07486d9081d03a63648bd681870154010807d09461a5c0618705036e07442ed40c381f60084861870700ab1a9c0c0860b0f0e0e3c38c8d8f004201f4251869717ae2f0c5d785db08021cfc0e887050c362f62010c6cd00aa1f3c69f86cf00aa03a419d81810da603ac4c380c3246e1a0c010884312d6260c3f88733073a425c2bd820d0d2e0b6c2fb87b712b6258c190822512ad03ae02a85b501d3087c02a87cf034a1b4c07486cf0043030c02c827f030200f402a88630d061ab416d85f70c161cdc54791d9004203ac6fd89871306256c229846f0e66107c4c5841912cd03a60c080c300b209fc02a81a50d0606c48ec801f007a0b6c2fb818d088a163407481ef077e020c042823502064fa20d8c0c300b209fc0c080550d0615ac2b4861e834b1b4c061805904fe060401e8055187215ec43186830d5a0b6c2fb87cf0d9e182c39b8a8f23b212ac0d281c712d6256c4c189870c2e47ec399909725ba2144361898a834b00f439b8059031a171c98b84090b1a1c141ae82252326238423990970d8206940d88a07063a282a0d8c321063e28da0d2ca3f142a0c6c52f40c39a7e06c402a80c30da6060419d801704fe1a0c36785b5061a06920d8c18100aa030c19d86d31a7e073c00b827f003e15ec43186830d2e0b6c2fb86cf0c1608dc1cc87db0361073e02a80c30676005c13f801f0302218c3e487bd0731030e10f86cf0302015406181cf0da61a0c18681a506f20e6c97341a58d061b4c2fb860b05b61f3c4318a8f034a47641cd8734861b213446f83ad2252082a0e7cd3f0d9e1b4c06180550af6060443186830d2e0b6c2fb87cf0c16073c54791d9002e08dc25481b10d7e46120e7c379070a1d943b3921304fe073c383804319fe358c6ad858919b908de1068483130e25ac2d0822512c61cfc1c887b6818701540c08683018617da0dbcbb717862f5c21f8bd4836312a442188e10aaa25ba0d2c86306e20e9454791d9001e17fa061c1810c16015443186831a4e030c2228449039e171c254846b12de2a3c99e40c383020154693818d0f9e0b6c3058c3910c64c5c204835d01860e0c1c283c908522a3c9b4858d03f213949b140c3831a1f3c2e384a915a611ac1ea8a8f06cd015606186cf00aa104c22040558302030c01e82db034a4ddc10e86cf00b209fc431868300aa110491b84f306be0c341aa81b71ede0e3421181b111f6009411b83ef07da1c0a0dbc7dd036e1174397851528e1117634187bf07921b52211c03d05b64ddc10e805904fe218c3418f6f071a06c447d8025017208dc39781f90f7e108a1afcd8f230608c21aac35f0f961d6a0d2c0c30d9e06941aa8413a46e177a1aac1a50d9e176a080c1011da63f9c0ca8f9c8203040475481971d4106960c080c30c160b6c36783550f0e11040d28445082634fc02c827f0d0603a421293e9267a06c400f88fa8827111422e41a5a46e060436988630c1600f4209805904fe118c69f86a50d06016413f8425267a007c11282db081210040f981e911f61b740d2446385b61b3c341945b084a4cf400f8021045e3eb427991ff26d21efc36a87db07c2238484b8743137e270c19089ce88bb00f402c827f05b6516c07480828883060436780c3007a46ac2eb4355807a09e418691c515950c3613c8355089204bc1dc41a5a6d20f249f440e9823e004c8b88f6e8187060416d88630d06030c369830d0d9e03a4355821f0f961efc22e81a50881117628185150ade4c2c99e828d0e1d1106341818105b61aac3df87cb043e118c431837906aa1cbc93a856f0dba4cf43b085a51035108e1f086d4861b1b4c06181810d9e34fc18686a50882117423784530bbe0e14211850f084a16b222ec1810b76111425481cf08d625bc21291d888830b6c367868306f211241d68425267a263c39a430d81861b4c0c08d3f05b61b3c3058683061a1e1c35284410952143c985828d0906476422e84250e0e3542241c95b12d6255c2d08321212d1106341818101861b4c30586cf1a7e0c343c386a508d6109499e898312de47ec2aa430d89060b6c367868306f20dd41b98355084a4cf421d800f0042256c4b5830d045e2144220909713061a948fd45038e5e0e2434c827f051a00344c84483a426045a212c56f182906961d6850281d3363c2a582308187060416d86cf01861b4c2ed85d7088a112469f84830a8a4c2c14680e907de1a9411840e98da6030c0c082db0d9e176c22485d7088a34fc241854526160a340f781f503ee142c34186ab0c162efc0d2866501d20cd4212953489071e4c2358620839f11d4235863281d3007c00b80e90dde3c1c89441a586ba14d2061c18105b61b3c34186d30a16176c2eb850d0d56120c3df81a50af2134c98580c32916184c39d40c387d20f8c11888df018646240e741a58d06060416d86ab267a06943b0450d8d9e199435281810c160b6c36785d70bb60744369850b0d2e16848ec87530af214341128d8f0e4e1c1c36187050e16314c190831b173d1c2e3858b7e8a1b10043828707141e15743ae850d13a9) (ReplayFast.packedGroup 6 0x131402288cf11a644e4404809b243646642f7441d9bc2398446686150dca3974022841d297e38b4102809d2272233c396441d9012234c39642cba54a076c179841c83a70b2c0e9441f8fce266c3e28404883b03e40e643c7a23a0094950438fa9ee22ea1b8c7450a3e15d40ac436585d22a721afc3bb29150d562608d9883631e940d840298052043c20f42e180be144c28784e884d71134a44425b8a0212bc135422988ea5302105c3c70231081616f82e90bf506fe2a4933a83631e9c20641a3a9420b4c344860d07960ab4012820504120c5480c838506e610b438487cb29321aaa0a2cc3b0a36125498d805911821a740df9516815f00f49f4808280f30684057946710ba0512025c04b00f2390a08fd1df20a101e60da804b8096068c211856f0976068c029804b0b5a50bc21191610416529c03c8d35219242d482f90c503620ad427f90cf0b421bec29a90d105b631ca03cc1a30bce012c02992e5011e087c08f805108de01e208fc1a30bce012c02992e5011e087c69a80798b5a50d4105827d0cd2047c03c8a6f2329068e02585ad034601441e692da834716b418e804b1caa3b3411490cf05ca068c188905f056a4b6437090d1031a0b6c2da899b18aa1f54864422980aa4b4a0d1c5ed25b1012e1b28229009611e47168e390346397449b84951cc21e2c30c931a834707f472a825f097252ec023804d80aa3982025c229063a087c27c84bb04520d940e8860520be40bc6978d33071e3b3449b8b4505c2433c12b825b225a4b641af91df213215ac8af84b10dc2107479d8911009601348688169153a068a114c56f09760d941b891610452432496c80550dc2433c86887d506a90dc625d8ecd09e242d2114c56f09760d9485a90cb25b2417c817822906e10e3e76690cb20be2d748174365863a087c1b2838f09f313e42cb45a18dc24b621c7c38f0adf110472a438f897640bc15f836500a64f94867916121924b6418e85ad0ade1b8479d90d1071e1f540c6827705a62c64606459da89e23d21b2c31d0b1216742d685a11c5a378473092d9087a1b8472d83651cc516b62cb831c8b4b097c92845a18976167618e92d90b2e34d407d45978b9a15522c4c05525b115be029803b0246273213fc27f22e515ae01d81231165155637f80550df9152e34482d3231514d63b381b1071d145e567917923062b2c9974511956e0cfe19f93c4888b1124222838c8a1b11b4618870c8a1716d418e450388fa53ea27dc57b063913b61b084ec89f3014c24a92130c61138e186920889ab12ec22044b59d7e06847c444b1810248aa241c107021e3cf2238c35d00a6023c01e8201059e2fc40159171280d005601e801488df484c6964467816650a411b4463939615b4048803f030a48b425a445d84fa22ca220c0511ca510fe26984d502b9108e49881af007a24843ff441f82163c5206cc73f01b1106612f85f32695103e9088b0283571d1420780e482b706ac1e3815a882720dc414440f8a8603721e6c49529910f266ed8f6b09f10e8e30c9380874313f430c8470873b54c43ef87a108190d56817905f05c60d521ccc7d526cd0e3e3f288bd0bc10d561aa829686e30154867436b85ca01148cd436585ca12ec3ea8a9d122224548af88f3052e519c2cb8e3928f2380a1afc2e9225a0d5644286b486a74ca413fd3b328cd05fe248827f0c41056e0bf815a8677049c339431da5a230b2186cab704db0cfc8b24237a8d613ea00ec7f1003908d60b2846682071ce4081422985661e3a112cacb06bd082e0298ec281a70df406941b188aa50ca0d2c6930799060634784e2822f180c1d0410d843e3b02081c10d06a5008601087c281f7528425840d3870e472202ac6cd0041009e8bc822904f608c2010c20b01f6008402a87cf004d0156a3d8d52804f1b3c0c08683034a0604369802701a60154081805322c2045c9e6837908a5040e369802701a6015401086830d4e08d40498c630206263c0d887348207005c04981810c16180c01e80210d063bec136836b14260e8c36587dd0205009e0c08683034a0084251802681a71b3c069410382061cba069c18101a61a0c0d2c2db0d55034e01080d3093e03ec11a85a10349034e0c0802101f6069411a80d3141e089447085112971034e0c080d3007a08d400b8086846b060402a802101f61a0c206864f0849040e13c826d27d2542c54d8f6f0a2e02e408140eba70e3fc2069c0210946008403e805501f61a0c5e18bd712de069420687ed0b3a2f62013c181004201f402a820d01f61a5c301860b004e034c4b7840e80ab1b3c02a40c3807a021c5ef8a9a80ab060416d820b01f6008436986830d56069402a80c3177e171c07582350d86103c5028734846b1a0c1b2840c81d706043058603004203ec11b40c38d061aac5df802101f6127c06180ea80ab1a0c07d80210416060435581a50c16180c02a82350e0e1d9c5478941081d08de3278a8e846b00f45078acb0f0e4a0c09991248417008432341b7897e42e20d8c36b0415030e33e90b480ab060402a86830bee0604305860300420154251807d041a03ec341869712de009c3b38a8f0819009e0d88d8f0e32009a02ac0210946030c0c08055036e1c1416d81812102008403e80fb0d7e1b0c5e98ba117a22f545c68bb70c8626620e7c3a5046106de061802100fa)) (q (ReplayFast.packedGroup 6 0x14423784c325ae015428d421b8136001c03f8e42800f001c6f041fd800e026c26185f50095056625d8158834b0c34925415982b2184a0ccc04b270d056610d8199063207f402892d70136001c6f08cbf1cae39742ce8e5300a6235c46789191152069471c93990c3211cc27e82471cb61d142b593c11c0615b47ff8159099a2f6a123d2d705b6023c04d947b0986015422f851526d208747a541a5a5ae51ec26182010a1e0d9c0d286368437066418c81fd00a2130c04d800725ae01547168de1197e39742ce8e530566014c4678e39115210f41b38e5b0ada380c28d940283fb130c0fe809a8333066432a41d38126080412389d48333026c03f86bb000f12ec26192d700aa398425d8006829f155c34040078136066400383cd0881001e25d814f000e0a2c0e9420585be2adc197414f8976053c30941ada1022adc10083e104da08ba0a7ce5d000e130c2aa800703a616cc10d409d98621a72003c4bb25ae1b9404d92d703a611040cc8205000e48dc72d819d013e20fc48c8a9d18e9001e04d92d71cba074c22080590332081472b859d11a2233c412915f2272027404f80090002001c0c98195033a380c72d814f1cb206b46f7869d24ca08041dd829b1c71053e2b9809b25ae32fc16b8275087a538c71c829b0776053c0af860b01cd074e25d85bd096e130c04d81d303fb012c70e41d38b2a4b5c0cc82d70136130c02a86e5044a110402c8b0b1c3a395c72e8e591cc616d43b78e5b03e607dc3ea841f17f1066625d8199009b4b5c261804c833312ec0fe819903a60a2e04d8441246e124c14541fd8c2612ec0cc81d3013638b422081fd092a0bac145ce430516396a175c09b00b2125496b81990132130c02a843d065e461430c82c788f216620fece5d03fa086e721859d0682396a0fec1fd0b3a39720ccc19909864b5c02a8856833312ec0cc4219887a41820ccd2d703a638b437281990b5a251a0ccc09b25ae16547318e5d0882016465c8cbd06321a5c91b84931cb606743ea83a1098a4a8c47788f511f221bc48c88f710822a74358819923860bac176864d0c8a19240048001043608643f9839106de221c8d682c68743235c467891911520e822d6c5951cba0744261859d0bba07f6467913911a2457c96b843d1c720ba40fe91ad0536064c0ca83bb1c06061c93c459d8e5a395a2cac6e925ad074e25d81d28a13533438341d7a63e07e20e9c5951c3a130c18e809b0b5a4b5c26180551cc2026c96b84c30096396c71681d31c720ba40fe82d9089606343e784050dd20eec73185090535074e04d92d70986012c72d8cbf0d120b343748e63031a15043e781d326c2380c3ab94670b3a075a2d6d2d709861b94025459989864b5c02a8e2d1c7252dc73045958ba638721f3c35d1002063c1f344678122119a1d0c6b10742166220cc86f083115ae0c3818f1c0627e46f742ff811e00f410082ff17e212ca2a6c195286d151681f82b320dd0a2e04d80db033a0b9441f883d123223cc359828b0b290ace12f82b2897303d47e68fac813712e404d44d580d22c9204dc09b09a91246362840c890f1a8c5c242b383fa0acca5d409b81364d5a242d3f309d10bde131856a85c305ac0c88b24822b0454087810b1e2d04567ab81072005026e96a84c301360c6408a82e100aa0cbc42b84850976378472d8045013a466c89c87d5119e398c37082f71cb9121604d82e1022a130c02a885706320cbc18885bb08b612ec6f08045013a487c8cd883f1126121472e848717420c742d784a8890b32fc4af820d0c82181c3708ba51cc617e425b88fd1cb236b42b3916f021a0ca43f68baa822b0b8496a84c300aa215c08a85ad090a130c24392c6890b026c02f84c3098a235c48c93990c325304239854509510456261805510ae026c2eb85ad05c6045490184910c321b8499d84fd0976396c1ccd3c31cc504561cc848502290e6625d8e5b098a0e642a645d78986015402f809b06320294a0e949c8ba7130c28545bb85c24b5404d84c300aa215c67883930b5b12ec71c456b80621d7a1b5c7d506d50b8696a85ad05c2130c04d804500aa12ec7308e5d090e3d6a170c4c300aa16b404d83190976378465f805f0c260d9c2b6856b0a3612a423985c705c116b604d85bb25aa130c02a80450b5a12ec7308e5b22b220f447984b71cb209dc3708e0328ce398a2ddd2d50d76130c90980fb063916b626185a1887a0c722b7c62d1b3e4afc28f44f1856613c229fc1870a7d15ae90994c10a36507229ac6192779146e169854101f624f481040638d12006c03182ad230e39ca287c68905a203ec010437b85a2420455b92090cce24f421393e08417082c1bd431780aa0b6418b446d88e619a4236450787964b021acc03f156e199c1ac84588a0300fc2a3409b8caa026c9ab44f982f63672278c1950a0d11363e08404813712ec261809b00aa233204dc4b7098634fc04d84bb089912c602f808f08ae1454331933a889b130c72c8e61089a01b4a498e531cbe17ac72e84870962396c262839918e912c604784c30ace0cac20686c515ee16bc26184a9216111362e38e610bd612e472f85b51cb6130c72b84a9089a394c1a38c74889b4d54a60933b06ee0dd4a4a409b896e12ec04d4423939604da20ed1af1fe627520e9c44b03a5026e72c8de1083a38742f58e5d090e) (q (ReplayFast.packedGroup 6 0xc5c1ba8dbe825f149c2bd82470c9204bc32bc6eb10f504be16c87cf089606342da9361080a2b4c32b81f9025e41fc6ca94748caf25dc2148d950a820f5203cc5d718d201e428946498af62b1c123461389823faa28bc4c1201913c6019804504ba447a16ac101164d0a9609b8b2884d7304c9144075902e18da01cc19d01b6474c77440039cb2091c03880391bc2395c00186e30a2e000c13585b100ea35fc6ba8d7d01b620fc47b85fb0dce360a135c6eb0007378428b80030b6209ac37682a5008a390c72d86131cc50a966ba8d7d1b060b94a2180da84d7145c0018e571aee01d608780511c86397403a8d7a8007395c37885b10a2e07443568649021e014431982a509e2000c72d8e03242e0d4c45381611cc60eec16a826a8c67011431991391dbe396a152c0910ada118c15292008c9f0e1c31c92be8c93145c6bb4633904635dc8cc8dee8a2f378428b82e50b62396c06d883f12322a742e48e628a2f145c721461585ca456c2ffd21d294506660ce81988bf710e43b787d50fe514b6308864e8a2f1bac6f086f11cae416c160803d0de6145c82d852d1cd24e5c735452d8d5a416c2d886f3007a145c2968633247a3a1a296c21f04ea00f463c82c9083a275438e87230bca1f7c9fd8aab07c6109c1eb80c30e0e11d463b8e6a8583394c23e8e5c809b18cc729403980e2091c01c804d058214b46f186e31ad637746ef825d0512379c24485e3898e2dd2296c2c1009a14b46bc85fb05d61b8c73b452d85821b8c02682c10a5a043c71680330b620144a4f85fe8a5b1b8c6ba82e51ae235fc1598d73087a0d9c3738d7d0ada18546c142c1809a37841608045275e1bb42d8852d1c8622c472f452d9c563d8c91042c19b0235d46b882c105ca00046bf86ed0b62360c6be84390d0d0136375804c89e3527c4cb8199832a3832026cde10de2395c6bb804d00a30bac72e404d9c5a00cc08789970326065472e8e030de6272c028403980e2091c0268de100721b8c01c8e4303320b949c986ed0c3213c42968e910b623a2406d921d0d6d14b616086b3123622548128e6289e30b9471a86b30bc6246c44a8841204a48eca3c8b548333390c01c8e2d1cbe394c16082e5256e10e43768e628073378435680391cee3924717825f056638ec04980011cf21a240cc8e6728fe4e4c247843d267a30c473a856d05da036c704803b107214b46f9419985ca456c41f8893065210e43738e7c8003097c160819900020e7a01cc6ad06fe00e4324803b0cae197481b8e6928fe4e4c02c848f18621a741768e0f09e238fa32ec6ad06fe00e4324865700761974a3f939300b2123c61886190d3a0bb42f182b3244637fa32ec37f1ca5195e01d80d51c8a1956a3f9393091e30c4327c5b108d1192672e8e431c5a0acc729947f09fa38e421e83670ada0a2a01cc37f0d5a394c9c98059091e30c430c80390d3a390c323d2231c05178e9118dfc807339747218e2d0072397c0ccc25f05ca0b040cc437f9c8653fc72e404d9bc201c41bf86f1009a1ab4729803b28fe4e4c02c848f271e178c2d88645a9d627721bfc0710de201c412386450dd60dfc729947f09fa16c43a281db05151916038804d8dd6013231bc47d27150136038804d1cad0dfe7298e2d1c7216e49c982e906fd18ce23e95251c7118c630e847d18c90a2e6f78e5b1e26380a026ce5d1cbe11f4026828a8c5b016401e892921022adc16880b1084e09b40e980ae8c4311f4a92461f89fe1f5448b8a9c8c373f5c78482c71b41185e17282e91c6d185613f8d6e8c270b949d146059ca63b1c72d45ff9c9a241471945fb9c92241471744b59c8624147164007800e12d224ec0070939020600380808bf3001c96545f5800e39ba2f9c0071ff117c60038e1e8bdf001c70345eb800e39c22f3c0071e9d178600390408bbf001c83c45db800e3fd22ebc0072191174e0038ecc8b7b001c86245bb800e3c922d6c0071e9916760038d928b33001c6f84595800e3d422b5c0071e15155e0038f2c8a87001c867453f800e428228dc0071f5114560038ffa8a27001c7cb450f800e3be2262c0071f05130e0038dd48977001c88544b7800e3fda258c0071b6911e6003907488bb001c83b4441800e3f2a20fc0071cc910660038dd68827001c6d143e1800e36ea1d0c0071b550e460038fba86df001c78e4341800e3b82186c4ff1929091e72c82471c390bb6049843d08d10bae72b84891aed0b1e02284131af501466bb8e2d1bde398c0238039008a042c028428b8de6398a123c5cb00e1086e0038dc283330e7c1928009083222320acc6ad0df1026e003905e80a31dbc0284071800e3952028c2610be601c4413865c809b378472e938b2a4a18743b788cb1c72205432b85f118f24c12003c4bb009a12ec4a381990436026c003807f02b24b5c72d8e4300a2394c24a8c3b298213f430c82471c720b8c9cc82c7122a00f422e88f30a864f047ff8e02848f056465f80fb25ad086e96b809b000e01fc047815928f610f422f8cbf1c8638e417180511ca6125461d84b12982145430c82c7007a09f416d93588333130c04d800700fe06620acc4bb009a12ec0ac861283fb40b4159905c82b3056410d81fd000e4e1c02892d70136394c91b84931cb64ceca6084fd0a2618641238e392732245447993c11c061f3c2b6853e848f) (ReplayFast.packedGroup 6 0x39c0e88099048e001c23086e3005a1bac3568261007a0b6c147835f05ca11c41888b85174e0ad4185861d20cd11c616d8689253e420455b82012316109c18a8389098e030a230c1d10132149c00380e7005a1ab44d0804b05ae1b94374822518d21f3c225818d13361c1a1e6c6e321d1098601e83cd04c1039e02384bd01cd0986247805928fe4e4c9c786450109039e0e884c1048d00b6073850b0dc6074404c8ac70059039e0e88099005a12fc0e88099005a039c130802f05e616d4870426184c2163c2d18dc681cf074404c80e7005909860e8809904c1068e9b581a283a700fc0e9401588aa005222ec45508e10566567815881a70dd406944338dd60152212c6d100a9107604780910201009e013893e81cf12fc073815b0b6a42321f0c2df05d2026c55b92f284c30f841304413a1c253fc85c429b81260804344843d156e0b4422f82651a7a09b462e4261805a098425f829b0de20d7e2e5908c85370a940254261805a12fc0168001043e039c14d826102b64244843862120a10a6e2e5905b211909863568261211a07c621e8ac681cf16d44d0402d8002149c00181f1005a01c4031c4bd082500b61f0841d07a6149c00182e506321ab472e8cbf197635dc13187c705e635ec16382b1000a00b441c883f1bde457c4498329086612f472f80631c720d7c14d4063812608043448063081a462c015842501cd107672e94ff1ca50f8618c85bf009501360268e5c83e3390c0f8807087a7149c02842c98dd6075a130c2750dd600f4164841d0e3a09821e3c02f05e7098c244875e85d710843e8426187a60bcc65b85c1288d0006003800115ae08f60038e1c825f12fc2609008800f001c000823d05d604bc1f08261097e13041d1c6e321c509860978e2d08ba1bb41728e5b1cc61f5413087d51ca613fc2c988f5123224e2130d47f078e4e4a097c9db025e276c13084bf07330b94870903304be53fc15f90b9064a0e8c9c942618a4e000c1728e2d1cb612f472f826128fe4e4c27e86190dce0e6222ecd771162104e3718e5e85d716fc003412f85d612fc870812f1b8d0bae2938e2d1cba35dc175890484c31b9c1608e5d1ca6398c12f86370c3a09821f0c23d0002276a097c02f091204ba1e3c4fd0a690e8612e804505ca0afc9d2423d800e00041aa823c873f48148714317897e0c5a1aac4bf06731bac18bc4c121c50bde085899284c31dbc32d423d800e07c637585270006075e25e8e5e800f0c74000c0070002172c2bd81f1048d000600380010af6091c0eb82f71fd208f40178489025e3f5a11ec6131f7206d401d85270d5a3f5c15994ff1f8e3f7c049865483af172c00341b59b72372c15f82e504be0acc6d99251087a0d9c6e4856d034236720adc6eb158d005e0178996800f15ec123887b0af6091c0038123008a45140da82bf04ba0e7a003c007000215ec123801710f6149c033826b228a16d4970802f04c2391c0c985f91396144a00bc57b048e21ec00080170247012c10d40178af6091c10f821b0b9a056c2da92f5002e4b8402c8a630a4e062c09185cd02b22fd4356876f0faa0ce40eb8bf8802f149c0c581230076127c4e88dd3002e037c2bf840d1e721f8a0adc6ad0de905666c78e9701c10006000823d02b20c5c0ad8d911e363ca445886e31e89056e2bd8247062e056400083550216056c14984f120a2024c2609093087a1a2484791331d8e3e1c839908682b71b8c0ad43558af6091c18b823d000213043718dcc862f056411e91451c42086c08584f10cc10bde2bd82470dd6184a152c6e525e5096e3718ac6847b15ec123800102b2069c2e581f18dc6184a0d3c04b10f5056600086f10002001e3728316800315ec1238001034e001c81b81591e6a365c15f9301275505660ac810b052613c482c809303e21a2421e90af1d8e44cc84d90731f2107c608584f103e105666d285cb0985001e0d380010af6091c00381591b2200bc244812f1e320a4c90382611e3e3cac72380930d1210f499e8f330ada068477a415986aa00bc244812f09823cda097d2710ebd001e00081a70512149c2bd8247000e04bc0ac80450912042c17b88291326208c1749139047a09842e582a4847b404c21e8367205215b423041598af6091c00081a7000e172c6d0412f825e122417b829c825f00d409784c11b7a0b9412f82bf056649441928db70326223411e92fe800f00d414486ad093a056412d84890ebe042c7238993010210f429f81a3000d096e1d083e1057e0acc5b582d30961069e00081a70c92096c1e386eb0bcd0f1e2bd82470dd600dc2ce856b008a0a4c244826122ce16ec7238823032610f489c85ad22ba068416f83c70a1d096e3248001034e15ec123825b0dd612dc261829308ba16d413b84bb2266146a12dc6490dd6192400081a70a4e15ec12386ad04b6104c09b829304c2042c5948441231e10f437487e50bb614543ea8b3c84b700dc10d8293091209840858e471326064c16f85b50bf2026c12d8512862f15ec9798246834f069c3759144834f15ec123815b898240e2097c4c11b5d000609781a702b63fa42bd82471fae0b9412f80b7056600049288fc71fd610f41b3856d0201069e7dc815b8b96012a097c5270af6091c10f812f0c923ffc620865705b23ffc3e78277030e15b422581a702b6172c9b089330eb2))))) (q (q (q (ReplayFast.packedGroup 6 0xec0a284bf1c5a39741bf82b31ca638e49c9947f01261a24308846929c61b9c1474145840a008c08f81e105ca02640a284bf1c5a53a47299159107220f48af88f3052e38e4049868904ce396c373840d1cc615cc1354267833a3dda0a2c49b05ca51fc23584fd097e32ec1338e5b0dce0514147ce6304d7380c21c87ae84cf06742d580da84c3024c344933c840b018c60f41e1823e008c1728063002e001c3568099043634fc06b807109f626840f08261258e53fc713862d0622026c0f8c2b505b62e120f0d14505a20afca1882d3031e33d4289414f82e2257a08fc5272906011c04c84c10005020601b903280eb02cc0c183cb24920f0c1c5838518e1008e00b80d500c6001c3568527013202040bd81e11b72423401d8075040a008c8488503029d008e68e8607004501d600b8063010205ec04c8527000607846dc803b211a035435686e32122047c03a8f86823f407c4e594310326047a0f0c0170cc105ee00b83f48103005c293809901020a74001407580ea053e32a90868103005c1334063800e018c0408e1c80e712f47e1406380c6043c0a78081002e1ab404c84b51c860b946bd82c7107637bc404807304ae492c18884c71741018e0a7808100ce149c04c800300c601420a7c0710103019c00b8007013200bc0a7800101023f5c309861b05e61d7c7f482570c0e158a040c14f02f602020a7c14f002e026401786ad021e0784a4f899305ca423c0f8832e83c3043c0a78081091216c413584c11af620f402388690dc643a40ce81e10dce43d2135c14f0102005c04c800708ea16c423f810f210e423c90b823502de3e1c89d8f288103001c089814f005e005c04c810f04d6264c4cb82e50102064c0ca92a5125909ae087814f00ce005c04c80070d5a149c330826b05ca4b64278914504c204dc7108b2d02de0c4490b82d684c3181c69f8022829f001c0a78ad682f7001c24486130dc63fa20a7c017021e053c25f899305ca42320a7c48925a20c5c25f80e78dc64382016c6eb1b99005e130814f043600b4073810f002e0ba42608993091215440bd419f88c61564900417ba94a4b1a00bc17b0a4e001c01680e7029e043c00b819f0c82122401789970326065414784c110e10a3e25484c508462cd20cfd0670de2026a0bdc01715c200b200bc02d05ee0e5c00b817b005a039c087828f0912264c16f8ab7072e080400384c1267e16c40cf428f872e0bdc016828f002f130400b428f872e0bdc04c92c7000e0a3a1cbc0e7021e00b40bd83970912264c16f8ab7062d0e5e17b8c2100590bde37882f6833f026423190eb033e485a1b2c5df0526178200bc0e7021e053c01683650dd63e8487881950912005a1b2c10f005e149c135949f267e0b5e21e85d6859705cca9d428f8b6208961658608829f05ec0a7890b051e00b411286e506c9089601692e1005a254c01e8397078e0164016814f25e2039c00380d708e21ba4634876f044a05940b7851308ce3882112c2d70a4e089413a83cd1ada063c34f89df083617721e6ce2102120f34289818716ad0f360ca92190a990f1e42d802c872f00b40a792f108e2140a1b2c14f25e10d7e8a1851284ff418c13f90de86a751f404542f7829e5292164c16f23dd05ee0bd86eb05924b4401642c982f60b24375802d01ce0b468a2809b006e477c89682b90326065444185131066272c04b816f1c410b260bd843d0dd61ba400385270bb90a3e25f802c84ff06748ef42618dd605ea11ed4690cb254ba0bdcac70059039e073802d000e184a0a7c4c10059039e37580070225030e2638b34805b00b41648070805b02642938002800f001c25f80e701321ab40a780c302f600b411e81a51c8635ec71c883f12322db41b28e62847b001c04c814f0af61ab429394ef09e608f41888617174508f6003802d01ce05ec06180450af642041dd83cb00ee0e5c701402d805a396a061cd7702f6039c03880c30132053c01686ad0a4e0984371835f0099030e0bd802d1cb635dc003857b0a4e026427994ef01ce01c40a7802d0d5a098406183110c2e29942ea839d1cc61f5464440c3807a0b4494f9081156e138c213826d062a0e245d680c282f7074404c823c829f039c085c6eb00e1001e073810b0dc6039c0e88247051e042c0a786eb05ee001c1a9908c800f1ab404c80e703a2001c10283c7005e457441d88c7266e0f341798d45217a1b9c0bd90f504fe3e7a1e6c6ad0132039c0e88007040a347c84386e702f6425c13f8f86878f1ab404c80e703a2001c1028ca31b9636e437394ff1ba2370413f84f885ef042c07386e30d5a026407381d1048e001c147810b0dd6081417b85cb06a7371c1e390e085ef36e48488f2909120bda0a7c10b051e074412380e7005a372401786eb211e0bcc1e6410b851e074404c8247000e039c01689a10bae035c10d802f08e2457441d88c7266e389c1a9866105e64b1c0858e2102f61b84289827f18d1042e0e88099000e039c01782f3258e181c01685d708e2457441d8809107e2464022852702160bdc035847504ae1b8463486b706ca186404d814f05a208c21a9c1d10132086c01685d701ce001c238915d1076231c99b8e2701ae149c372826b05ee38843748c6906a605ec289447185be0ba4230cab701350d7e34482d121022adc100918b084e169c531428f8a4e) (ReplayFast.packedGroup 6 0xb8c13183252976223c00488ac848f017c9a492691262547c103859a846b10e44a54209807e0d6402d837a840b12fc2d890d283ab00040ea41fd800242da0f8c0011cad0796260818283c71094023418380aa4cfa01cc12b030613b401c41e195de047445b41d7a11a247c87041cd8ba2012a0b6d53b059605b2040c097097e02020dac17302d906ae25f8f3e8333109402384c10002395c5c492d8830b18bc12a417b8002051626090d8823f00046e240fd800216f200bc017179e14cc5ea40178a7214c45f44001800212fc08f400181fa000487280170289047e07e811e828b00042a180fd884a03f2098c751099d040638b944a81fb011c2608e5f23e24b6400bc5cb002d024e0c492928047137478440178002005c7f68425002e184c70e801781fa000409880fd002e16c40a24017802e024c07e8099038e047c080858300020b147d14017802e024c07e81450002008c04c81c70dd60d9c188832f16c1056625f8f9a829f0b6ca20409381fa000409880fd028a16c40498099030a492400b88b7071602462b68091081a196419b4131984e047a080c0010261024e07e81450b62005c07e8001020243b40008f47006a05bc04984db1ffd040608f80fd884a005a03ac48f1d3d00e605981831e4e49241e5807519ee1c74104884b085a00e2031c4bf1d25005e00b800121ee130400b811e804706540ce8fb6802f005c25f81d7002f005c1cf809900464b640308047098202642d881c703321b5c1e9817a802f03f487192d90046005c18c85270132018403190bf1f4245b441e88f327be4cb207ed20525b216c496c86d70a4e008c01d818f002e0c6496c8063029e026403081010132071c96c80fd032a0594160817a81fb4b64011809901fa071c2938b650b9205645b3852f02f7131c5b1406380764e4ca3f8059126e123c31a80632295053e28e94a7290d040696c85b100464b6404c8061031e02640e38b3f032a03f60ce814e80c7063c1ae85b103550186a3585b100c5008e01192b91e89008e0308023271901869028023a5b216c403080990a4e04dc0848023038e0b52011c06101324b6429381370212061c592816f1aee18cc302802300a1018602394930b620404a498061002e1b5c07e847d009e0b040bd90e880c3149ca3f84fd01320184260828a82f70b0c3254101a92616c4a4981090a4e026408080fd247a1b1a080c48f28fe4e4c03081c7020227d45fe88e70d7215a499e4061830e01820a7ce0d09823ed2030c48f28fe01843a2922f06e1008e246856f1b3e018421f945f06e1005e01180171c85051600085428047008c00b811f80023982031c0910ada06144e59201245a07341e790450716291407083e32795008e00b86df00e1005e260909309824bcc36f800121ed001e25f91108003047c01180990a4e0514123800100c6053c01e8017000e02dc17286ad1fca1b8c7f494ff1fbe123c9c9947f186218641768fc72732244448d915f10820c0414a40638046018c0038da0829f001c0118112828b008c0038139897e387204ec48f00b2027200bc023002e001c7eb404d85a61a249c986e30c2239cca7693c480732a6c34e40238272053c2d880990a4e1ab4003801700c6008c09c811f009a000c0a282e5029e05ec084816f007206d401a86e321d253fc85d939328fe18643a281e120ca0ad49cc8835012d078604c8261125215b481a810103970afc2d241b5826e3724596843d062105ee0a78139004605ec2d88f4082f7008c0a2811f0272036c41f88f70dc63d0c2fd86e71e91053e0a280990a4e0134001811f0272008c0318017000e1ab41278dc71e7e34ec084803921be1b8c2098399272600f430c86e70536439c83184392732078c436891a828b013409c8017211a05142d8908e828b0264293804d0006005c0118f2902de0424846811f0d5a067411a950923ae3e1c432804f0ada44e4843809f04c20cba026c023002e001c356809902f60b940a28109009905160118c1c8273524c99f80231c42042400b866105ca001c356809900e2053c0b7804d134200e42eb843d08360c4404d82b5090d0136293857b09ba13cc5d1804d166d024e08481ca809b51f418a838306e604e2011c1e1004601341028145082616c404941718cb21032049c023040a024ca7f915b03ca43a2049c023009a081408f81450826026435680170126069482e830b21761a3416d835d031e1f3c8db41458d5a07840da803b00460134102939300b205c430c86110a8e488c7cd4093836a008c08f81e1009a081404c852700060e640b88145012610f40f894ff206e138483341f183fa42f20b8c1b50076008c0f0820505ca005c00386ad0a4e4e4ca3f852d02e216c420e8ae913d506d6011811f009a081404c852700060b9403180170d5a371c0da8da9034a0c440f88db2840b047c37181e0828b0264293804d0006008c0ce80db107220f441688f3028a08147bb902c840b036c41e88f3033a477c7bb905c828b0514819902d28624f7c7ba4145806e0afc04b81651eee3e54a1890b8812742ec86f903522b600dc15f8839105a457c04b829702ca4194a188f9c809b078408f802300c6005c3568099012600fc0d28145097e35dc0269393091e016461886190a8e191a0a2c607097e35dc13e85628127008c08f81e105ca005c3568527040a)) (q (ReplayFast.packedGroup 6 0x12fc04f90311e7a434c0378295033e002ca128f9880df0004003803901b620e4416819d097e027c81886ad00dd027e003800123be02040b28f3d20c2434ca188f98812b1ab401c800700020afc15a903100df000404c806f1e79016607e80398072012c0898039000e388402c80390096163c147809f011320e4416808902ca05cc28990491341022614784c91c4e02048a292330c2a4b1a040c0371a8d01663308039807212fc02c40398ba200e425f81a280d712fc78740398b1e174402284c1029e00e4027c1990b86309a01cc19d05ca036c41c882d22be00e48ef82b5052a12fc0028097077a170c819403981b620e44168199013212fc02385c320c600e40d282bf206500e683181a5007205b404040458982013c03580c9008a01ac02784bf0dd601662e1908c808b0114027805900d6022408f81270b8635ec41c882d005e12fc04a8097057e0ad4073d03326d6418a04ac4bf008a013c02c806b023e170c04a87c701cd053e2e180070355049e2e18158823f1304064c5c30d15022602c8089105644e490d932900d6013c2e88fe6811301ac03c806b06aa12fc00380891e7e011402c802f097e022408f883b10120324035804f0d5a056c26090e3024e0e848194127824e06241df833b0cea053c00c8fcd03ae105c85c415b8112274a08fcd7b265242b2064c08900b212fc0a080450d5a02640e380c91fca0594a6f84c121c6423415a82bf20c6069481940c98282001c78781910589022603580798b86013a035c04f25a2171c02c80c925ea4ca441c882d0112026408f92d100d6001c0e380790ad6155c0b282bf29bd01e60c780788113026406492d1011201ac027800706de171c0e38391031e0b1208fc4c1267e4b4402782d90dd2171c97a805901924ca441e88f303424b440358045000e02640e38b5f012a2cfc0c794670b29032603585128113001c71092d100d6144c02784eb00d60264a0b818f038e01e6162887a80eb063c31587cf16a101ae02c804f008a0264968806b00ea02cc27581e1007e076c7ff84c106c901d60038e2080d7171c027405984360894027c11f02f6013c00086e30b79013e022804f0d5a000404c90d700b240c4035908b0f8e0ad4037c1a520c101ae00086eb0b79016600085bd21ae2bf4145404f800e000479e40458002066486d8199097e43942e1828e800f0164037804f0b86309403780590b6e01bc02c85c3008a06640ad8006808b06dc083804502de475a02cc1b702de01640ce806b020e0772035c04f023d016602780011b8a01ac0cc800103aa05ec86b90db21aa016410c406b83fa05ea02cc1b705d201aa027c19900de096c027806f0b6201bc027800100b2170c86d405980de06dc02c8001052e1bac03a90d721aa40c4845819d05ca072a03ac06f0b86013e0ea84bf00f2013c03781d5246e06dc02c8211184e09fc04c86eb0099016602c80010332436c027806f28fe152403a40598526013c03786ad017e082c14b86e3036e05bc02c939328fe25142a4872928fa18e202cd05b2726123c371923701321ab419f803d00b2000404494e30a1a032406a82e5138e064416d85f722e24082044c6850bd22774a3e8088852f01e40bd4293809e01bc03ac03d00e908962e18c2482b701bc0db80450982011c37385c302b501e603c831683fb1b8c03741b7841600040db8fe2809f013c10580011fc6013c0dbc4bf00de082c0d1c5c31fc9056e25f90e726fa437a027c15b009d0516375814482b7056c037404f809e06dc0fe8199009e12fc0b780bf0132423426090e31122068c83141fd897e013c7cd804f059242e2027c199009e01e62e1806e809f013c0b780bf03fa0b24448817b000202647cc81a320c1013e03c9097044a4254843804f26fa423a112c5b100dd01e603786e7053901be105803500f20a3c11282bf00de21ec0b78097105644e48ad885a80df082c43d8079044a0afc147806f01fa082c01a816f012e20ac89c821b246e027a112c293044a4512149c079041621ec0b782931c4e224404d429382de0a3c03c806f01fa082c01a821b013648dc15a9055013d0896105809900f20c6403780fd03320804260887b044a086c99f8059007a124c2a58086844b1304713933f05921a241af409f8226036c2eb40798332150c03c820b10f501e697986610526451403c8e27009e0b2414b8513013612fc13b89a080f30a4c8a2806f043603f491b85d7033a026410591df0136089441c809f05be05bc374860d00f108962eb8855097e3ae44d082250a250a4e037821b02de03f423882931c4e0164249923723a2175c082819d23aa4932149c4710dca4b1c2ff913e80df4bcc149806f105644e41478d7b0cc101be14980450332082c05f8099022619840b7806f29be144c0d182b501350a4e022820b051e044c037851305364514149809b054a4b1c979806b05be183214dc29b054a4b1a14dc20b02260a3c1f0806b820e011401a915d132620fc41d8919101201ac32686b280df065403791c6852f0ba48ab912c851f06642a1420b841617442e581d485171bac845427d8002436a105c85901f905f60d482f902fa112c10581f884d7484c5f3949b094e10a40e4837701fe2ef4372861084cf0f9497781908093086c8a28e2704ba0124a934261a28a0e4c04d425584c6095400294ba84ab) (q (ReplayFast.packedGroup 6 0x34fc06b809b016a20ac2608081267e00948a240b5831e38840c385130a86052c03f804b0226019c89a8eb902350096169893d0d12014c047803d040205545f888a500564eb406485f70172077a00ac07102b6052c03f804b02260094710816f000a026c05a851301ae00548a282bf25e60b4c5a140b580ce150c002809b016a046e2eb84bf0982000c21e933e816b0094710814b00fe012c08985430282053c75c8197226a0aec18e886518d23ba42e285bc804b056c002814b00fe012c029808f0076046c215817702f6009405680b50226035c038809b0a26059422e9145010220ac89a91f70bae0664070836113fa06520ccc07102b6052c03f804b0226035c002809b08ba4514040883110d2041418e934f0b6631a20cac35714de08ea0bdc03b01be0414a0a814b00a6023c01581770856046c0ad800500fe012c08980d700e2026c2898a6f040205948a28081106221a491380aa82ef052c029808f007610ac08d80050d3a02cca0a831d0ada48b406b91e90135056e0a5807f0cc100160a5807f0cc2150c0ad807117ea0b8c03882b5063a05a421c832709822234445933f105a457c4769151153a00142eb80970ace05843e7858c82d301c40a5807f034d03361a580cc82b74b6418e8fff00e20c740a5807f009616cc0ad887b0a2605940ac415b80e2052c03f804b10f601c496c82b5063a0a4428985d7032e4bac03a8e2082b3451484c8542817b1c5c29e8363017905568a18190829f053c2f88b190ad5053e0a785ef02c616620a7cb1902ca143a0a5c0010ba5051e7c68660828b24f45b58285074e0eb41da8b87171608d45cb41318c0e0822094c019001a037204fc031013d049e10d85d71c42214c289411f8002130476b411780023aa207ec0011da5036e0008ece819f000476540cb80023b5a03cc00300f202be0008ebc80f3170c4d989f70b62064c16f85c9212e01e49098d211a4a348c600873d11e901e603c8ac71c8501e6000821f02ee172484b85cb0b6227dc2e186ad0dc64ee403c8bdd1fb23cbc85282bb1f1615b431183670d3e1b141388c3e80f3170c2e486e32772087c0bb86ad0b62540484b85cb00a637dc4fb90910d5a1dbc8478f291c863f5c3ea816f0212300c60c947d0b060d9c1874003800642340008dc700fe3b4202cc4c71929013615a877b27d9000e9028dc70006016487189a1009a00e402983190d5a27dc1388df727e60c3c128939300f202bc5ca90e10c3a1512057c6a70d5a0c644fb80531bee0c3c128939306ea09c437390e10a8a18745be8bed0ca2194c5f98bd3093219fa03cc9f704a2092c1be838900a637dc047803d015e045c01582db007a0df41c4822f043a1a7c3ab80cf081a4a9c27a404d80721a24169893d063a1b9c0268e59011e10344fb89b30d5a01e42e891612532081c2be951f17222e4c355927d026224fc5ca8b8f172e190c295910c80f326cc03c83c1168602660a8819080f3014c18c803b098e452a02cc3a3134100e60008ed0800f09ec93640038006371c1908039000e39641908039056a0afc81986ad007a013423c827113ee1b8c9c79083284e4074837404d914a4dac047803d00a6080401586891366103426b859f0af100e600082b106321ab41a08de5056a0b0c15f8ebb1dda3acc9b5804d0a2217b455b81a5007a09b47528edd1dd63a740d681690c3a301a001c0011b8e3b440018007936627dc2058455000e0ad416190851aba0bfa003c40b08aa27dc4d98e83198a0adc17f8e3c80070c7472c82bf056a014c04782b106321ab437189b313ee37dc0019033007a020c9c7808701e6509c24c8007210641bc187861d2a5a08545e240078d12080484081d3081a00ac0aa84f4800727dc16f80531bee26cc3718e59057e023c15883190d5a095c138824506521a2494f888d081a215400191750dce08fc8278bcb0faa167c8254003811e1a2420689f7048a26cc0c9803d04f20804840888909660eec0aa80ad029633ba000c03900b2001c00080990196000c03c40cb80b2001c2e18e5881931ca438a86030251027e08380ca812b15c43cf840c81131ca434a826480b312f402c406f9cc2187472e4059842e0664003806f1cb601642db803880df001c0008e5700de001c721809f012a01bc0e68089000e398c1b58d76813f1b9c01c4095811201bc003803900b2390c70e80db033a20f447992a30b9e398a044c0071cc101e60cc8e7a80df1bac01c4059800e07c2022c0671c4219840838048807301c4003c039000e01142db84bf0072001c02285af134100e607e81d500f2001e03781990a86001c03792d0800f02240038059099204ac01c828100de171c82492c71c4e144c08992f30c3a45b41688165032a20e416686891032215423a814728a2362a044c00700b213240958039050201bc13a808b08ea4b1c71395250ab6026a003c0071c4201be02c85c3097e0ce401c4059800216f401c80010289007e1a4801f01764a9c134404f9fd210e487a403980b2013c01c85c30b6e30a2027c04f00b2001c0258e210cc2044c26482e51c4e022489f404f8332150c0278059800216f401c800121aa00041024039800200e484584bf00de016401c800121a6172c7f1406f807201bc0cc827c80df00e40bd80db1072457c42a882d05ca06740e880390b1e001c0008099012a) (ReplayFast.packedGroup 6 0x36846518ca101220d9c6c88db302de00d404b8833112600b46dc82e304360c9c21c85c91ba100b610d917d0059041e5578a9c820b368400580811b3a35dc60f80030b6217242e18dc91ba237143ea940b11ea23c447c8919118e21b4a1d8db9020a370402f9269126213a416f80ff26ca2b0a082d1770de2372a07dc4ff119245da026c30727ca02a400d805b25be4aa40e44009809a002458e40438fc2070c02140d7898e2f62066c48b2981012e2608176806f00dc02540ad897e05da055c4c11c85027e08f817681374fcc05184e901ee0534125802a80db10bc19a404991560f5421480aa808b12148bd4043885e02a201bc07f029500be3a882ea8043032411e88010c16110a005c1d1000f01c42c48543006e451403a814b011e035c69f804500160ac4003809b056a0af4330933f00da389c37292d10192008422187590c164d12010c4e5099a1caa003c00b0562044c022821b0086041c05f8589006e451403a84db02960334161933f00424dac30381270a82001c920813505c1002e18e8045043600bc089804302de537c417807509b6211c04f8eab0a26002c056883311060122066c14b028e4b62024c1db030e026c91c92588087044c022821b006e451406b8d3f1c42010c25f89a10092537c2608165267e144c0648236809338840898045097e26840c7807509de139c27585890a8600dc8a2814b0092389c2508bfb00da198415a8b4d0262026a024c2b10296023c06b8d3f01f5010e71080450436162401b914500ea052c047811301ae34fc41788090086012415880cd1c4e4b4427584e709de03ee07d82010406026c22182bd267d03ee1ae803f045e03d425c867729810336710811300ea011410d882f101200bc11c85bd09d60c72021c03f005e035c0a5817302ca268428984eb0086119a024c037228a01245a1818f25a1012616d92f2808b162401b914500ea044c0228e2100920e0c1c0837301ae34fc25f89a109de130499f82db01920f9a024c14b00fe19848a2803d00a6150c06b845d01360ad417184bf1342063c23384c10a264cfc0b282db2a5a0c3c6054045822600dc8a2807525e61a5c05f803d0296014c26d808f01ae34fc16d804501360804452802b09a20f249b48540808b052c03f8661034200d40b7803d056a025c419882f1126220c42381a5052a095c00581fb019900de03881e5029600dc07d8d3f0a8601b4a498e27267e1684991826a806f01c497980fb008a0b7c3308113057e04c401b80971066224c192832704be10e40ce92c6808b03ec022868925e501163308113057e03ec0988037012e20bc404820d008a012415582d325e501263308113057e03ec0988037012e20ac89a814b07760f2c289940101550116330814b0032003400d805f00a60aa4157823b0092086c1f2810501ba0112098c16502e605bc28989a12862388207dc20d0226026c07d866102623884038816f028904c604d80fb0cc2083408980710262144c0b2814583ca0562098c0d71a7e12fc4d084c101224cfa07dc09b00ea052c098851301f638844d4807109824cfc18e84eb164103ee098851301f6220c419814b00fe086c0898071057205bca6f4131829601fc10d803300ea136c08981311c42041c0b18e9b109220c403882b929bd04c603a811300e20ae49688071029601fc10d816529be20c4434808f01ae34fc27585bd108a175c2b3949302e24cfa07dc0fb1c4201c415c84bf13420a6490040fb829601fc10d803300ea136c0898071057205bc04b882f108e027c05684fb1342061c912407580e200160a580750cc200142eb80fb022604c40b0816514ee144a07dc0050a16175a002c0fb013601d43308005043605140cf81610982060c99f8543031a12fc130811313420b6c2e687cf200e181c2aa419f856a00bc04b8833112624641928263258e524c0c1933f0a862a740ce414581f6026c03a866105c6051207dd2d9063a063408980750b2e035c07d418d80ea19840988165033e144a03ac005043600bc0a581450346144c0c6811300da0594a498e27267e01d48a281a71fa2026a0d3c14b02ca0ae404b8833110611da0c6d2d9028a1ab428592d108960b640c687cf0b9a266ca3a85c70a1231a20d1d493267e3ffc968419f82e63ffc4d041458b12150a021c5bd0086017c98a8a5480eb052c098866103a201542a1806d1c4e051c06b8d3f000a1b949688fff0192144c03a8e210dd231a415d85d70656034c31c413183a2035c69f814b000a0c640a282b1057e0b0c15a914503064cfc04d8689078a0084303819f000e04c42fb86e102aa114c5a54021914a052c49e86892286150c0e883190436035c69f92c7082a389c02f802120424da419584730a3213a2010c68900424b420a2c0050436052ca6f88331126524c0c1933f034606940ac809b05a60c6449e8b6b05120a141d986411656041c0a241a5864a06860c1854303424cfa0d1d4930306150c99f80050436537c419889304ba098c8a292c7033e0c9c0d0c2df05c611820cfc439033b1b84634400180023a820ccc0011d69065e0008eae832b0004753417b80023baa0bbc0011bc1056e0008e98829f0004764411b80023bba05cc0011db502d60008ed8810300046c4402580023b1200ac0011da900162c4800502b60054038831d031e05840a5807f0096)))) (q (q (ReplayFast.packedGroup 6 0x2b1c00ac0150216397a00ac0710de6398c0288071002a1b7c0898e5b016a3982028c00100fe00b403880150de61b7c08986f100a10056000807100fe00b437986f10dbe023c028800100e2034c047801500be24c410f80631bee491c263933a811f01c42d891f0811b00042af81be80c70ddc8fc4015800200540d48062802b000400a8187260501ee4988000802b005418e4063802a001a028ce5d1cb601447314015802a2e244854061969a13545a0405180a2394a02bc161257629a2028c08d1cc1005637986df0dd6014402b805100c200543f286eb00c601ec388871b0fa2176400081a901520ccc3b2870680f701ec000801500a20bd405481a90bb101ee000808901a6087c030838d002a01442ec8451287a000403f802d0dd60054378805100f6103c2ec81a9253600644278577098e02a419683310036003456783a903e608bc9b093211e6216e462f407b8002014400a807a80c70004028801500c601eea7e85d880c7005402886f100c601ec735800121de17640d48e8f01520b7c588407b8002014400a86eb00fe00b4047807b2a1a402a03dc001043e014400a90ef00c6027437881a901520b7c0e2817d162201ea04ec6eb1895023e8778d871339018e031911680a30004378801501121bac069807f005a4c3c31185e9011e0144877809f013a3a4c8088d872209027e000805f1fa24954239409d8002005487786f1081e02747358e8f09fe131c649409d80024c3c3758c6f0002005487786eb00fe00b46c38c4a80b31f5423f84ff00b101460478061002a1f94375804700021bc406986230bd24c3c00a807f013a027c0578e8d00a21f5405a840f094a0c3473440b5820e0002057c00100fe00b48798fe90faa361c06b82292179027e04e84c10002398401a81071ca5027600a86c6811f1bc400a86eb1dc6436c86a90d7000201fc016808d0002041c85b40898002016c0dc80a480f7000400a90ef0dd601fc016805722263d841b6910080f304e47f2406180020bec0dd80a880af3bdc86c404f8226015c0c8816b009e149c27994ef169d013e0898ad7097e013c02bc52700ad013e29381131dfa064479f810900c2013c2638b4c80c3000403f91cc809f423400084751e7e042408981911dfa149c030806705e2000c9208b25007a01ec872948d20662d045a5825f0dae1b6c02740619e7e042408981911dfa149c8e64057802a015c03040239fca008c7f1406180024bbc1e594e080af000402b85730d7a047a02bc001037a02a2025c113000d0056025831d000200e40de80a905fa1bac17a8001001e06f42b9801902be016c02f811f036200545238464809700049778a7702a600040c392ae80734c440004015801e1c94044400f811e00060a5809f0dc6052c04f86e70dd6109400081770072005405a80db015e02e430e847d082a05343b7802d001e00962638c9a801f000422d800f0c7900060a28001016a109404f400180ae00042e5814a8003027c0a580cf01960004373804b09121ab40a3814b00c2065406a8025073a035a030c4890c82098c08b80670072052c08780c3064646242f1404b8072036a000c04b0296027c35680cb0c8200e4016803b00c251fc9c9848f0ed6184417680db0af61ab403c86410e42027c0bb800f0c72045c000819902ca4264064819680c3012c0a58061013902b6247802c807302b40b88038809702b4025803881971bac0a5404b8296012c0b1407980ce052c03c814e8097012c0a3815b019605dc0b780fd027e00540b880db0212032c0a581e30dd61b9c05a80af01724d3c2fd88f710d505c62e1814a827f1b8c0a5411b821e4d3a007c14b001e0e241c0837d0492131c8f5400f8296003c12494ae80af05dc25f8038801f052c293947d023617540f681f31146003c08d814b0226172c0bb83870a4e0dc4a3f80150492015c2638087007a04fc602815b02ea00e209fc13f084a4e52007c14b0a4e51f40f981770baa046c45185cb0226003c1248057098e021c01e807702e2301425f817a82e304fc34f857d0819003e0a5824900ae003c263808682b31ca438a84f6823702b40a58067049a09441248185023605640b1c5cb022d05660a582490936149c0e881588237000c08d415987020df41c483870cda0d4a0a6d4cf2709051e05680390b62052a0a2c14b002a1b8c04f409b811e02948bd8a930612026a098c30727ca02a400d805b22420c141e585d10391049e389948e820f1f54498926903260b7c083412183620f52004c2e30c3a002208fc08f081904660898007015a0f4434d41138b7e142a082c2510d0103fe3a387d0804b425c0a787d5004903ee257929b0352006442740ef8832002c01b8514812f017c498933b1bee03fc07740358faa03ea016c21b098e00b46e781e3006a2a82040c449031204641ab85d1287a0384094918122f64c841c740358436172c6d080970ada367410d802d1b9e00d46e486d70102170c6e281111b82048427f920d1aed025e10d802d1b9e1b5c040808f081a1ae4a608dc10b8637140908081005a373c10d808f081a1ae4a608dc1006a170c20780351b92086c2e190a91b8900d601a8dcd043616c45504035805a10946e7402d9aee00b425f8002805b35dc01a802d020900d62e5821a805b00b46dc856d006a0b0c15a8dcd06ce36ca01ad1a10ada) (q (ReplayFast.packedGroup 6 0x109437181f3022600dc20f818503a2081c1b381a0806f395c37186e103e6109401b402180421b8c038402180e20084018c5c3098e027a010c24b043e00cc0188cbf1c5a00846f7424b884a397472981691cc109261d88242848f2cf459c87eb167508d6798823521ad09169388700847308e47ef41638a86048c0b18e26821301740299275143a0e9c084404d809a10ea121c1d7028904fe0eb813e821b087c3e486a10d4a14840864207840e0712092c12501ae02a2120c08f021108fe0f18230847b097411dc0d317061fb43f78b8116fe060c07f423988fe3f8a11ac481216d08a630091e2844b122c0d0404980a607040c9803d033a0292007c00f009108861d38221020d06360a980550d7a05da08ec18d00f61b0435e80cd0239086628093b703fe478210ac10f1c3907ce00585f0839b0ebc09b41c786ea0dcc0a641c180a604120d8c1e3014106ae029803b014a04140cec08716d200b2056c0ad013d0446263811080cf019c254413d80ce129209ac067026904ee033813a826f019c09e404180ce0102085c067026d0426033810a820f019c084408580ce041a016c0850059021e043802c8107020c016408b811600b20cac2830059064e24c802c825704ac0164133826600b20c5c49b0059061624a802c82eb0734016403b807600b201ec03d0059014e029802c8103020400240cb8196041205cc0b90135033e3a880ce8167095404d40b1816602c204ac09503e502d63b280b482e716c400241718bfa026a0b4c14f22a5059e02d940882c7105404d408580a60212043c053010d020e02980828247048c003415f824a303a0adc0051c41053e131809a8297380c70e81672a7504fe1d68144824f049c86684f6823f002c7f5411d80be11cc10381928163006405881ea812b025402140ab8fd202aa06ac6bd0c4502ae03680588137026c055815b02e6170c0b980ab02b603542e5816281ab05c406a80ab02b605cc08e85b102bd047608e811f0156056c0b984ff0dc61b9c09f81c108fa00d4906814f0c4e052a08ec11d084a026a08ec173023a057c02f814f01361b9c0e087d5030904462e18111034606843a281da823b02ac0ad85b102e502be3718214815712fc06a409b815605d202ac153038e1a2407b4005800a389c0038589063a4b642e3818b00aa044c02f800503e2087c236809b01b614640ca81ab033a18a41b38a8f09de01d204dcf930a3e4d4c269815280fb04842014055863a002c02a80051c4d015603e852700a901f60b480ae800b001c002831c80ab026c03a400580aa4b645b68005043100de01b802d0226396c2fa83470bd5015618e807d29264cfc002c1130bae00dc01680550dc2150c0388c69000a0d1c04dc4eb0b7901f60b98037005a451412e845b094601f408392c7013601542a1841500e1026e2c0933e802b04b408e817c8003000400a809a810302040004097812e0002022c015008a0002026c04d0001003e00781b08243003c090421d802a5384000404380860002055c015015504c6098800081ef005407b8000819b033400040498092000207dc0fb0001086e007845e843300542aa4095801e025210bc40f0001073600a81cc842b091c000420b84ce0002091c01502450826007841a840b005422742038a9e00020fec00f002a090a0fdc01522e907ce007839c83e311bc00041eb89d200020c0c1810001079600a82a681db005407641e3802a46420f0c0151099077e49e800083bb003c26f40f1801e03c20ebc8dd0001075600784ca83a7003c25641d185de00020e5d29b000107261208000838f12ac000410d801e0432088c1110001071658180008387219c00041c1802a425a0dfc01503d506f69398000837700541a740f381e600020dcd4c1000106de6fb8000836700549eb41af88b200020d6d241000106ae0078456835350f400041a7838200020d2d4190001068e99d800083430054a0f8000833f4f94000419d802a4fca0cccfb10001065e7b68000832b2bdc0004193801e4cf20c6d269000106269d68000830b2acc0004183801e10820beca6f0001029e053800082f729dc0004177802a1bda02ec05d0001016e02d800082eb00548494173802a19820b8c0152115058e00a8fd682bf0054847415b802a42320a9c00f0819053e00a9094829b0054187414b802a3e1a051c0a30001051e1838000828b0054229413f802a424209cc01505b904961818000823f00548434117802a0a1a085c0150519042600a828480a7014c0004107802a0a22015c00f005502a60548000814b02940004105a2f6000207ec1a90001036e0d7800081af06cc00040d5802a390a02fc05f0001034e5998bc300d22dca067c00f100e161c175402f801e00ba065c001002a37dc8c8810501ed032612980008143000400a80a081730afc5b540b5876e183a050d235143a03da04ec001002a0e1c02d80f6811f000402e80a080ff00541ba838108a501b60078001086201b40544051802a10148028406809700547eb80b71c39008600782db00410056047804b00a21b940008015013a01fc057c4a9013d0056000807f013a00540288433063a16f401680070a86389c1a385cd18d1027e000800f267653049348931040e124200ad2f50029024e0928092813b0054260890b013a171c9688014813b001c047c6eb00a3) (ReplayFast.packedGroup 6 0x7aca4b800d015250541518030806f026c00281e502422e2c5b58623063e2e1435e81b2801700a40048017004203cc09b83a906e60de40e6810b000a002c09c8801007e00dc02685b101620392026c21f09de27bc0a986230b0a01f201bc009002e0084079813707660dcc1ba83790216053407b81a7015216c4a4b86230bca08da005c0290012005c079813707520dcc0e6810b02e650c40059497016200340549415053e53dc018c58502a500a60148031008a019c01b8021002e00142d8804d01624a1c09c40678906002201bc0290062011400280370272019c0e4800900ea08841f5806103b2034a03ac12901c204142bf8071853e054a033c4c7004100de0148021002e0b3c9db835d025200da022c0171c3a005c0028612806301140338021002e002423a82390b6200c2033c0c30041011601482b10012026c01080170af6019c2d8806d167a010c5998439086a10dc0388b3b0f2201141ef917916622ce439992dd0f6a24ec49a892705ce1dd43bb8795091202ca022c067004216c40368b3d00e22cec3c880090136005c0148043166610dc21c8b250af62cbc06c80c7166e15fc022815280e3002404d8017004200a403385b100da2cf40218b3308722c941fc8587165e038459b80c71e91011603380210b6201b459e8b3b0f22002404d80170052010c5998437086a10e4002857b165e100c39f80d905424b7405f86ad024d010e04d813f04860ec41f583f316522ce45978b3b029e0974a2c4029808601145a1807b0012005c038809100ea001404b835d098200a204bc0171f71024604d820d04ba02e404783a7020d01ee00480170042010c038809b008a2d0c5c380c100ce01ec106825d0172023c09f8107010a2e2c2048373076a19045cb894b0fde2e6c2d8853a80f7002400b8043008a2d0c03a8b87018215ec1ca834d113e217c0bc8141236a01c403d84090f9a02443c48b97068603845c78537062502460108017001202445b583b5172e03445c885b100c60712048c25700d20ee45c686790f0901ee1ca834d2396249444f91b50042005c004813f04862dac1d8814f172e03441118b91171e16c49ea81c480eb002404d8021002e07645c581d70b9204fc0a28b6b07620e940a7825d172e040c5c3404380862caa022c01700120114038c2151cad011600280090136005c05b82c3057e043c0148045208d010e00281e50136010c190831b16662cb40a38009013609740a780210522005c033839b012a0ec41d28b3d16722cbc4bf8cfd112e472c3f582e7124a2cec06187950b0e0f741078bfe80cf172401040438042026c00b8b2900860b0c2e48e1d013604fc59984391cc5010e5948b25000a397c00b80051fd6079404d816f057e05940218f011ef601161ae92bb02e602c2021c021043e005c002856d0b92076c1e59431118604fc05d8ce90899008600292d8802f00142e592d88013048c2e58005002e008402981b70382087c004818b0b861b5c07b81e30712022c0d5947c804317242d88053036e02940e08005098e061406a8176802f07cc260811e801704140f5829f0411002609185c90b62014c00481eb03c202940db9497033e008404a81c1000a131c04581770cf6002c14f81d50e0d002e0918053036e16c40528009292e00840cf81eb00c617240f084c7005a00f40028177011619ec1c580f9002e02540e0870703aa162c1b482a307fd002609181c10c460a7c15184c7240215b402981b7014a1724004800b0b160574008802d1782021a018c111012d008609185c9000a314200ec08b032a05da00bc1c1043e014c0d5803b035e062c0fe80828017061c02840098b86048a002c005000f170c2e38006800b0024018800b0dc608d409e86e7000a109410f8095019216c45e98bd9042e007404e8021002e0de40e3806317420244357810b022a2cd200bc67f048204dc5ba8b35029e005c86b4021803a002c3718009006208d409e85b1042e2f3c3738425012a2f6406481c3015202945b1814d040a071c00d8591070a2f0c33f810d068a43ba00ec00b0dc600240188235004204f42d88217179e1b9c212809517b2001434b868906ce188c0ea857f0b062d3458c801d06ee018c0f58b63003200342c894150c4a3c4200ecbd917ae1e4433f824104862f545ba8bc3029e0072018c00b0dc600c2005c007000b0014371815b000a1b8c2de80090226002c3718e270dc63b1c2eb400b800a1b8c08981d100ea4f5403d40058226002401084250016172c002806700ea058c0d18f9302b2193a005c5cb258d002600485cb0245002600481230dc602b2004c053084a087c3e78071001207040db80f7008a078c1c486231f561964263947d011500260388021084a026c00585bd0be603ac22080430dc20022021c00b084a17cc038844101360b8c0758021016e1f3c02980ef02ea082410d821d008606dc07b81210d4601fc2009179154905d621285f30b7a187c2ed40718042109421e854105a6077c48480710136002c2de85f3016e05d437085dc82eb002c07584b7093e18c2038c15f04ee10f402986e3038202942638184801312dc23e8008808b109401bc5b100890086010803702ea170c0f940378042109472b803700e21b9c05685b100690616a4b8063005a022c01e9412806b39747298e5b1cc200d473140378042))) (q (ReplayFast.packedGroup 6 0x26c018813f04920fcc16d8244800f00dc0148003003a125c000802d013600c410f87e9002a0fc40eb807f000e04fc1ec83f304924784094803b0072086496292710db21c0201dc7e9008a0014a9a8701029e2bca00ac0370052000c00e800100621fa401783fd004600540a485b701610056016809b092e087c006803f0456041409c808524e22dec00a8b2916e62d040ec8b9c805f0074001855d005d00de0148003003a125c01887e91b1e0fac1fc802f8fd20114383401d800600bc2b08005000200a4001802d013600bc3f48249003a013406984391c3a154c01b8d8f0dc604ba01bc005000200a40588003005a026c07080e302c2003401f94df020a20cc16f8893064a09749388fbf0dc601ca017c7e9007600140148003000200c410f87e9006e16dc1fe83f90d5202c4011802f01ca0384006803f01e604b4082817d027100de0148003000200b4018821f0fd203a438381d700fe001c09f91e100821c02016c1930059005e121813f075e022a000c01d0fd201b40028001002e00c4004800300521fa438383f100fe001c121813f07b20faca9a83af0e0201240a7804314d20b3c36b80368093064c0454043802e000401480090fd21c1c09f870104860ebc0018031013649c424b80e9008301a40218b3c806f00140b5821f040a03dc0e08019029e019c53485770aea1b8c11481388003001400e80170062002400180290fd21d941248037009e012403e85610aba154c1fb8001036e014c04d804d01a610e470e806b00aa1fb45f08bb31675000600281910112087c1c6805d011e072404580d30002026c21c80411c3a0b6c3094055976a2cf40628be2809f0014004824e806f0014004824f000a0eac1b983750fd20024124801d002e00c40018037032201242ae804f084a1a8c1698153029a0544054404f800a0ed41db808b01361fa412480d3087238743c1823b029e145a024c7e90077007403640378fd2100c382807c803b000c2db8028802f000c01485b7000a00a40c187e90062000c00483f301221aa407f802307fa087c263873102d6022400b81c1009204e4098801c802f00140b58089098e060c35487d10e2a00bc07f8101136e005c05386d7023a18ec5348c3f0a4a00da00bc005098e1aa408083f907e6087c0bb803b03920b3c00b805f019a02340db817f0cd60ee200bc63f0d02041c00b837727ed00ee11281390196027429291e3006f159400bc0f3076604d2004c0290ba2000e018800307e2001401b84f30006002401d801709b22d3c002821f00ee072c044805d0889005e0028009006e00ec2798003006212fc79f804f06a20f6400b404f87d6013c1d7932a809f075c10f819903de070a01dc00504e500de00180310fd20fac00481d703ea07bc07681290149000e01b800902261fa40368707001200dc01d80050e961c4c38b87e90eca044c014806d043e01340278055037a19fca6786e30372011c10b80710f62434c86f90b921ca016400140718372111c5f58be117ae14a485b4055876e1dfc045809f046a2f5c5ec87ed1785013e00281130cf2065c33f810503960dd42bc818c807700143f48789076a0edc1b983750f0a45e43b28009022600a4036809b043e06a4a6686e30cf20204045807700c207a405291e3047a00142824037800a00c435487d6801f10e4069400980ea00c404d800f001200dc21c8bc9000a096201bc00500f100260188075001e00a4004807b0fd200dc383803b0dc619fa01dc375076e00ec02780a50b3e0152027c019001a28f201dc6e31d2d003e00287e9001201ec1fc83fd007606b435480cf0306038400789b7026e041405283b30b3e197c038403b80a602940e0803b0b3e1af40a9403b8052014c052803b0b3e014c0db81c1098e054c043829f03c5008e00287110e361f42004c04f0fd2008c004806c8047013c3f4806d000a05ec0b580228123104423d80a8804700142798b4b169e06ec21c8022809f001401484f30fd202441fe83f90bb205ec0278f3d02d64cac5a58b5b11c61fbc5ab4091800a1fa42ec8005001205ec0b5807d96b62d2c3f68b5880eb01d403dc0050fd2176203ac0050fd200c4022824307620fcc1f8817b2a6a05ac00287e900620fc409f8243075e05ec1f5807f03c204a4070807b186a03743aa80bd00e901ee3f4803107e2090c1d783eb025201fc01f8075814a04142cf805500e301c409c4067800a05840a1402d825600ec016401d82fa04cc00e404d811e087c3b2867b135a0ed41208049022d00c60148067173600c45c587ed0fde2e645cb880311c60132018c03100521fa4121813f075e0136263804c80cf1fa4022c04500d901365958b6b171a01a40454045812a1f740ee86c30b5202a201bc425012900c63f48113006201b45cd40318052044c2e884c7171a00c45cb87ef171607dc0f78b2b038a2d7c29c8b910b224352018c0290ba2131c5c681130fd245e44d694cd170e08c45b58b930426545481a86d70faa40ea014c4fb000a2682010c1810036067a00bc0fd02ae072a004c0050226082a003c379070a0512002c007000a395c0028045001200840c781871bde380c4fc85b11cb500160028ac6801f0064006805b282a04dc06f400b801e101a004c00b0052002400b80f3026e0ecc1d4837306ea042c0e683ff081200dc0b994310162) (q (ReplayFast.packedGroup 6 0x1b9c01440018002398a002c4bf008e000401480050dce439a001c0051cb100060008007002a00a40008003000e002415887e9037e1a241b3815f00160f2c156805100360544052400b800a001c0148001037e000c15886890dc61aac29187e9008a057c1b3809b0392008410f857d035a0e3400582bf1cba097c0068a0f15960edc00e8048801b000c3838003000e07ec380400b800a00a40008007037e057c10f81c900060ac434486e30d56148c1b3857d035a0e343f48045001238b481981b500161c1ca9a83af03220f6c0cd82ac80171fa401485b71595002600282b1022600540df868906ce080c35586e30af9001e002800300020ac401480070012002c0f284250d561b8c07d81090046041405281b7011e06c401e803f002d002e004800700020ac410f81c9024a002c3b2801103320ed4118400b8fd201140018707000e0004158800b24ea0f5c9a6800500020ac4003800b24ea1fa410080450012000c0b38cbf01ea0fb40d283512a69002e0078009800e000415880030fd200240228707048604fc0e74009800e000415880290fd200240058201009a08ca005c2b103ca109402680a080131fa41248001001a00f401f8105014a002c0f28425008a02740e381350011002e10f87e90392011405a8009800a026c0038001056200a43f4804d098e08c40698d8f06421b8c11d400780020ac40148003043e1fa40038021039201140058009001a00f401f8227020a029400c8707299a19bc3b287490b6e05dc009818d0c064a9c0314019800a02940e5801780ee00a426381e903da0182008c76507560662004c00700020ac4008800b0fd2080402292830011004600587e9008a000c50787068017001400381c90002087c3f481d70016004409f83ad0226066404d8cbf0e361c7c0d282c30af20d9c6a440118052075c3f48001056208040e48021043e27541d281d30486020c08981990ba235040f88d4d0ed602ac69c400b8fd20114001800d007a089c008800b07620ebc380867101d201a41234011800a00041588007001a00fc00583af076208b4008802100061fa40078701029e015c0bb869f02aa54d2007c1ef0149002e05287e903de090a003c0010562000c3f481e5084a182c3038045001e001c006822d020a029407b81c7002601fc0f381cb0015004e3f487870011003e3f4800103ca01140018425011e218407b805304820eb43834007800a000415881e5084a027430387e9000e03dc00c8a190136363c00783a5040a004c12180a9077e0fb407e807700c9003e3f480450013000c383400780020ac40f28425013a180c305805d071207fc015822f003e0d7427a869f02a5000e00082b1000e00240f28017014e023c00186a50141000e3f4801706ea000c03f8029011e0e1c0128007007a00fc04d8135098e003c70e4017800a005c000800903ca060c3f482b1000e26dc011c425021203da00bc0290002002437181e4801300940018e1d043e000415881c9000e080400b80090135005e1c1838506e60622004c017000a02240e4800105620084003821f0fd24dac45280230fa200241c64017800a000415887e90872001c00188a5004e06440b58b4b002e04fc1f790810d2208c2013c005000e22943f489b725090096002800101360ad400180b708720b0c003820d097e438c83180e7210205b400bc3e907ba2d2a003c007002a0002003c017000a001c04d80250006000405b8439057e0ac401080290fd21b8c3448183206e02149388b73136e09241ee924304dd005e0df8000800f000c0038029005a1fa40c9801700a6029400280010136012c0df824f08720d9c04c8b4a804b001c00082b10042000c014821f0fd2026c0df8cbf0dc61a240af8045003a014c0e08193014a16dc0ce8507030900760028e2d1cba097c7308e59010a00cc0b48b470232396a003c0050002026c0df801d000a1a243e5800105620084001821f197e001c127833d0295001e04d8029000600040258e5708721eac3f486e3127e39743b787f5000e2524729886d023602b2003ce57005239743b7845b019201bc16080248007000415880290fd2044c0018007037e0054010820306ce009c72b802f0dc600d2017c005015d009e002809b0002007615f8210802b026c0b89015056a38b2003c001000e072c07e81a50032017405481e51f0a10940a640078002001c0f286a5000a00a400082b10006001c0f28015020a02940db801d01b610940d881c703c600f401f813b00ee131c030401d87f61094352823e802b1fa40008003000e07943df811301220ac4013801d002a0fec3529274803b014c00d800d00323eb407a80930039009e02983ef089249d450c801d8c0e090200ac00500ee000415887e9002a035c1ea83ff22f21cc200ac05300b602a40fc88ab02760ea41ff4007800a1fa400080030562087c0e48201000e006400680150f960d9c8408ab7099e0fa41f183dd0146039450c80f103f1005600288a5024a008c3e881990e9e4fe2003c0050fd2000445281c9024a0ac4010821f000e008c3e8819900130d6c0bb4007800a029406d87e90002000c45281c9024a0ac40898091043e0d9c840857907d20f7438f84d7154e1a9403b80270e61000600480008007174401440018062001c354802f0fd200a400380450006007424b8001005a) (ReplayFast.packedGroup 0 0x212f400084c10005000602380050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38501 : (runProg 6 (evenMask 217) (s38501,get4 s38501 0) p38501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h70 h72 h94 h98 h103 h112 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38501 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u112 Z3300 112),Z7471,(R u1 Z3 1)⟩,⟨(R u65 Z862 65),Z4244,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u94 Z1548 94),Z5016,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2571,(R Z6920 u70 70),Z2571,Z2571⟩⟩,⟨⟨Z187,Z3522,Z7617,Z187⟩,⟨Z1034,Z4438,Z1034,Z1034⟩,⟨Z1828,Z5545,Z1828,Z1828⟩,⟨Z2697,(R Z7023 u70 70),Z2697,Z2697⟩⟩,⟨⟨(R u91 Z558 91),Z3780,Z7793,(R u91 Z558 91)⟩,⟨Z1187,Z4646,Z1187,Z1187⟩,⟨Z2181,Z6350,Z2181,Z2181⟩,⟨(R u57 Z2915 57),Z7185,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z701,(R (R Z4032 u8 8) u72 72),Z701,Z701⟩,⟨(R u91 Z1387 91),(R (R Z4797 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u112 Z2358 112),(R Z6728 u70 70),(R u112 Z2358 112),(R u112 Z2358 112)⟩,⟨Z3094,Z7323,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3341,Z7503,(R u65 Z29 65)⟩,⟨Z920,Z4282,Z920,Z920⟩,⟨(R u91 Z1584 91),Z5213,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2616,(R Z6939 u70 70),Z2616,Z2616⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3570,Z7662,(R (R Z326 u5 5) u39 39)⟩,⟨Z1077,Z4502,Z1077,Z1077⟩,⟨(R Z1866 u98 98),(R (R Z5990 u34 34) u98 98),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u120 Z2781 120),(R (R Z7058 u34 34) u98 98),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z600,Z3854,Z600,Z600⟩,⟨Z1212,Z4730,Z1212,Z1212⟩,⟨Z2220,Z6460,Z2220,Z2220⟩,⟨(R u121 Z2938 121),(R (R Z7217 u34 34) u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z739,Z4082,Z739,Z739⟩,⟨(R u27 Z1403 27),(R (R Z4816 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u112 Z2414 112),(R (R Z6783 u34 34) u98 98),(R u112 Z2414 112),(R u112 Z2414 112)⟩,⟨(R u121 Z3143 121),(R (R Z7359 u34 34) u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3390,Z7543,(R (R Z87 u70 70) u98 98)⟩,⟨(R u27 Z954 27),Z4328,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1632 u30 30),Z5379,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2647,(R Z6970 u70 70),Z2647,Z2647⟩⟩,⟨⟨Z471,Z3619,(R (R Z7739 u34 34) u98 98),Z471⟩,⟨Z1108,Z4548,Z1108,Z1108⟩,⟨(R u38 (R u37 Z1915 37) 38),(R Z6068 u70 70),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R u120 Z2839 120),Z7111,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z618,Z3881,Z618,Z618⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4752 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2251,(R (R Z6552 u34 34) u98 98),Z2251,Z2251⟩,⟨(R u57 Z2954 57),(R (R Z7252 u34 34) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z768,Z4128,Z768,Z768⟩,⟨(R Z1472 u30 30),(R (R Z4848 u8 8) u72 72),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u112 Z2471 112),(R (R Z6839 u34 34) u98 98),(R u112 Z2471 112),(R u112 Z2471 112)⟩,⟨(R u94 Z3194 94),Z7407,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3460,(R (R Z7590 u34 34) u98 98),(R u65 Z129 65)⟩,⟨Z1005,Z4380,Z1005,Z1005⟩,⟨(R (R Z1787 u33 33) u39 39),Z5465,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2675,(R (R (R Z6999 u34 34) u70 70) u98 98),Z2675,Z2675⟩⟩,⟨⟨Z508,Z3716,(R (R Z7755 u34 34) u98 98),Z508⟩,⟨Z1151,Z4590,Z1151,Z1151⟩,⟨Z2140,Z6176,Z2140,Z2140⟩,⟨(R u120 Z2896 120),Z7146,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z671,(R (R Z3996 u8 8) u72 72),Z671,Z671⟩,⟨(R u94 Z1352 94),(R (R Z4770 u8 8) u72 72),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u112 Z2268 112),Z6672,(R u112 Z2268 112),(R u112 Z2268 112)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7289,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z802 u8 8) u48 48),Z4182,(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨(R u94 Z1532 94),(R (R Z4874 u8 8) u72 72),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u57 Z2490 57),(R (R (R Z6891 u34 34) u70 70) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3259,(R (R Z7445 u34 34) u98 98),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u112 Z3306 112),Z7476,(R u1 Z10 1)⟩,⟨(R u65 Z875 65),Z4256,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u94 Z1552 94),Z5086,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2582,(R Z6925 u70 70),Z2582,Z2582⟩⟩,⟨⟨Z191,Z3540,(R (R Z7644 u34 34) u98 98),Z191⟩,⟨Z1038,Z4450,Z1038,Z1038⟩,⟨Z1838,Z5558,Z1838,Z1838⟩,⟨(R u101 Z2736 101),(R Z7028 u70 70),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨Z578,Z3789,Z7800,Z578⟩,⟨Z1193,Z4688,Z1193,Z1193⟩,⟨Z2195,Z6380,Z2195,Z2195⟩,⟨(R u57 Z2924 57),(R (R Z7192 u34 34) u98 98),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4044 u8 8) u72 72),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u91 Z1391 91),(R (R Z4801 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u112 Z2368 112),(R (R Z6738 u34 34) u98 98),(R u112 Z2368 112),(R u112 Z2368 112)⟩,⟨Z3101,Z7335,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3359,Z7507,(R u65 Z33 65)⟩,⟨Z927,Z4294,Z927,Z927⟩,⟨(R u91 Z1591 91),Z5318,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2623,(R Z6945 u70 70),Z2623,Z2623⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3577,Z7670,(R (R Z350 u72 72) u103 103)⟩,⟨Z1091,Z4516,Z1091,Z1091⟩,⟨(R Z1870 u98 98),(R Z6030 u70 70),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u120 Z2794 120),(R (R Z7072 u34 34) u98 98),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z605,Z3861,Z605,Z605⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4735 u8 8) u72 72),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2225,Z6482,Z2225,Z2225⟩,⟨(R u121 Z2942 121),(R (R Z7228 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z752,Z4098,Z752,Z752⟩,⟨(R u91 Z1423 91),(R (R Z4823 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2424,(R (R Z6796 u34 34) u98 98),Z2424,Z2424⟩,⟨Z3155,Z7373,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3417,Z7551,(R u1 Z92 1)⟩,⟨(R u91 Z971 91),Z4348,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u94 Z1644 94),Z5405,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2655,(R Z6975 u70 70),Z2655,Z2655⟩⟩,⟨⟨Z480,Z3647,(R (R Z7743 u34 34) u98 98),Z480⟩,⟨Z1122,Z4556,Z1122,Z1122⟩,⟨Z2064,(R Z6088 u70 70),Z2064,Z2064⟩,⟨Z2850,Z7116,Z2850,Z2850⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z3892,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4756 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u112 Z2256 112),(R (R Z6560 u34 34) u98 98),(R u112 Z2256 112),(R u112 Z2256 112)⟩,⟨(R u121 Z2974 121),(R (R Z7256 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z773,Z4136,Z773,Z773⟩,⟨(R u94 Z1477 94),(R (R Z4857 u8 8) u72 72),(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨(R u112 Z2475 112),(R (R Z6843 u34 34) u98 98),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3201,Z7414,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z161,Z3472,(R (R Z7594 u34 34) u98 98),Z161⟩,⟨Z1013,Z4402,Z1013,Z1013⟩,⟨Z1811,Z5472,Z1811,Z1811⟩,⟨(R u120 Z2679 120),(R Z7005 u70 70),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z512,Z3725,(R (R Z7759 u34 34) u98 98),Z512⟩,⟨Z1164,Z4602,Z1164,Z1164⟩,⟨Z2155,Z6224,Z2155,Z2155⟩,⟨(R u120 Z2900 120),Z7157,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z676,(R (R Z4004 u8 8) u72 72),Z676,Z676⟩,⟨(R u27 Z1365 27),(R (R Z4782 u8 8) u72 72),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2307 101),Z6704,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7297 u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u112 Z807 112),Z4194,(R u112 Z807 112),(R u112 Z807 112)⟩,⟨(R u94 Z1536 94),(R (R Z4880 u8 8) u72 72),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u121 Z2525 121),(R Z6901 u70 70),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3264,(R (R Z7449 u34 34) u98 98),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 (R u112 Z3310 112) 120),Z7488,(R u65 Z21 65)⟩,⟨Z896,Z4264,Z896,Z896⟩,⟨(R u27 Z1559 27),Z5151,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2590 u98 98),(R Z6929 u70 70),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3548,(R (R Z7648 u34 34) u98 98),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1042,Z4468,Z1042,Z1042⟩,⟨Z1852,Z5759,Z1852,Z1852⟩,⟨(R u101 Z2745 101),(R Z7035 u70 70),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z588,Z3820,Z7835,Z588⟩,⟨Z1197,Z4702,Z1197,Z1197⟩,⟨Z2203,Z6418,Z2203,Z2203⟩,⟨(R u121 Z2930 121),Z7197,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z719 u70 70),Z4054,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u27 Z1395 27),(R (R Z4805 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2401,(R (R Z6754 u34 34) u98 98),Z2401,Z2401⟩,⟨(R u57 Z3106 57),Z7339,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3376,(R (R Z7524 u34 34) u98 98),(R u1 Z37 1)⟩,⟨Z931,Z4308,Z931,Z931⟩,⟨(R u91 Z1598 91),Z5324,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2630,(R Z6953 u70 70),Z2630,Z2630⟩⟩,⟨⟨(R u65 Z434 65),Z3593,Z7682,(R u65 Z434 65)⟩,⟨Z1095,Z4524,Z1095,Z1095⟩,⟨(R u101 Z1902 101),(R Z6044 u70 70),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R (R Z2827 u39 39) u53 53) u56 56),Z7088,(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R (R Z2827 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z609,Z3866,Z609,Z609⟩,⟨(R u120 Z1234 120),(R (R Z4739 u8 8) u72 72),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2232,(R (R Z6538 u34 34) u98 98),Z2232,Z2232⟩,⟨Z2946,Z7232,Z2946,Z2946⟩⟩,⟨⟨Z757,Z4112,Z757,Z757⟩,⟨(R u91 Z1427 91),(R (R Z4833 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u112 Z2463 112),Z6806,(R u112 Z2463 112),(R u112 Z2463 112)⟩,⟨Z3172,Z7384,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3437,(R (R Z7568 u34 34) u98 98),(R u1 Z104 1)⟩,⟨(R u91 Z980 91),Z4360,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1649,Z5426,Z1649,Z1649⟩,⟨Z2662,(R Z6979 u70 70),Z2662,Z2662⟩⟩,⟨⟨Z495,Z3690,(R (R Z7747 u34 34) u98 98),Z495⟩,⟨Z1128,Z4568,Z1128,Z1128⟩,⟨(R u121 Z2100 121),Z6109,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 Z2888 120),(R (R Z7131 u34 34) u98 98),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z648,(R (R Z3980 u8 8) u72 72),Z648,Z648⟩,⟨(R Z1330 u30 30),(R (R Z4760 u8 8) u72 72),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u112 Z2260 112),(R (R Z6568 u34 34) u98 98),(R u112 Z2260 112),(R u112 Z2260 112)⟩,⟨(R u121 Z2978 121),Z7271,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z777,Z4150,Z777,Z777⟩,⟨Z1487,(R (R Z4862 u8 8) u72 72),Z1487,Z1487⟩,⟨(R u112 Z2479 112),(R (R Z6847 u34 34) u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3205,Z7418,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z165,Z3491,Z7601,Z165⟩,⟨Z1025,Z4416,Z1025,Z1025⟩,⟨Z1815,Z5485,Z1815,Z1815⟩,⟨(R u120 Z2685 120),(R Z7015 u70 70),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3753,(R (R Z7763 u34 34) u98 98),(R u91 Z541 91)⟩,⟨Z1175,Z4620,Z1175,Z1175⟩,⟨(R Z2164 u98 98),Z6297,(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨(R u120 Z2904 120),Z7173,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z684,(R (R Z4012 u8 8) u72 72),Z684,Z684⟩,⟨(R u91 Z1378 91),(R (R Z4787 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2316 101),(R Z6717 u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3070,Z7304,Z3070,Z3070⟩⟩,⟨⟨Z815,Z4210,Z815,Z815⟩,⟨(R u94 Z1540 94),(R (R Z4892 u8 8) u72 72),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2541,(R Z6909 u70 70),Z2541,Z2541⟩,⟨Z3277,Z7453,Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3333,Z7494,(R u65 Z25 65)⟩,⟨Z906,Z4274,Z906,Z906⟩,⟨(R u27 Z1566 27),Z5191,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2594,(R Z6933 u70 70),Z2594,Z2594⟩⟩,⟨⟨Z300,Z3564,Z7653,Z300⟩,⟨(R (R Z1067 u5 5) u53 53),Z4482,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z1862,Z5776,Z1862,Z1862⟩,⟨(R u38 Z2770 38),(R (R Z7043 u34 34) u98 98),(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨Z592,Z3824,Z592,Z592⟩,⟨Z1201,Z4722,Z1201,Z1201⟩,⟨Z2211,Z6442,Z2211,Z2211⟩,⟨(R u121 Z2934 121),Z7203,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z729,Z4070,Z729,Z729⟩,⟨(R u27 Z1399 27),(R (R Z4811 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2407 u39 39) u48 48),Z6761,(R (R Z2407 u39 39) u48 48),(R (R Z2407 u39 39) u48 48)⟩,⟨(R u121 Z3136 121),(R (R Z7355 u34 34) u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3384,(R (R Z7528 u34 34) u98 98),(R u1 Z43 1)⟩,⟨Z935,Z4316,Z935,Z935⟩,⟨Z1626,Z5339,Z1626,Z1626⟩,⟨Z2642,(R (R (R Z6961 u34 34) u70 70) u98 98),Z2642,Z2642⟩⟩,⟨⟨(R u65 Z447 65),Z3613,(R (R Z7735 u34 34) u98 98),(R u65 Z447 65)⟩,⟨Z1101,Z4536,Z1101,Z1101⟩,⟨(R u38 (R u37 Z1908 37) 38),(R (R (R Z6061 u34 34) u70 70) u98 98),(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨(R u120 Z2833 120),Z7100,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z614,Z3875,Z614,Z614⟩,⟨(R u120 Z1245 120),(R (R Z4748 u8 8) u72 72),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2243,(R (R Z6544 u34 34) u98 98),Z2243,Z2243⟩,⟨(R u57 Z2950 57),(R (R Z7248 u34 34) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z761,Z4120,Z761,Z761⟩,⟨Z1446,(R (R Z4840 u8 8) u72 72),Z1446,Z1446⟩,⟨(R u112 Z2467 112),(R (R Z6819 u34 34) u98 98),(R u112 Z2467 112),(R u112 Z2467 112)⟩,⟨(R Z3183 u30 30),(R (R Z7401 u34 34) u98 98),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3446,Z7574,(R u65 Z118 65)⟩,⟨Z999,Z4370,Z999,Z999⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5461,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2670 u56 56),(R (R (R Z6995 u34 34) u70 70) u98 98),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z501,Z3696,(R (R Z7751 u34 34) u98 98),Z501⟩,⟨(R u94 Z1136 94),Z4580,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2112,Z6158,Z2112,Z2112⟩,⟨(R u120 Z2892 120),(R (R Z7135 u34 34) u98 98),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z666,(R (R Z3988 u8 8) u72 72),Z666,Z666⟩,⟨Z1347,(R (R Z4766 u8 8) u72 72),Z1347,Z1347⟩,⟨Z2264,Z6616,Z2264,Z2264⟩,⟨(R u121 Z2982 121),Z7277,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z789,Z4166,Z789,Z789⟩,⟨(R u94 Z1528 94),(R (R Z4867 u8 8) u72 72),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u112 Z2484 112),Z6865,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3234,Z7427,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z176,Z3514,Z7609,Z176⟩,⟨Z1029,Z4428,Z1029,Z1029⟩,⟨Z1824,Z5500,Z1824,Z1824⟩,⟨(R u120 Z2690 120),(R Z7019 u70 70),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R u91 Z550 91),Z3757,(R (R Z7767 u34 34) u98 98),(R u91 Z550 91)⟩,⟨Z1180,Z4632,Z1180,Z1180⟩,⟨(R Z2168 u98 98),(R (R Z6310 u34 34) u98 98),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u120 Z2908 120),Z7180,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4020 u8 8) u72 72),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u91 Z1382 91),(R (R Z4791 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2325,(R Z6724 u70 70),Z2325,Z2325⟩,⟨Z3076,Z7314,Z3076,Z3076⟩⟩,⟨⟨(R Z824 u72 72),Z4222,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u94 Z1544 94),(R (R Z4902 u8 8) u72 72),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R Z2564 u34 34),(R Z6916 u70 70),(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨(R u112 Z3293 112),Z7466,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z3301 120),Z7472,(R u1 Z5 1)⟩,⟨(R u65 Z866 65),Z4246,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u94 Z1549 94),Z5055,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2574,(R (R (R Z6922 u34 34) u70 70) u98 98),Z2574,Z2574⟩⟩,⟨⟨(R Z188 u72 72),Z3524,Z7619,(R Z188 u72 72)⟩,⟨Z1035,Z4440,Z1035,Z1035⟩,⟨Z1835,Z5546,Z1835,Z1835⟩,⟨(R u101 Z2729 101),(R Z7024 u70 70),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z560,Z3783,Z7795,Z560⟩,⟨Z1188,Z4674,Z1188,Z1188⟩,⟨Z2191,Z6354,Z2191,Z2191⟩,⟨(R u57 Z2916 57),Z7187,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4038 u8 8) u72 72),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u91 Z1388 91),(R (R Z4798 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u112 Z2359 112),(R Z6730 u70 70),(R u112 Z2359 112),(R u112 Z2359 112)⟩,⟨Z3098,Z7324,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3351,Z7504,(R u65 Z30 65)⟩,⟨Z922,Z4284,Z922,Z922⟩,⟨(R u91 Z1585 91),Z5219,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2618,(R Z6940 u70 70),Z2618,Z2618⟩⟩,⟨⟨Z343,Z3572,Z7663,Z343⟩,⟨Z1083,Z4504,Z1083,Z1083⟩,⟨(R Z1867 u98 98),(R (R Z5992 u34 34) u98 98),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u120 Z2783 120),Z7061,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨Z602,Z3858,Z602,Z602⟩,⟨(R Z1223 u56 56),Z4732,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2221,Z6468,Z2221,Z2221⟩,⟨(R u121 Z2939 121),Z7218,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z747,Z4084,Z747,Z747⟩,⟨(R u27 Z1404 27),(R (R Z4817 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u112 Z2415 112),Z6785,(R u112 Z2415 112),(R u112 Z2415 112)⟩,⟨(R u121 Z3144 121),(R (R Z7360 u34 34) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨Z88,Z3412,Z7546,Z88⟩,⟨(R u91 Z964 91),Z4332,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u94 Z1634 94),Z5380,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2649,(R (R (R Z6972 u34 34) u70 70) u98 98),Z2649,Z2649⟩⟩,⟨⟨Z472,Z3620,(R (R Z7740 u34 34) u98 98),Z472⟩,⟨Z1111,Z4550,Z1111,Z1111⟩,⟨Z2011,(R Z6070 u70 70),Z2011,Z2011⟩,⟨(R u120 Z2841 120),Z7112,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z621,Z3882,Z621,Z621⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4753 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2253,(R (R Z6554 u34 34) u98 98),Z2253,Z2253⟩,⟨(R u57 Z2955 57),(R (R Z7253 u34 34) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z770,Z4130,Z770,Z770⟩,⟨Z1473,(R (R Z4849 u8 8) u72 72),Z1473,Z1473⟩,⟨(R u112 Z2472 112),(R (R Z6840 u34 34) u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3198,Z7408,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3463,(R (R Z7591 u34 34) u98 98),(R u65 Z130 65)⟩,⟨Z1008,Z4382,Z1008,Z1008⟩,⟨(R (R Z1788 u33 33) u39 39),Z5467,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2676,(R (R (R Z7000 u34 34) u70 70) u98 98),Z2676,Z2676⟩⟩,⟨⟨Z509,Z3718,(R (R Z7756 u34 34) u98 98),Z509⟩,⟨Z1152,Z4592,Z1152,Z1152⟩,⟨(R Z2141 u34 34),Z6184,(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨(R u120 Z2897 120),Z7153,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z672,(R (R Z3998 u8 8) u72 72),Z672,Z672⟩,⟨Z1353,(R (R Z4774 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2269,Z6688,Z2269,Z2269⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7293,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z803 u8 8) u48 48),Z4186,(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨(R u94 Z1533 94),(R (R Z4875 u8 8) u72 72),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u121 Z2516 121),(R Z6894 u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3260,(R (R Z7446 u34 34) u98 98),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 (R u112 Z3307 112) 120),Z7478,(R u1 Z15 1)⟩,⟨Z878,Z4258,Z878,Z878⟩,⟨Z1553,Z5088,Z1553,Z1553⟩,⟨Z2585,(R Z6926 u70 70),Z2585,Z2585⟩⟩,⟨⟨(R Z192 u72 72),Z3545,(R (R Z7645 u34 34) u98 98),(R Z192 u72 72)⟩,⟨Z1039,Z4460,Z1039,Z1039⟩,⟨Z1849,Z5572,Z1849,Z1849⟩,⟨(R u101 Z2738 101),(R Z7030 u70 70),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z580,Z3795,Z7808,Z580⟩,⟨Z1194,Z4690,Z1194,Z1194⟩,⟨Z2197,Z6390,Z2197,Z2197⟩,⟨(R u57 Z2926 57),Z7194,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z710,(R (R Z4046 u8 8) u72 72),Z710,Z710⟩,⟨(R u91 Z1392 91),(R (R Z4802 u8 8) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u112 Z2371 112),Z6748,(R u112 Z2371 112),(R u112 Z2371 112)⟩,⟨Z3102,Z7336,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3372,Z7509,(R u65 Z34 65)⟩,⟨Z928,Z4296,Z928,Z928⟩,⟨(R u91 Z1592 91),Z5319,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2624,(R Z6947 u70 70),Z2624,Z2624⟩⟩,⟨⟨(R Z352 u103 103),Z3578,Z7671,(R Z352 u103 103)⟩,⟨Z1092,Z4518,Z1092,Z1092⟩,⟨(R u101 Z1898 101),(R Z6036 u70 70),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2804 u102 102),Z7075,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z606,Z3862,Z606,Z606⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4736 u8 8) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2226,(R (R Z6534 u34 34) u98 98),Z2226,Z2226⟩,⟨(R u121 Z2943 121),Z7229,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z753,Z4100,Z753,Z753⟩,⟨(R u91 Z1424 91),(R (R Z4824 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2427,Z6798,Z2427,Z2427⟩,⟨Z3158,Z7377,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3432,Z7552,(R u1 Z99 1)⟩,⟨(R u91 Z973 91),Z4350,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u94 Z1646 94),Z5409,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2656,(R Z6976 u70 70),Z2656,Z2656⟩⟩,⟨⟨Z481,Z3649,(R (R Z7744 u34 34) u98 98),Z481⟩,⟨(R u94 Z1123 94),Z4558,(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨(R u57 Z2067 57),(R Z6090 u70 70),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2858 u103 103),(R (R Z7128 u34 34) u98 98),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),(R (R Z3974 u8 8) u72 72),(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨Z1307,(R (R Z4757 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2257,(R (R Z6562 u34 34) u98 98),Z2257,Z2257⟩,⟨(R u121 Z2975 121),Z7265,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z774,Z4138,Z774,Z774⟩,⟨(R u94 Z1481 94),(R (R Z4858 u8 8) u72 72),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u112 Z2476 112),(R (R Z6844 u34 34) u98 98),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨(R u94 Z3202 94),Z7415,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3473,(R (R Z7595 u34 34) u98 98),(R Z162 u8 8)⟩,⟨Z1014,Z4404,Z1014,Z1014⟩,⟨(R Z1812 u103 103),Z5473,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 Z2680 120),(R Z7008 u70 70),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3727,(R (R Z7760 u34 34) u98 98),(R u27 Z518 27)⟩,⟨Z1167,Z4612,Z1167,Z1167⟩,⟨Z2156,Z6236,Z2156,Z2156⟩,⟨(R u120 Z2901 120),Z7159,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z678,(R (R Z4006 u8 8) u72 72),Z678,Z678⟩,⟨(R u27 Z1369 27),(R (R Z4784 u8 8) u72 72),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u101 Z2310 101),(R Z6713 u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7300,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z809,Z4198,Z809,Z809⟩,⟨(R u94 Z1537 94),(R (R Z4881 u8 8) u72 72),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u121 Z2529 121),(R Z6902 u70 70),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3265,(R (R Z7450 u34 34) u98 98),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,Z7489,(R u65 Z22 65)⟩,⟨Z898,Z4266,Z898,Z898⟩,⟨(R u27 Z1560 27),Z5154,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2591 u98 98),(R Z6930 u70 70),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3550,(R (R Z7649 u34 34) u98 98),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1044,Z4470,Z1044,Z1044⟩,⟨Z1853,Z5763,Z1853,Z1853⟩,⟨(R u101 Z2746 101),(R Z7036 u70 70),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z589,Z3821,Z7839,Z589⟩,⟨Z1198,Z4704,Z1198,Z1198⟩,⟨Z2205,Z6420,Z2205,Z2205⟩,⟨(R u121 Z2931 121),Z7198,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z724,Z4058,Z724,Z724⟩,⟨(R u27 Z1396 27),(R (R Z4807 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R (R Z2403 u39 39) u45 45) u48 48),Z6756,(R (R (R Z2403 u39 39) u45 45) u48 48),(R (R (R Z2403 u39 39) u45 45) u48 48)⟩,⟨(R u57 Z3112 57),Z7340,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3378,(R (R Z7525 u34 34) u98 98),(R u1 Z38 1)⟩,⟨Z932,Z4310,Z932,Z932⟩,⟨Z1606,Z5326,Z1606,Z1606⟩,⟨Z2632,(R Z6954 u70 70),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z437 65),Z3594,Z7683,(R u65 Z437 65)⟩,⟨Z1096,Z4530,Z1096,Z1096⟩,⟨(R u101 Z1903 101),(R Z6046 u70 70),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R (R Z2829 u39 39) u53 53) u56 56),Z7089,(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R (R Z2829 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z611,Z3868,Z611,Z611⟩,⟨(R u120 Z1236 120),(R (R Z4740 u8 8) u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2233,(R (R Z6539 u34 34) u98 98),Z2233,Z2233⟩,⟨(R u57 Z2947 57),Z7233,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z758,Z4114,Z758,Z758⟩,⟨(R u91 Z1428 91),(R (R Z4836 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u112 Z2464 112),(R (R Z6808 u34 34) u98 98),(R u112 Z2464 112),(R u112 Z2464 112)⟩,⟨(R Z3180 u30 30),Z7385,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3441,Z7570,(R u65 Z115 65)⟩,⟨(R u91 Z982 91),Z4364,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1657,Z5428,Z1657,Z1657⟩,⟨Z2663,(R (R (R Z6992 u34 34) u70 70) u98 98),Z2663,Z2663⟩⟩,⟨⟨Z497,Z3691,(R (R Z7748 u34 34) u98 98),Z497⟩,⟨(R u94 Z1130 94),Z4570,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R u121 Z2102 121),Z6118,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2889 120),(R (R Z7132 u34 34) u98 98),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z650,(R (R Z3982 u8 8) u72 72),Z650,Z650⟩,⟨Z1331,(R (R Z4762 u8 8) u72 72),Z1331,Z1331⟩,⟨(R u112 Z2261 112),Z6570,(R u112 Z2261 112),(R u112 Z2261 112)⟩,⟨(R u121 Z2979 121),Z7272,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z778,Z4152,Z778,Z778⟩,⟨Z1493,(R (R Z4863 u8 8) u72 72),Z1493,Z1493⟩,⟨(R u112 Z2480 112),Z6852,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3211,Z7419,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3508,Z7605,(R Z166 u8 8)⟩,⟨Z1026,Z4420,Z1026,Z1026⟩,⟨(R Z1817 u103 103),Z5487,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2686 120),(R Z7016 u70 70),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3754,(R (R Z7764 u34 34) u98 98),(R u91 Z544 91)⟩,⟨Z1176,Z4626,Z1176,Z1176⟩,⟨(R Z2165 u98 98),Z6300,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R u120 Z2905 120),Z7175,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z686,(R (R Z4014 u8 8) u72 72),Z686,Z686⟩,⟨(R u91 Z1379 91),(R (R Z4788 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2317 101),(R Z6718 u70 70),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3073,Z7308,Z3073,Z3073⟩⟩,⟨⟨(R u112 Z816 112),Z4212,(R u112 Z816 112),(R u112 Z816 112)⟩,⟨(R u94 Z1541 94),(R (R Z4895 u8 8) u72 72),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2554,(R Z6910 u70 70),Z2554,Z2554⟩,⟨(R (R Z3289 u48 48) u56 56),Z7461,(R (R Z3289 u48 48) u56 56),(R (R Z3289 u48 48) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3335,Z7495,(R u65 Z26 65)⟩,⟨Z907,Z4276,Z907,Z907⟩,⟨(R u27 Z1570 27),Z5193,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2597,(R Z6934 u70 70),Z2597,Z2597⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3566,Z7656,(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R (R Z1068 u5 5) u53 53),Z4490,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z1863,Z5780,Z1863,Z1863⟩,⟨Z2771,Z7046,Z2771,Z2771⟩⟩,⟨⟨Z593,Z3825,Z593,Z593⟩,⟨Z1202,Z4724,Z1202,Z1202⟩,⟨Z2214,Z6444,Z2214,Z2214⟩,⟨(R u121 Z2935 121),(R (R Z7205 u34 34) u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z731,Z4074,Z731,Z731⟩,⟨(R u27 Z1400 27),(R (R Z4812 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u112 Z2409 112),Z6764,(R u112 Z2409 112),(R u112 Z2409 112)⟩,⟨(R u121 Z3137 121),(R (R Z7356 u34 34) u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3385,(R (R Z7529 u34 34) u98 98),(R u65 Z63 65)⟩,⟨Z936,Z4320,Z936,Z936⟩,⟨(R Z1627 u30 30),Z5362,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2644,(R Z6964 u70 70),Z2644,Z2644⟩⟩,⟨⟨(R u65 Z450 65),Z3614,(R (R Z7736 u34 34) u98 98),(R u65 Z450 65)⟩,⟨Z1102,Z4542,Z1102,Z1102⟩,⟨(R u38 (R u37 Z1909 37) 38),(R (R (R Z6062 u34 34) u70 70) u98 98),(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨(R u120 Z2834 120),Z7101,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z615,Z3876,Z615,Z615⟩,⟨(R Z1248 u72 72),(R (R Z4749 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2245 u48 48),(R (R Z6546 u34 34) u98 98),(R Z2245 u48 48),(R Z2245 u48 48)⟩,⟨(R u57 Z2951 57),(R (R Z7249 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z764,Z4122,Z764,Z764⟩,⟨Z1447,(R (R Z4843 u8 8) u72 72),Z1447,Z1447⟩,⟨(R u112 Z2468 112),Z6821,(R u112 Z2468 112),(R u112 Z2468 112)⟩,⟨(R Z3184 u30 30),Z7403,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3447,Z7575,(R u65 Z125 65)⟩,⟨Z1000,Z4374,Z1000,Z1000⟩,⟨Z1765,Z5462,Z1765,Z1765⟩,⟨(R Z2672 u56 56),(R (R (R Z6996 u34 34) u70 70) u98 98),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨Z505,Z3707,(R (R Z7752 u34 34) u98 98),Z505⟩,⟨(R u94 Z1139 94),Z4584,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2117,Z6162,Z2117,Z2117⟩,⟨(R u120 Z2893 120),(R (R Z7136 u34 34) u98 98),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z668,(R (R Z3990 u8 8) u72 72),Z668,Z668⟩,⟨Z1348,(R (R Z4767 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2265,Z6628,Z2265,Z2265⟩,⟨Z2998,Z7279,Z2998,Z2998⟩⟩,⟨⟨(R Z798 u8 8),Z4168,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u94 Z1529 94),(R (R Z4868 u8 8) u72 72),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u112 Z2485 112),(R Z6885 u70 70),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3251,Z7428,Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z181,Z3517,Z7612,Z181⟩,⟨Z1030,Z4430,Z1030,Z1030⟩,⟨Z1825,Z5506,Z1825,Z1825⟩,⟨(R u120 Z2691 120),(R Z7020 u70 70),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u91 Z554 91),Z3763,(R (R Z7768 u34 34) u98 98),(R u91 Z554 91)⟩,⟨Z1182,Z4640,Z1182,Z1182⟩,⟨(R Z2169 u98 98),(R (R Z6312 u34 34) u98 98),(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R u120 Z2909 120),Z7181,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4026 u8 8) u72 72),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u91 Z1383 91),(R (R Z4793 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2329,(R Z6725 u70 70),Z2329,Z2329⟩,⟨Z3077,Z7317,Z3077,Z3077⟩⟩,⟨⟨Z830,Z4230,Z830,Z830⟩,⟨(R u94 Z1545 94),(R (R Z4903 u8 8) u72 72),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R Z2565 u34 34),(R Z6917 u70 70),(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3297,Z7467,Z3297,Z3297⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u112 Z3302 112),Z7473,(R u1 Z6 1)⟩,⟨(R u65 Z868 65),Z4250,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u94 Z1550 94),Z5078,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2578,(R Z6923 u70 70),Z2578,Z2578⟩⟩,⟨⟨(R Z189 u72 72),Z3525,Z7620,(R Z189 u72 72)⟩,⟨Z1036,Z4446,Z1036,Z1036⟩,⟨Z1836,Z5548,Z1836,Z1836⟩,⟨(R u101 Z2732 101),(R Z7026 u70 70),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z565,Z3784,Z7796,Z565⟩,⟨Z1189,Z4676,Z1189,Z1189⟩,⟨Z2193,(R (R Z6362 u34 34) u98 98),Z2193,Z2193⟩,⟨(R u57 Z2917 57),Z7189,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z704,(R (R Z4040 u8 8) u72 72),Z704,Z704⟩,⟨(R u91 Z1389 91),(R (R Z4799 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2361,Z6731,Z2361,Z2361⟩,⟨Z3099,Z7325,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3353,Z7505,(R u65 Z31 65)⟩,⟨Z924,Z4290,Z924,Z924⟩,⟨(R u91 Z1586 91),Z5274,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2619,(R Z6942 u70 70),Z2619,Z2619⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3574,Z7668,(R (R Z348 u72 72) u103 103)⟩,⟨Z1086,Z4506,Z1086,Z1086⟩,⟨(R Z1868 u98 98),Z6018,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u120 Z2790 120),Z7062,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z603,Z3859,Z603,Z603⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4733 u8 8) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2222,Z6476,Z2222,Z2222⟩,⟨(R u121 Z2940 121),Z7219,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z749,Z4086,Z749,Z749⟩,⟨(R u91 Z1421 91),(R (R Z4820 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u112 Z2418 112),Z6789,(R u112 Z2418 112),(R u112 Z2418 112)⟩,⟨(R u121 Z3149 121),(R (R Z7361 u34 34) u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3413,Z7547,(R u1 Z89 1)⟩,⟨(R u91 Z967 91),Z4334,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u94 Z1635 94),Z5395,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2650,(R Z6973 u70 70),Z2650,Z2650⟩⟩,⟨⟨Z475,Z3642,(R (R Z7741 u34 34) u98 98),Z475⟩,⟨Z1114,Z4552,Z1114,Z1114⟩,⟨(R (R (R (R Z2036 u8 8) u39 39) u48 48) u56 56),(R Z6080 u70 70),(R (R (R (R Z2036 u8 8) u39 39) u48 48) u56 56),(R (R (R (R Z2036 u8 8) u39 39) u48 48) u56 56)⟩,⟨Z2845,Z7113,Z2845,Z2845⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z3886,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4754 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u112 Z2254 112),(R (R Z6556 u34 34) u98 98),(R u112 Z2254 112),(R u112 Z2254 112)⟩,⟨(R u57 Z2956 57),(R (R Z7254 u34 34) u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z771,Z4132,Z771,Z771⟩,⟨(R u94 Z1475 94),(R (R Z4854 u8 8) u72 72),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u112 Z2473 112),(R (R Z6841 u34 34) u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨(R u94 Z3199 94),Z7411,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨Z139,Z3469,(R (R Z7592 u34 34) u98 98),Z139⟩,⟨Z1010,Z4386,Z1010,Z1010⟩,⟨Z1799,Z5468,Z1799,Z1799⟩,⟨Z2677,(R Z7001 u70 70),Z2677,Z2677⟩⟩,⟨⟨Z510,Z3722,(R (R Z7757 u34 34) u98 98),Z510⟩,⟨Z1158,Z4598,Z1158,Z1158⟩,⟨Z2144,(R (R Z6194 u34 34) u98 98),Z2144,Z2144⟩,⟨(R u120 Z2898 120),Z7154,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z673,(R (R Z4000 u8 8) u72 72),Z673,Z673⟩,⟨Z1357,(R (R Z4776 u8 8) u72 72),Z1357,Z1357⟩,⟨Z2273,Z6690,Z2273,Z2273⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7294,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z804,Z4190,Z804,Z804⟩,⟨(R u94 Z1534 94),(R (R Z4877 u8 8) u72 72),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u121 Z2519 121),(R Z6895 u70 70),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3262,(R (R Z7447 u34 34) u98 98),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z3308 120),Z7483,(R u65 Z19 65)⟩,⟨Z883,Z4260,Z883,Z883⟩,⟨(R u27 Z1554 27),Z5101,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2588 u98 98),(R Z6927 u70 70),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R Z193 u72 72),Z3546,(R (R Z7646 u34 34) u98 98),(R Z193 u72 72)⟩,⟨Z1040,Z4464,Z1040,Z1040⟩,⟨Z1850,Z5574,Z1850,Z1850⟩,⟨(R u101 Z2740 101),(R Z7032 u70 70),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z582,Z3799,Z7819,Z582⟩,⟨Z1195,Z4692,Z1195,Z1195⟩,⟨Z2198,(R (R Z6410 u34 34) u98 98),Z2198,Z2198⟩,⟨(R u57 Z2927 57),Z7195,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4048 u8 8) u72 72),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u91 Z1393 91),(R (R Z4803 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2380 u102 102),Z6749,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3103,Z7337,Z3103,Z3103⟩⟩⟩,⟨⟨⟨Z35,Z3373,(R (R Z7522 u34 34) u98 98),Z35⟩,⟨Z929,Z4304,Z929,Z929⟩,⟨(R u91 Z1596 91),Z5321,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2626,(R (R (R Z6949 u34 34) u70 70) u98 98),Z2626,Z2626⟩⟩,⟨⟨Z406,Z3589,Z7673,Z406⟩,⟨Z1093,Z4520,Z1093,Z1093⟩,⟨(R u101 Z1899 101),(R Z6038 u70 70),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2806,Z7083,Z2806,Z2806⟩⟩,⟨⟨Z607,Z3863,Z607,Z607⟩,⟨(R u120 Z1231 120),(R (R Z4737 u8 8) u72 72),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2227,(R (R Z6536 u34 34) u98 98),Z2227,Z2227⟩,⟨(R u121 Z2944 121),Z7230,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z754,Z4102,Z754,Z754⟩,⟨(R u91 Z1425 91),(R (R Z4825 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2434 u103 103),Z6802,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3160,Z7378,Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3433,Z7554,(R u1 Z100 1)⟩,⟨(R u91 Z977 91),Z4352,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u94 Z1647 94),Z5410,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2657,(R Z6977 u70 70),Z2657,Z2657⟩⟩,⟨⟨Z484,Z3651,(R (R Z7745 u34 34) u98 98),Z484⟩,⟨Z1125,Z4560,Z1125,Z1125⟩,⟨(R u121 Z2093 121),(R Z6094 u70 70),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2886 120),(R (R Z7129 u34 34) u98 98),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z645,(R (R Z3976 u8 8) u72 72),Z645,Z645⟩,⟨(R Z1328 u30 30),(R (R Z4758 u8 8) u72 72),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2258,(R (R Z6564 u34 34) u98 98),Z2258,Z2258⟩,⟨(R u121 Z2976 121),Z7267,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z775,Z4142,Z775,Z775⟩,⟨(R u94 Z1482 94),(R (R Z4859 u8 8) u72 72),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u112 Z2477 112),(R (R Z6845 u34 34) u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨(R u94 Z3203 94),Z7416,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3475,(R (R Z7596 u34 34) u98 98),(R Z163 u8 8)⟩,⟨Z1018,Z4412,Z1018,Z1018⟩,⟨(R Z1813 u103 103),Z5478,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2682,(R Z7009 u70 70),Z2682,Z2682⟩⟩,⟨⟨(R u27 Z522 27),Z3750,(R (R Z7761 u34 34) u98 98),(R u27 Z522 27)⟩,⟨Z1168,Z4616,Z1168,Z1168⟩,⟨Z2159,(R (R Z6256 u34 34) u98 98),Z2159,Z2159⟩,⟨(R u120 Z2902 120),Z7160,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z680,(R (R Z4008 u8 8) u72 72),Z680,Z680⟩,⟨(R u27 Z1372 27),(R (R Z4785 u8 8) u72 72),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2311 101),(R Z6714 u70 70),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3052,Z7301,Z3052,Z3052⟩⟩,⟨⟨(R u112 Z810 112),Z4202,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨(R u94 Z1538 94),(R (R Z4889 u8 8) u72 72),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u121 Z2532 121),(R Z6905 u70 70),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3268,(R (R Z7451 u34 34) u98 98),Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3326,(R (R Z7491 u34 34) u98 98),(R u65 Z23 65)⟩,⟨Z901,Z4270,Z901,Z901⟩,⟨(R u27 Z1564 27),Z5180,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2592 u98 98),(R Z6931 u70 70),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u38 Z267 38),Z3551,(R (R Z7650 u34 34) u98 98),(R u38 Z267 38)⟩,⟨(R (R Z1065 u5 5) u53 53),Z4472,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z1854,Z5767,Z1854,Z1854⟩,⟨Z2748,Z7038,Z2748,Z2748⟩⟩,⟨⟨Z590,Z3822,Z7841,Z590⟩,⟨Z1199,Z4706,Z1199,Z1199⟩,⟨Z2207,Z6434,Z2207,Z2207⟩,⟨(R u121 Z2932 121),Z7199,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z726,Z4060,Z726,Z726⟩,⟨(R u27 Z1397 27),(R (R Z4808 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R (R Z2404 u39 39) u45 45) u48 48),Z6759,(R (R (R Z2404 u39 39) u45 45) u48 48),(R (R (R Z2404 u39 39) u45 45) u48 48)⟩,⟨(R u57 Z3118 57),(R (R Z7353 u34 34) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3380,(R (R Z7526 u34 34) u98 98),(R u1 Z40 1)⟩,⟨Z933,Z4312,Z933,Z933⟩,⟨Z1614,Z5335,Z1614,Z1614⟩,⟨Z2639,(R Z6958 u70 70),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z441 65),Z3595,(R (R Z7733 u34 34) u98 98),(R u65 Z441 65)⟩,⟨Z1098,Z4532,Z1098,Z1098⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R Z6050 u70 70),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R Z7097 u34 34) u98 98),(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R (R Z2830 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z612,Z3873,Z612,Z612⟩,⟨(R u120 Z1240 120),(R (R Z4741 u8 8) u72 72),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2237,(R (R Z6540 u34 34) u98 98),Z2237,Z2237⟩,⟨(R u57 Z2948 57),Z7234,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z759,Z4116,Z759,Z759⟩,⟨(R u91 Z1429 91),(R (R Z4837 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u112 Z2465 112),Z6810,(R u112 Z2465 112),(R u112 Z2465 112)⟩,⟨(R Z3181 u30 30),Z7389,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3443,Z7571,(R u65 Z116 65)⟩,⟨Z985,Z4366,Z985,Z985⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5430,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2667,(R (R (R Z6993 u34 34) u70 70) u98 98),Z2667,Z2667⟩⟩,⟨⟨Z498,Z3692,(R (R Z7749 u34 34) u98 98),Z498⟩,⟨(R u94 Z1132 94),Z4572,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u121 Z2106 121),(R (R Z6130 u34 34) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2890 120),(R (R Z7133 u34 34) u98 98),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z660,(R (R Z3984 u8 8) u72 72),Z660,Z660⟩,⟨(R u94 Z1344 94),(R (R Z4763 u8 8) u72 72),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u112 Z2262 112),Z6572,(R u112 Z2262 112),(R u112 Z2262 112)⟩,⟨(R u121 Z2980 121),Z7275,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z780,Z4154,Z780,Z780⟩,⟨Z1499,(R (R Z4865 u8 8) u72 72),Z1499,Z1499⟩,⟨(R u112 Z2481 112),Z6859,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3219,Z7421,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3509,Z7606,(R Z167 u8 8)⟩,⟨Z1027,Z4422,Z1027,Z1027⟩,⟨Z1818,Z5494,Z1818,Z1818⟩,⟨Z2688,(R Z7017 u70 70),Z2688,Z2688⟩⟩,⟨⟨(R u91 Z546 91),Z3755,(R (R Z7765 u34 34) u98 98),(R u91 Z546 91)⟩,⟨Z1177,Z4628,Z1177,Z1177⟩,⟨Z2166,Z6301,Z2166,Z2166⟩,⟨(R u120 Z2906 120),Z7176,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z689,(R (R Z4016 u8 8) u72 72),Z689,Z689⟩,⟨(R u91 Z1380 91),(R (R Z4789 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2320 101),(R Z6719 u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3074,(R (R Z7310 u34 34) u98 98),Z3074,Z3074⟩⟩,⟨⟨(R u112 Z819 112),Z4214,(R u112 Z819 112),(R u112 Z819 112)⟩,⟨(R u94 Z1542 94),(R (R Z4896 u8 8) u72 72),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R Z2562 u34 34),(R Z6911 u70 70),(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨(R (R Z3290 u48 48) u56 56),Z7463,(R (R Z3290 u48 48) u56 56),(R (R Z3290 u48 48) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3337,Z7498,(R u65 Z27 65)⟩,⟨Z911,Z4278,Z911,Z911⟩,⟨(R u27 Z1572 27),Z5194,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2600,(R (R (R Z6936 u34 34) u70 70) u98 98),Z2600,Z2600⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3568,Z7660,(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1070,Z4494,Z1070,Z1070⟩,⟨Z1864,Z5854,Z1864,Z1864⟩,⟨(R u38 Z2772 38),Z7047,(R u38 Z2772 38),(R u38 Z2772 38)⟩⟩,⟨⟨Z595,Z3830,Z595,Z595⟩,⟨Z1203,Z4726,Z1203,Z1203⟩,⟨Z2217,(R (R Z6454 u34 34) u98 98),Z2217,Z2217⟩,⟨(R u121 Z2936 121),Z7207,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z733,Z4078,Z733,Z733⟩,⟨(R u27 Z1401 27),(R (R Z4814 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u112 Z2411 112),(R (R Z6769 u34 34) u98 98),(R u112 Z2411 112),(R u112 Z2411 112)⟩,⟨(R u121 Z3138 121),(R (R Z7357 u34 34) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3386,(R (R Z7530 u34 34) u98 98),(R u65 Z64 65)⟩,⟨(R u27 Z941 27),Z4322,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1628 u30 30),Z5376,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2645,(R Z6965 u70 70),Z2645,Z2645⟩⟩,⟨⟨Z455,Z3615,(R (R Z7737 u34 34) u98 98),Z455⟩,⟨Z1105,Z4544,Z1105,Z1105⟩,⟨(R u38 (R u37 Z1913 37) 38),(R (R (R Z6063 u34 34) u70 70) u98 98),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R u120 Z2836 120),(R (R Z7108 u34 34) u98 98),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z616,Z3879,Z616,Z616⟩,⟨Z1254,(R (R Z4750 u8 8) u72 72),Z1254,Z1254⟩,⟨(R Z2248 u48 48),(R (R Z6548 u34 34) u98 98),(R Z2248 u48 48),(R Z2248 u48 48)⟩,⟨(R u57 Z2952 57),(R (R Z7250 u34 34) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z765,Z4124,Z765,Z765⟩,⟨(R Z1469 u30 30),(R (R Z4846 u8 8) u72 72),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u112 Z2469 112),Z6826,(R u112 Z2469 112),(R u112 Z2469 112)⟩,⟨Z3192,Z7404,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3449,(R (R Z7588 u34 34) u98 98),(R u65 Z126 65)⟩,⟨Z1001,Z4376,Z1001,Z1001⟩,⟨Z1773,Z5463,Z1773,Z1773⟩,⟨(R Z2673 u56 56),(R (R (R Z6997 u34 34) u70 70) u98 98),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z506,Z3708,(R (R Z7753 u34 34) u98 98),Z506⟩,⟨(R Z1144 u70 70),Z4586,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2130,Z6168,Z2130,Z2130⟩,⟨(R u120 Z2894 120),Z7139,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z669,(R (R Z3992 u8 8) u72 72),Z669,Z669⟩,⟨(R u94 Z1350 94),(R (R Z4768 u8 8) u72 72),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u112 Z2266 112),Z6664,(R u112 Z2266 112),(R u112 Z2266 112)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7280,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z799 u8 8) u48 48),Z4170,(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨(R u94 Z1530 94),(R (R Z4870 u8 8) u72 72),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u112 Z2486 112),(R Z6887 u70 70),(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3257,Z7429,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z182,Z3519,Z7613,Z182⟩,⟨Z1031,Z4432,Z1031,Z1031⟩,⟨Z1826,Z5507,Z1826,Z1826⟩,⟨(R u120 Z2692 120),(R Z7021 u70 70),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R u91 Z555 91),Z3775,Z7775,(R u91 Z555 91)⟩,⟨Z1184,Z4642,Z1184,Z1184⟩,⟨Z2170,Z6341,Z2170,Z2170⟩,⟨(R u120 Z2910 120),Z7182,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z698,(R (R Z4028 u8 8) u72 72),Z698,Z698⟩,⟨(R u91 Z1384 91),(R (R Z4794 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2348,(R Z6726 u70 70),Z2348,Z2348⟩,⟨Z3092,Z7320,Z3092,Z3092⟩⟩,⟨⟨(R u1 Z836 1),Z4234,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u94 Z1546 94),Z4927,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R Z2567 u34 34),(R Z6918 u70 70),(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨(R u120 (R u112 Z3298 112) 120),Z7468,(R u120 (R u112 Z3298 112) 120),(R u120 (R u112 Z3298 112) 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u120 (R u112 Z3304 112) 120),Z7475,(R u1 Z9 1)⟩,⟨(R u65 Z872 65),Z4254,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u94 Z1551 94),Z5083,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2580,(R Z6924 u70 70),Z2580,Z2580⟩⟩,⟨⟨(R Z190 u72 72),Z3531,(R (R Z7643 u34 34) u98 98),(R Z190 u72 72)⟩,⟨Z1037,Z4448,Z1037,Z1037⟩,⟨Z1837,Z5550,Z1837,Z1837⟩,⟨(R u101 Z2734 101),(R Z7027 u70 70),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z576,Z3786,Z7797,Z576⟩,⟨Z1190,Z4684,Z1190,Z1190⟩,⟨Z2194,(R (R Z6364 u34 34) u98 98),Z2194,Z2194⟩,⟨(R u57 Z2923 57),Z7190,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4042 u8 8) u72 72),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u91 Z1390 91),(R (R Z4800 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u112 Z2367 112),Z6736,(R u112 Z2367 112),(R u112 Z2367 112)⟩,⟨Z3100,(R (R Z7333 u34 34) u98 98),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3357,Z7506,(R u65 Z32 65)⟩,⟨Z925,Z4292,Z925,Z925⟩,⟨(R u91 Z1590 91),Z5275,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2621,(R Z6943 u70 70),Z2621,Z2621⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3575,Z7669,(R (R Z349 u72 72) u103 103)⟩,⟨Z1089,Z4514,Z1089,Z1089⟩,⟨Z1869,Z6022,Z1869,Z1869⟩,⟨(R u120 Z2792 120),Z7070,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z604,Z3860,Z604,Z604⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4734 u8 8) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2223,Z6478,Z2223,Z2223⟩,⟨(R u121 Z2941 121),Z7220,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z751,Z4090,Z751,Z751⟩,⟨(R u91 Z1422 91),(R (R Z4821 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2421,Z6793,Z2421,Z2421⟩,⟨(R u121 Z3150 121),Z7370,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3415,Z7549,(R u1 Z91 1)⟩,⟨(R u91 Z970 91),Z4346,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u94 Z1636 94),Z5403,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2651,(R Z6974 u70 70),Z2651,Z2651⟩⟩,⟨⟨Z478,Z3645,(R (R Z7742 u34 34) u98 98),Z478⟩,⟨(R Z1119 u30 30),Z4554,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u120 (R u112 Z2054 112) 120),(R Z6086 u70 70),(R u120 (R u112 Z2054 112) 120),(R u120 (R u112 Z2054 112) 120)⟩,⟨Z2847,Z7114,Z2847,Z2847⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z3891,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4755 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u112 Z2255 112),(R (R Z6558 u34 34) u98 98),(R u112 Z2255 112),(R u112 Z2255 112)⟩,⟨(R u121 Z2973 121),(R (R Z7255 u34 34) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z772,Z4134,Z772,Z772⟩,⟨(R u94 Z1476 94),(R (R Z4856 u8 8) u72 72),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u112 Z2474 112),(R (R Z6842 u34 34) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨(R u94 Z3200 94),(R (R Z7413 u34 34) u98 98),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨Z141,Z3470,(R (R Z7593 u34 34) u98 98),Z141⟩,⟨Z1011,Z4388,Z1011,Z1011⟩,⟨Z1800,Z5470,Z1800,Z1800⟩,⟨(R u120 Z2678 120),(R Z7002 u70 70),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z511,Z3724,(R (R Z7758 u34 34) u98 98),Z511⟩,⟨Z1160,Z4600,Z1160,Z1160⟩,⟨Z2150,(R (R Z6196 u34 34) u98 98),Z2150,Z2150⟩,⟨(R u120 Z2899 120),Z7155,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z675,(R (R Z4002 u8 8) u72 72),Z675,Z675⟩,⟨(R u27 Z1364 27),(R (R Z4781 u8 8) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2304 101),Z6702,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7295,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z806,Z4192,Z806,Z806⟩,⟨(R u94 Z1535 94),(R (R Z4878 u8 8) u72 72),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u121 Z2523 121),(R Z6897 u70 70),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3263,(R (R Z7448 u34 34) u98 98),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u112 Z3309 112),Z7487,(R u65 Z20 65)⟩,⟨Z894,Z4262,Z894,Z894⟩,⟨(R u27 Z1558 27),Z5149,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2589,(R Z6928 u70 70),Z2589,Z2589⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3547,(R (R Z7647 u34 34) u98 98),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1041,Z4466,Z1041,Z1041⟩,⟨Z1851,Z5578,Z1851,Z1851⟩,⟨(R u101 Z2742 101),(R Z7033 u70 70),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z583,Z3818,Z7831,Z583⟩,⟨Z1196,Z4700,Z1196,Z1196⟩,⟨Z2201,(R (R Z6412 u34 34) u98 98),Z2201,Z2201⟩,⟨(R u57 Z2929 57),Z7196,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u94 Z716 94),Z4050,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1394,(R (R Z4804 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2382,Z6750,Z2382,Z2382⟩,⟨Z3105,Z7338,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3375,(R (R Z7523 u34 34) u98 98),(R u1 Z36 1)⟩,⟨Z930,Z4306,Z930,Z930⟩,⟨(R u91 Z1597 91),Z5322,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2627,(R Z6952 u70 70),Z2627,Z2627⟩⟩,⟨⟨(R u1 Z411 1),Z3591,Z7678,(R u1 Z411 1)⟩,⟨Z1094,Z4522,Z1094,Z1094⟩,⟨(R u101 Z1901 101),(R Z6040 u70 70),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2824,(R (R Z7085 u34 34) u98 98),Z2824,Z2824⟩⟩,⟨⟨Z608,Z3864,Z608,Z608⟩,⟨Z1232,(R (R Z4738 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2231,(R (R Z6537 u34 34) u98 98),Z2231,Z2231⟩,⟨(R u121 Z2945 121),Z7231,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z755,Z4104,Z755,Z755⟩,⟨(R u91 Z1426 91),(R (R Z4828 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u112 Z2462 112),Z6803,(R u112 Z2462 112),(R u112 Z2462 112)⟩,⟨Z3170,Z7382,Z3170,Z3170⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3434,Z7556,(R u1 Z101 1)⟩,⟨(R u91 Z979 91),Z4358,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u94 Z1648 94),Z5421,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2661,(R Z6978 u70 70),Z2661,Z2661⟩⟩,⟨⟨Z488,Z3689,(R (R Z7746 u34 34) u98 98),Z488⟩,⟨(R u94 Z1126 94),Z4566,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨(R u121 Z2096 121),(R Z6100 u70 70),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 Z2887 120),(R (R Z7130 u34 34) u98 98),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z647,(R (R Z3978 u8 8) u72 72),Z647,Z647⟩,⟨(R Z1329 u30 30),(R (R Z4759 u8 8) u72 72),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2259,(R (R Z6566 u34 34) u98 98),Z2259,Z2259⟩,⟨(R u121 Z2977 121),Z7268,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z776,Z4146,Z776,Z776⟩,⟨(R u94 Z1483 94),(R (R Z4860 u8 8) u72 72),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u112 Z2478 112),(R (R Z6846 u34 34) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨(R u94 Z3204 94),Z7417,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3489,Z7599,(R Z164 u8 8)⟩,⟨Z1021,Z4414,Z1021,Z1021⟩,⟨(R Z1814 u103 103),Z5480,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 Z2684 120),(R Z7014 u70 70),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3752,(R (R Z7762 u34 34) u98 98),(R u27 Z531 27)⟩,⟨Z1170,Z4618,Z1170,Z1170⟩,⟨Z2162,Z6272,Z2162,Z2162⟩,⟨(R u120 Z2903 120),Z7161,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z682,(R (R Z4010 u8 8) u72 72),Z682,Z682⟩,⟨(R u27 Z1377 27),(R (R Z4786 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2313 101),(R Z6715 u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3069,Z7303,Z3069,Z3069⟩⟩,⟨⟨(R u112 Z813 112),Z4206,(R u112 Z813 112),(R u112 Z813 112)⟩,⟨(R u94 Z1539 94),(R (R Z4891 u8 8) u72 72),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2537,(R (R (R Z6907 u34 34) u70 70) u98 98),Z2537,Z2537⟩,⟨Z3271,(R (R Z7452 u34 34) u98 98),Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3331,Z7493,(R u65 Z24 65)⟩,⟨Z904,Z4272,Z904,Z904⟩,⟨(R u27 Z1565 27),Z5190,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2593 u98 98),(R Z6932 u70 70),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3563,(R (R Z7651 u34 34) u98 98),(R (R Z268 u5 5) u8 8)⟩,⟨(R (R Z1066 u5 5) u53 53),Z4478,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z1861,Z5774,Z1861,Z1861⟩,⟨Z2753,Z7040,Z2753,Z2753⟩⟩,⟨⟨Z591,Z3823,Z7842,Z591⟩,⟨Z1200,Z4708,Z1200,Z1200⟩,⟨Z2209,Z6438,Z2209,Z2209⟩,⟨(R u121 Z2933 121),Z7200,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z728,Z4066,Z728,Z728⟩,⟨(R u27 Z1398 27),(R (R Z4810 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R (R Z2406 u39 39) u45 45) u48 48),Z6760,(R (R (R Z2406 u39 39) u45 45) u48 48),(R (R (R Z2406 u39 39) u45 45) u48 48)⟩,⟨(R u121 Z3132 121),(R (R Z7354 u34 34) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3382,(R (R Z7527 u34 34) u98 98),(R u1 Z41 1)⟩,⟨Z934,Z4314,Z934,Z934⟩,⟨Z1623,Z5338,Z1623,Z1623⟩,⟨Z2641,(R Z6959 u70 70),Z2641,Z2641⟩⟩,⟨⟨(R u65 Z443 65),Z3596,(R (R Z7734 u34 34) u98 98),(R u65 Z443 65)⟩,⟨Z1099,Z4534,Z1099,Z1099⟩,⟨(R u38 (R u37 Z1907 37) 38),(R Z6056 u70 70),(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨(R (R Z2831 u39 39) u56 56),Z7099,(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨Z613,Z3874,Z613,Z613⟩,⟨(R u120 Z1242 120),(R (R Z4742 u8 8) u72 72),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2239,(R (R Z6542 u34 34) u98 98),Z2239,Z2239⟩,⟨(R u57 Z2949 57),Z7235,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z760,Z4118,Z760,Z760⟩,⟨(R u91 Z1430 91),(R (R Z4839 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u112 Z2466 112),Z6815,(R u112 Z2466 112),(R u112 Z2466 112)⟩,⟨(R Z3182 u30 30),Z7390,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3445,Z7572,(R u65 Z117 65)⟩,⟨Z989,Z4368,Z989,Z989⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5445,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2668 u56 56),(R (R (R Z6994 u34 34) u70 70) u98 98),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z499,Z3694,(R (R Z7750 u34 34) u98 98),Z499⟩,⟨Z1134,Z4578,Z1134,Z1134⟩,⟨(R u121 Z2109 121),(R (R Z6132 u34 34) u98 98),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u120 Z2891 120),(R (R Z7134 u34 34) u98 98),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z665,(R (R Z3986 u8 8) u72 72),Z665,Z665⟩,⟨(R u94 Z1345 94),(R (R Z4765 u8 8) u72 72),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2263,Z6588,Z2263,Z2263⟩,⟨(R u121 Z2981 121),Z7276,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z783,Z4158,Z783,Z783⟩,⟨(R u94 Z1527 94),(R (R Z4866 u8 8) u72 72),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u112 Z2482 112),Z6862,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3233,(R (R Z7424 u34 34) u98 98),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z175,Z3512,Z7608,Z175⟩,⟨Z1028,Z4426,Z1028,Z1028⟩,⟨Z1823,Z5496,Z1823,Z1823⟩,⟨Z2689,(R Z7018 u70 70),Z2689,Z2689⟩⟩,⟨⟨(R u91 Z548 91),Z3756,(R (R Z7766 u34 34) u98 98),(R u91 Z548 91)⟩,⟨Z1178,Z4630,Z1178,Z1178⟩,⟨(R Z2167 u98 98),Z6304,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u120 Z2907 120),(R (R Z7178 u34 34) u98 98),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4018 u8 8) u72 72),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u91 Z1381 91),(R (R Z4790 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2322 101),(R (R (R Z6721 u34 34) u70 70) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3075,Z7313,Z3075,Z3075⟩⟩,⟨⟨(R u112 Z822 112),Z4218,(R u112 Z822 112),(R u112 Z822 112)⟩,⟨(R u94 Z1543 94),(R (R Z4901 u8 8) u72 72),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2563,(R Z6913 u70 70),Z2563,Z2563⟩,⟨(R u120 Z3292 120),Z7464,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3339,(R (R Z7502 u34 34) u98 98),(R u65 Z28 65)⟩,⟨Z918,Z4280,Z918,Z918⟩,⟨(R u91 Z1580 91),Z5212,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2606,(R Z6938 u70 70),Z2606,Z2606⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3569,Z7661,(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1072,Z4496,Z1072,Z1072⟩,⟨(R Z1865 u98 98),(R Z5954 u70 70),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u120 Z2780 120),Z7056,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z596,Z3835,Z596,Z596⟩,⟨Z1206,Z4728,Z1206,Z1206⟩,⟨Z2219,(R (R Z6456 u34 34) u98 98),Z2219,Z2219⟩,⟨(R u121 Z2937 121),Z7215,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z737,Z4080,Z737,Z737⟩,⟨(R u27 Z1402 27),(R (R Z4815 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u112 Z2412 112),Z6773,(R u112 Z2412 112),(R u112 Z2412 112)⟩,⟨(R u121 Z3142 121),(R (R Z7358 u34 34) u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3388,Z7533,(R u65 Z69 65)⟩,⟨(R u27 Z945 27),Z4326,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1629 u30 30),Z5377,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2646,(R Z6967 u70 70),Z2646,Z2646⟩⟩,⟨⟨Z459,Z3616,(R (R Z7738 u34 34) u98 98),Z459⟩,⟨Z1107,Z4546,Z1107,Z1107⟩,⟨(R u38 (R u37 Z1914 37) 38),(R (R (R Z6064 u34 34) u70 70) u98 98),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R u120 Z2837 120),Z7110,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z617,Z3880,Z617,Z617⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4751 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u112 Z2250 112),(R (R Z6550 u34 34) u98 98),(R u112 Z2250 112),(R u112 Z2250 112)⟩,⟨(R u57 Z2953 57),(R (R Z7251 u34 34) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z766,Z4126,Z766,Z766⟩,⟨(R Z1470 u30 30),(R (R Z4847 u8 8) u72 72),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u112 Z2470 112),Z6827,(R u112 Z2470 112),(R u112 Z2470 112)⟩,⟨(R u94 Z3193 94),Z7405,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3456,(R (R Z7589 u34 34) u98 98),(R u65 Z127 65)⟩,⟨Z1002,Z4378,Z1002,Z1002⟩,⟨(R (R Z1786 u33 33) u39 39),Z5464,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u120 Z2674 120),(R (R (R Z6998 u34 34) u70 70) u98 98),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨Z507,Z3710,(R (R Z7754 u34 34) u98 98),Z507⟩,⟨Z1148,Z4588,Z1148,Z1148⟩,⟨(R Z2138 u34 34),Z6172,(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨(R u120 Z2895 120),Z7145,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z670,(R (R Z3994 u8 8) u72 72),Z670,Z670⟩,⟨(R u94 Z1351 94),(R (R Z4769 u8 8) u72 72),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u112 Z2267 112),Z6668,(R u112 Z2267 112),(R u112 Z2267 112)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7282,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z801 u8 8) u48 48),Z4178,(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨(R u94 Z1531 94),(R (R Z4873 u8 8) u72 72),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R u112 Z2487 112),(R Z6889 u70 70),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3258,(R (R Z7444 u34 34) u98 98),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z183,Z3521,Z7615,Z183⟩,⟨Z1032,Z4434,Z1032,Z1032⟩,⟨Z1827,Z5508,Z1827,Z1827⟩,⟨Z2693,(R Z7022 u70 70),Z2693,Z2693⟩⟩,⟨⟨(R u91 Z557 91),Z3776,Z7786,(R u91 Z557 91)⟩,⟨Z1186,Z4644,Z1186,Z1186⟩,⟨Z2175,Z6348,Z2175,Z2175⟩,⟨(R u120 Z2911 120),Z7183,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u94 Z700 94),(R (R Z4030 u8 8) u72 72),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u91 Z1385 91),(R (R Z4796 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u112 Z2356 112),(R Z6727 u70 70),(R u112 Z2356 112),(R u112 Z2356 112)⟩,⟨Z3093,(R (R Z7322 u34 34) u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z859 65),Z4242,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u94 Z1547 94),Z4993,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2568,(R Z6919 u70 70),Z2568,Z2568⟩,⟨(R u120 Z3299 120),Z7469,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38501 ok38501)

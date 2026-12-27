import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s36649 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8389615675) (lf 846761397710192666) (lf 57349)) (node (lf 88255274414894044227608610) (lf 1144019866924638272) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9298023808194401632412) (lf 9150422824656682041388) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 123710025162959) (lf 135800424103968) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 5436219425) (lf 70927023841401) (lf 8707755005684329529380) (lf 5436219425)) (node (lf 12685025453) (lf 6420223628153316507676) (lf 12685025453) (lf 12685025453)) (node (lf 98531217821735768226848834) (lf 8486457135990288580660) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443547813) (lf 81373256351764) (lf 16443547813) (lf 16443547813))) (node (node (lf 32437673631771) (lf 3227925) (lf 8191345269503022563398) (lf 32437673631771)) (node (lf 132503030849705) (lf 9150548916650155622428) (lf 132503030849705) (lf 132503030849705)) (node (lf 6510223439) (lf 9298239982621621616704) (lf 6510223439) (lf 6510223439)) (node (lf 110016824881924623630434348) (lf 1071977666989375580) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 88521357615247) (lf 3211601) (lf 88521357615247) (lf 88521357615247)) (node (lf 16711622837) (lf 9297942731852075089960) (lf 16711622837) (lf 16711622837)) (node (lf 12691792315561036808216) (lf 9372063005305799114848) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 8657969233) (lf 999877188910710798) (lf 8657969233) (lf 8657969233)))) (node (node (node (lf 1335443) (lf 70926889492573) (lf 6936714450018637217824) (lf 1335443)) (node (lf 1026915284316102818) (lf 8486276976612030644248) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12819325087) (lf 9298113870836938735660) (lf 12819325087) (lf 12819325087)) (node (lf 6510338141) (lf 1153018270221000752) (lf 6510338141) (lf 6510338141))) (node (node (lf 29139004497941) (lf 70926621089857) (lf 9445579739234849751088) (lf 29139004497941)) (node (lf 130304812884133) (lf 7822194192156302082076) (lf 130304812884133) (lf 130304812884133)) (node (lf 598087) (lf 9150666023434607001652) (lf 598087) (lf 598087)) (node (lf 8121016421) (lf 1153006176398475290) (lf 8121016421) (lf 8121016421))) (node (node (lf 1286173) (lf 3211553) (lf 1153051255569743952) (lf 1286173)) (node (lf 1532083) (lf 9150666010240467468316) (lf 1532083) (lf 1532083)) (node (lf 6241820755) (lf 8855473093253559795784) (lf 6241820755) (lf 6241820755)) (node (lf 8855504637150434525356) (lf 8707529813608332689422) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 8191075032088930599054) (lf 3342685) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 138001394393243) (lf 8855301938875533361192) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967070875) (lf 9372081032898448162936) (lf 14967070875) (lf 14967070875)) (node (lf 2056437) (lf 7305631310497920057364) (lf 2056437) (lf 2056437)))) (node (node (node (lf 11342651527) (lf 141304224653533) (lf 846764696245076000) (lf 11342651527)) (node (lf 15503515783) (lf 9150485864056349065240) (lf 15503515783) (lf 15503515783)) (node (lf 106115691421857) (lf 9372026947921477763116) (lf 106115691421857) (lf 106115691421857)) (node (lf 8657838161) (lf 1062958375723958342) (lf 8657838161) (lf 8657838161))) (node (node (lf 117110136316053) (lf 141304224686305) (lf 8707863098672456384560) (lf 117110136316053)) (node (lf 97318524477583) (lf 9150395794262824747036) (lf 97318524477583) (lf 97318524477583)) (node (lf 1794255) (lf 8412724206189379584058) (lf 1794255) (lf 1794255)) (node (lf 8121098281) (lf 999889286625738788) (lf 8121098281) (lf 8121098281))) (node (node (lf 103914386186389) (lf 3391797) (lf 103914386186389) (lf 103914386186389)) (node (lf 6936804533563976614036) (lf 7084387480700872769566) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6376054855) (lf 8855464092651374805076) (lf 6376054855) (lf 6376054855)) (node (lf 132507192090799) (lf 7305631307199385174030) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6510092321) (lf 3244397) (lf 6510092321) (lf 6510092321)) (node (lf 35738221977629) (lf 8486511172588747358248) (lf 35738221977629) (lf 35738221977629)) (node (lf 105181121531399715324264476) (lf 108861046964275) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 8389599349) (lf 8707709960891962720276) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 112161730035853) (lf 69826438225983) (lf 8707854082677108604960) (lf 112161730035853)) (node (lf 15772016813) (lf 8855464059666025971736) (lf 15772016813) (lf 15772016813)) (node (lf 9445602264933595545760) (lf 9298194936729743179822) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15369789603) (lf 738668413609869326) (lf 15369789603) (lf 15369789603))) (node (node (lf 14429708439) (lf 3318163) (lf 1153024867290447932) (lf 14429708439)) (node (lf 3288719405) (lf 8265042150715703230492) (lf 3288719405) (lf 3288719405)) (node (lf 6376005711) (lf 9298113881832055013440) (lf 6376005711) (lf 6376005711)) (node (lf 1941739) (lf 1062952875548573756) (lf 1941739) (lf 1941739))) (node (node (lf 8117288054694580748428) (lf 3506497) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1466519) (lf 9298239963929923944478) (lf 1466519) (lf 1466519)) (node (lf 6510272585) (lf 8855473100950141190230) (lf 6510272585) (lf 6510272585)) (node (lf 7584211053) (lf 8781442890692871716878) (lf 7584211053) (lf 7584211053))) (node (node (lf 1008911880453079192) (lf 3375485) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 103916399665325) (lf 9150368781461153497132) (lf 103916399665325) (lf 103916399665325)) (node (lf 9298167940976811278492) (lf 130851279921262) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1040503) (lf 6493974574551758274586) (lf 1040503) (lf 1040503))))) (node (node (node (node (lf 548869) (lf 16980599019) (lf 9445579727140221845530) (lf 548869)) (node (lf 88255274414894044227608580) (lf 6641530511643681980440) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4362592287) (lf 8855301941074556616748) (lf 4362592287) (lf 4362592287)) (node (lf 123710025097375) (lf 1071946878650048548) (lf 123710025097375) (lf 123710025097375))) (node (node (lf 1204243) (lf 70927023808625) (lf 1071946878650286116) (lf 1204243)) (node (lf 11611185293) (lf 7895963154052764991516) (lf 11611185293) (lf 11611185293)) (node (lf 127007486189767) (lf 8855401024664405458996) (lf 127007486189767) (lf 127007486189767)) (node (lf 6913024071) (lf 1071938084570775572) (lf 6913024071) (lf 6913024071))) (node (node (lf 85232590957988797898440714) (lf 3326231) (lf 8707863110767084290118) (lf 85232590957988797898440714)) (node (lf 132504104607917) (lf 8486511165991677591580) (lf 132504104607917) (lf 132504104607917)) (node (lf 7583965257) (lf 9372081002112122585152) (lf 7583965257) (lf 7583965257)) (node (lf 139104396091627) (lf 1153043559793819742) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 122606352326807) (lf 3342673) (lf 122606352326807) (lf 122606352326807)) (node (lf 12416524441) (lf 8855247895680004816936) (lf 12416524441) (lf 12416524441)) (node (lf 1794139) (lf 9298194966416557129828) (lf 1794139) (lf 1794139)) (node (lf 141303419363565) (lf 8191345238716696985614) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 4764852231) (lf 68727329366077) (lf 8191093047033168429088) (lf 4764852231)) (node (lf 1368103) (lf 8264952076524132401176) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 8486511174787770613804) (lf 17114325151) (lf 17114325151)) (node (lf 6510338129) (lf 103366106153020) (lf 6510338129) (lf 6510338129))) (node (node (lf 83418980732527781374738436) (lf 116061638510497148122693696) (lf 8707755012281399296048) (lf 83418980732527781374738436)) (node (lf 1433647) (lf 9297933718055750565916) (lf 1433647) (lf 1433647)) (node (lf 630851) (lf 8265006138411358617658) (lf 630851) (lf 630851)) (node (lf 7584145481) (lf 891800696545394720) (lf 7584145481) (lf 7584145481))) (node (node (lf 33537051025429) (lf 3195173) (lf 9445732885811436437596) (lf 33537051025429)) (node (lf 31339638464533) (lf 9372062967922403770396) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241820693) (lf 9372026963314640552008) (lf 6241820693) (lf 6241820693)) (node (lf 1957999) (lf 6493947546356924235790) (lf 1957999) (lf 1957999))) (node (node (lf 8191210140077751713934) (lf 3277151) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548349) (lf 8855337967672552390696) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 135799216635918) (lf 1810525) (lf 1810525)) (node (lf 2056439) (lf 8781370836397368541204) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11275534470) (lf 139104664527037) (lf 9445579730438756728864) (lf 11275534470)) (node (lf 31339370061861) (lf 8486457120597125791768) (lf 31339370061861) (lf 31339370061861)) (node (lf 141300197744801) (lf 8855301942174068244526) (lf 141300197744801) (lf 141300197744801)) (node (lf 106390194929471084095471648) (lf 135804584968272) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 954862087519248530) (lf 141303956250817) (lf 9445795912016963928112) (lf 954862087519248530)) (node (lf 131403519221903) (lf 7822257242551085383708) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679437) (lf 8855464078357723643962) (lf 1679437) (lf 1679437)) (node (lf 13282160192310947151912) (lf 846773496364630064) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 121508719730843) (lf 3522871) (lf 121508719730843) (lf 121508719730843)) (node (lf 9002857884217955877012) (lf 9150485867354883948574) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976631495) (lf 9298194957620464107604) (lf 122609976631495) (lf 122609976631495)) (node (lf 140203907735727) (lf 8707583856803861233678) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 123705863954589) (lf 3162479) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723839311901) (lf 8486529186987256873000) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053766869) (lf 9395896371) (lf 139103053766869) (lf 139103053766869)) (node (lf 7852433461) (lf 8191246162823429537812) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 5301985295) (lf 115457101795695841518534718) (lf 8781713116566119088160) (lf 5301985295)) (node (lf 102266259734690) (lf 9298239960631389061144) (lf 102266259734690) (lf 102266259734690)) (node (lf 581699) (lf 7084387492795500675124) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 78074721468430) (lf 1876069) (lf 1876069))) (node (node (lf 18143619768341) (lf 3383707) (lf 9445723861019995635772) (lf 18143619768341)) (node (lf 7583703087) (lf 9150485866255372320796) (lf 7583703087) (lf 7583703087)) (node (lf 7449731143) (lf 9150548936441364922432) (lf 7449731143) (lf 7449731143)) (node (lf 1925347) (lf 990900779068653638) (lf 1925347) (lf 1925347))) (node (node (lf 8117414157133615890572) (lf 3211591) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1368215) (lf 8264916056523206393896) (lf 1368215) (lf 1368215)) (node (lf 5839069209) (lf 9298239994716249522262) (lf 5839069209) (lf 5839069209)) (node (lf 8657969263) (lf 8117414147233648443406) (lf 8657969263) (lf 8657969263))) (node (node (lf 11208532131) (lf 3383707) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021021) (lf 7379508371979579588652) (lf 139100906021021) (lf 139100906021021)) (node (lf 69825498701915) (lf 806241099852414990) (lf 69825498701915) (lf 69825498701915)) (node (lf 2023655) (lf 8117288053041151606810) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 548871) (lf 17114816731) (lf 999883785980477466) (lf 548871)) (node (lf 99517413499043) (lf 7895918115857467949080) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341883) (lf 8486403088396713525292) (lf 8523341883) (lf 8523341883)) (node (lf 140202699579551) (lf 96762392371248) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 10403094675) (lf 70927023743041) (lf 8781641061171104284708) (lf 10403094675)) (node (lf 15906218125) (lf 8855193845887406506012) (lf 15906218125) (lf 15906218125)) (node (lf 1035945575865450695) (lf 8855446060660679245876) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 131407143526599) (lf 792718206208180250) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 102814874558611) (lf 3195163) (lf 999920069864292432) (lf 102814874558611)) (node (lf 1080969475564880044) (lf 9371954881531346681884) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 102157552558725185994768402) (lf 8855401035659521736776) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104396091621) (lf 5682263785514463297550) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 87421577519247) (lf 3211609) (lf 87421577519247) (lf 87421577519247)) (node (lf 1531963) (lf 8486340035802906968104) (lf 1531963) (lf 1531963)) (node (lf 8255168603) (lf 9298276031209849946212) (lf 8255168603) (lf 8255168603)) (node (lf 140753663541484) (lf 8707863079980758712334) (lf 140753663541484) (lf 140753663541484)))) (node (node (node (lf 1237127) (lf 141304224768237) (lf 7305703374689027883040) (lf 1237127)) (node (lf 11342766243) (lf 8265006119719660945432) (lf 11342766243) (lf 11342766243)) (node (lf 70922862567473) (lf 8486529189186280128556) (lf 70922862567473) (lf 70922862567473)) (node (lf 53332689952801) (lf 1062952878165819452) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 83418980840616371656237060) (lf 141304358969569) (lf 999895880608383024) (lf 83418980840616371656237060)) (node (lf 61026049777679) (lf 8412499009715336232988) (lf 61026049777679) (lf 61026049777679)) (node (lf 876623) (lf 9298059835337991585850) (lf 876623) (lf 876623)) (node (lf 6912811049) (lf 1062937482385784864) (lf 6912811049) (lf 6912811049))) (node (node (lf 51129505521685) (lf 3326245) (lf 51129505521685) (lf 51129505521685)) (node (lf 93091568025198314593337364) (lf 8264898036627138740254) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916693) (lf 8855401042256591503444) (lf 14295916693) (lf 14295916693)) (node (lf 69826572574767) (lf 8117261024846317568014) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 35736342749209) (lf 3539297) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723839311931) (lf 8486457129393218813992) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057741) (lf 98417297686564) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056419) (lf 792714903646765076) (lf 2056419) (lf 2056419)))) (node (node (node (lf 13423149208) (lf 9445872513900345131196) (lf 8707755003485306273824) (lf 13423149208)) (node (lf 11342766245) (lf 8265105198911463276568) (lf 11342766245) (lf 11342766245)) (node (lf 141300197728433) (lf 9150485876150976970798) (lf 141300197728433) (lf 141300197728433)) (node (lf 141302345474209) (lf 130853897093200) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 84023517438318590189256710) (lf 9482770506747171700928) (lf 8191246184813662093372) (lf 84023517438318590189256710)) (node (lf 16040583343) (lf 9297996768450533867548) (lf 16040583343) (lf 16040583343)) (node (lf 1810637) (lf 9150666026733141884986) (lf 1810637) (lf 1810637)) (node (lf 7449976939) (lf 999895883695505456) (lf 7449976939) (lf 7449976939))) (node (node (lf 103914654638221) (lf 3506491) (lf 103914654638221) (lf 103914654638221)) (node (lf 93696104730989123072213014) (lf 8855401012569777553438) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1108007568553951430) (lf 9298276022413756923988) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140203773452463) (lf 8117306060842591354894) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 106113677893785) (lf 3359091) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570745373) (lf 9371972902526925963304) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103322218709) (lf 135804451127388) (lf 139103322218709) (lf 139103322218709)) (node (lf 16712114357) (lf 1062930883168305172) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 95668115988614) (lf 140204578824415) (lf 8191147092427720228900) (lf 95668115988614)) (node (lf 128655344124066) (lf 6198817663272125448220) (lf 128655344124066) (lf 128655344124066)) (node (lf 15369674953) (lf 7896071253637961613364) (lf 15369674953) (lf 15369674953)) (node (lf 7315693605) (lf 1071934786035892238) (lf 7315693605) (lf 7315693605))) (node (node (lf 10330428900450345598996) (lf 3326223) (lf 8781713131959281877052) (lf 10330428900450345598996)) (node (lf 62126769446957) (lf 8412670146501176623132) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731087) (lf 9150593972437638709312) (lf 7449731087) (lf 7449731087)) (node (lf 68727060930667) (lf 1153030365654286406) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 52229017165847) (lf 3342663) (lf 52229017165847) (lf 52229017165847)) (node (lf 1515577) (lf 9150359772062875484200) (lf 1515577) (lf 1515577)) (node (lf 6510256153) (lf 9298185957018279116896) (lf 6510256153) (lf 6510256153)) (node (lf 70926084202545) (lf 9445579720543152078862) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 15235080355) (lf 3178881) (lf 15235080355) (lf 15235080355)) (node (lf 106115557073053) (lf 8412526040109193527340) (lf 106115557073053) (lf 106115557073053)) (node (lf 69825364451415) (lf 1062947927880466446) (lf 69825364451415) (lf 69825364451415)) (node (lf 991289) (lf 6936768489915630878746) (lf 991289) (lf 991289))))) (node (node (node (node (lf 548899) (lf 2072701) (lf 8707863086577828479002) (lf 548899)) (node (lf 125905692598437) (lf 8855193843688383250456) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575599) (lf 8265096202707324796972) (lf 12953575599) (lf 12953575599)) (node (lf 9371954918371161129118) (lf 1062947930162167856) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 14161240211) (lf 70926889590849) (lf 8117414165925346115632) (lf 14161240211)) (node (lf 103915728511117) (lf 6641602571436743295004) (lf 103915728511117) (lf 103915728511117)) (node (lf 1035945575865442438) (lf 9298185932829023305780) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1108012517094375590) (lf 990876589812842522) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 981871590655615122) (lf 3326235) (lf 1062971565098647632) (lf 981871590655615122)) (node (lf 483379) (lf 9298185919634883772444) (lf 483379) (lf 483379)) (node (lf 14698602707) (lf 9150593976835685220424) (lf 14698602707) (lf 14698602707)) (node (lf 139104127590605) (lf 7305577264003856629774) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 122608365592731) (lf 3195229) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819341499) (lf 7822284270745919422504) (lf 12819341499) (lf 12819341499)) (node (lf 16846135515) (lf 9298276032309361573990) (lf 16846135515) (lf 16846135515)) (node (lf 140753663541424) (lf 5903651739295679725588) (lf 140753663541424) (lf 140753663541424)))) (node (node (node (lf 11208351879) (lf 139105067180221) (lf 8707655924293503942688) (lf 11208351879)) (node (lf 11745419427) (lf 9298023787849274884120) (lf 11745419427) (lf 11745419427)) (node (lf 96718788228421268288176160) (lf 9150620983040286703660) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 6510321697) (lf 108863664291910) (lf 6510321697) (lf 6510321697))) (node (node (lf 117108525670547) (lf 141304358772929) (lf 8191345257408394657840) (lf 117108525670547)) (node (lf 11879702695) (lf 7084360458003596869660) (lf 11879702695) (lf 11879702695)) (node (lf 99740291233317385855844362) (lf 9150539925943575281722) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 8121000009) (lf 846766899294863396) (lf 8121000009) (lf 8121000009))) (node (node (lf 88521223397517) (lf 3440943) (lf 88521223397517) (lf 88521223397517)) (node (lf 103915996881045) (lf 9150359766565317345310) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443416725) (lf 8486511196778003169364) (lf 16443416725) (lf 16443416725)) (node (lf 110620845065368920025317422) (lf 9445426598155821203470) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 4362346525) (lf 3228009) (lf 4362346525) (lf 4362346525)) (node (lf 33539064438813) (lf 9371900844932887904296) (lf 33539064438813) (lf 33539064438813)) (node (lf 105180088500219139439820828) (lf 96766419460144) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1859763) (lf 8781442893991406600212) (lf 1859763) (lf 1859763)))) (node (node (node (lf 11544002701) (lf 9445872510601273245884) (lf 999887084515360800) (lf 11544002701)) (node (lf 12416589993) (lf 9371909843336049639448) (lf 12416589993) (lf 12416589993)) (node (lf 141300197695649) (lf 8265105211006091182126) (lf 141300197695649) (lf 141300197695649)) (node (lf 140752589652128) (lf 1071986461069115443) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 14429659287) (lf 9482761497348356702400) (lf 990895278289190972) (lf 14429659287)) (node (lf 8781505959783715618958) (lf 8486367050803601473564) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832738445) (lf 8265096213702441074752) (lf 14832738445) (lf 14832738445)) (node (lf 8255299691) (lf 891816089708183612) (lf 8255299691) (lf 8255299691))) (node (node (lf 121506572181645) (lf 3326269) (lf 121506572181645) (lf 121506572181645)) (node (lf 1515671) (lf 9150593953745941037086) (lf 1515671) (lf 1515671)) (node (lf 9076798001593970114710) (lf 8855446079352376918102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372026984762365821102) (lf 792711605111881742) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 864779649745649816) (lf 3252619) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 95509714830349899516968988) (lf 9371981909726180720680) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 139103053717661) (lf 129754385711212) (lf 139103053717661) (lf 139103053717661)) (node (lf 16443547861) (lf 8781641052375011262484) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 927837191354310790) (lf 9445881521099733975230) (lf 8117414159328276348964) (lf 927837191354310790)) (node (lf 59927477755949) (lf 9150296715071022415900) (lf 59927477755949) (lf 59927477755949)) (node (lf 15302557900) (lf 8265042163909842763828) (lf 15302557900) (lf 15302557900)) (node (lf 15369789605) (lf 738671712144752660) (lf 15369789605) (lf 15369789605))) (node (node (lf 12416393365) (lf 3490065) (lf 999907975236288582) (lf 12416393365)) (node (lf 7583834161) (lf 9371900838335818137628) (lf 7583834161) (lf 7583834161)) (node (lf 16040845519) (lf 8855473088855513284672) (lf 16040845519) (lf 16040845519)) (node (lf 68726792429613) (lf 130851279847504) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 52228882915343) (lf 3260747) (lf 52228882915343) (lf 52228882915343)) (node (lf 8120639529) (lf 8264925063722461151272) (lf 8120639529) (lf 8120639529)) (node (lf 6510157849) (lf 9150666047623862812768) (lf 6510157849) (lf 6510157849)) (node (lf 7584194609) (lf 8707754993589701623822) (lf 7584194609) (lf 7584194609))) (node (node (lf 29140078370853) (lf 1008911876090257472) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100905971869) (lf 9297969755648862617644) (lf 139100905971869) (lf 139100905971869)) (node (lf 105785658228184424664121374) (lf 1071938082557026324) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 136905708437688) (lf 8191147086930162090010) (lf 136905708437688) (lf 136905708437688)))))) (node (node (node (node (node (lf 90117) (lf 8523833435) (lf 8117414153830718210074) (lf 90117)) (node (lf 88255274378863047984037892) (lf 1080981565829988419) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298023808193998979228) (lf 9297996777246626889772) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140202833862871) (lf 1071944679626792992) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 149536802865166) (lf 70927023841393) (lf 990882084149657636) (lf 149536802865166)) (node (lf 11879686285) (lf 6862945485923151052828) (lf 11879686285) (lf 11879686285)) (node (lf 98530627489893313900199942) (lf 9298113875234985246772) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099008066820260004) (lf 990873291277959188) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 85231410240267290920763402) (lf 3277077) (lf 8707854103567829532742) (lf 85231410240267290920763402)) (node (lf 132504104607919) (lf 9298122869240100470812) (lf 132504104607919) (lf 132504104607919)) (node (lf 7583965263) (lf 9372026958916594040896) (lf 7583965263) (lf 7583965263)) (node (lf 110016824868412175078228012) (lf 1153042460282191964) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 105014166282395) (lf 3244369) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953526441) (lf 9371729708147047514152) (lf 12953526441) (lf 12953526441)) (node (lf 12691900401952093700120) (lf 9372081019704308629600) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 8657969201) (lf 1062927584633421838) (lf 8657969201) (lf 8657969201)))) (node (node (node (lf 10872832134) (lf 70926889492541) (lf 7305649331493499338784) (lf 10872832134)) (node (lf 1026919682362613922) (lf 8855211858086892765208) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 17114325179) (lf 8486466138791496826924) (lf 17114325179) (lf 17114325179)) (node (lf 53332690051153) (lf 1153057306105086000) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 46731190542357) (lf 70926620958785) (lf 891809488611885104) (lf 46731190542357)) (node (lf 130303739076749) (lf 8264916049926136627228) (lf 130303739076749) (lf 130303739076749)) (node (lf 663625) (lf 9298239976024551850036) (lf 663625) (lf 663625)) (node (lf 6913040457) (lf 738678309214519328) (lf 6913040457) (lf 6913040457))) (node (node (lf 18143888236565) (lf 3244321) (lf 1153052355081388112) (lf 18143888236565)) (node (lf 1466531) (lf 9298239962830412316700) (lf 1466531) (lf 1466531)) (node (lf 5704933397) (lf 9150620998433449492552) (lf 5704933397) (lf 5704933397)) (node (lf 9298240007368015970476) (lf 8781316789903305113614) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 8191210140627843104918) (lf 3162463) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325083) (lf 9150449844055423057960) (lf 12819325083) (lf 12819325083)) (node (lf 14698569883) (lf 78074721230862) (lf 14698569883) (lf 14698569883)) (node (lf 2007267) (lf 720657309608706068) (lf 2007267) (lf 2007267)))) (node (node (node (lf 13490135175) (lf 141304224653501) (lf 8191201133424225517600) (lf 13490135175)) (node (lf 8486285992611741450374) (lf 7896161310237346398232) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197744829) (lf 9298276000423524368428) (lf 141300197744829) (lf 141300197744829)) (node (lf 6510223393) (lf 1112518863621029958) (lf 6510223393) (lf 6510223393))) (node (node (lf 810733705035423890) (lf 141304224686273) (lf 8781650074967428808752) (lf 810733705035423890)) (node (lf 131403519221927) (lf 9297969746852769595420) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925327) (lf 9150593969139103825978) (lf 1925327) (lf 1925327)) (node (lf 7583899689) (lf 1062939681409040420) (lf 7583899689) (lf 7583899689))) (node (node (lf 121506572230805) (lf 3506485) (lf 121506572230805) (lf 121506572230805)) (node (lf 9002857885867424759972) (lf 8264979101420431556638) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839052823) (lf 9298185950421209350228) (lf 5839052823) (lf 5839052823)) (node (lf 140203907735783) (lf 720654011073822734) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 87046201075363972919820312) (lf 3260781) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 68723839311925) (lf 8855446054063609479208) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709890978005) (lf 108863664783430) (lf 123709890978005) (lf 123709890978005)) (node (lf 8121131093) (lf 8781496937186935144468) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1171471) (lf 115457138711704186634747998) (lf 8781641058972081029152) (lf 1171471)) (node (lf 12550774947) (lf 8855473066865280729112) (lf 12550774947) (lf 12550774947)) (node (lf 9445602264933595480224) (lf 9150666020136072118318) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15772475619) (lf 792711609138413582) (lf 15772475619) (lf 15772475619))) (node (node (lf 14429642887) (lf 3326211) (lf 8191345264005464424508) (lf 14429642887)) (node (lf 62125695688749) (lf 8412616103305648078876) (lf 62125695688749) (lf 62125695688749)) (node (lf 7449747535) (lf 8265105220901695832128) (lf 7449747535) (lf 7449747535)) (node (lf 16040943843) (lf 1071960074803331132) (lf 16040943843) (lf 16040943843))) (node (node (lf 8117414157133615939732) (lf 3522881) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564839) (lf 9372062969021915398174) (lf 1564839) (lf 1564839)) (node (lf 8120967255) (lf 9150621006130030886998) (lf 8120967255) (lf 8120967255)) (node (lf 70926084202605) (lf 9445525677347623534606) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1008911880453062808) (lf 3416479) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 103916399665309) (lf 9297942734051098345516) (lf 103916399665309) (lf 103916399665309)) (node (lf 9298154428528259072156) (lf 135805659086958) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 974935) (lf 6936696432321592819738) (lf 974935) (lf 974935))))) (node (node (node (node (lf 90119) (lf 16980599003) (lf 891797393983979546) (lf 90119)) (node (lf 95119098552483) (lf 7822122132363240767512) (lf 95119098552483) (lf 95119098552483)) (node (lf 8523358271) (lf 9150449846254446313516) (lf 8523358271) (lf 8523358271)) (node (lf 140202833862815) (lf 846775148047990832) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1543675923) (lf 70927023808609) (lf 1153011673150914596) (lf 1543675923)) (node (lf 15906218149) (lf 8264898035527627112476) (lf 15906218149) (lf 15906218149)) (node (lf 127008023060679) (lf 9150548929844295155764) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927751) (lf 1153002877863591956) (lf 7449927751) (lf 7449927751))) (node (node (lf 85232590957989897410068490) (lf 3375385) (lf 8781650087062056714310) (lf 85232590957989897410068490)) (node (lf 132504104607913) (lf 8855446047466539712540) (lf 132504104607913) (lf 132504104607913)) (node (lf 7584096337) (lf 8855392028460266979400) (lf 7584096337) (lf 7584096337)) (node (lf 139104127639781) (lf 1071986463082397804) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 105014166282383) (lf 3162451) (lf 105014166282383) (lf 105014166282383)) (node (lf 16711622825) (lf 7822257249148155150376) (lf 16711622825) (lf 16711622825)) (node (lf 6376104027) (lf 9371981942711529554020) (lf 6376104027) (lf 6376104027)) (node (lf 132507192107185) (lf 8707854072781503954958) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 4764917767) (lf 68726792364093) (lf 8707601881097975398432) (lf 4764917767)) (node (lf 3154452519) (lf 8486313005409049673752) (lf 3154452519) (lf 3154452519)) (node (lf 9371810785588751483038) (lf 8855446056262632734764) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 8657838175) (lf 103362079621180) (lf 8657838175) (lf 8657838175))) (node (node (lf 83418980840616371656237074) (lf 116061638510494949099438144) (lf 8781541988576371720240) (lf 83418980840616371656237074)) (node (lf 26941189316623) (lf 7379481341585722294300) (lf 26941189316623) (lf 26941189316623)) (node (lf 745549) (lf 8855301948771138011194) (lf 745549) (lf 745549)) (node (lf 7584145449) (lf 87970326118432) (lf 7584145449) (lf 7584145449))) (node (node (lf 51129237069845) (lf 3227941) (lf 8781713150650979549278) (lf 51129237069845)) (node (lf 64325255864357) (lf 9372080982320913285148) (lf 64325255864357) (lf 64325255864357)) (node (lf 7852433429) (lf 8265105231896812109908) (lf 7852433429) (lf 7852433429)) (node (lf 62129856929895) (lf 6936669404126758780942) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1318945) (lf 3318163) (lf 1318945) (lf 1318945)) (node (lf 35738222026805) (lf 9150485872852442087464) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057755) (lf 135799619289108) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023651) (lf 738671708118220820) (lf 2023651) (lf 2023651)))) (node (node (node (lf 13423018118) (lf 139104664395965) (lf 891800692518862880) (lf 13423018118)) (node (lf 3288670245) (lf 8855392002071987912728) (lf 3288670245) (lf 3288670245)) (node (lf 106115557171361) (lf 9298023799943902789678) (lf 106115557171361) (lf 106115557171361)) (node (lf 141302345490653) (lf 129754385449040) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 954862087519273109) (lf 141303956119745) (lf 9445804919216218685488) (lf 954862087519273109)) (node (lf 11745419407) (lf 8264979100320919928860) (lf 11745419407) (lf 11745419407)) (node (lf 6241787981) (lf 9150611983537613340730) (lf 6241787981) (lf 6241787981)) (node (lf 13282196226605658472488) (lf 891809492638416944) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 88521223348365) (lf 3359035) (lf 88521223348365) (lf 88521223348365)) (node (lf 516153) (lf 8265096195010743402526) (lf 516153) (lf 516153)) (node (lf 122609976631447) (lf 9150666041026793046100) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507191861423) (lf 8781370833098833657870) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 106113677910169) (lf 3211631) (lf 106113677910169) (lf 106113677910169)) (node (lf 33538661785629) (lf 8855464068462118993960) (lf 33538661785629) (lf 33538661785629)) (node (lf 121510733455517) (lf 12013633616) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980582645) (lf 8707754996888236507156) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 81605370723245044522893318) (lf 141304358887647) (lf 7305703376888051138596) (lf 81605370723245044522893318)) (node (lf 128654538801314) (lf 9298275989428408090648) (lf 128654538801314) (lf 128654538801314)) (node (lf 680003) (lf 8264979113515059462196) (lf 680003) (lf 680003)) (node (lf 7315693667) (lf 990869992743075854) (lf 7315693667) (lf 7315693667))) (node (node (lf 1677910037) (lf 3162383) (lf 8707863105269526151228) (lf 1677910037)) (node (lf 3288703017) (lf 9298059818845317169180) (lf 3288703017) (lf 3288703017)) (node (lf 5302181903) (lf 9298122889031309770816) (lf 5302181903) (lf 5302181903)) (node (lf 2056427) (lf 999907978323411014) (lf 2056427) (lf 2056427))) (node (node (lf 1302559) (lf 3227975) (lf 1302559) (lf 1302559)) (node (lf 2023591) (lf 8412490009113151242280) (lf 2023591) (lf 2023591)) (node (lf 8120885273) (lf 9372081014206750490710) (lf 8120885273) (lf 8120885273)) (node (lf 7584211025) (lf 8191201123528620867598) (lf 7584211025) (lf 7584211025))) (node (node (lf 1351843) (lf 3408255) (lf 1351843) (lf 1351843)) (node (lf 106115557138605) (lf 7822230229749414133804) (lf 106115557138605) (lf 106115557138605)) (node (lf 69825498701911) (lf 1112497969141694478) (lf 69825498701911) (lf 69825498701911)) (node (lf 2023639) (lf 8707583863400931000346) (lf 2023639) (lf 2023639))))) (node (node (node (node (lf 155659) (lf 17114816699) (lf 1062934181703188506) (lf 155659)) (node (lf 125905692565667) (lf 8264852997332330070040) (lf 125905692565667) (lf 125905692565667)) (node (lf 8523341871) (lf 8855337969871575646252) (lf 8523341871) (lf 8523341871)) (node (lf 9371954918371161194702) (lf 98418102501424) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 14161191059) (lf 70927023611969) (lf 8781650068370359042084) (lf 14161191059)) (node (lf 103915728511141) (lf 9150341751067296202780) (lf 103915728511141) (lf 103915728511141)) (node (lf 963883583378350214) (lf 9150593965840568942644) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 131407143297191) (lf 846761401736724506) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 102815008776339) (lf 3244315) (lf 1062970465587003472) (lf 102815008776339)) (node (lf 1080969475564880040) (lf 8486529180390187106332) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14430150867) (lf 9150548940839411433544) (lf 14430150867) (lf 14430150867)) (node (lf 132507057823917) (lf 5903624714399380570126) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 122606218076311) (lf 3227993) (lf 122606218076311) (lf 122606218076311)) (node (lf 67624059232283) (lf 8855274917277769089064) (lf 67624059232283) (lf 67624059232283)) (node (lf 6376087579) (lf 9372063007504822370404) (lf 6376087579) (lf 6376087579)) (node (lf 1153054011731837104) (lf 9445732842930482954254) (lf 1153054011731837104) (lf 1153054011731837104)))) (node (node (node (lf 1368199) (lf 141304224768221) (lf 792721500716531744) (lf 1368199)) (node (lf 11745435815) (lf 8486367048604578218008) (lf 11745435815) (lf 11745435815)) (node (lf 70922862567457) (lf 8855464070661142249516) (lf 70922862567457) (lf 70922862567457)) (node (lf 70925010329633) (lf 1071960072789655603) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 86321931657363) (lf 141304358969537) (lf 1062946276331094064) (lf 86321931657363)) (node (lf 61027123585039) (lf 8855220867485170778140) (lf 61027123585039) (lf 61027123585039)) (node (lf 647179) (lf 7896161328929044070458) (lf 647179) (lf 647179)) (node (lf 8121098341) (lf 1071944681640542240) (lf 8121098341) (lf 8121098341))) (node (node (lf 51131384602653) (lf 3375401) (lf 51131384602653) (lf 51131384602653)) (node (lf 103916265447589) (lf 8486258965512056012830) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443482325) (lf 9150548947436481200212) (lf 16443482325) (lf 16443482325)) (node (lf 69826438324327) (lf 8191048001141289992206) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 4362346527) (lf 3228003) (lf 4362346527) (lf 4362346527)) (node (lf 33539064504365) (lf 8855392010868080934952) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725987057693) (lf 135800693030948) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056403) (lf 8117360107336654782484) (lf 2056403) (lf 2056403)))) (node (node (node (lf 122891) (lf 9445872513900345000124) (lf 8781541979780278698016) (lf 122891)) (node (lf 11879653543) (lf 8855401009271242670104) (lf 11879653543) (lf 11879653543)) (node (lf 141300197728417) (lf 8855392014166615818286) (lf 141300197728417) (lf 141300197728417)) (node (lf 140752589668572) (lf 140749501890640) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 10268893331) (lf 9482770506747171569856) (lf 8707755018878469062716) (lf 10268893331)) (node (lf 16040452239) (lf 7379562406379015110684) (lf 16040452239) (lf 16040452239)) (node (lf 1941709) (lf 9298239979323086733370) (lf 1941709) (lf 1941709)) (node (lf 7315742819) (lf 1062946278478807088) (lf 7315742819) (lf 7315742819))) (node (node (lf 121506840682637) (lf 3522875) (lf 121506840682637) (lf 121506840682637)) (node (lf 1515699) (lf 8412724190796216795166) (lf 1515699) (lf 1515699)) (node (lf 1108007568553951382) (lf 9372062998708729348180) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372026984762366017742) (lf 8781388847497343172622) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 123705863938201) (lf 3391859) (lf 123705863938201) (lf 123705863938201)) (node (lf 95507501207548606221221916) (lf 8855473075661373751336) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 123709890928797) (lf 122055186694195) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980549861) (lf 1071938082557263892) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 113260302033030) (lf 140203773386943) (lf 9445525689442251440164) (lf 113260302033030)) (node (lf 1417261) (lf 7895918118056491204636) (lf 1417261) (lf 1417261)) (node (lf 14228750536) (lf 8265006135112823734324) (lf 14228750536) (lf 14228750536)) (node (lf 64328745918501) (lf 1152999579328708622) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 10268893333) (lf 3375377) (lf 9445795918614033694780) (lf 10268893333)) (node (lf 7583703085) (lf 8855392004271011168284) (lf 7583703085) (lf 7583703085)) (node (lf 14966972615) (lf 9298167925027583557696) (lf 14966972615) (lf 14966972615)) (node (lf 68726792478821) (lf 120955675050064) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 52229017165839) (lf 3162443) (lf 52229017165839) (lf 52229017165839)) (node (lf 3825639449) (lf 9297933724652820332584) (lf 3825639449) (lf 3825639449)) (node (lf 8120868937) (lf 8855473106447699329120) (lf 8120868937) (lf 8120868937)) (node (lf 62129856716849) (lf 891790796914212878) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1859747) (lf 3211649) (lf 1859747) (lf 1859747)) (node (lf 139101174472877) (lf 8486313016404165951532) (lf 139101174472877) (lf 139101174472877)) (node (lf 69825364418591) (lf 1071934784022142990) (lf 69825364418591) (lf 69825364418591)) (node (lf 140754200477940) (lf 7305703371390492999706) (lf 140754200477940) (lf 140754200477940))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926889607261) (lf 8781650062872800903194) (lf 77978150488493595035746308)) (node (lf 125906229469349) (lf 6641602569237720039448) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575583) (lf 8486457131592242069548) (lf 12953575583) (lf 12953575583)) (node (lf 9371954918370892693662) (lf 1071953475719815216) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 7748434236364146507923) (lf 70926889525345) (lf 8191201142220318539824) (lf 7748434236364146507923)) (node (lf 130304812916909) (lf 6862963500321660567580) (lf 130304812916909) (lf 130304812916909)) (node (lf 1646665) (lf 8855473082258443518004) (lf 1646665) (lf 1646665)) (node (lf 1108016365720617126) (lf 999883789067599898) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 981886983952629915) (lf 3359007) (lf 1071978764487606352) (lf 981886983952629915)) (node (lf 417827) (lf 8855473069064303984668) (lf 417827) (lf 417827)) (node (lf 14430134419) (lf 8486529204579442917448) (lf 14430134419) (lf 14430134419)) (node (lf 139104127590573) (lf 666610815545278478) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 122606218043535) (lf 3244381) (lf 122606218043535) (lf 122606218043535)) (node (lf 105016045559963) (lf 7896071247040891846696) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832853147) (lf 9298276037806919712880) (lf 14832853147) (lf 14832853147)) (node (lf 140753663525040) (lf 6493947549655459119124) (lf 140753663525040) (lf 140753663525040)))) (node (node (node (lf 13355835527) (lf 139105067049149) (lf 8781442900588476366880) (lf 13355835527)) (node (lf 15503515811) (lf 7896107267041817853976) (lf 15503515811) (lf 15503515811)) (node (lf 96718788228421268019740704) (lf 9298194935630231552044) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 70925010313297) (lf 135802974240838) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 117110136283283) (lf 141304224751857) (lf 8707854091473201627184) (lf 117110136283283)) (node (lf 12819243183) (lf 7379508363183486566428) (lf 12819243183) (lf 12819243183)) (node (lf 1695949) (lf 9298113878533520130106) (lf 1695949) (lf 1695949)) (node (lf 8120999977) (lf 891802895568650276) (lf 8120999977) (lf 8120999977))) (node (node (lf 103914654638235) (lf 3178801) (lf 103914654638235) (lf 103914654638235)) (node (lf 134702859460773) (lf 9297942726354516951070) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269653364884) (lf 8855446078252865290324) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 110621361578709332567638062) (lf 6051252710184853962766) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 6509830173) (lf 3309929) (lf 6509830173) (lf 6509830173)) (node (lf 68723570860077) (lf 8265105207707556298792) (lf 68723570860077) (lf 68723570860077)) (node (lf 105181121531399715726983196) (lf 135801498337328) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1728691) (lf 9445525680646158417940) (lf 1728691) (lf 1728691)))) (node (node (node (lf 13691486349) (lf 2089087) (lf 1062937480238071840) (lf 13691486349)) (node (lf 828759099802173604) (lf 8486511163792654336024) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 141300197630113) (lf 8855446057362144362542) (lf 141300197630113) (lf 141300197630113)) (node (lf 106993846205060452603936802) (lf 666610819571810318) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 10671546515) (lf 3162371) (lf 999902477678149692) (lf 10671546515)) (node (lf 1450033) (lf 8855301932278463594524) (lf 1450033) (lf 1450033)) (node (lf 15906480269) (lf 8486457142587358347328) (lf 15906480269) (lf 15906480269)) (node (lf 16040960235) (lf 103363488907324) (lf 16040960235) (lf 16040960235))) (node (node (lf 121508719730837) (lf 3350935) (lf 121508719730837) (lf 121508719730837)) (node (lf 2023609) (lf 9298167906335885885470) (lf 2023609) (lf 2023609)) (node (lf 6510272597) (lf 9150593984532266614870) (lf 6510272597) (lf 6510272597)) (node (lf 9372026984762097385646) (lf 8117360104038119899150) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1008894837821505688) (lf 3449251) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115557187765) (lf 9150666016837537234984) (lf 106115557187765) (lf 106115557187765)) (node (lf 9298167940976811344076) (lf 135805524869228) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16443547829) (lf 8707863083279293595668) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 3288604687) (lf 9445881518900173848766) (lf 9445579732637779984420) (lf 3288604687)) (node (lf 59927477723173) (lf 9297870667660967264284) (lf 59927477723173) (lf 59927477723173)) (node (lf 1630279) (lf 8486403092794760036404) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 792714907673296916) (lf 16443613413) (lf 16443613413))) (node (node (lf 12416458905) (lf 3522833) (lf 1062958370958999622) (lf 12416458905)) (node (lf 91882494649641645491191848) (lf 8265105201110486532124) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14966972559) (lf 9150620994035402981440) (lf 14966972559) (lf 14966972559)) (node (lf 110016824881924623630630988) (lf 140746884644944) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 86441664234464075638292494) (lf 3293515) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12953526453) (lf 8412499016312405999656) (lf 12953526453) (lf 12953526453)) (node (lf 8120967193) (lf 9298240000213807661152) (lf 8120967193) (lf 8120967193)) (node (lf 70926084186193) (lf 8781541969884674048014) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 55528357437477) (lf 1026926274868174912) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100905906333) (lf 7084387488397454164012) (lf 139100905906333) (lf 139100905906333)) (node (lf 105785658228184424395685918) (lf 1071941381091909658) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 140754200477880) (lf 8707655920994969059354) (lf 140754200477880) (lf 140754200477880)))))) (node (node (node (node (node (lf 155653) (lf 8523833403) (lf 8191201130125690634266) (lf 155653)) (node (lf 88255274414891845003001860) (lf 1080987063388209163) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 7822284272944942678060) (lf 1564735) (lf 1564735)) (node (lf 123710025162911) (lf 806241101328810020) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1225023082331373582) (lf 70927023841377) (lf 999889283538616356) (lf 1225023082331373582)) (node (lf 15906250925) (lf 7379454319987958022172) (lf 15906250925) (lf 15906250925)) (node (lf 98531217785703672605851654) (lf 8265105214304626065460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 999880490532716564) (lf 1892455) (lf 1892455))) (node (node (lf 85232590831888008332066826) (lf 3293461) (lf 8781641079862801956934) (lf 85232590831888008332066826)) (node (lf 106114751766697) (lf 9371909845535072895004) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510223437) (lf 9298276011418640646208) (lf 6510223437) (lf 6510223437)) (node (lf 110016824881924623227781164) (lf 1062971567246245982) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 122606352326811) (lf 3260753) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953526425) (lf 8264952085320225423400) (lf 12953526425) (lf 12953526425)) (node (lf 12691900407449786056728) (lf 8855473108646722584676) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 7583965233) (lf 1071934784022380558) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 2483200005) (lf 70926889361469) (lf 738678305187987488) (lf 2483200005)) (node (lf 1026919682631049378) (lf 9150359763266782461976) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12819226783) (lf 8855401020266358947884) (lf 12819226783) (lf 12819226783)) (node (lf 70925010329693) (lf 1112497972228702268) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 46732801155093) (lf 70926084087873) (lf 8117459201921619902512) (lf 46732801155093)) (node (lf 130304812884109) (lf 8855211860285916020764) (lf 130304812884109) (lf 130304812884109)) (node (lf 1646791) (lf 9298276004821570879540) (lf 1646791) (lf 1646791)) (node (lf 6913040425) (lf 792721504743063584) (lf 6913040425) (lf 6913040425))) (node (node (lf 33537319477275) (lf 3326241) (lf 8707863122861712195676) (lf 33537319477275)) (node (lf 1466515) (lf 9372026939125384740892) (lf 1466515) (lf 1466515)) (node (lf 51132995624981) (lf 9150666034429723279432) (lf 51132995624981) (lf 51132995624981)) (node (lf 9298226494919463764140) (lf 9445399576558056931342) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 8191210140627843104910) (lf 3211615) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16845856923) (lf 8412616109902717845544) (lf 16845856923) (lf 16845856923)) (node (lf 16846119067) (lf 98415821291534) (lf 16846119067) (lf 16846119067)) (node (lf 2007251) (lf 8191075026037589147668) (lf 2007251) (lf 2007251)))) (node (node (node (lf 13490266247) (lf 141304224522429) (lf 8707709967489032486944) (lf 13490266247)) (node (lf 1384489) (lf 8265096191712208519192) (lf 1384489) (lf 1384489)) (node (lf 106115691323553) (lf 9372062976718496792620) (lf 106115691323553) (lf 106115691323553)) (node (lf 8657838113) (lf 1071965570347876403) (lf 8657838113) (lf 8657838113))) (node (node (lf 954848893111279762) (lf 141304224555201) (lf 9445732861622180626480) (lf 954848893111279762)) (node (lf 105015240155279) (lf 7084387479601361141788) (lf 105015240155279) (lf 105015240155279)) (node (lf 1925339) (lf 9298167921729048674362) (lf 1925339) (lf 1925339)) (node (lf 8120770601) (lf 1071946880663797796) (lf 8120770601) (lf 8120770601))) (node (node (lf 103914386186381) (lf 3359031) (lf 103914386186381) (lf 103914386186381)) (node (lf 9002857885867424759956) (lf 9298023791147809767454) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232641470535) (lf 8855473099850629562452) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507192058063) (lf 8117288046444081840142) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 88521357631641) (lf 3309933) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738221912093) (lf 9150593959243499175976) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103322218715) (lf 108861047365702) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389566549) (lf 9445579723841686962196) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 3154370575) (lf 115457138711704186634747966) (lf 8707863089876363362336) (lf 3154370575)) (node (lf 12550791331) (lf 9150620972045170425880) (lf 12550791331) (lf 12550791331)) (node (lf 9445602264933327044768) (lf 9298239972726016966702) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504007331) (lf 846754804666957838) (lf 15504007331) (lf 15504007331))) (node (node (lf 7895918115861830975622) (lf 3514795) (lf 8707854098070271393852) (lf 7895918115861830975622)) (node (lf 3288719401) (lf 8486403079600620503068) (lf 3288719401) (lf 3288719401)) (node (lf 5436465167) (lf 8486466149786613104704) (lf 5436465167) (lf 5436465167)) (node (lf 16846282987) (lf 1153024868096147516) (lf 16846282987) (lf 16846282987))) (node (node (lf 8117414157133615939724) (lf 3547567) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564823) (lf 7822194198753371848744) (lf 1564823) (lf 1564823)) (node (lf 6510272537) (lf 9371981935014948159574) (lf 6510272537) (lf 6510272537)) (node (lf 62129856946257) (lf 7305757407988951777294) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1335331) (lf 3539325) (lf 1335331) (lf 1335331)) (node (lf 139100906021045) (lf 6862999537914772619308) (lf 139100906021045) (lf 139100906021045)) (node (lf 9298167940976408625308) (lf 140754065391744) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2040055) (lf 7305631313796454940698) (lf 2040055) (lf 2040055))))) (node (node (node (node (lf 155655) (lf 16980598971) (lf 8191246166121964421146) (lf 155655)) (node (lf 99517145063587) (lf 8855139800492854706200) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228341807) (lf 9298023798844391161900) (lf 4228341807) (lf 4228341807)) (node (lf 140202699612375) (lf 1112492473865175088) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1812111379) (lf 70927023808577) (lf 8191345250811324891172) (lf 1812111379)) (node (lf 12684992653) (lf 8412471988117571960860) (lf 12684992653) (lf 12684992653)) (node (lf 127007083520135) (lf 8412724202890844700724) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449927719) (lf 720660612170121242) (lf 7449927719) (lf 7449927719))) (node (node (lf 87421711769747) (lf 3490073) (lf 8781713137456840015942) (lf 87421711769747)) (node (lf 864788446912544936) (lf 9150593952646429409308) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 101553901350691461298487368) (lf 9371900862525073948744) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 130307900350637) (lf 1153051256375214188) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 122606352326799) (lf 3227987) (lf 122606352326799) (lf 122606352326799)) (node (lf 16711622809) (lf 8264979106917989695528) (lf 16711622809) (lf 16711622809)) (node (lf 8255152219) (lf 9150666049822886068324) (lf 8255152219) (lf 8255152219)) (node (lf 141303419363505) (lf 8781641049076476379150) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 4765048839) (lf 114852675792889672658419772) (lf 8781388857392947822624) (lf 4765048839)) (node (lf 6912548903) (lf 7822284261949826400280) (lf 6912548903) (lf 6912548903)) (node (lf 1581121) (lf 9150593961442522431532) (lf 1581121) (lf 1581121)) (node (lf 6510338081) (lf 135802303152188) (lf 6510338081) (lf 6510338081))) (node (node (lf 83418980840614172431630340) (lf 116061638501487749844697152) (lf 9445624775231123537968) (lf 83418980840614172431630340)) (node (lf 34637904994319) (lf 7822203199355556839452) (lf 34637904994319) (lf 34637904994319)) (node (lf 876621) (lf 9298023806540972556346) (lf 876621) (lf 876621)) (node (lf 8121016393) (lf 990879888347725856) (lf 8121016393) (lf 8121016393))) (node (node (lf 51131384569883) (lf 3260709) (lf 51131384569883) (lf 51131384569883)) (node (lf 33538661720085) (lf 6420223629252828135454) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832804051) (lf 8412679184486756958292) (lf 14832804051) (lf 14832804051)) (node (lf 69826572574827) (lf 7305604285601620901902) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2214846493) (lf 3342687) (lf 2214846493) (lf 2214846493)) (node (lf 35738222026797) (lf 7896161319033439420456) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725987057749) (lf 98417029251104) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023635) (lf 6936768486617095995412) (lf 2023635) (lf 2023635)))) (node (node (node (lf 13423149190) (lf 139104127525053) (lf 8117459193125526880288) (lf 13423149190)) (node (lf 3825541157) (lf 9150539907251877609496) (lf 3825541157) (lf 3825541157)) (node (lf 141300197728441) (lf 8265042160611307880494) (lf 141300197728441) (lf 141300197728441)) (node (lf 123710025212065) (lf 135805524607056) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1237015) (lf 141303419248833) (lf 891816085681651772) (lf 1237015)) (node (lf 16040452263) (lf 8855274910680699322396) (lf 16040452263) (lf 16040452263)) (node (lf 7315529805) (lf 8855473085556978401338) (lf 7315529805) (lf 7315529805)) (node (lf 13282196226605524254760) (lf 96766419140656) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 103914654638229) (lf 3391803) (lf 103914654638229) (lf 103914654638229)) (node (lf 466967) (lf 9150539910550412492830) (lf 466967) (lf 466967)) (node (lf 118211661586583) (lf 9298239993616737894484) (lf 118211661586583) (lf 118211661586583)) (node (lf 131407411994799) (lf 6493992582353198022670) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 123705863954585) (lf 3285391) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570810925) (lf 9150611973642008690728) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103053766813) (lf 9396215888) (lf 139103053766813) (lf 139103053766813)) (node (lf 16712114405) (lf 990873288056635412) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 96217938911367) (lf 141304358887615) (lf 792723699739787300) (lf 96217938911367)) (node (lf 128655344124076) (lf 9372062965723380514840) (lf 128655344124076) (lf 128655344124076)) (node (lf 811075) (lf 8855274923874838855732) (lf 811075) (lf 811075)) (node (lf 59930162520101) (lf 999877191997833230) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 2214797333) (lf 3211535) (lf 8781650081564498575420) (lf 2214797333)) (node (lf 62125695672361) (lf 7896161312436369653788) (lf 62125695672361) (lf 62125695672361)) (node (lf 7449862223) (lf 8486511185782886891584) (lf 7449862223) (lf 7449862223)) (node (lf 1941613) (lf 1062958373106712646) (lf 1941613) (lf 1941613))) (node (node (lf 18144022454287) (lf 3260743) (lf 18144022454287) (lf 18144022454287)) (node (lf 2023575) (lf 8486276985408123666472) (lf 2023575) (lf 2023575)) (node (lf 6510256201) (lf 8486529217773582450784) (lf 6510256201) (lf 6510256201)) (node (lf 7584210993) (lf 8707709957593427836942) (lf 7584210993) (lf 7584210993))) (node (node (lf 15235063971) (lf 3441023) (lf 15235063971) (lf 15235063971)) (node (lf 106115557138589) (lf 7896017206044386557996) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332690001951) (lf 98415820800014) (lf 53332690001951) (lf 53332690001951)) (node (lf 2039929) (lf 8781370839695903424538) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 286739) (lf 16846119099) (lf 1071941381092147226) (lf 286739)) (node (lf 125906229436579) (lf 9150296712871999160344) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523341855) (lf 9150485875051465343020) (lf 8523341855) (lf 8523341855)) (node (lf 8265145767599913156766) (lf 96765009854512) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 10403111059) (lf 70926889590897) (lf 7305757426680649449520) (lf 10403111059)) (node (lf 97318390243469) (lf 9297915703657241051164) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035941177416278150) (lf 9298167918430513791028) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1108016365720846534) (lf 891797398010511386) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 120409073901723) (lf 3277083) (lf 1071977664975962192) (lf 120409073901723)) (node (lf 1080969475564863656) (lf 8855464061865049227292) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14698586323) (lf 8486511190180933402696) (lf 14698586323) (lf 14698586323)) (node (lf 139104396091565) (lf 6493920524759159963662) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 105014032031887) (lf 3277145) (lf 105014032031887) (lf 105014032031887)) (node (lf 11585104751533025091634) (lf 9150422822457658785832) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14967087323) (lf 9150666050922397696102) (lf 14967087323) (lf 14967087323)) (node (lf 132507124990128) (lf 9445795893325266255886) (lf 132507124990128) (lf 132507124990128)))) (node (node (node (lf 1630343) (lf 141304224768189) (lf 8117360113933724549152) (lf 1630343)) (node (lf 11342766215) (lf 8855301930079440338968) (lf 11342766215) (lf 11342766215)) (node (lf 70922862469153) (lf 9150611975841031946284) (lf 70922862469153) (lf 70922862469153)) (node (lf 6510321745) (lf 1153024870713393212) (lf 6510321745) (lf 6510321745))) (node (node (lf 99516071190675) (lf 141304358904033) (lf 1071953475720052784) (lf 99516071190675)) (node (lf 11142112670088899641358) (lf 9150368772665060474908) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 876611) (lf 8265096210403906191418) (lf 876611) (lf 876611)) (node (lf 7584129097) (lf 1153009474933358624) (lf 7584129097) (lf 7584129097))) (node (node (lf 51131384569877) (lf 3391789) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916265447573) (lf 9150341752166807830558) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832803989) (lf 9371909876321398472788) (lf 14832803989) (lf 14832803989)) (node (lf 69826438291503) (lf 8707556835206096961550) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 6509830175) (lf 3178857) (lf 6509830175) (lf 6509830175)) (node (lf 33539064504349) (lf 9150539916047970631720) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718556701) (lf 96766418903088) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056371) (lf 8191147083631627206676) (lf 2056371) (lf 2056371)))) (node (node (node (lf 221195) (lf 9445872513899808129212) (lf 9445624766435030515744) (lf 221195)) (node (lf 11879653541) (lf 9150548914451132366872) (lf 11879653541) (lf 11879653541)) (node (lf 106115288670369) (lf 9150539919346505515054) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709958095008) (lf 140754065293392) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 10671562903) (lf 9482770506746634698944) (lf 8781541995173441486908) (lf 10671562903)) (node (lf 131403384938639) (lf 7822284264148849655836) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679501) (lf 9298276008120105762874) (lf 1679501) (lf 1679501)) (node (lf 8255283307) (lf 1071953477733564464) (lf 8255283307) (lf 8255283307))) (node (node (lf 121508719763613) (lf 3277117) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564857) (lf 8486511167091189219358) (lf 1564857) (lf 1564857)) (node (lf 1108003719927611542) (lf 9372081013107238862932) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9372026984762366017710) (lf 6936768483318561112078) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 123708011454621) (lf 3424627) (lf 123708011454621) (lf 123708011454621)) (node (lf 95509714830349899919622172) (lf 9150620980841263448104) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 139103322218701) (lf 122055186899038) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980549845) (lf 1153002877057892372) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 113261375774854) (lf 9445881521099734106334) (lf 7305757420083579682852) (lf 113261375774854)) (node (lf 33538393350181) (lf 8264852999531353325596) (lf 33538393350181) (lf 33538393350181)) (node (lf 15302492360) (lf 8486367063997741006900) (lf 15302492360) (lf 15302492360)) (node (lf 15906676963) (lf 693635715870965780) (lf 15906676963) (lf 15906676963))) (node (node (lf 10805780631) (lf 3408145) (lf 9445804925813288452156) (lf 10805780631)) (node (lf 4362477609) (lf 9150539909450900865052) (lf 4362477609) (lf 4362477609)) (node (lf 16040714439) (lf 9371954901322555981888) (lf 16040714439) (lf 16040714439)) (node (lf 68727060930661) (lf 122055186694224) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 17044242358287) (lf 3195211) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362543145) (lf 6862972514117985091624) (lf 4362543145) (lf 4362543145)) (node (lf 8120868889) (lf 9150621011627589025888) (lf 8120868889) (lf 8120868889)) (node (lf 8657969261) (lf 8117459183229922230286) (lf 8657969261) (lf 8657969261))) (node (node (lf 1351717) (lf 3309953) (lf 1351717) (lf 1351717)) (node (lf 103915996946589) (lf 8855247897879028072492) (lf 103915996946589) (lf 103915996946589)) (node (lf 105785658228184424664186958) (lf 1112519959374577678) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1153058410315284664) (lf 792718202181648410) (lf 1153058410315284664) (lf 1153058410315284664))))) (node (node (node (node (lf 1204359) (lf 68727732019293) (lf 8781713113267584204826) (lf 1204359)) (node (lf 125906229502117) (lf 7822194189957278826520) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114341567) (lf 8855392013067104190508) (lf 17114341567) (lf 17114341567)) (node (lf 9371950412022486253726) (lf 1153018270220443696) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1220629) (lf 70926889525313) (lf 8707709976285125509168) (lf 1220629)) (node (lf 130304007577741) (lf 7084324429206577840156) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436416071) (lf 9150620987438333214772) (lf 5436416071) (lf 5436416071)) (node (lf 9076870067985174806694) (lf 1062934183850901530) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 981886983818403986) (lf 3490079) (lf 1153043558988234832) (lf 981886983818403986)) (node (lf 417811) (lf 9150620974244193681436) (lf 417811) (lf 417811)) (node (lf 981902380739747986) (lf 8855464086054305038408) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9298240007368016167116) (lf 8117234003248553295886) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 122608365592719) (lf 3277149) (lf 122608365592719) (lf 122608365592719)) (node (lf 12685107355) (lf 8412580081105698816040) (lf 12685107355) (lf 12685107355)) (node (lf 14967070931) (lf 9372063014101892137072) (lf 14967070931) (lf 14967070931)) (node (lf 111830139851395718072385586) (lf 693635711844433940) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 13355901063) (lf 141304224719069) (lf 9445525687243228184608) (lf 13355901063)) (node (lf 11745419399) (lf 8265042148516679974936) (lf 11745419399) (lf 11745419399)) (node (lf 96718788228420168508112928) (lf 9150666019036560490540) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 53332555735073) (lf 990900781685899334) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 99516339658901) (lf 141304224751841) (lf 8781641067768174051376) (lf 99516339658901)) (node (lf 11879702671) (lf 8264952078723155656732) (lf 11879702671) (lf 11879702671)) (node (lf 1794253) (lf 8265105217603160948794) (lf 1794253) (lf 1794253)) (node (lf 6778593321) (lf 90169349373988) (lf 6778593321) (lf 6778593321))) (node (node (lf 121506840682651) (lf 3211569) (lf 121506840682651) (lf 121506840682651)) (node (lf 134702859460757) (lf 7084360459103108497438) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 9150593983432754987092) (lf 1761367) (lf 1761367)) (node (lf 110621361578709332299202606) (lf 6493974567954688507918) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 4362346521) (lf 3178861) (lf 4362346521) (lf 4362346521)) (node (lf 68723570860061) (lf 8855401018067335692328) (lf 68723570860061) (lf 68723570860061)) (node (lf 105181121531399715726917660) (lf 103366106644540) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 9224480056518695862450) (lf 846758099175309332) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 13691617421) (lf 70927023726687) (lf 1071944679627030560) (lf 13691617421)) (node (lf 11745468579) (lf 8855446045267516456984) (lf 11745468579) (lf 11745468579)) (node (lf 7121298999747529801888) (lf 9150611976940543574062) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504023779) (lf 693632417336082446) (lf 15504023779) (lf 15504023779))) (node (node (lf 14429642899) (lf 3195139) (lf 1062952873400860732) (lf 14429642899)) (node (lf 26941189365801) (lf 9150449837458353291292) (lf 26941189365801) (lf 26941189365801)) (node (lf 1695823) (lf 8855392024062220468288) (lf 1695823) (lf 1695823)) (node (lf 15906726115) (lf 990895281510514748) (lf 15906726115) (lf 15906726115))) (node (node (lf 121508719730829) (lf 3375425) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564851) (lf 8855473070163815612446) (lf 1564851) (lf 1564851)) (node (lf 8120885333) (lf 8486529212276024311894) (lf 8120885333) (lf 8120885333)) (node (lf 9372022478413690945710) (lf 8191147080333092323342) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 8265006124671624773784) (lf 3187075) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557187757) (lf 9298239969427482083368) (lf 106115557187757) (lf 106115557187757)) (node (lf 8265136760400524181660) (lf 130851279847475) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16443416757) (lf 8781650059574266019860) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 5436088335) (lf 9408965512754617893054) (lf 891802891542118436) (lf 5436088335)) (node (lf 1351139265865973805) (lf 9371657643955939688476) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 56630687899719) (lf 8855337974269622157364) (lf 56630687899719) (lf 56630687899719)) (node (lf 134706081079461) (lf 846758103201841172) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 828750302635278484) (lf 3178773) (lf 1071965570347958342) (lf 828750302635278484)) (node (lf 106114751783085) (lf 8486466129995403804700) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714383) (lf 9298194946625347829824) (lf 16040714383) (lf 16040714383)) (node (lf 110016824881924623630630956) (lf 999920072951316572) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 86441664369572614550765582) (lf 3342667) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12416622761) (lf 8486285992607378423848) (lf 12416622761) (lf 12416622761)) (node (lf 8120770585) (lf 9372026976508780085344) (lf 8120770585) (lf 8120770585)) (node (lf 70926084186161) (lf 9445624756539425865742) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 55528894308389) (lf 1035933474257133632) (lf 55528894308389) (lf 55528894308389)) (node (lf 7084401006900703232156) (lf 8264979109117012951084) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 140202833862875) (lf 806241101060374560) (lf 140202833862875) (lf 140202833862875)) (node (lf 8523849851) (lf 8781442897289941483546) (lf 8523849851) (lf 8523849851)))))) (node (node (node (node (node (lf 286725) (lf 17114833147) (lf 8707709964190497603610) (lf 286725)) (node (lf 88255274414894044026257412) (lf 1080990361923141643) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592303) (lf 7896071249239915102252) (lf 4362592303) (lf 4362592303)) (node (lf 140202833862863) (lf 98417297195044) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 149538950479904) (lf 70927023841345) (lf 1062939679261327396) (lf 149538950479904)) (node (lf 12684992677) (lf 7822176177757792567324) (lf 12684992677) (lf 12684992677)) (node (lf 98531217821735768159698950) (lf 8486466143189543338036) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927779) (lf 1062930885316018196) (lf 7449927779) (lf 7449927779))) (node (node (lf 85232590957989897477251082) (lf 3326229) (lf 9445723866517553774662) (lf 85232590957989897477251082)) (node (lf 132503030833321) (lf 8412724189696705167388) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510223433) (lf 9372062987713613070400) (lf 6510223433) (lf 6510223433)) (node (lf 132507057873125) (lf 1071978766501003358) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 88521357582479) (lf 3293521) (lf 88521357582479) (lf 88521357582479)) (node (lf 16711688377) (lf 8486313014205142695976) (lf 16711688377) (lf 16711688377)) (node (lf 12691900407449651839000) (lf 9150621013826612281444) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 70926083956785) (lf 1152999578523009038) (lf 70926083956785) (lf 70926083956785)))) (node (node (node (lf 1105927) (lf 68727329366109) (lf 8117306070738196004896) (lf 1105927)) (node (lf 1026919682631073957) (lf 7084360455804573614104) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 17114325167) (lf 9150548925446248644652) (lf 17114325167) (lf 17114325167)) (node (lf 53332690051105) (lf 103359462211635) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 83417800140907063963435012) (lf 116061638510497148659695712) (lf 8191246178216592326704) (lf 83417800140907063963435012)) (node (lf 8707709976289488437388) (lf 9150359765465805717532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 647245) (lf 7896071256936496496698) (lf 647245) (lf 647245)) (node (lf 8121098343) (lf 846764700271607840) (lf 8121098343) (lf 8121098343))) (node (node (lf 51129505521691) (lf 3178789) (lf 8781650099156684619868) (lf 51129505521691)) (node (lf 1482805) (lf 9298275991627431346204) (lf 1482805) (lf 1482805)) (node (lf 7852499029) (lf 9298239987019668127816) (lf 7852499029) (lf 7852499029)) (node (lf 9298240007367613317292) (lf 5903651735997144842254) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 8191210140627843072142) (lf 3244383) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9224227824150620029082) (lf 8486403086197690269736) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 78074721787918) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2007219) (lf 8707583860102396117012) (lf 2007219) (lf 2007219)))) (node (node (node (lf 13490266265) (lf 139104664527069) (lf 8781496943784004911136) (lf 13490266265)) (node (lf 26940786663461) (lf 8412670144302153367576) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197744817) (lf 9150422825756193669166) (lf 141300197744817) (lf 141300197744817)) (node (lf 70925010214945) (lf 122057803939920) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 954862087250813074) (lf 141303956250849) (lf 8781713125362212110384) (lf 954862087250813074)) (node (lf 131404458762415) (lf 7379535384781250838556) (lf 131404458762415) (lf 131404458762415)) (node (lf 128657491869900) (lf 8486529196882861523002) (lf 128657491869900) (lf 128657491869900)) (node (lf 13282196226605658701896) (lf 1153011673956614180) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 121506572230797) (lf 3424567) (lf 121506572230797) (lf 121506572230797)) (node (lf 9002839869819446395028) (lf 8265042151815214858270) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641372183) (lf 9150621005030519259220) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507192058031) (lf 8191075022739054264334) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 106113677910173) (lf 3342701) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723839311917) (lf 9298167911833444024360) (lf 68723839311917) (lf 68723839311917)) (node (lf 123709890977949) (lf 135802974732358) (lf 123709890977949) (lf 123709890977949)) (node (lf 7852564565) (lf 891794095449096212) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 5301854223) (lf 115457138711704186634616894) (lf 8781650066171335786528) (lf 5301854223)) (node (lf 15772016803) (lf 9150666008041444212760) (lf 15772016803) (lf 15772016803)) (node (lf 9445602263833815416992) (lf 9298276001523035996206) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1053968771944571042) (lf 891790800940744718) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 1253401) (lf 3547567) (lf 8781641074365243818044) (lf 1253401)) (node (lf 4362477615) (lf 8855337961075482624028) (lf 4362477615) (lf 4362477615)) (node (lf 6375989319) (lf 8855401031261475225664) (lf 6375989319) (lf 6375989319)) (node (lf 1958123) (lf 108861047046214) (lf 1958123) (lf 1958123))) (node (node (lf 8117414155484147122316) (lf 3162439) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2023615) (lf 7895981175048344272936) (lf 2023615) (lf 2023615)) (node (lf 8120885321) (lf 9150666042126304673878) (lf 8120885321) (lf 8120885321)) (node (lf 62129856946225) (lf 846754800640425998) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2617548835) (lf 3359103) (lf 2617548835) (lf 2617548835)) (node (lf 139100906021037) (lf 7084360466799689891884) (lf 139100906021037) (lf 139100906021037)) (node (lf 1826911) (lf 806232303759261710) (lf 1826911) (lf 1826911)) (node (lf 2089207) (lf 720660608143589402) (lf 2089207) (lf 2089207))))) (node (node (node (node (lf 286727) (lf 17114816747) (lf 990876586591518746) (lf 286727)) (node (lf 125905424130211) (lf 7822131139562495524888) (lf 125905424130211) (lf 125905424130211)) (node (lf 4228341791) (lf 8412616112101741101100) (lf 4228341791) (lf 4228341791)) (node (lf 140202699579599) (lf 1112497971423395888) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 10134659219) (lf 70927023743073) (lf 8707854084876131860516) (lf 10134659219)) (node (lf 15906349229) (lf 8486258964412544385052) (lf 15906349229) (lf 15906349229)) (node (lf 127008023044231) (lf 8486511179185817124916) (lf 127008023044231) (lf 127008023044231)) (node (lf 6912794663) (lf 738675010679635994) (lf 6912794663) (lf 6912794663))) (node (node (lf 102815008792731) (lf 3162395) (lf 9445795924111591833670) (lf 102815008792731)) (node (lf 1080961229026328744) (lf 9298167905236374257692) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6107619411) (lf 8265105225299742343240) (lf 6107619411) (lf 6107619411)) (node (lf 139104127639725) (lf 1153052355886841966) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 122608365609119) (lf 3178841) (lf 122608365609119) (lf 122608365609119)) (node (lf 9150449853405299277976) (lf 8412553059507934543912) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6241869851) (lf 9298240002412830916708) (lf 6241869851) (lf 6241869851)) (node (lf 141303419347121) (lf 9445723835731228196878) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 1171591) (lf 114852675792889672658288700) (lf 6936768493214165762080) (lf 1171591)) (node (lf 6912598055) (lf 7896071238244798824472) (lf 6912598055) (lf 6912598055)) (node (lf 35738221944865) (lf 9298167914032467279916) (lf 35738221944865) (lf 35738221944865)) (node (lf 70925010329681) (lf 999902483382517820) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 83418980840616371454885892) (lf 141304359002305) (lf 990888681219424304) (lf 83418980840616371454885892)) (node (lf 61026184060943) (lf 8264925057125391384604) (lf 61026184060943) (lf 61026184060943)) (node (lf 745551) (lf 7822320309438543102010) (lf 745551) (lf 745551)) (node (lf 8121016361) (lf 999887087602483232) (lf 8121016361) (lf 8121016361))) (node (node (lf 33537319477269) (lf 3309861) (lf 33537319477269) (lf 33537319477269)) (node (lf 64324987297813) (lf 7822176178857304195102) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330785941) (lf 8486466160781729382484) (lf 121510330785941) (lf 121510330785941)) (node (lf 69826572574823) (lf 693632413309550606) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214846489) (lf 3514795) (lf 2214846489) (lf 2214846489)) (node (lf 35738222026781) (lf 8265096200508301541416) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555767837) (lf 135800424595488) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023603) (lf 7305703368091958116372) (lf 2023603) (lf 2023603)))) (node (node (node (lf 109962438312070) (lf 9445872513900345131228) (lf 8191246169420499304480) (lf 109962438312070)) (node (lf 10920724719606218145828) (lf 9298113859841822457880) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115557105825) (lf 8855337970971087274030) (lf 106115557105825) (lf 106115557105825)) (node (lf 141302345490593) (lf 130849266335795) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 2080579607) (lf 9482770506747171700960) (lf 8117459208518689669180) (lf 2080579607)) (node (lf 12819226767) (lf 9150422815860589019164) (lf 12819226767) (lf 12819226767)) (node (lf 7315628109) (lf 9298194943326812946490) (lf 7315628109) (lf 7315628109)) (node (lf 1925227) (lf 990888684440748080) (lf 1925227) (lf 1925227))) (node (node (lf 121506840682645) (lf 3440955) (lf 121506840682645) (lf 121506840682645)) (node (lf 516119) (lf 9298113863140357341214) (lf 516119) (lf 516119)) (node (lf 122609976533143) (lf 9372026969911710318676) (lf 122609976533143) (lf 122609976533143)) (node (lf 140203773485231) (lf 738668409583337486) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 123708011454623) (lf 3309935) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570810909) (lf 9298185926231953539112) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890928845) (lf 16577036368) (lf 123709890928845) (lf 123709890928845)) (node (lf 16712114389) (lf 999880487445594132) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 113811198828687) (lf 141304358756543) (lf 8117360116132747804708) (lf 113811198828687)) (node (lf 128655344107682) (lf 9372080980121890029592) (lf 128655344107682) (lf 128655344107682)) (node (lf 15369609417) (lf 9297996781644673400884) (lf 15369609417) (lf 15369609417)) (node (lf 7852630117) (lf 1062927586781134862) (lf 7852630117) (lf 7852630117))) (node (node (lf 3825410069) (lf 3260687) (lf 9445732868219250393148) (lf 3825410069)) (node (lf 4362477613) (lf 8265096193911231774748) (lf 4362477613) (lf 4362477613)) (node (lf 6375989263) (lf 8855446067257749012544) (lf 6375989263) (lf 6375989263)) (node (lf 62129722712165) (lf 1071965572361470022) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 52229017165851) (lf 3293511) (lf 52229017165851) (lf 52229017165851)) (node (lf 9076653869361316282518) (lf 8855211866882985787432) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8120967253) (lf 8855464099248444571744) (lf 8120967253) (lf 8120967253)) (node (lf 70926084202577) (lf 8781496933888400261134) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1368227) (lf 3539327) (lf 1368227) (lf 1368227)) (node (lf 139101174472885) (lf 8264952087519248678956) (lf 139101174472885) (lf 139101174472885)) (node (lf 69825498701855) (lf 135799216144398) (lf 69825498701855) (lf 69825498701855)) (node (lf 1056889) (lf 738675006653104154) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 548883) (lf 9372081034554964132026) (lf 1153006175592775706) (lf 548883)) (node (lf 99517413531813) (lf 9297870665461944008728) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575611) (lf 7896161321232462676012) (lf 12953575611) (lf 12953575611)) (node (lf 9371954918371161194654) (lf 990890336124108848) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 14161207443) (lf 70926889590881) (lf 846773492338098224) (lf 14161207443)) (node (lf 130304007577765) (lf 9371702679952213475356) (lf 130304007577765) (lf 130304007577765)) (node (lf 1035945575462789254) (lf 8855464075059188760628) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1108016365720846502) (lf 84671791235098) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 837756402579759250) (lf 3293467) (lf 1153042459476590672) (lf 837756402579759250)) (node (lf 434227) (lf 9150611967044938924060) (lf 434227) (lf 434227)) (node (lf 14295916691) (lf 8855446071655795523656) (lf 14295916691) (lf 14295916691)) (node (lf 132507057627309) (lf 6936642382528994508814) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 122606218076303) (lf 3178845) (lf 122606218076303) (lf 122606218076303)) (node (lf 94905178124558541550665754) (lf 9297996775047603634216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853203) (lf 9298240003512342544486) (lf 14832853203) (lf 14832853203)) (node (lf 1153054011731837104) (lf 9445804900524521013262) (lf 1153054011731837104) (lf 1153054011731837104)))) (node (node (node (lf 10134610055) (lf 139105067180253) (lf 8191147090228696973344) (lf 10134610055)) (node (lf 15503532199) (lf 9150449835259330035736) (lf 15503532199) (lf 15503532199)) (node (lf 96718788228421268288241696) (lf 8855473077860397006892) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8657838173) (lf 1153057306910392380) (lf 8657838173) (lf 8657838173))) (node (node (lf 117108257235091) (lf 141304358904001) (lf 1153018270220681264) (lf 117108257235091)) (node (lf 11142328850567662002214) (lf 6862999529118679597084) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 876635) (lf 8855392020763685584954) (lf 876635) (lf 876635)) (node (lf 7584129065) (lf 792723703766319140) (lf 7584129065) (lf 7584129065))) (node (node (lf 88521223397525) (lf 3408175) (lf 88521223397525) (lf 88521223397525)) (node (lf 101716973625493) (lf 7084324430306089467934) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206549) (lf 8412724220483030745172) (lf 134705007206549) (lf 134705007206549)) (node (lf 110621361578709332567834702) (lf 8781343811501069385742) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 2214830105) (lf 3211625) (lf 2214830105) (lf 2214830105)) (node (lf 68723570860085) (lf 9298113868637915480104) (lf 68723570860085) (lf 68723570860085)) (node (lf 105181121531399715726983244) (lf 98418102992944) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1859795) (lf 8707655917696434176020) (lf 1859795) (lf 1859795)))) (node (node (node (lf 112711552966797) (lf 9335178535360133824700) (lf 990879885126402080) (lf 112711552966797)) (node (lf 12416524453) (lf 9298122867041077215256) (lf 12416524453) (lf 12416524453)) (node (lf 141300197695665) (lf 9298113871936450363438) (lf 141300197695665) (lf 141300197695665)) (node (lf 140752589668512) (lf 1071977664975962163) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 10268893319) (lf 9482770504547611443392) (lf 9445624781828193304636) (lf 10268893319)) (node (lf 131404458745999) (lf 7896071240443822080028) (lf 131404458745999) (lf 131404458745999)) (node (lf 15906611405) (lf 7896161332227578953792) (lf 15906611405) (lf 15906611405)) (node (lf 7449960547) (lf 1153018271026380848) (lf 7449960547) (lf 7449960547))) (node (node (lf 103914386137229) (lf 3309885) (lf 103914386137229) (lf 103914386137229)) (node (lf 1515687) (lf 8855446048566051340318) (lf 1515687) (lf 1515687)) (node (lf 1108007568553853078) (lf 8486511197877514797142) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8855513644349823500462) (lf 7305703364793423233038) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 123708011454617) (lf 3539315) (lf 123708011454617) (lf 123708011454617)) (node (lf 95509714816837451367415836) (lf 9298194933431208296488) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 139103322218653) (lf 135804585345118) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980549813) (lf 8707854076080038838292) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 113261375897743) (lf 9445881521099734106302) (lf 846766895268331556) (lf 113261375897743)) (node (lf 59926672416805) (lf 8412426952121298173980) (lf 59926672416805) (lf 59926672416805)) (node (lf 15302557896) (lf 9298023803242437673012) (lf 15302557896) (lf 15302557896)) (node (lf 130307497681061) (lf 720657313635237908) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 10805780629) (lf 3440913) (lf 990900775847329862) (lf 10805780629)) (node (lf 7583703081) (lf 9298113862040845713436) (lf 7583703081) (lf 7583703081)) (node (lf 13893165199) (lf 8855464081656258527296) (lf 13893165199) (lf 13893165199)) (node (lf 68727060930605) (lf 129751768203344) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 34636696870927) (lf 3244363) (lf 34636696870927) (lf 34636696870927)) (node (lf 4362543129) (lf 7822203205952626606120) (lf 4362543129) (lf 4362543129)) (node (lf 8120967241) (lf 9298194964217533874272) (lf 8120967241) (lf 8120967241)) (node (lf 7584194641) (lf 8191246159524894654478) (lf 7584194641) (lf 7584194641))) (node (node (lf 29139809902627) (lf 1080959575597277230) (lf 29139809902627) (lf 29139809902627)) (node (lf 139100905971885) (lf 9150395803058917769260) (lf 139100905971885) (lf 139100905971885)) (node (lf 105784551419033653416149022) (lf 806241100255068180) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1153058410315284664) (lf 8117360110635189665818) (lf 1153058410315284664) (lf 1153058410315284664))))) (node (node (node (node (lf 1335431) (lf 70926889558109) (lf 6493992592248802672672) (lf 1335431)) (node (lf 810742502202319010) (lf 8264916047727113371672) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12819325103) (lf 9150539918246993887276) (lf 12819325103) (lf 12819325103)) (node (lf 1843297) (lf 1153019922709741616) (lf 1843297) (lf 1843297))) (node (node (lf 46730922074131) (lf 70926621089889) (lf 8781496952580097933360) (lf 46730922074131)) (node (lf 103915460010125) (lf 7379472334386467536924) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436416071) (lf 9298194940028278063156) (lf 5436416071) (lf 5436416071)) (node (lf 7584145509) (lf 1071941383105658906) (lf 7584145509) (lf 7584145509))) (node (node (lf 981886983952621714) (lf 3178785) (lf 1071986461069115472) (lf 981886983952621714)) (node (lf 1482931) (lf 9298194926834138529820) (lf 1482931) (lf 1482931)) (node (lf 1744981) (lf 9150611991234194735176) (lf 1744981) (lf 1744981)) (node (lf 9298240007368016167084) (lf 8191020979543525720078) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7010483411371519295630) (lf 3293533) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16845873339) (lf 8486367057400671240232) (lf 16845873339) (lf 16845873339)) (node (lf 16846151899) (lf 9372081028500401651824) (lf 16846151899) (lf 16846151899)) (node (lf 2023669) (lf 6493974571253223391252) (lf 2023669) (lf 2023669)))) (node (node (node (lf 13356032135) (lf 141304224719037) (lf 7305757417884556427296) (lf 13356032135)) (node (lf 15503581351) (lf 8855337958876459368472) (lf 15503581351) (lf 15503581351)) (node (lf 106115691421873) (lf 9298239971626505338924) (lf 106115691421873) (lf 106115691421873)) (node (lf 70925010313249) (lf 1112510067527876678) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 117108525703317) (lf 141304224751809) (lf 9445723854422925869104) (lf 117108525703317)) (node (lf 16040468655) (lf 8855247889082935050268) (lf 16040468655) (lf 16040468655)) (node (lf 1925325) (lf 9150548933142830039098) (lf 1925325) (lf 1925325)) (node (lf 8121098313) (lf 990882087370981412) (lf 8121098313) (lf 8121098313))) (node (node (lf 86322065875085) (lf 3309873) (lf 86322065875085) (lf 86322065875085)) (node (lf 134702322458773) (lf 8264952079822667284510) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839151175) (lf 9298167936022699835476) (lf 5839151175) (lf 5839151175)) (node (lf 132507192090855) (lf 6936696425724523053070) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 6509830169) (lf 3195245) (lf 6509830169) (lf 6509830169)) (node (lf 35738221977645) (lf 9150548923247225389096) (lf 35738221977645) (lf 35738221977645)) (node (lf 105181121517887267174711324) (lf 135802303643708) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2007157) (lf 8191201126827155750932) (lf 2007157) (lf 2007157)))) (node (node (node (lf 112161730035853) (lf 69827243663455) (lf 1153009474127659040) (lf 112161730035853)) (node (lf 12550791341) (lf 9150593950447406153752) (lf 12550791341) (lf 12550791341)) (node (lf 9445602264933595545776) (lf 8855473078959908634670) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15772459235) (lf 720654015100354574) (lf 15772459235) (lf 15772459235))) (node (node (lf 10671546503) (lf 3260675) (lf 1071960072789819452) (lf 10671546503)) (node (lf 35737416622125) (lf 9298023790048298139676) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436465223) (lf 9150539929242110165056) (lf 5436465223) (lf 5436465223)) (node (lf 16846266603) (lf 999902480765272124) (lf 16846266603) (lf 16846266603))) (node (node (lf 6936696433977169445004) (lf 3408193) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1466535) (lf 9150666011339979096094) (lf 1466535) (lf 1466535)) (node (lf 5839167513) (lf 8855464093750886432854) (lf 5839167513) (lf 5839167513)) (node (lf 1974385) (lf 8707655914397899292686) (lf 1974385) (lf 1974385))) (node (node (lf 1008911880453079196) (lf 3219847) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 139101174472891) (lf 8264925065921484406828) (lf 139101174472891) (lf 139101174472891)) (node (lf 9298167940976811344028) (lf 130853897338990) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9298276040562678857908) (lf 6051252716781923729434) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 5436219407) (lf 2105473) (lf 8117459195324550135844) (lf 5436219407)) (node (lf 11879686309) (lf 6346436651858344083484) (lf 11879686309) (lf 11879686309)) (node (lf 56630687948871) (lf 9150485879449511854132) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676901) (lf 891794099475628052) (lf 15906676901) (lf 15906676901))) (node (node (lf 1269787) (lf 3195157) (lf 1153030364848586822) (lf 1269787)) (node (lf 106114751783081) (lf 8855401011470265925660) (lf 106114751783081) (lf 106114751783081)) (node (lf 1071978770998018190) (lf 9150666030031676768320) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 110016382146554406048989228) (lf 1062970467734618204) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 88521357615255) (lf 3178833) (lf 88521357615255) (lf 88521357615255)) (node (lf 12416622745) (lf 9150368779262130241576) (lf 12416622745) (lf 12416622745)) (node (lf 12691900407449786155080) (lf 9298276029010826690656) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 62129722499121) (lf 990869989521752078) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 88253503491431971867082756) (lf 1080969471201927232) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9298023808194401697964) (lf 8855274919476792344620) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 123710025195679) (lf 98417028759584) (lf 123710025195679) (lf 123710025195679)) (node (lf 8389615707) (lf 9445525683944693301274) (lf 8389615707) (lf 8389615707)))))))
set_option maxRecDepth 524288 in
private def p36649 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x492e07c836ea48f491c0c0900b025a04a4924d0f722fe3f1a923c121231601cc87b801d025a016c8059245897a04628e5c4b3095e472a921c4dd096612c425784a721f643e4805870109da26f487e89dd121e49069208106a47f03dc02552318a3e16fa910c1eb2461485e13c90faa0eb065c9114fc9939a2552280c4b1094e139427184e120ea48840b58fc91ef23ddc7b28701137a270c4ee89cd121e267428080811cce3d040c28f2d242e0484096805b09b23dd290bc4b3095e129c08285bd011a3dd48bf8f18a01b03dc0624fc9a44205ac27084e3247e06340c0910b21a2485c80689bd13ba243c77584dd096612bc9208107025a04a4880917f1f9149061c882d30dce09c400f8074a47f138c26e808120a648f6017923b85a601d291cc86b0b2a13640ac864b0bba48e4309499993be266291cc52f0aa948d637384c6a4431394271907509c2137425884af094e48849158f7b1ef23ddc7be8f65210221ac3808f75138627344ce92351e82193c30c85a11e5a04b428085bca46b12bc2539234a46f00dc2aa52358c7a4892919c9c322c616f2918c289043d42062ca886b0c96186283ad0751ef209e47b2507584e6420486990d504ee48bc83a508184e609d413c9081221a48be169922d8dce468a910c87f09c2138c27284dd096212bc25392210e02270c4e6899d0a020204914922b1ef63ddc7338f65244e3dd42de8135024204b478c805b1e5a12f48c6522b89ba4872914d21d1e81489e32684d902a6165430c85dd0bc221c43ea8850a44b04cc2de522381222162910c4e509ba48747bc521f8dce09c290ec02f00e5486e04885a10231486686b886b21a9485e25884a72212485c868518b89b2462a90bc2790e0148563f587e70c39484e25e84bb24231fac3f38612a41f0d7c3dc8696a41b05540f1520b859201d248ac9cd122948260f582a6a40f1e343ac520583d609c2901c86b0c31480631a8e6a906b20d441f87bca3ff00d42528494a3fb0a1c8fdc1eb044147e6149830ca3ef1c048fac9c5133d47ce224845906dd47c61928323004547be31a8efca3db18d47c4474991b21d24469493f935624fa8f5d1eb23da18a431a9128a3db47ac88b8621223947ae31586410c6e44428f4d13d06de125424b823109e6008c28d8552a3cf134429a8472a2bf135c8af51e5809a012c1c480fca3c7061c0c5836e938b26ac4e2461b89aa018230bc61b0982185a8f0c0dd0aa546c63f38423236121e63f3887887cf0f9c4068850a3bf1ff43f088830e6221928eec31f017a0dfc1a251db86b20d540d451d98c9a17824bec97d09711fee3f287faa3af0e0c02451d593be26fa8e9c41d116e11921cbc31902020e5a8e8c319072d279e4f489e6a39f164c0bc8104a39b075423151cb811a04128e4c9671379471e07091c58a2615528e1c9a313ba25fa4b1c96312ca2792198c0a50661252e4f4894aa38308dc34c47f58fca1fd23b8c7870efa1dc488f47f78fca1fda8dfc7e507161fda8dec7b310a546ee2138756a37304d474c4331862e0cc28dbc7e7100e21d28dac31f07de0dec3eb8344a3671fa48d94349863e0d220d2c31f06f60d120d0c1a106ca0692473c8e712c527463f287d107021fd2474c8e913a21e728d9c65d0d3125064f18940a363204c43c494591d225141a851af847e1d1c34d51ad8f6a0dba8d5c7db068d2436072836e91cb23944864343863e0d0a1a3c31f068d0e5618c8394a353201c43b51a78dc2468a8d2c14f03c5468e0f5826aa34328942b78a1c9207273448148598b3604621a0c31f0681215642c87a110a9467e3f580d90a26154a8cec7e50f9a29328cdc7d310ae46663d88682a32b1f948ca51498faa215a4aec351229225728b6c7e522d9465e3f4823b0cca1a5a5cccba3173615745cc44678f421ecc29d446388ce0d54231519587161f3c3fc519399ea35f44508d80a32333fc6cd88871b39463e0a785350bb946360488118a317054c02d51898296016a8c3c0bf00b526ee0c7836e88af115c223836e91c323844dd51858546460e26d805ca3030d8c22f517f89b2056402d517d870e1fea8bdc3511272276c4a351778fca45da8bcc4d500b945de1c587faa2eb26fc4ef89b6a2e70a5402e5171846e1a6a526c38b0ff129165228a4d14aa156c52f516f871a1fea8b6c38d0ff12f165d68bbf178a156c5da4bad975a2eec2ae8bae975b158c2b78bac948b290c528855d1489290e2b1856f148545ae11f865d0d2d45a63e687f2a2cf01cc03a804d0096038421283892279459615f8756a2c727344ce51618a2a1ef28afc6e1098d457607b80c2925f26ac497515b8b3a1ef28acc39b0306045a8abc5a1098d1fde3e587f6a2ab0af403a5153809a012c8a8c38904b5453e1c2846492cf27744b3514d803e01328a5c7670dfd45264f48944a28f095402648eb93ba23aa8a2c0f506dd450e4ee890ea28324444ef88ec92572764495434f8ce21bfa1a6c34d069e10da89fc0b3004544f63f4823706dd44ee2118813074d44e627e8078a26f135423a513581b2155489684f3006a011c24a5133870a074407e5131a262365435b8bd4a2631a7c3528bdaa25f1a7c3518d249a5b08dc34b4a478ade15ec2b18a47225a34b26b6d12f1ada1a9c6b7512f8d661a846b9512d81b2154a178c03d09310b7e17882df18c5) (ReplayFast.packedGroup 6 0x131c3a08920a4df1364937491fa39603b4487891f038548de27384df09d648ac7c0493ba2461e5c4118adb0bae34021f3c06909d213ac27384df09ba24ec71283e71f0248dc7c2526389ba48d291bc59524a50f9e71284d905b6118c27384df09ba12c42539263223a446482c8823086209e438089bd138627744e6890f12aa48740b5927f02420494097923720223f3c2cd80910bba018408e87d507cd49fe27384e909be446c26e84b3095e0f6419392530b3640448e581051f9e02240ac80c90b922b7a931d26324f549f61398275245e421a93dc4df24d313a4867911ea4c7165471284df09ba12c4253827924c6499c38089bd13ba243c90e816b032e49a493bd17f24e549a626c84dd22fe48d427484df202a472c7e9526789d2137c26e8823247a448a931c2791c4a13a426f84dd0962129c82f905d10461c044de89dd121e499c0b581971fce45fc93152678b2a136430c80770e9e131a712c4eb09be3894734493b80d213a427384df09ba24ec88c911f0b2a3bdc929c4d9246924ee03484e909d6139c26f84dd0962129c13c893b0e0226f44e189dd139a243c4aa925309b2499c6f78ded1f023e147a1859510d64204217861302d6038491c8f1b025e472c1ea8f2f0722051c08e85e1013220f4936526789b2129c25882790e0226f44ee890f09ce137c26e92671c8e392482c9277107a20cc9348121024a04bc8088fcf0b36177429792799c861ef2934c4d909ba49a293bc4df09ce416426c84dd246e49a68bf8fcf243a05ac02d91cb028e4042933c4d9094e12c413c8701137a277448784e909be13742ca9267246a49a2939c125025e3e72934c4dd22fe3f4c90e812f02d6065c8e59014a4cf13a426f84dd1c024174840816b032e066c7f3923924c73e8c09491caa4a701a427584df1cd201a4712ce25219f137491e4e2589d2137c77c493b80d213a427584e709be137440c8e2509b2433c712881900d213a427384df09ba24ec91e911aa46f048409285e10b36404249dc4d904f213a426f84dd0962129c2ca92630bc2176c82e812102b2051c28f842f1fa64054046802f243a24840b5805d0552472c48789dd137a24ec47e86ff05f60914024828901ce42240fe80aa9c4b206403484e909d6139c26f84dd09a23894867cdef1f023e142ca92729c4b01a4268881909d2139c26f8ef509ba498c77c4b3b81aa4792034cb3b21a601a486684e121a2494c867882121ae38943279266a43316e486ac9991301389659d90cd09c6138486890d300d2494c86788212432435c2728f6521aa389426e9267031a49a403986170b3a48da938c197243549ae4df89df1301494e59d90cd24a6462c933c081207d498e840819b24d5494e59d8ed8a38f13448e348ff93be23fa923c36508b9471e8e385daa45314cc29686e2a38f14cc296926ca20f1fac8e3490193b2240282ac1eb0445390e37484c69c831bac71fc6e90f7938f60f98022967701a440c84dd167638f487d926304f2208c71f92530a01247e4ee891e9c7f43fc26c84dd0b2a192c2ed85e10a3e04840a98159028e412c7e3900b085e023471f802f243a24840b5805d0552472c48789dd127623f417d824500920a24073907d065a02aa71fc64b0b2a38ec26e8f7309e243f4840886b24e138f603484dd09ca138c2709055248e49dc71e8081245138f69338819031a01dc0398039006e38f44158e431c82443493c910e9c7b063471e8e3f220a441c93cd1f305ae193c43588d303c20e341b75277a20220ac8845229a0a220ac82650559676462c82a51d98b2a476282acb3b09b2138427184e500d2206426e808120a23d04829904f2452208c0cd926b20a949d6017804c924b256c4925273a10221ac2ed9271a38e184a937c1590bc614dc297926d8dc6131a935c5950c9621ac2ed8613238b1fac8e246e38dca1b8c3de5269831a480a933c823104a440a931d0fb105643da923cf7910563dd259dc4dd1676498c923526584e2007c03c52639dce139490b8e66a48f14049239253a1f213bc91e8f72a48f1384775521789ba442e0c6921c96773b9c0408ea88a0301b487e84ed21f101b627184e1221501a628090cd24a61404923921700da12c425390fb1ee61c0403384f100d213bc4de89c321fa43e44ee89cd121e26748c590f724c6402c09c80590b4204e40c284dd2406046c42a825f1675498e25984af094e04b48e581050b7e3f1c806c0890a3e052c80652618b42046a92fc1f304e1480e3279202a4bb21cc30c525b81f6095c02852598f461ec442b525790d61d6292ac7cb10ad463e268918ea4a30a2403052498dce4912923c06d0a02495403d8f72a48b0a248d14e3983d6087a036c501219a494c28084dd00da491c825812f02664922036c50124a6485c0368e3924a21374039801d2016490e09c924500b538e60368501242e03fc915816b031a490a036c4dd00da2486017807480db48ac71c9255085e140490b806d055205ac25884a721f6402c3808197137e43e44ef8921127a0bec122804901ce18b40e14e39a456140490b9255085e38e2926c38508b938e626e802f00ea109415480ff02d612c42538e3b21f638e49218701033626f44df89dd13be243c49e91cb05f63f1c12282cb24994956280904aa4a71404773525182d606340c09242a49f007c90f524d8092)) (q (ReplayFast.packedGroup 6 0x4a9e01a8255254b129402652a384fe468a950c7ef0d994a7e19b80c2a53b087c3ed81a4a537134429992998d0211e294bc4f5098d4a5642e8d9c8a071664281529383d6008a948c25904a6060c947c17f06dd4a3601a80f72517129402552898cc2008a943c0fb04b2012293bc0f7133a096412991e324ee0762942c5410972120c4ba89df12d14a0e25d84c10bb94a06160836e939f26ac4e7527f84fe0af40f582692346130c37583a700ed482e27e920aa4ef478c22282ff06de00dc038527385521ce2885c0f72215499e22a9239806248e2931c445058e0c4a91cc03306dd442e88580c4a44f1b4439d521b803e09a290bc68b0d8d443e2ca84f92469442e00e8048a2131fbc68c50cf8fa6214267ec6e7057e09aa49dc82b0b79015e02b893b00d243743be90e109ba433427490df09ce436c3af9276989710b446b493b80d2137c3bf90d285ab00e416a80748c1b1f4c42b447f83220dba02bc06900ae11fc86785008a07165c3de45018a02139c274911a88ff137c270877f2211015e90b806909ba140c88784df2436015c0908125025e04cc49d92271f3a45fc939405780d2140c88784df09d248e43af84dd24ce49bc26f84e92472442c90d842f05b6118c26e926310aa303456f82e91896489c3a8874f00ae33f4263847f0c1a33aa931c59524c61364913526780d2140c933910ea4f705ac90e5267a4ce49ea281c4dd00d21d7c93b8502a39747d438145038a0601a48e584e90ef2447a93ec025065a02ba4a4c35112ca252293bc86b24dd140e2818068a4ab235492a88d6a4e7444c3be91169223277c488526f85a626fa934d269025a04cc7f35269a0ae049480752658042031a92fc38308b9494e374925ea4731dc489152279dee1df477d521ba0b61df482f510fa43643ec3c3910ea4371df43bf90fea397472c87d84e32219472e3b3877f21f924ee2d08197127545be7538e93024e3b72788d16f025a04d4788516f9e3a04a4798513b864244ea49dc93b023141d677e812d1d35403640888789d3320ac38049f384c2131a4e9c2cf06dd2676017804892ab27cc45643a7864210841d3490f883611741ac81a290e321c409281331d3122a6169913890e33ab40968e8c8e7f12c425784a71056274a2aac7e522dd12ce31f85bc87cf0c841d3406980d2137c25984dd07ce13ac7b384e721b60634274873f21bd12ce1f3806909d213ac27384df09ba41d46f78f811f0a3e0c4aa818503123cbc2598121025204b47348f1b1efe48e426c864d0b2a17742f087d50a5e21442aa88710c2512ce26f84eb09ce3e040c28f2f02d609e425984b1095e129c73488a91efe20ac38089bd138627744e6890f133a472c08285bf201a3c6a454c4df09d6139c7c08e69030a3cbc0b582790962129c26c815323b2206438089bd13ba243c8e588a892ab01a427484eb09be41d47c284e71f020f9c26e8955024239a49138f7f025a04d4797921b1e35255603484eb09be41d47c1827909d23e142738f8107ce137425884af094e39a49138f7f10561c044e189cd12aa26742de85bf0c3e494c21683d507b20e4437392371e9e0cb478d814b01ee076a929c1df029614a478d5241851245e291bc289246707ac1375227a102489a915c7eb0aa941d61f3806909ba48f483a510b84f249f283ac4e909ce137c26e910b2235389628987bc95af03e402443e780d2137c1f384eb1ece13a486790de93a748cc380491d93a61e721f3c06909ce137c25884af094e0f9c48e911122324164415813304f22b5a48ec06909be247427592691f0526fe3738758923b0f9c03484eb09be12c425784a704f224744df8f7f105604cc56b49bf937e137c0cb8e25024a04cc8074e2589ba48f413c84e909be12c425784a71c4a44524dfc27909d6137c25884af094e26fc9158f7f1c4b20ac56bc701138627344ce86390b7926fe0908125025e04cc807921b1f99247613c83e700d213a427584df09ba12cc25884af094e415c7a1905d10561c044de89dd121e24740b581971fce04b4920493b803a01ca48fc2d30dce499248ec06909be13742758f4309d2417439fc2d300ed171e4d7891c87cf0f9c2e3865700d20f9c712861f09d6137c91b842f0e7e3e0c48f8121024a04bc80990751fa1247e27584df1f06137490e816b032e45fc809891f1fa11cfe0348e250b2a13a427584df09ba1cfc9298f84915345fc78d473f80d20f9c71285c7246e187c26f873f1152065c93b48a9825e04940908279085e165403484df09ba12c425392151276208c38089bf13be27cc454885b0c3a45fc9398859013202542aa493b9faa488c80b473f80d20f9c71285c705b6118c91b842f0b2a136427484df09ba24ec90e816b032e18149378adb15ae131c23f873f15b149be26c861f09be13740ac85d724de208c6808ceb098e11fc39f8cfca4df3f5448f901694732d140d78a38a46f165426c84e909be137491a905c95bb02842c045c780d20f9c71284e709be192c82c85c7025e1d068bf8fce8b8f137c273864b20b210bc2758f811c9213a488d82db246e05ac93787410b2e171c2e1855115b62b5456b88c70aba2b72937c64b119a232c20d845d06b20e140d18557028e2bfc506856b16411d063258e491c8e187c26e874102b249bc4608ada8e83416426c84dd1f9e247c808814715b6) (q (ReplayFast.packedGroup 6 0x3b6c26a817d22f24b8400d80270052433427a84a5092a11d4026804b0d2608648a8401b9db645e426a817d0512006c23490cd0a2313d42528035092a1a44243c47508e605de3ec868280373b6c0a58fbd22f20a2483b802502fa1b9c96b84d50a524b8484b8273027240042c7805321ba133c7148e271c5638b424381770552006c39d90db1342091e31085b883ef009428841778daa1b4c046858f099e091c0bb8105228201aa0bbc1e703ca0094046858f02ea05dc46e8109122e244c8a1892f1202265c0fb83290a230824057832f8cd2147c23c432992020094194832f12921e7429285b90152159428841f7804a07dc29480ae91bb0e441ca921f129e0b44166835106e248e41b780f50de7096c02442478daa0094046858f00a6133c47188db11ba268449388ed00d605d40bb92ad048e080c33486f3246211e200dcedb09aa05f437384f9098e16742cf90dd090e1b540a58fbd22f20a2483b802525c2425c13981392002023496b858f00a6133c7138e2b05520ab4155873b12e2268495b92cf03ca006c956891502ea0412967c4f90dce487c89d83e7259e0d94866809b006a008a956c025011a236c00d8927122a4ab41ca894f06a20ca412481fe890f3b6c0a58fbd22f20a2483b802502fa1b9c970909704e604e4800808d25ae163c02984d521ba133c4a3897d11be25a448c88e3137a265c4d581e525d64adc86d90e110d6121c30b49b3898a26ca243c53d09f2131c2ce8487219a00d42a7809b0045121e241848709361a1423a87530cd21d7c37f52eb899e20843be8700a5b711cc0258951a33e124a39dc08d1232238c95681e5072209c2336c5810b8f262c4cd417da1be4374975873b1ece3b6c0be8121243a151625d805a82fb3b6c96f92db0e763d9c76d89db219a11a486e92ed21b2133c86f86d1035604e40a590011f7a01542c7808d12fa246408481050da2133c7b389db219a11a446f89bd0dfe19a43808827103a103c4be890712e6389c71584d522f211e428f83950512253c4a890770b8e009433680a912b6033c288854502f94bb68c58eda8e77437c976873aa5df265c2dc52eda1ba4bae3b392e1212d1cee76d873b25d3048496f52e7a472012239dc73b25be3b6a971c28900b11cee76d90dd21be4b5c970909725b604e4800814b1f7a023415784cf0da213548bc92e320ee009439d8469219a129401a804b08ea11cc07386690a3e1bfc05492e5920e271a39dc08d0b1e133c02986d1128e25f446f89cb123226f439d92ad13561c04402841110420e549638866a5c70a2476d52e1a5ba3b6a96fc4d500b54b761419178a5b73b6c96cc27322f14b5e76d918b21b14b562628752a5a7116c0ec52d1826e4632967c75d0c2e1a1429e8486a51700d494552cd8b1e041a965c5310f794b2622d878d06254b1e4a989eea58b1c04961c4b70b79278e09b89e2a58319e434087bca57f16844d952bd8a72031295dc86b11a94ae607a89dca56f187c95952b584fe0882952c03525494ac68a1858f25620412959c5290b714ac600b88dea55f14a42e052ad8b1e49be0468108a4cf1a2c242525d890a1ce4907c9cf12dd482612a8314a407095402451cf888a499a8b3c0f7009144d60c690db09da139c86f90cd007648ea897c4d10a6a11e2840c4f50925290e7b389f589fa4872164c2c909fa01da4f4c01f04e1278e04880c493bf1b9c90f920904d92776129825906dd276e27b803b00e52766268847493af00d494949d589ba01dc03982c90076437c27490cc939b00bc8b349c98a2644d24dcc27f255926ce27c9202935f13e492e49ab80aa473a4d1c57b1485219e3f0886690c71f8443148698fc221a2432c7e110c9121e234848682170154085410380aa040a084c0550211041e02a8106890311a4240448588d21212280c6a1225d041602a810480d7014c035448388d2120a036c06d0a0125de27e926e80db137c036496589f242024a9c96512a523ee4b288fa92b7276c4bb435193b60d42068c95b01a1238e4ad88e292b3256c4ac493192b624c248cc95b1231241e4ad890691e3256c478494793be251a46ec9df11b924a64ef892891f326bc47c491d93c624724a6c9e3129924d64f18934923727a448d4995935627d24abc9ab12ad264e4e689948cb7276432d451193b214424c6c9d91371262e4ec899292d727644b5497593ba25d246fc9dd11bd236e4ee88da92f727744e4497993ba268a3cec9d70f3925de4ea879c8cb726cc32d4511931a14424bac98b0a2112e64bc84b892e725dc25c494792ea12e2484c97b0971237e4b984b886a3251c1a840d19212034200dc8df0035237646e801a91c7238c00d48db91b6006a8efc41323bd47063f491c0a3c3146c8f051a98fce46a28d7c7e9235d45a63f29168a2fb1f948be4a4d8fca29328b5c7e922d545c63f4917090eb1f9c43a487d8fce21f243bc7e710ed1fe63f287f88fe71f943f9487b8fce21ea04dc32501350d1618f83448d331fa434c469d8fd21a7234ac7e90d2934b63f48d2c8d2f1fa434b469b8fd21a6a896c7eb225915463f585508ab31fac2ac45538fd6154a2abc7eb0aad0b5627e82d48f5f1ebc90751a78516469a956c2bd030201dc26191a2935327344d452ab8042098c08e52a9806a129426884750096013423985330a5a1a0c32e9135092d) (ReplayFast.packedGroup 6 0x4a049d8c19b00e54ebe00e80c6a75b0af402e8075097e007c13553ab8b3e1bac26353a98b3e16744e64909938a24229d3c4fb00e525ce4b58972a74b04fc02d4b598afa2d629d0c21d06854e7e4358752a73b04fc96f539ba43a1094490538589f6067490e537d89ea49b2955d2ab00454c1e27b8035260d18fe410863f0b814c262f085dd0faa20243de50df811a4d9a4c7c813084621da25cc421023902a67de8edb003241047148e2d09aa02a486c85291ece00bc02d805d02c64aa486d858b0c4e4b6c866898f226e01340258219071212e427e82d5270a096a25ccedb226e135402e86690032410413990df0972425c98490dd85224372984c4cf229647d495b498f89ce0064820849b2612437c076854109fa160490e898f02d625e42fb52db805e129427b92daa6130064820849b26fa25b4076854113261602954c4fb032e48727b3d2a91ecd4b862d285a3139b19d433d87bc89734e5c76d429da2c612e2054cedb003241047148e2d01524b8401a84a5053a124c24a9097139a4e72970cedb273643340548fbd0032410404692a91ece48740b592e121b6139c2c993670c5a1504488930896772cec02552e19db6135402e89f3924216544f952a9a5c24e8484b51738ada156c24140a99db600648208e2d015213dc7b3829d00f6425a14ec4d522e6017414e92a881533b6c054939ba00241de0a392de8153433476d84d51f7a0064820808d01da4b8484b939b08e6147c9cf88fd01524e940129076a74b3b6c26a84730a5a425c86692fb21ba1de425093a11ece13ec27e90db0aa21e549d1c5411a214e8600c807b20814e7e00c904122864d9c86d84fb27394e6e00c904127364e7603d8f66a737006482084fb09fa436c86f936726fa4e664b58912a72f0a0c02e539589aa45ca9c9c0f901894e4625291e6a71300bc94089dd27114e3e29a912f018a03243ed80f906854e360388191032a27749c5c36f271303e44ce538781c2155a8a5c6d1229545560179154a70b00bc039804d032206544ee53838f1e1c8a9c0c58f26ce189c8a192eea6ff1f4c341537d89364d3a940c073250201d29bdc37f06894de60549377920e26829bac1eb051608824e9c2cb13a54dce0cd819d06dd4a062129280a6e3146c91552b78c4e4ada9b7c143012204722a5c54b0a394db610a8022a6d70224082536986aa068a9b3c16f0b2604129b2c03700720dba967c4d3259d4d8e9608478a4cf13a4933447f832a11fa9b0c0f924714d7e00f8222a6b314a49ac535d807e0dba9adc08d01514d6607680a8a56b07ac95a453789ae211c29b85e2a6af1b6c39d535583e6199a9a9d3190f794b3e33f92ce8547136c1518060a6a300bc025534f8a824cea9a6c38304b54d2e15c826aa5f320341d349c9a5f227229a4c18d268f13ec90e53458a82091c996933aa68713f416a91e324394d0632885e0a67f0df41a1533d83de008a99dc4e90d16120299cc6df0dba1ef298ec4d726394cde3f79294a66b030c06287dd06854cce3ed8348a6631e3c4208722a65f134c33f829704aa11e411382210fba007c02480f701f60d12996c96b13354cae2a08482a653140c3de86df098d4c9e1428720a64b1ae4549532385a609c2990c94713494c7e26984c6a63b1c8439288410f314c6e2d283a502394bee26992faa633024c28e53178b32166c1f353158dc20a14135531389a619d433d84710a06178c38584c6a623168c3de530f85a6469a968c18125a14b3e36d8297259d006600c8edb261b136c148805ca61705ac4fa5309934a17da983c495139a124a982c4f700e948ee27e923aa60700bc0e2818b030e4c064ee8048a5ff135c97ec8410e394bee33f8474a5f31e2c27a86db006a134c252928b08e6013424980fb01ea467c8f48873058e1d624e4c03509a61294945847508e6013433a82530d2e272297bc29d22f14bd621681e0a5e719fc23c52f1900e21f2976c423102621f296bc65d0d2d4b3e3c587208213163c08452b78b1616e28a2c0fb2289091e2c582469393272424b52ad89a619fc918c4a508e9455e20f83e6a26b17dc715c9a912d92756269867b0e4a1f5423c44dd8d9607ec36344af8e4a129e3ea885280333b6c00c92de80cf0a5402c4019803213740338f67226a275400c406780323b6c25884af094e43748bc827305120a0c83b90970ce21de437f89bd2286019c8ab4e278a2e026a4eac9d513b6015c84b49e990d6184a155c4fd2479006676d801925bd006e046812b0209006600d82ab1ece063486d81812002164c76d816b21ba054c0a5915721b23ef4267900100aa245448b892f09aa45e413982830512425c83b8025129e12e491882f70031253e36786d121be13f416984c700ea27a4477c815074d006600c867104050ca61b782ad81b6037c01142ab9db64b7c00d92d7129e05ac76d81210272052c0e291571f7a45e413982830512425c15580270052012c25290cc855743742679143132e05ac48a88ef0a5216fc40e9001011a41dc0128913120202a40578e271c5601ac15682ab05d248c425a86d301d60ca2918c917138a0d3a8abc1210272052c8008fbd14870234082494f8b1e162c800818521b5238e26788210efa1c120bec01d0095006e0be8a431db64ba400d48dd8ce21b2200dcedb00364b7a39dc4f922ad14961f392528037)))) (q (q (ReplayFast.packedGroup 6 0x48f42e686f505e209cc13682bf0fbe34ac52847df8f124f6237ad29b01bd0bc606f87a3098213142cd8599059205540a78153247a17342e585970b2a0bc437a82bf0f1a4b243ab823725161a6237aca51054e39ec48f86f51d920cb475b46f5854e1bd40f091db06822faa37ac45906821f7c5fc8bf111921bd248fc7db0f9a247c5f5cbef17d615c450d491f923e029460f857b1831247e8d08a1e85e31e9c3cf89cd2859037e26085990592054c91e85cd0b96165c48f8a3d057e0bc406f942d27ba36dc4e653dd8b2e1664526c9cd148b372c03f8da485e31fac3f289a2834b39740468e5a81bf13042628599059205540a78153247a247c459826f147a0afc15381a501be078422c85cb0b2e1654960836105e215643fc89a28ea3037401141a5923e28f415f82c902a6055426288b304de0a9c2e6814f034a0bc43a8905491670c8c0f98502834b06941a283810e910bc62cb859b098200d44eb91f10136037417885028ea3130426282c9247a247c0f5826f01be172c51e85cd11664d5452687509167165c2ca850323820d842ac81e11166268a51ed4351489247e2cd8599059205541eed3dd27c20782164c5990b3613041ee82d3286a5014164891f108250b44778a3d148950e6046810aa86b13142608a418fd21f9c3ae43dd8b36076c1ee9435148223baa1bc7dd068d50d61ee85950b36076c262826f04da0c8c0f982d103520db4281883d0a66177a695cd2b1d9138f672d807f1d0129467698e6f00fe3bda1eec59b03b60f7406f883d14a10f7647783dd03c5356e15681a894bf036c01140df8b361654a1a81a906da037c06d93f3148929460f1859b0b2a12f4229844908b6016c0d4836d01be036c01181eb04ba0a9c5228a3d285929062cd859508a6211420184010bbe0c7c3ee842103520db406f80db1c7a140a51ec83d0fb2177a51dc4250842487a2b4c5691476294451e8563148129462b585651a3128ee2b48d0f147615ec68945698ad2297c528857714a9297e2be85791ab515a62b085670ad2297aa1ac367084a2912a19c02909d601aa178c69105e150c603f909a974b1384314850c8d6f2e9435b542f84ee09e475c46f58dea2fd2a16c4c5097a1e2438e542b8d5e2c6aa14c94b13c1509e36086ab1a451b0e35486bf0d862f52a12c4e51ead508e3f487e70ea534ae13d8eb6999319c466448b3898a130445988c90ea533266c78cc9076e325a522d21f24a60c8c28147518ea21d1c46749a3948a268c69585650abe34f2695cd330ae2356a4d1c575134615ac6954ba5974a508c36186b51799508e5d28bdb0d7a36325d2c6bf0d8a1ae45e546b7974a1adc68e86bb1a491ade35b86c11a3d2e965d48bab0d662e92a10c5411da10b262cc859b097a130416982c9123e23bc8c589de923f07749f0891ea83f1b4427188dea40f21ac903541d8b1613844a345e5805212122efc5df097a1792a0dc0df01aa012aa0cc04b009a08cc8a8541782ba0a6402f541589b24e5aa09c18f03122772a08c13d10b1503e2a0940d8052120aa05c5a1030a185200dc58f00355026370826ea80f14a4123540588a6078a4d0c91913414c0607b8445089e115499a9239011e4c02a01c4d900b55006146805ea7ff03e419a80c2a7fb12fc25e839d27f704749fcc02104dd4fde025804d01aa27722a2c54512414fd6048839d02394fce12e8022a7e313f44904727805e482a38fc71f097e1c9a9f7c48b238a0da434c53ed804647c411c836e9017202440584c6a7d7104c43253e989a2131a9f3d19d232a11da9f2c8d711aa1f2c526469d8dce4a8a2a6c7b706d2153434e53e3900a47429f0c41707cd4c1601d9304a7bf1ff443244378fae20341f38355083e469c1a1440b910e102c21b43f987f247729eec10f074d4f6e270850d238617d29ecc6db0e454f5e4038878a7ab165427c84c6a7a720dc4e6497388d225ca9e8c6230a194f3e345927e85930af437384fd24160b24263801f030223bc90f527f8d9223844b749b9937249fa9e6c80d04dd4f2e14a8060a79318ec3b7850ca78f20642ed53c591be26f438044b9897246328c3c595230d4f0e2628720a78304f42cd85dca77f13142ee52cb8a724b2a9dec59b023927a627c89e8a77704dc0c2918ca77313ec0c68072853b091c2c5829c8dbf176c36ec6df0dba14cc9dbc52d0f794ed622d8314a74323c44c4536b91be25fa498c931138d25ce93386d112e54c8e42085daa6431434955c96b1305461e27d8614a1b3163c4a35041a57a1ef2800c6610cba008c24b849509e647827dec4f3233d3d9e27984949db70074027401980323d9a054c5a1034d006676d80a902420064820802f00b6016425e84d921b204c40938fbd2002437604892aaa1b71b9c39d50cd8fb64e8284bc6e7264502a676d80a925bd253e99085f6815302a44a78f671db6135496d4e2d90321c92714c80d07cd02a64a790db219a139c76d80a9027e400400c904102de056486c86270b1e3d9c26a802f0a8217dc4d289a7122225ac082800d0906126c23991870095253e7b38e29129e25f62529306929f3b6c8bc90dd1c5a3d9c9c28e2909f648740cd80a9219a11a49c490970dda015c76d80a902b243642678f6722f2135427d921d02d62484017813f2002163c02a894f04ba25f4011891926d54eb614193aca767) (ReplayFast.packedGroup 6 0x4ae40265009806600c48a289dd00a13dc60c28f709f8b0a041cc82bb04d13dc62d0813b02313b96370839904d938de152805c9c6b18b42a084e70bed15161c687f482973b9400c814b0996133487490f329aa4bdca72414b9c6e15140a58019094a435c26f849b1c6a26042864e37803218d432194d521d138d62a2917904e64b7c090801929a640247b88fc5011a47544888e3529b2020487790a11c6e4bdc14a810521e641ec25b834e8a8b151400c4f7189aa462400c904900fa0204a664e37a9a640240b5816d268e3dc271ac999209253548748e3529a640242c784d525be462409092b31f8938d6a6a863521d115163c2877721424bdc879414b829641242a28f7100fa43822a2c14b2092539c71a802f260e49d486b80190102428490592f721ea1e4487991710d161d94690414b9c6e38d40a594c900b63dc425d802f24ea151490e939b2835052e8c590e9003218d426594d32012163c090814b1f8a14a42dc89972286006c0b584d5275e11d48bc87d90a76145ca638f71005e4fcc03854c780fe531aa73c4a321c1534ea738f7129a604e4a749048a9a7539ca6954e980fa0062a73d243209200649d694e581024282a71c4c100e5538626b85dca9bf02d401154dd8b8a131aa6dc58b0b79536609190de9c5b16f43678e2ca4e304fc93854d78dce09b29adc12326b553568c59048a9a753247b854d18f9e1fca936c52d0b8649b2a67c4690b16139c46f54cd9ee24eb485053bb8b424eea8fdc67f052e47eaa65c6e104d54bce26992f291df12942394115822a23baa64c01900fe0164a63c283214153160298029094225caa61c5130aa1530624f9266a97f1b443b086fe8eb710444028395258e21923aac75b09861d52a5ec091022d4cae273932aa2df134c341496381b203f23fec87b23621074200469d857e1a72205c7fd12c6102a417c801105d21c6438916ea9771f74060937aa9471044a51496392c620b2a5cc37b117f1f5c1a147f7917e0e1c3fb54b7817a03f2a5ac0bd02bd52ce0aa94a6a963095411054af8f961fcaa56c42710f552ae3fe8866a9531f348b6422984520d42a09d4130091529e42285e0a94b0df43ed821b068d528e40285ef10cd0e063e88380a943119c8a4438187021fe2a4fc3810fa20d0aa4ec78f2937210c391549990ce279c4995497909a1c8a921c1810272490c02d801d097601caa4ac7cf22d9524e11f82d8a92321bc0c78618a91f0d942a9514182f226ac8a09432a837012ca0d823307120dbaa46c3f108c5522e0c089f4a9130ccc12b821ea90f0574a3f548590961ef2a41c36f13a60e6413453f582824fd29fed16d03c5017e0a293fd00bd520614f805ca8ff0a7c030547d85120172a3dc8c303c551e61bf8340a8ef05aca1b5475874609a2a0ec4cb283951ce0149266a8e3132c31a850ca8df190c286546d8a521602a35c4bf04dd435686a85bca6d74dac28653ad85064eb2a34c98b1305519e00f91970929519634a869b0f62494c72183630b420f9aa31c0350929518632e8694a8bf008408e545d81ce0762a2dc58f02da041aa2cc16d011a50da8f1c02f04b2094c8f18070a41b113c9065457830607620bfc09502fe0462a2ac37d0681514e146945182a20162a27c339043d513614391a2a89705342298402a89309440f4821ea88f023c07980c6a88b0a8437094348cef19f433b87bca887114c2278798a78712f49e154418632103c4a4543f873a09b2a1ec28b24654eb602e84bb275950ee26d82a500bd50de2c78127020924ee09986270b16133c49d543583d60e74137470989ae131438485e2a84f19d433d85030bb550860f58268a81b03648f25405813214723eac7d50a754f76421871ea64716543259322a6bb16548af403d807a4d729d7c4d508e5468693282249ecf07ac1124a09865a28226fbc38508c130569af8048981b4ebc0244c0389a211e25fdc4eb28192fe604689aa97cb056c0654bab89b205740304a9da4563d9c2a940b7816e008a54cc3c507960ee463443c187822e9c54c83ab15392e9e1e083af076a2f9a54dd42717561a9c5d34a3d9826303c3598c1487832a6c5f283c117f5247e6fb832d1c091d26a108eca8e0b055420046fd8dfa30345fc83ab18051bf637e8bfb076e2f9a37ec3b107862f9237ac0d503511726060943685e3035c069802285931bf4256870481bf037c2cb859b097a462c07b80f50136172423c847300864a4c01181f30592210441e8682859334ac48f80df0b32166c2ef82c905e2074446c87490f12277a2e4c59b0b2e037c07b80f5013603ec8d0891f0b3213042e4853327ba234c0e5845327c2487406f91a1147a1bd448f82c9231648f29eec7e710da22cc91c8022a47b36ec6d4807f1b9d46863d38321147a0b4c15f918b149936de16682d106dd34ae0aa8bf1908a177a5f5c24b1795247e48f916d01bd29365228db6923f1f3c3e683dc8deb0b342e6c2d122890f7625e847885e344ec9f088d28593116c3c688d882a7092c196820881bf037c3cf84c10b320b240a9923d0b9a165c17883dd149a50b21eec2c902aa17340a984c1097a166c2cc814f247a0f7417886f505b6037c2e5891f25360a9a48fce3d123e11e2464c07f1cc11bd616d84c5097a09cc13787df03d650bc52842f18b361664164815507ba12f426084c502a6)) (q (ReplayFast.packedGroup 6 0x12c4286555d86725572aeac4b70b6d5576aae944eaba709fc137510b829e442aae8c6410ef61432aa6c7632a99573e33492b4ab9b0aa418655b5889e56d2ae5d23927d957263f688d0ab8f061409d839d24c156ce15f95b2ab8b525446c55c38a823912ae0c967153556fe36887650e0156f636887650dfd56ee25d8614ab7305aca1951a581ee4692adbd14525cd56d61498314ab670a0418855b1858e21b43aa55af8076124a259c821096553f619c94fc90df21bc46b55adaa4656ae2a887a50a2603cca23814d068556a66ac81d719cd569e3169528ab4312ec26084fb250656842f155a5898a147437155a3805e55a49a155a1908a195a5f8c15b17e153ee09e94faab3f053c2ef54d589ce5352acec1ed0045566e18f80c6ab3308fc34d55978b36047a7f9cff329b23ebaac2c4e32b095656375826aab0f0604ac3559386f60dbaac8c3350195563e4cb85beab1b13b4a6a558b8c9a16544d75589805e01c2ac3d2b9073a04ec262811aab0b1b4439c5583a3ea0b22521c129148556061bd81d8aaff49ac286557d80aa163c4e3557b84f255e641582c8aaef1a2c3645575905604b42de53d189c24f42ab9c8af235155c64c18ba4aadf52ec1a287d70bbd55b65e182f519dd55ae28b8022aad303eca6255678a1a559693582c8aac7106422f55618862417aaafc91126cd557601080c2aab71b4427488deaab31b442748946aaaf2334231555584f220ac4e35553883a21eaaa8d0ef0f79520e04794828ccf07b4333553b80aa54eaaa7c279105655363688700aa97192c2ed52c584f220ac09992c4aa93215c468554789fa1f9c3f482d30dce1d72aa2c93b00be0062aa1c58b1c695506342953f90b61d7294fc0f9253d54f612286c8a8fb1364a3e553b8b1e4f22a84d5090a1948861bf9220aa730254011553789be1384853553586b2096aa99c63d217154c60ab805881e703cc04780c48a8f03e419a8be482e3147c09085b881d3022c01580e902e2151c068552f84ae09441b7552d82820472a95c4fb00e954a62a09500aa4f03541b7551b83d6546aa92c023011e274aa91c0f3011e0392a90d4611a41547e0f5951d80ea130c27d802304e201c4089c0db0225546e143944eaa330a1c9175517837a33baa8ac4e10c621432a89cba51d5d0cde12b83369ecf0a1c7b3449989ee126274cc2791d3154466f98022aa1f0a2412d550d8246290a9e2c58f2a19271e3688767278925664ac89c6aa1b049c2dc485981aa025442c550b932e24eaa81c1eb2a0554269e4897eaa0f051c2cd85e2aa0b02047655503873a0a1c1344337866e087aa80c16f0b2617da8fbc93b105647da02fc28d00bd53fea20879ca9fb02440a080c2a9f7166c08d494f8b16189c4a754d580aa5352a1ec5a1287953e61ce8400a6134c2426341138842044c0d1536f8b364dbaa7bc02f23e14ec60b4943d02c900de01b93b0a9eb113c20154f3897a131439144998fd21fac01d84988e13135c38f87090e4953c6271876f0c821432162c2c5031601c2a77c45b029553b607b899ca64f1b8499354eb89c6137c82942c194be4c1416282c113b613dc01793f3133a47c407c9389283653a63f4849894bf096498282c50582276c27b8727005e47c4a0d84990fd2465c52f532989ae4ca2a73c4d70e3a13142ed50e9897643a2a72c4e30ed61432a6ac59311bd441627184df22094ece27d802f2765041e2c9816f020d534e37082bd04d953361928321023953260b5885b0bf1531e27d819700e5531612b8048a97300bc91f515784de455c1355497844a10dc3924e338dc238ca7b3c3391ecd524625e84c50e49521e3f78586831b13ec0c68076a8b7194c0ef545789f601e2a1ec091023d50d625d84c30e49507e3ed8342a8371fac070836ea82f135c426815523b1297e0178a5f13b9503e4958206a7e703cc4ce53e381aa03f2958c4e92989102e443840a82a700940a950018f5640025d3c05525611ff68db87fc95332a645d353c9899a507a9c0c4e327914d560939380a60f049ca2d52bf8c9e524254dc4eb281d1b0e3618a9a81bf194406f465b88da196a4bac46b12e93b961478ee49c6f136c71b45e589d6179295cc287286934ae3288d2aa4471364a0b443787ca10da905c41127c547860c292bea3771364a43515987de52e287ac6e1287943ce26a8478a1df1ba49aa45c986fe17221fcc7d707f137ce3f591e0862f0c5c6f950e989861c8a19dc7bd06760892870c4d7292d43762278314a1af166c09e85e09cb3106416c4e57909a41ea727c6e10e4539162c585f69c670e749fc81169c37147c6fd4e09a47e03dc09b9009239e515a701c2bf287d37ee07b89e29bf346ec3a94317862e3772483c183088a077a25ac65d1a5912a62ca831d8c9a177218dc90713110c5e18b91788633050c9114317862e386c1418ddc862f09cc18d83171bba0a3414882891c6639647048671063200946fc917f1cae20ac25a824b04010c666ee82911cb20a247048273051a38cc3388053063a0c6418d83170952081c493892d11b63f2401384b51056395c8c58e03085e0f4c090812f024a37e46fd859b21b912d649589c11c9e0b22254c31b062e12a425a84691c8a135425284750cd2081c49589c10dfe393e3bf8e4ea14316644e6507b8b3605242f1504982764562804d0090096) (q (ReplayFast.packedGroup 6 0x4c1427d89131dd959664be8ea8aa271fbc6bc4a5f92fa3b9a50fca1f0be20af4017807102d601d427d8a5f09d2544c7578d5d269e150431484ab2269544e017807102d601d427d8a5f04e65964017807100ea13ec3939512acbb1e3c993551382d61dac345847b0c864cc47428b3b01da55c4a89804714c6296cb2dc78f0cad4cc624f9330acb3127c9988f04935b540448cc9191359297e13982bd005e01d427d8ef500e205ac7559571094209641298a5f08fe164c74b56579aba4192a1fc59314bd287e017897d287e287c75d8ea32c6b127c15e807500e213ec0b58ec126634cc46ae4a1fa87e138c4be85f1005e0af403a84fb143e3bb475489139dd618c44895623974e265a489c02f00ea13ec7758ea91cfe01c40b580ed2c460964129847f1d2a0234a6c85931226244448089a52c9e58d4af88ed8ac4739fc017807509f601c4024957127c6588c1bf838d05361e3c76c86572c573bc419687ef1925287ea1f85f1005e0af4038816b00ea13ec271897d2c5612ac50f8eaf2c434d3c2a086292269287e2f8897d287e0af4017849f2c5612ac038816b00ea13ec50f8a5f1d09287ea1f85f112fa0af4393802f0ed6127c34596212c56132c25580712a261a2c24f802f00e205ac03a84fb0c8603b452f8f051dfa287c14d8edf065a595c12c8047068228aab2bc02f00ea13ec038804927c6588c1bf878f0cae323ab10c04d22e25882b15c02f00ea13ec03887272a26595cb158d5d1d5d595e6ae8e84ac5700bc03a84fb0d16127c32180ed1aba5394782898112fe23fc4b39267001a593c76f95f10536195c61456219a420c1c608558d865a32126aec49f0ed635749a7543f805e17c477b82bd00ea13ec77a807112fa3b9c345943e943f2cecab88915008e195c50f543f8e4e544c2a0802f00e20a14a69957118461084a1f5513a2e21a6c024835727c551be3348478a87f03844ee534f89424d3a9fbc02f00e2065403a84c3050a50fc187830d0f1e58aa998c4ab14bf150471a8e2b2675245626184bb266117c601786d112fa297c48a8ebd09c613343b28ebb1d4611a424f868b0c8653944c0898712fe273c4b387390e6e4cec93382a9001601d4aac84fb0be23b0248ac27312fa1b44017827b0ec219c4a8984cd057a01d403884c309f651bc7758e7f1d523b64a1f826d1d2a1084a6c93f7122a126c4c29514a8df138c234849f0d1651bc753943f2b1951beab882450d9223844c3946eaae30124b10830caa2725f40178eab1d023b9c00c9155057a130c27d8071287e3bd40b595131d2d297e4be802f14be1d8475e84cd1d763a8c24f82bd00ea13ec760951512fe259c9a74d5d92d655c252fc6d1005e3574122825904a6297c9d987610ce2595c26686ff137a27048a1898d057a01c423f95771d2a3bac73f94d91d5155de24f9576acaf357452f82592766094c01782bd00e205ac23f8e971d563a047738ef52a27164ca6c8911134a38d26aec6ed005e1c9c024804d093612943b08671057a01d40389623097613ec06a93e30f22592c1ab835506fe1a6c0d18d5d099a56f44e2898729ca190ca894d5d8ce23aac7408ee71dea18b434585411aae35746438655118211c4196907b00315956334851f1805594e3388b6aaca31ecc428564f804a04bc19680a6ac9b15046ac564b81b2155ab24c32d040d56367578e8d2b1a2e92a98c2992a61591e4c68982909715040b795010b2604944d289a7122225ac4258104ac8b4eb4762564389f600dab20d077202558fe783963d89f64552b1dc2bd262958e63f78f088bf324444d285f8ac6f240c49656358bf2217475a8e351de158ce07e8048ac63138c2708f06ac5f51e40284b6b98622dac3578c34abdb0604af651bd8f4a46f29f9c45b0ca2078a9c5d3f3271558b68d583feac530a6cb14562b9bee0122af8c29b0f1e57c2b14c78f2bfd589e187830d08a21e42a42c83b29095896140826aa35b1ea48d65623805e01c4189962181aa587e1c280fcac3b476c0ec561b95ce2b943538ae8ac3314bc04980c4ac2f1b0c6928d210d5e2ea208ec0a902390fd61fa80c6a90f1904a43529d84aa07ac94e95deac2b18dca435475857651d271fc13b29f1212e006932a8133166c0aa839d0e0a047441d884b0042026471f826ea79b4f348ab53538aea22b255dc3c3157514de26b85370bc620dc9a95613850a1c8ab08c5d10e390c762ca814f0639583e0a6844f03c558360bf8556a7bb0a6c9ee5301898a178a8e7c0f7239e4c02b05c8250b8158260489607826e030a820c1f301aa4102b02c3e501913f1607980c513ba00847e25603909a135c3925361809a4d84028560185522482aa6d54d24d653c2afdc2c32bf5566e192959aab43056cad055ff88a20c52afec31f0646087a8b2c6e722c957ee163836eabe70af4af955f9850257d2a2fc39d287e09a4262945eab270c7cac955f7857e487a4dfc2bf137d57d69fa84c5287d57ce13f830eabe3114418855ef904610cc1ec55498f3e1ea43f39548abdb04ec0ec558dab1a25faaf5c321064609c2aa6c8232a9947e622791f8abd318bc28649b99372113c15e830cabcf0a0467e537b8fb64deaaf2d1630b7d578e01a8496abc319a4aefc1eb04fe52c28e7d1cf24051d8e36887630df5577636887610df5576e41182c8abb3162c2db55d78dfe) (ReplayFast.packedGroup 6 0x54e2b03c51b01ba026aafec7cf0fe957be13f943e807700ec27b84949be313548c44dd9a9ee57bc6f8807f1c324b746ec55efa9a657baafbc31f064a03dcb0355efa9ee379c526525789f2495aaf5c151287537f609e8dfcab5f1b6c26b93d4ab3703dcacd55ad89aa04e609c805aa81309cca0455a18a7643caab8c6e12bd5425e1918321212d55be0208022aa030a84a80540986460c84a04554b851237a2a96c28d22f137a61af835d06460c84134826f0dce0b626f3c6e11bd136b66d680811bcd37a619183211bd154ae1e183b118d937a6148826e9bcf47c46d6802f00fe379a6d6cde92a5a54ac03e92dd1b5954c625b85beaa5b00dc6f4552b9bd24b746d2551fa8d6017214ac295287d5336012964886c30c8c19095f681530d741b08321064a045c05494ccaa2b0a5ca1f550186460c7c33f8224a9a70c8c1908285281150fe12a95fca7ef26642dc53c995be0edc5624de9a9ee37a29e3c03523e137f62cd94cc9bd337a403e8dfca76700ec27b95af28ce54429c6c00b00224f229c4c7ef11594e06334851f08ed4d9e04883a12a59041e0998106a6bb19a437d46638cc61a5a998c15b0bc54c0e8b89461232e088293bc4d302b621348f38535225e4c4c8aac4c10bc544ae265941d13024f4214cc29922f1428628f93aea0ff0dfcab7501d832e01e271dc4d12536300c33486790df6140c9e34d6589964e02641c59721412e9e2ca954a8bf305bca6c85930bf12566097832d04f6208c4ac4a5f8dc24c7a4dcc197287926b6048952c934f20843b14959abde25641644727a4ce472437f4547826a041e41585c0806f00dc12a810704fe26e2162c2a92a55081e99c9602836f4bcc14b867f0182089a0c3c84520f5041e01b802f057a547a01bc727006e041c9d68de2820f00dc24c87e50fd21fac03193ad020e4d240c38dc71bae1504345876b1aba358c6b084cd0fde376c3c78de4832b1fbc4c388e10d95061e0d587e70fca1fa43f582db1c76392434585411ac6359404287f10fde218447c8e5512c2116c21d8ce4820f4eb401b8107030e58f46eb41878932371c3b5868b1aba179c6d787e90fd613346ed85412c6a596c6b04107806e4eb46e74037805e47c40838727006e25f49d68eee806f041c3938187006e40743938107030e00dc1628207032a12ac26684cb093e297c4d681b71d6645fc83141b782de1c9c01b82070c6211ec036884b1c6a26944d3891112d64cac006936702424b7c78085471dc506563938107030e00dc162820708f601b40ca81b7275a3aca0dbcba70a8212743189501134a269c4d4891112d6262c4c2932b09022e940069367036e1a9c2c24ba78e4e41fa103c47b00da3be482e911b2a624b7c250862d003204fc4259014832b320c0c3c187020e1c9c0ca93ad1d1106560838727032a081c5d384cd2c7a3c1c97b912a840f1c9c52f8207174d297e3938a5f099a4eb401787271e160af4a8e93f700e207bc12c847e832b041c0ca93ad22a949ce32180ed0637143418d964ea2ab1c9cb1f507fa75a3a7a80ed3ad1e0d065608387272c8a41fc08381950e4e081a4d6ce9f25ee4072103c4e70c5215049d68eb31d3e07964d694d8832b41fc083802509ce00bc39382bd275a01c4a8e8eb3032a06440f2849f0c6227749fb95711e1609cc14086710eee3b8c286832d130224a4103507f820e2e9e3938a5fa75a3be24c4c4fb26b9041ea7b93ad020d249626684cb220517c6338907e85834b7c02580bf275d041e2f882c5124a00dc1608eeb0be20b1449282c109da3aa452f876b0946596474a816f13123ba4265812727a226044bf8911174e041c36883911dda34e614294d2931359642f882c5124a0b0452f802f09461dac75480370a6a13448978d39143e3bb433d86750a06455415e82852b4201c4a69891513120e9a69cc5f105820b1449296591d2a164c754816f00aa297c4c0897f1222455415e84c32b423b640928107020a0e4400b826d27920a147764c83805e4e32162c037058200bc16294ed24ee277412c93032b592496017965908d217c401b872724e61a2c77a8eaf1d823a6c3b5849f0c86015449286551dfa132c2c7812729ca26044c3897f1332556447089670b723c1499d855d057a547414284dd232e30a2492d2730be200dc77a8eaf0c865964017849f0ed63a6c16087270a6a1344897866928c2455415e951d0982568403880211dbe05ac9c3938f0a3a2494a7284cd1e0a0a14a6989cd122a262640686570bb52496092868b1302261c4bf8989122223844b389250d8e4cec933855d0ad6003469c8a490386040c2eb80bd07560ec464152818aba4cea939d65909d200bc34592810ed64cc474685931aba4d3ca8a84ad24e54cc6b2c9281005e0af4038816b26614a0674b8eab094205bca1f45478a6a151c940403789f600dc9d9835527114a06017853502b656840799280ab4314d4ad05659805e17c49c6c091004600bc15e81ef271958d631685411aad17c60c385f0a4e725bc0b589cf24e601c2b10c9cf24e554562749620a3c712043958ba4830f25f401782c50e4e0af403891e3030e0604024914503de008c121809b0f6e1a522f8d3ad0be133de6b781c119ed287e2669514922715041968c888be300bc2f88ebd1d4625f4b1a8eba8be317c40178a1f14be138cb2c82bd00ea))))) (q (q (q (ReplayFast.packedGroup 6 0x45fc8c493a525be45e4b0290bf207a3ffc09082730296163c31e8e23219220ac2de899f138a47a403e88db2195388e9868ed69c3f4ea4386931e92bb1b6c27c931e899313240ba8fbb1c3e388c4ae4e4589a623ba71ac58b1f7e542a4aec4cd0996432485f91e70a6a44bc0ac966909824c4a1ebc16b1c6905d676b83d723164b7cad690bf02423ffc2c790b71f8205d49d7851f07ae56b47ff808d25be05440a5812109aa01744cd8901051249f4839417587ae391486293491ec642dcad68fff231642fc26a805d035612948568469005205d44ae4e4587ae462c85f90b7099656b47ff92df024213843118e45093612948568529268a59e42a090cb1ec64c2c67b4e4587ae462c85f90b70c46132cad68fff011a163c96f81211c3e388c9d7851f0b72265c8a1801b135605ac7b1802f00e20b3c1659145009538862a08cf69c3b4cb4a034cf78036246472243d787ae3b5a46dd6871ec50f5e96f9179291a40f485b88db21961e643b583d7217e18f432c80ed094614a452e8d171a76011c2aa8471178635e435d8cf687af4b7c0ae814b20ee3ffc85b88db21961dac271879909aa40f432184a307ae387486286571096345c25290ac9c3b165426384fb00fa3d8a1ebd1791c3e388c70e90c90e1a0f5a70ed0b7094640f483b8fff011a4b7c0ae814b11b6432c3b584e322f21334939895d851241ca46dd0b7207a01f41558f6287af1b74879437584e2008408f41e785ae44e20bad03d25be45e4090815104e6052c0ba882b285105d681e8df11f7613542c78e211c3a3f04196808d004a01544cf8997133624bc4ab914311b624041eb83d90036079c0fb840f06ea10ec0ba895ca8530a4486453dd900220b49e8d42923a14ee61be88bea5e30c7c1be836e887b109c9784439887a0d2c21c4c69879a0eec63453678982130c40b4c6f967231142f98c26875b0eb41e383bf18dd4646441919126ce340a9c7c035094a4a2c026919f096a578a9b8d4e5213d4d062699648863b134418e531d894a00d402752dba6924b6a441c85b110530d64468c34a5df13449c752d589ae4d024d3c4cf134d4ace23494d4a4db1334ade51e9899a56fa878c4cb27a138ce1478e328973024425c50e5882258fa4bed4f712f9434e3c793dca13b07acae95045831e562a803c0312a45380e3738e0281bb03749b84dff9b5a37fa725cdd91c95173e2e7926c9edb00f48f4497389d225ca770c80f098d38c600c8ee109aa38c47b6807f272e42727e0c4cb0c6a4aca718cee125be048426a8e3112fa00dc01790d3213a11a426f8081208a462c8c495ad277243947e090071c5e132c31a940700aa163c046849d0a82265c8b188df2286259c4c28105090214340b5872b13ea43c2968c8ef2462481e3ec853aa1db05e42c98629197943ae9bf85daa1c700bc0c094e325a143462cd85350632463c0e689e2a1371a1429e886b13d213e496a50438c4251b2802c7652b093efe234955a9dbf13e4903419983320e8ca1e4e2f9c5e3b7a7b5c6e103d6532c017963d0cfe4bcc4ea802304ae4c7428b91350a752546918847709762542717ce2f261a43aa717d4311ed600dc84d90ed003238bc266897d25be434409084690102410c8c58df12b5a438c7df90050c6a14a42c7953b25dd50c600c92dd286143b6876801909aa0aac7b5807f2d095a4e04992c0ad0f13f4b43569188b60c32484c6d11212452ab47c7b70d055a3613b82029bf31d4c6fc900c886b10d40a5568b8f6e1e8c29d5689a2d2534423c5687a4761b9c169801f098e01dc08a921ead0b4e5c84d4e038502380ab41cd0b149615f46a55233850e48cab40c0f7029a0762b3fc5410ef23562b3ed473241e59ee3b0868b0da213a439c56798b1e1884b3bc179197959d63108cbcace70534153534589424d12b38c01d00991bd621286f49a0b4d9c8c88889a6ce59ca441c88323224d9cb384883911222444418d04ace722746d05367914222349b356719112220468053679132367a61ac881111633ca618d34d00a1303e6188c0f0d5a30d209cc4db02711d362cd81430bb9198e3a6823f0cc516962d29366acdf48c425280352002549229bc5030a6d38ae9958e2b1c694e3e04881430a6a4e3c9b7d36f20f559b69558a9aa68321049a0566b8cd243cab34d0f30c361c6c2f146e988ea11cc3ec86e88eaf13e43ae875710d61e6a9d8d3b124c10a961528baaaccf1b749f4566589e6598e01a8495096a0132b30c7bd0a62147218ec5350639597e37086e98dd21a0ab02c15700b556ae36884cf0ece3a62a08c18528214aee32792baa45348a49ea5525a46205dc477532389ae4c8aa2bc02f28ad4b0e11d86650d311c0e9618702a6df056c048960526dd442e29a910aa26b07aca924cbd89de150489a8bfa958b56ac2ab4a998f9e144c29d48a581b2122c9b88699008608ec011489f95f632f41da8c8487830f0454c889f156e0eb455c489f877e0ecc562488f913e223c67888911b01223e44788a51a0d227e450889f111233d2b2dc3390449035e06a80d700e5596600c807f1d912f7e76e8e7d02563a4a5bccbdf16d20b845bc4bdf85ca0bac5ef40db81b6043405c8e26ac93273491851078b2a27a48838964a7ab13449ea564580ea1094039535fa6be013ab1fc805072958f633f8220ac6b08841be952f2472) (ReplayFast.packedGroup 6 0x4b474142b7825246e2117ca850d762ba2116c3450f4a026a08cc37f06861e8c3cf9479017a02d48ac949f283e045418f8a732b26115c20d841d0832045c08c82730d6a08b48658696845b09cc02c83d1045a331c5898d871b12362c1dc8881029508b611686af171e2a345bd8bcf17a220041dc822f0e6a0ada116cccb1b262f3458b8c5d1b2220041dc8735045a0ada1e8c3d102961ae435286a115262e5459a81011d251ae635c86bb17ae22045ec46b997aa07ec75c46a38e121a8c35e86b917a91c2638486ad0d622f32384cbc90d8a361a35ac37f283e52ec02384768d531ad43548d850d7e361a354c6ad0d52363235acd1f1a361a9c68e430b8d6a1ae46ca4119883a0dfc1a187a3293e507c08c830b060a011c51e8709181e140435c8c388e1334b434c84f5137d0466a3c80bd083a0dfc1a187a322b2527ca0f94bb02321a6434b84f5137e0c248654119888a17ac184805916d604643848e310ce23ae2384c7090cb23b747538639102929ce1bf9479016a527ca0f8115046a0c642f583090606486ca3c893783de537a08cc9370d421aec08c493798862a9c1de8c00902b2da435d8c2c8bdb2c743528a9287a317b41dd83d115061aec56745ed8bda0ee454a86bb164d17b666786a5172d047608e8116863308ec18c45eb9ffe44c46c6903d1b0d045620b837f022a0d0c3cf94792b2607bc1bf8a7286330904a6f42b983de00e4a8e4119951e2db41e88bd6822b0dfc20b811908ba07ac13f8115235a0ae4aca411586fe105c08c845d0bd60c646fb85ed043629d408a88cd102a57cc0d34815882e04646fb8a75022a23341bf81eb08ba17ac13f89370bda086c3258067102a29ec53ec04329bd29ee3f287e90d862a44a158b2094eb0dfc20b811908ba07ac13f893714e70c7c91c94de822b52ec97994bb082e04641bf845d0bd60c6408a8a730fce1f940f5827f126e0cfc6fb8857119e0c0c01b92a3034e130c9084a73a506082490892a3057a069a2f6d5df08b917ae8ee87db2bbd0c6618c837f082e046422e81eb04fe0ae449b95950bda4f8218cc37f082e046422e8df72b2646b43cf93e1068a477418c918d04fe12f426285a123464f2c18182bd102a17ac46294f31bae36bc6e88dbf1b52376c0b9882b14f517ae9e588150fce1fac2f58dd6902b36bc6e881331b7d17b61b5833f063e463440a85a30bda537c3de821d048243ba08cc0f7023117b626294df047a468a2f5c5eb0bda2bec2f98b108bdb17bc2f68b048bd729d453985eb14f904660e881cb03ae0dfc20b81eb29760d1483f91b50f3e1e943d087d10fb6564c9f092e31c3e085c145827f04be3d5425d84bd0232007412184771d923eb45818e3d1cf52c0e7648a511d92388430a8b031de63bd409a882b0c422c3a581cff1026a20ac5938b0f0ac62c0a7f8cecf00fe39aa7d6d6591cc93d561bf83450f3e1e843d294bb063e4d8a764c03900e13886245922a9c3f105c1bf83450f421e7c9f087db03d6383618f963499ef2a8c55485ad154124de1bf83450fb652c228cd36d283d08d611a8518856f103417082b7072a253449b492189364282395c4cd2a1109861308ec88cdb54ec4de926c84c309848178df109aa462c3369095006a4b4425288ef2462013428984932bc613d425a466d8cda3d54130902f23164264ad68ff10b1e01546f88fad25be048423484eb123238bc00c84cb0c6a12747e0899722c6259c46f89850bca1b3c28686850ebe1cac84f84f90ea621ac3c0814a923313ac0bc86211c4119b6130902f23164264ad68ff10b1e37c47d692df024213549a492db1c5e425400c854109ce188c24e8fc119ee265c8b1816b12ce25e44c289f5090217d4878872f213d16e6b32938e84c33b2400c826100fa3d52130c0190c8616e484c92df028e3fc4268897d212a137c1308e2f21be2464a944261a2f216e484c859509f64fa413089208b7316e400c463f899e18fa2dcce0d1c16132c31e807d1eaa3b244be92df09aa45e484a812108d2137c938866d23324e947f88055192a38bc27d92730b72147c8798e1f1c621ddc9b586d122f549ce03e8f551d921354938863d0996458c4c2968726e119b60d585a900fa3d54764927125be04844be90950c7a132c7d6816301da14a49548e2f256e1504336527192fa127484a51998b16163c71792711fe1437e83b805b22fe3fc409090df1f5945eeb43909e8f971fcc8b487cb0e39455e8d88754a2733a9c03e8e64a1970afca6b4437901a10dc42850c9842e4ee228cc2310045047e9c38df30aa2146408f50c5851248dc25f805c901f203c43a50bf8a8218ac2bf50b784660b62856d2c126c61ef43ee8224a0e745ec15a4209897e4efa100c6e104d9001e10480070401408640a91569097139c4254c958c5a164c0b784a109ce54a471589a5001a557a5b0c67120412d165a28cf303662d6a5a2c1c1036a2d12535c7a12331295e64a83ab19e5181630293868e0726648ea8702949f57944e14a3998ca01945b041bd837a28e250bca6b149e157452b41bd836606f450b503d8d562f3271ac4cf1c693ffe7ff903d17961a845e9503d8d761abc6c24fff8d821a9c3598bc89f7737cc011848f1ec7038c2ab4ed78bfe131a711c1572875236e0ab828d0c3505d60ba90b689934ea49e141759dae135426481751f76)) (q (ReplayFast.packedGroup 6 0xd9c0d686a9045a063410883bb00ce083419f84bd097e0d0c16e8043045d0b761bf94bb022a1acc5e88367035a1aa4116818d04220eec033820d067e12f425f834317be43340218a850d622aac54f82dd04c10d0e18f849b0d7a29cc3ed851923661974247420d86fe096c020820d00450cfe1dd86a9031a08440d68bd108360d9c5ef806729760c7c19f8a3d0bbe0d0c35e88c5045e010c0388501091a2a0454a8a71150e225c2d68065036a3e3c8f98f44891b1aec58c8ab114ee2bc42d680650919140657a8b27156a1b1454985ad091b0b947ad448b891217b458b448989122a343508a8e89131abc35d8b1286870d0c021837f0fb60d14a0f821529bd0d0ea5d8472867f1aa40c68211035a2f7ca5d837f067e1f6ca0f848d06890cfe0d686a9031a084408c8bdf00ce04541bf833f06861e8c34b86990a02277a19fc1ad0d52063410886b702322f4420d8bdf0d660dfc19f834516061e8c34b869909ea122c3ac84c50c3a03f40eb844923d6231219fc6a9045a2f441b38bdf0d6652ec021833f063e537cace92c3232e229424486b487770dfc45f91b5077652ec5ef81ad0d520634108837f117e46d4461848d175a1ada246c6b3042a086c08c91b30cba1a5c27a875929be12fc24684729187019c8da88c301ee118a53eca970bde29c253cc56f150d1a96269847887f315cc54a804715d50eee106804129bd0a8e3e187c5164d08460e894b4831b1a940c684d922fe346a0c6c18d17be0dfc45f87d707f20a8c42b8809248906360d68bd108362f7c3598067022a52ec1bf821108c6075c0e889d115962a0c0c68b270ade2c3a0c6c9d1031a2c445578b0d1102052c0ba83bb05ca2a8c53e8a8a831b15bc2d68a7916521b1444285ef1f1e06348944a8395de2ab457b8af9110a052c0ba8b6905ca2a1c53ec21704b529ee2b98a83008e2b1a539ca7d14f508461bf94bb0d520c7c5e8836723e629cc10846c594f2019455a46bd8d8a1af499246c5962e1b145464d1ba4a251e2539c0bd02c51aa65e8841b022a0dfc35484c514e6046a667c01904c2020466746a986fe29cc3544cc78c4e188c8194b5ba0b240dc03f8f4695c7166c2ed4a3d83ae555a117c22f15c523165868b070d762a2a354cbdf022a2f4420d94bd240a51e20d6cbd1083604541bf8121035a075c46294bd01f90c2e18586a8918b0dfca5d811500ce2f7c0d681d708c623344628a3d06fe52ec0908210947b04844388b6b147a09b490282a6947b4bfc86684d70e45082625d9154835b04845e8841b17be0454a5d837f198e28f4a5e81ad10e2177c1049205117d2d0e5a185af0b66350a5a1cd370b6a35c2108d0f3219a186a0ddc1ed0f7906b608a8bd10836048451e94bd00ce331c2318bdf29760dfc8bf805b00b212ec8668077035a22fc46190c90422537c3fb80430d6d06b65a181ad199e04b49348f2700fe3f820d6c1ad03762d2c2da8b5a9687347c0d681bb16862d6c1de8d1b04c1347e81a905700fe3d12667c261003201fc79f4a3d998e28f25c9cff11de50186090907f28f24984600822d056e2e4c0304cc797a2106c5ef8067022a03dc090907f198e016c25d84bd00ee046c665cccb199a346c7888ccf00fe3f3268dcf6900fe0062667cf11025201fc8074ccd84c23ecc0948ff69997332c666807f04c204d40968f9a999b3c4478b812b1e55332e00c8135025a3e72663c1211722045c08d8021098a09c262ec261025a3a42607cbaf0b6a2f1a600c4bb097a18625e8c06706fe2f425efc06706fe10645e8c45d2b261e7c5e7c0f706892f3620c823d2b2508b61bf80b504592f2699e959295972b24567856f15952eb602181eb29bd2e4e10880229723048483f82b696070dfc5814b8f83d2088215bc2b717bd2dae25f930096d32a8456483bb15ed2c164ee9360960741fc0eb80fc95cb578c24984f5232d1b0e3f287e7119d1ad6ad28758891f123c35a40678702019a358caeb158e0eec54f46a78d62585c36186ad0d8a2f4a280c6930db613d43598758823304641848a8f0d4e2a42184c6c1285504665498b210d562c72033c119022a019c2808309284129f653e86ad0d8a2a3a53eca850d5e2b9253ac4bb0982178c32c46b58a3a205c3de46b38fce1074ac945018a020464033830f043a0dfc2f582110d6e1ad412094df068a046419f87a50d66140453a8067061e087435b85eb297628f40eb8e21175a1b046a08d5f0ab635ba35ac7e906fe564c222804305fb537c07e406794ea140408c811506fe0bf420c830315d217ac3ed834523ba02d40338519047a564c53e86c10d5e333461b86b5163529f653e86a7151e2db435a8b9094fb2a445c986b516dd29d62808a7506062ba453e85ea95d310643f4823f2b2529f608c8a75060614041bf831f0fb60d1405a8a7d0d62010c9b64a7d8fd257ec8b546b1ac2e1b0c6ca86b117b529d608c81150d4a29d4a10448d8cba0c64246869894f72ba454986b1163929d628086b30232084410e829706122c5c35b8d8d14fa1acc08a8ccb06fe46d46c883bd1c621dd40a5845b01f929ce0e894b68a03046408a85008d6b0ee46df46b38232045435a850185fe0c141068268861714041858d230d66348251ec37f01f9205675887099dee1ae603e8e6e8d6b573c08c46a5817a44ca1e8c1692b2e057a15bc2b71cea) (q (ReplayFast.packedGroup 6 0x7c405a803908860fac1ed823d1ba2564a0f8c0390672233422181d7041a01843ed83eb07da0fbc5b590e103e21eac34141f180720ce405a80610fb60dfc0f88682845f45bc239422d88322f349f640c188820d0c8a2406180720fac03085c9045e03043ee822d072e0d0cac9439780720184060837f088203f21a1c7ad0a7507ee0958e90822f106c20c958881ff08d412d406188ee00e41f583db06fe01843f287d10fea114c22180fd2b26019e05a823c80c301841a1822d00720fac1f683ef01fe019c08040ff808603fc01c83eb07da0164116837f1ba23b3c227843f01fa24dcac94061868603fc08b8061045a00e41f583ed00b23b3c01c83ed07d608b41a180ff022e0184227803700b2063208bc22d00cf075c32c4061845a019c01c83eb07da0f6c1f7837f022e03f405a8339008e010c02c83bb072e10fc03081fb1b662f22030cb4300c10e5e021817508ca106c20e841900e209b4a6b84c3098a186452891eb0f2e20843ba8d7a822f072c01c83eb07da0f6c02391fd072e046c08b84c527f10e5e07b803908820fac1ed837f063e0d1c3cf87a5228a026c11ed33d03de08f4134410199ee04041de8c2e820316d42d98c1881ff00e402391fd00720fac07f945101ee010c02384410396075c1a1822d00ce0fb41ed83ef06fe0d1c3cf87a50f4204045748397091e0bac1ddc3bb091616cc2d68a8687772edc5e385af15290e5e07b8043008e0e5c1dd809b07ba046a1cbceff2ca63afa080c397020221e4930809b07762de4781840f112e1012207cb7105ca2f821cbc48f05c20bac5bc8a810b662e02080c39716f23c0c080840596e60b945f14101912e221462240ff85b60d0c116803907d60fb41ed83ef07520dfc23280470086101420d841d0832016403880ff05c20bac5c18b77165a2a045c08b7b16ea2dfc3e388810df2040207fc0ff0cb20e5e67b840f16f103fe07f8eac868708b4033803906fe114c07e80b5008e010c1a18396891f3bfc13b8ebe872f0fac1f680590672110c1f78397179112364d685a52621122e6078a8a877733dc1dd840f8b660ef62d78c2087774fb45bc43978fd2122c6e88b431bb619c46d943438072114c22188cd06fe03f42f583198fd20c64ac9433f88324fb216ec07d1cc108e62cd8597013508b611681d7041a300a118c41904d907c618f9593247207c4011422d80720fb41f785df0b920fac116822f84a22e3a116c03900ce0c7c116844f0882451422987e90fca134423a80470f3617aa116c03907da0fbc2ef820d86fe030407e41ad867203f2033c039063e0fbc1f58067035a083420c8ee4841b0fb4a1d9593041a08466d78dbb0102373a106c0371b5e36a403e8dce835b50d422781cb08824514af5921d247906367568ef300fa39aa080c10127b9045669e8c1f176a354417585b31d9d019e01c83eb00ce2e3c2e486a481ff01ec735406780720fac11883db046609a2030cb1915e216b4583403986fe019c0c6836308ba00e407b825128f100e61bf8067031a0d8c22e821106fe019c0c6836308ba08341bf8067031a0d8c22e81d103ae52ec2ef8115045e00e40308cc50ade3352030c1ad06fe019c0c6836308be11740e881cb03ae04542da822d19862e5407f82f705ca334462388b7047a08e4a6f83450ab61e9465f8061225908b60d6837f00ce06341b1845d03ae0454116856f171908b62da837f00ce06341b1845d03a2072c0eb81150ade03fc1758bfd219a1aec66040ff867e03fc07b8ccc807308bc1bf8067031a0d8c22e81d103ae52ec2ef81ad08be21fc0e5822d0b6a1f141de880105ba27844a580f7068a1f6c1a180390ade2cc435d8b528073019c13081ad06fe06341b1845d0396117c59a82f716be22dc01c8b6301fe482a1a1c40f072d08b61bf8067031a0d8c22e81d7045a35fc5e3834306321abc6bb434386fe0d143ed86bb1ae108b60d68343045d00e6a3c81e9045a008c01c8cca8687019c1bf818d06c6117407b811500ce0dfc0c6836308ba072c0e881d72976177c1a192df17210d0e2d781170236007426084bd00e6016c5c9433f9fee046c76784bd00b508be0d6837f00ce06341b1845f08ba072c0eb8115297608bc69f8d5119762d3c5db8101067e0ee461090cd0d76350a19fc87f04c20bdc6a688b71aaa528c963920a845f0dfc033818d06c611740e881d72976177c0d6845f10fe072c08a822f175e34f45a58cb50f82103c08083bd10024744130895305d6279460c86bb05ba43345a1422f835a0dfc033818d06c6117c43f845d03a2072c08a94bb0b6608bc5a68cb9081e04041de880123a2400c4a994bd13ca0d143df82dc845f06b42d9837f00ce06341b1845f10fe11740e581d706d60454a5d831f0f8208bc35d86c1247203dc1a287a50fb6291c6a088b700c10b761de882e845f2cbc5c5840f02020ef440093d1105d08363e88bce835b0e040d6837f00ce06341b1845d03a2072c0eb94bb09162ba4764820d042303dc8da420d918a177c280848d14f106b61bf8067031a0d8c22e87db179d06361c086a9031a084411681ad17a2106c5ef86b300ce52ec1bf83bb041a0cfc25d84bf045e146403c848b05ba1d6451e85df118a3004280848d15022a545388a8714fa16b40328f8885bb0dfc34b91970f46537c1a2422f86fe52ec08a86b317a2) (ReplayFast.packedGroup 6 0x3046e583230642547a060cdd90182085414a82f3278e36946e186710612472493642f3abde36c214ac215052a0bca184c029298103060608e51042a57bc6ef82f39bb21bb46d687b90f4e0bb6341810085c70fec0f14231863e0c948ae422fa9ee293210ac0c10f2a03041af835d2ae253dc16c4101a31637c408041f1a12e37a2060c0c129ee0d8452641ada9ee2912060c7b90f4e0d7c1ae8353278e1a6406086ed25ee136c3c48e37230a376402e87f508be006412d8e071c26394c389843104962e8c5ce86a1173d030606081ad23160b6c3dc87a729ee37c4080954b0d0506b66d68dff00f653dc6f640c186c20302080c7a70f765682060c79b0f721ed43d3831f0f1a38647098dad2316385ca7b92df1be2054470588571056552c3418e05123e19c464c4067851a0982030d1c30bed016624e850c8073019c1c0806100720fb41f7837f063e0164227844108a603dc8d594a50182040402192390fd24bec3cd86a68203177ca52847100990306030805901ee52943ed8039063e04040608471022b00cc0264101863e0dfc01c83db07da01640e5844101ee01848d582150702019c227845307d651440d694a507de07c40808ecf02ea18dc1178e7b0a521fbc08a422f95de2bec2ae8b0c83e30c7c1bf803907b60fb402c81cb088203dc03091ab042a0e0403381ad294a2f120d6c7eb2472008c6f992612c0d04061bf805900720faca288453089e019c1f683ef063e0bdc17581011e0637445c98ef3268619043cc8c2a80b300e41bf81ad00b102d681b8cc72069016601c81f1088601843ed837f063e172402c804324721eac117405980c20dfc8d580b5007207c402c84510fb60fac1ed8211067e08c2151c07d1cc5016601c83eb07da01620f8c37f007206b40f8420d9cee396c03e8e8083e301843ed803907d60f6c1bf820d03e208c6b2f826c841b00e41ed837f00c246ac05a83ef07d61f6c1c082a30462083402180230cc245bc341965f0e45083621f91ab063e08341b58b04841b0834ac9423188ca597c11842a380c21f6c10d94a5008e172405a84730082008c330916e847b0d8c12d420d8fd21a9a033c03903ae019c10683ed07de29d432b865916d616549f4422d960a03f20f8c41906061192033c22d03e20a8c03385b5061222e401c845110fe075c106838107d60f6c1d482f30dee0b8c176823d17161b0465c423d86321f046a9823d2416351c4a68ae913d6477c62a4319a7ba10446a986c117710bb6093812b1d4a40e47118f9e85c70bb41718bb917162ddc574875b0e5e2ec2179cb650d82307a116c061294a02d41bf803908860c7c89e81f10546019c2da830908a2075c10683eb07da01641168c1b046a0bcc6dd9592845b00e41f683eb00c2529405a8047088607c41518067061222e443f81d7041a0e041ed83a9045a08d4ac9422d80b216d43f5822d063208f46598caf0ace32e218ccd531a6a159c686423d88221cbc90592c727bd08b60938dae80cf0c2445c8039088621fc0eb820d07b60fbc1d4837f063e019c65d8d55045a2edc89e8d490e5e1d6a116c03907de075c106806707023544360830880cf0c2401c838107b60fbc0338cd5045a1b045cb422d80720fbc1ed80670702335402385731961019e45c80390886075c1c083ef045a368403395930fd615746b5406786fe03f401c83eb07b6019a116c309054607c446680390886114443f81d707d60fb41d48411100a0c6443289eb129a482c093823d072a08b4ac943958c3636ba116c1d706fe0dac07e8039016a22e446681d707d60fb41bf861b045a1d54759423d8072110c0eb837f04790c661c0803907de1cc43978319072e319c5748d98863300e41f583ed07de0dfc18c8c6117ae08ccac98c3b05e601646dd4319863e2ba489e8b8086130a8c0f888cd03ae08341c0803907de0c246cd85b51a950c2615181f11172233401c844310fe075c10683db07de0ea41bf831f06120c641ca85b51766011c1198d0b2b261fac2b38d30872b23346a68bdd008e15cc6934319872a16d45ee8c651b3e334c89e83191b2d0e565d98c531a9e32dc89e8d4506331cd43ad43098072075c10688cd054607c4221837f01fa1abc18485b506323512184c8cd0072110c0eb8396854722e44668039088621fc0eb820d07020fb41ed83a906fe0ef41518b2506122acc3ad8735047a2c6a184c03907da23341c081d7041a0a8c5908af315d20c2454880470ae62b9a151c03907da0fac1c081d7041a0a8c5508aa70d8229fc0238573153d0a8e1ca803907520fbc1ed83ed0702075c106887f119a0ef41518b2715ee0f741fc42a390021bdc41682a30f822bd21cac03907520f6c1f6838103ae083446683bd13c2252c1dd824507ba20043608395156a2ba408c43dd919a00e422181d707020fb41f78397164d0eee4f089e7063e0dfc01c83ef07b60fb41c081d7041a21fc22188cd11720ef41dd8a95165644f4208880510ca1cbc58f43bb93c2252c01c83a907b60fb41c081d7041a233445c83bd077627844f3831f06fe00e41ed83ed0702075c106887f0886233445c83bd227a011c1ee8b1d1652104439793de87bb1afcb0d43bd959a2b2456786c114f50eee8728a96872b10341ca439780720fbc1bf86c10d5e365c11ec31901f907c60eb837f01fa00e41f583ed00b2)))) (q (q (ReplayFast.packedGroup 6 0x2a3e266954c951b133c8fb48898ebe2222545c13126b12a1e3259106950b1dacabb4107899e041a541c27f25392a06251948694ff1f94aa444b3899e12ca53ec4cf1d3129ee234955894f357dc704415384ea054a1edc41706f60f6c22f4a7786f6105c1ed846094eb0fdc1f2826e94e710a48d44a7186ae4602523c28f0e4929165228e73006e05d40408eb4948b01f475a4a3d8fba0d224f3c01503fd06c606781b101e106367798ead031a020401b8ece8dd712f42ce8475240e11ca30ad66d174917f674b8e8102563bca211d3c907560f0c568432581ee0c9432681d3039a17f430a84bf097a12ec01084232c0e28f430e442387464982192c0f701ea0c9425d84f309f211cc30a80dd0a2e026c09e818529f6476430b84232ae6077a192c32501ee03d44f3847508e6185429985170b2a4fa404d92110cbe04f437549e7804212fc4f3818f180228f6211842704e1279e2699213064a007407b80f501f601347b6952f01ba502c04d87a50f6e145c34184768bfb0c9400e80f701ea03ec326804d227a17f430a84bb097a1874a3180dc8c2b11d423987d90c0f145c29d45fd81ea0c9407d801d009a44f432780f70fce181c30185fd228a4024a97823313ce185443b84770f8a29aa4f3c95d0eae1ba625f86e88c2b185430e864d0c9e119c43b49e58b2a14cc29687c693c31e94b2849df8b1e04ac7e049ad873a0a3c9fd495f8c76582a425c62d1095254e27095e8917f1e040ba47df917e1f7c099812f1d05253611f91b30ea5252e34984d308e9250e1c09195018d250626793af226e147c33495830b7d24de370871c923f47544cc84cd0c762084aea92ea922b13a492e41fb83f63b3a472c0bf226523160f582872911230e03f8049005e397a45fc7df1cee04d475648b9901a215a45bd0350c6a40ca452ce7b02623b3a44cc25700a245341bf821e8fbf3a9c3ef8edc910b00c4a9c4409819e10244a2460d8e36183241cc5d922911cae271872a8877043c210833e880f0b9c203843a842f085ca2a482f83a24932416c383060a1172402c7cf06d520069b28078847f1d4c11f87588fbf04c40998e7c8fa3465c3c689be8f8f4eac93c47c589a611ca3e0d2c300451236247848c8f7f0da412d47bb8b1e04b413d95830b791ee642183390542512a3dac2a10e3d1bd637a81de8b9719a4ac1448da25e123496041bb90722124979867f0a6206ec2e547af9af235ec44c8cee8f5b1944a5347ab8f9e4ff23d3c2f519cd1e5e26892a72cdd1e4e26888ef0a5a14cc9188035094a13042cc8491278e40043de475b8e86234a3a8d16929a2300a398c45325751cb63f790be8e4f0aa438cc28724591c2e370828f21c11bde29686eb8a064c22248c7eb0fd21242362cc8329211b063f7862b0b091afe42688450f251af66c08d83113233d235ac78b27b11ace3858719098d0fd61fa80c48d63134429a936e8d53210c14787de8d47128c31a94e48d274ea44ae415782ae51fa30dc28d175517b613d832d004a49b497280ae8bbf11ec34594611b29175622e924d23ad173e1bd83830445172e150965a8b6b12dc37d45b382ba50022d7c1ef0596532a05ec0bd28f116b609d8e328ae71654a59456781da161a2adc4d52cdd1516142891522bd14be13b82608a331b7497f4501a79a1c8a258c46721e50cee960833a892b4b64758448f8dd60e7c919448d8126056c19c852f0191122e04b8022887f0e7413781f309191076a22841087f30fe413991791d19104637084d321ea07ac33f9496880b59140d143fd89424e8a1fcc3f91fcd00fe01f869309290fe61fc8fe1080a127c7f2897d07f9101674684d508223f7c1fc8fe100fe4b7c79384051fd619c4266841d0c6a3fa40ae81591fc65a1c7cc8fed02a624c48a5441d880a3fac26684111fbe19c41fc8fe100fe3c9c4be8fe509be00bc3c2850d130248ec8ea914b1fd9106626592190a1910469208e8c87bb13f41ee440fa3aa55e21e4c58b048e0f242db440d89be150431485f6880b4c3474643fd80fe3c9a1fcd2dd1d190fb617880fc87bb174c2e585d9238d0ef6368876109421c9a1ddc5330b9d0e5e26993410a6223ba1cac5d529b90dae1c387f4865310941944361884a549a1afc7cf0a890d7611a804e869b0ddc4a1894111ca257c1a680f081c7038c3a8403985e200e21a9c51315390cfe1f48e288643203c8db8722863f20ac8f443198a3e59aa180c541096e12b4258849d0c520c044d485f50e5a1ccc5d292ab09010c0624e8541095a12c44b6898523c50bce27284e31ce10bb622d92ba852b07c4117428390d64952134c5411acd07c60f892dd1b9507c696e83192bde37643768dad0f721e9c17695ef08f6376437680c10f721e9c1af83531b6247c434c86830eee127c3388d1d008a07c2117c2691c0a0c84862822e84d308bc6f381f50f721e9c70982ed1b5908564418d051a1107c63fc85ea818307c4a0480c083e30854060827303e21e5210ad4d301820854139832306420bca10ac0c1042a392c14a8dcb1b5a0c84139831f089e0a0c1ff88bb0f1a1ebc3d387b90d060c8c6ef826905520c0415e86a31b4a59f418cd3c71b850bcea359396852b36c413d8dbc8507113c1414215818209cca1f40c1842a00dc06042838f6a1e9c190831f07fe0ff40aa884e8183030410a8dcb0506) (ReplayFast.packedGroup 6 0x274c1b08bd91782590c59985ef1d5d02fe14685cb09be3a943c28eb30d163a8c15c869b1d4e19b405f825b06b20e0c1e78eaf0aae4d3c2a0830112de0b9e67289cf05ce1ce21e7c6e1005e262427d92a9274e3ab498f816510e218d42ff8b08817f3a9c125878516da2f4c46187130e2a1a945eb94bb292a2e1c5ea832d079e39dc05f8488952f0a2c54b4b63899a57425b0ca8306192d4e5a98980969f578437d4b2d8556172a088c11102bd2c7e2ca8544916f5154b17466d84ea3a922e5cea500fe397a146d2dd05190d3e2668777069d0a363368b6122f209cc58f807f00520a3483b83f9093a43b481b8291051240e480f8b4f099a141e33883bc851b45e41468d1f00fe4b7c090917904e613546678291207220ac45b939d16c61ddc68f882b09962cb424d850708ea172c2e04b2d9a3e01fc26f8b2d2076436c5b54b2d8da22cb245bc4cb00a6048426f846907f2163c45b849d2cf216f481b899722c6259ca9d88df130a179481d86cf2ba2143434284f902ea1d7c9cf4b6b96b602d45b4c58b08312d8e2948f9e963f2d8496f917904e619b479e930d1e9213343bf8b6322fe05747898ccf093a0a2479d867116d23d2c37393d516b62e944c0897f1252259c58f4b69a4da2704495815296c745e41468d1f1e7a4c347a4877f25be04848bc8273199e20ac1448f3b0ce20b244e089c312563f245b1939d1e260cb400382f507b12d8e3388ccf1a3e3cf43bf84cd07f218d43dd4b618cda40c403f8f4096bf09140034b53abbe47549ae4b4f95f240ea5a6c49d21d92d2e2c9967696771a842bf4b1f8ce21b9c9ea8f472656003c000824b0405281e24792c0938f4ddc05748dd8efe09e441589408def4084137466da75a0aaca758b1f099a13548bc92df04e6048414682890cda40c4829903f20461dfc37b904d22fe41dc4f98fa107f22cec827808d065a126c4e346f78efe4b7c090917904e6133437b954f105627144a08987093651c2336d17905120a3496f812104e6135458f84cd08d219b48bf907713e60fe45038b3b09362d2c5a688dd206d2d363b280550b2618a439548dd9f4a40a446e808d065a092c59a89b6969735747174b3b805e012c8f28b3b05e22c9e12e9588940f0484266903b208e40b47d490670efe0234196849d138f2e944c0824b166919b6234917905120a3496f812104e62c7c2668b270cda40d4130882b23d226f44e1953b22c60fe495480b529b640da336cb1f22f20a341448b270eca00bc15c92df024209cc26686ed29d619b495489c70f2a1a6c503954f105627044e1898d22c623745a1c58b0c4616f246ec76520521a2c24f824b11b9281e3b284cd16c238bc936858b0d1626f45038fbe938f127c5a1466d88d245e413992df099a0fe40b180550582126c5a1858f0cda271c4158b6096871d94813868b049619c4364917524d92c9e96f812122f209cc266903b20c6411c816877f10562c9c95490670b16188c4a085bd0936458c4c290f0964f411c83184cd07f218d433887ba93e7136402e84fb13e52c7e8bc930d05720a34144905120722c7c8348e3120562c9c8bf8fa7065a1e5434d868b0496326ca2a8bd2964f4c348349051164e2d0c954965696874c34593906120a211a4017906920722c7c8bc828d05724b7c26a94eb07f2058c02a858f0582126c3ca869b0c6a3574345936b1ae6419436784fb1dae4e9a59ac8ff125207da37bc58f0b160fe4954904e87774a6c26884fd08ea11cc33c83dd07761bda598c99b12020012597c28d2d0d2cb645b8b1c8a031b842804b2b84f63a9a594c86b129920069b98800827f04fc1fc4b27899613348304b1f8efe1dcc8344b1d90561334380873f2afd2c66268813d0bc507b6110822703da1f743de4b178122008a589c13729792c463ee837d068d2c3e11b91b2961b18a471747d18f1a1d543e884f52585199628993ef1c42199407149218fb23892381c4cf0e050a7ea968261105604cc26a805d12fa42c4139829f2a6e18f4490968721852486267876524da270c4e29163130e1704490850c8f7720ac3dd429fa16218f433490f30a3e44dc24d84cf094a54dc3bb86710a1a41c44c0829f1332041c13040b180fa3d72055d0f70c4243e2002c0b1000a02aa583c59b29c1086e1be821b283d0906ab19204847708ec1208022960b403477088789607134427d89e495f31b9c9ea4af788d2162c9424af582f218ac65e46eb8b2a1baa121c03304851d6e3ad88d88d5f127c26f8245174a1504314897f1306259c4c5932b0902009c357804901ce1612578c1cd2b112bbe015841320e52ba613883e104d52b9622988d88a5f09ec2974ad189c613947b74acf86b2491a565c35b06ce117a11ec383105a086411e4947846e451224ac279092916c61ad836708b916ae2d885ab128d2b26851868b21692b1e0eb914e956b1d9476a4ab3a2da0122558c7e50fce2342557c07b1d552ab691580e10c312aae1198e58954f162c0b98cbc846308c48e74aa3871248824d6c6e113591eb60aa87ac8d47132c35142ed8f1a0bb22b9c29b29390dce325857286630dcc19841ad835a0a52550c03515c90ae616582b8886f0f9421b4891878e31a2444c89111112a7e27395a6883b0a8420e44118516104201fc4f5007d2a5e9178f6a952b1334aeb4a93899e4b1204ccdfd0131)) (q (ReplayFast.packedGroup 6 0x347e7668e691d7a3a0477a8e9704ea092c094808d065a128454d8d1d966a25a268dc88d16493436665897785a625dc91d913b249d34267318e691a0b020405f4cf791d601aa67acaaf1d99336e77a8af59d2e3bec2c98af499ab15043f7832d191533360968e9699971b6c91d828f003e17a2663c4d706921f7442385e29987147c85f4cc18fde3e1a29bc0f7029e586429a912f0aa214da65fc0e30aad32ee0488137266926be0c789ae935b04ec4d64cb9894259e265bce1d15350f2631083c8827f04fc7d145a7812602442d34cb591fe24a44f34c3b8cfe104414581eb21ea0e8c61d495d89a6257434986e50b3a5542659c019086a55848194cb18a82338a111c223258617aa3dac67f0f6932be27f915e96c309fc5b04c9984aa47e2634c2db052a51d491c8b1698cf4db40644c65a5f607ac14584112c7a011458b41bba5e614e4298933909a619fc0dd4c6181ee53f23dac84d0f69315626b8e56988f530c9794c458db61e243a9482783d6123c7b3969300451f8ea3b8e908cdf209c33786fa8fc31f843f193da987738341124a2189ae1e245104667a536300c33393b6985f1fbc6b34c199cda375cad14c0f9b76568c7314bfd9cde376cad14be38996188caec42d18cfe07ac987828b234e10446d4822505a238325f0c58f2ae92f7e0948e5c97b314b404d43a7ab324c0c34a9589050e1ec49298181074d2f5e3208f0297a3530c6ac44b3824e163c25945678a52159a5e7c66904992f36b448d749793134c9ab8e5d0b1e36a427c84cb0dda376491a869308f2147c20c85b7025a2064732828f29212f1e3b587851da92ee63f688d2976b00dc738424d849a1fc43664bb1806e3d4a5d7cf532692424a36fc9b904ca515a361c4d310821944a7986c30dbe1c8a5d6c4590ff12eae9f293b48a6f19ec33a85368a8b0afc865854522ad204e3c582bf050a33f486583112586111422d91650eaa13e44098878974710a40f34b9f8d8a178a5cec4cd09963bfa15ec285057924368a2890c90df4ffc91c44478c9e1e3c223886e857b34e4b1d82bd003e0c4403a8071089e43a40c092f8972f213437084ff0d8a4fa25cac5351a552e462cd87ac971f467446c45ad82d616b253ec1810b5926ce167818b8316562248ed1d5133220ac53e81352a6119ce3428752865726cc92b424984ee24744a4832b0ce60924003475990e61d625c6c15321cd2e2e31a8b1c970700541024b81a42248a25bec1eb051213545be86f696ff1c94421879885071b9414146f789f248d437386f696fb231424784d524a207ac14486e7249236dc91b82cd065200c417880e301ca0f8c04b92c104492dee3bb876b218d2de631e80be93cf009409a8275065a279c0fbc275065a07da5bbc4d528a65a1a5bac6e7057e3b7a5b9c9811252001a5b6c11724bd2ca627c8b28865f4754471832f123d2dae41595d514f91b9627c86e4966713ec80e4b2f8dce4ae2372c59f0dca131a2dac5b50632041a596c1eb118a540c44289d2965747f4a5d90548b6b20ac2da866c963f39b454f8e5c8293166c0a44ab58dc20a3cb014149829226b2519c4d9165e0172510c6db25f914be1398bab0a5d10d621a8175086609824dfc59509f6131a416c117105925ce13d882b02661c0a461c77f156922ce37384f92756458426347ff802a533237fc82b09aa4ebc23a851f0cd2472c083431f84f60c7a336c82b2449151627c880b0a8917be079836f01f2564221ac42f086917a6169826a8a8b13e4a11915b098d146627c8ed0851b015486c40bf851a02fc75444898552495a230c8a9299225da20bc0e7150107b612a81ec861f11c428c429784aa47ea05fc0bf051a00dc24f8e5f052e0c3c75884cd0eee185475784f9082e1e3443589be882f127c01b8e5f1d6213343bb86151d5e13e426f8eb50c8257443f786e7057e261c4bf93d5132a259c75685e510421a14a9f88a686f30a4caff430f852e02fc269878b057e0a1498a82010d6a0c3c18892c304b2105c1ef8755115e118214bc28d017e00dc72f802900a6127c16d84df1d661a2ca39876b12d225bc4b591d5139e23844c182971d4609540f592b504fe58f43348eb1242e2a1426686d12cfa25cc115837929ca577439b82b30ffe093c44585e929310a5e146849f017e00dc72f8eb30d161daca39896b130625bc47089cf12d2475401484df052e3ac426686710da25394ae892170dfe1bec39b861f1d6a1fb4595881910b6114446942979d661a8c756876b0d16127c6d786e1050a275414b84ad122a0aa4a6591971166151475a87510fde113626e8c38852f2e94a788eaf163e3ad20f6c4d1052e4bcc33f852d0dba1c9441b81ec83770a840dd8724879f147c35240bf851a172c15580be86c321ac32a40bf851a172c1b080bf051a3acc3688ea50efe13346d784df1b5a00bc24f81eb2a3a0aa4b3d89cb139e47544c38d5d28e253947578ead0c3e2c0c71d4361851a3a9405f8eb31d460b8613b86d10efe127c345834f0ce2092c8ba86c8817f0a347588b2d051a36bc6d685cb152e0a342e58eb30d163a94751824b05721a6c05f828f05c2096c8a8835907160e0c1b082ef187228842b585751846471460d4361946633ec2b5857519ca471466d42e18b960ae475287851b5e36b45b68bd311860bbc1708799173e2df422691d3119a) (q (ReplayFast.packedGroup 6 0x257603b834b017e22ac40f80811ead23a61258cb5130122feb158ed8916701f473348aba5ee0d2c03b8ee725ee21a6733881f80fa02fa1a5d30d0695042e0bc810a90370cd412d48138f0a22fa3c4c32708051d1e8cf873b8aa654d498e434b80ee0d2c398c6a90e2f129494592a5007e4542354cee71cce01fc765434b83e21e2c36d86a9284627241a546b589c213947bb46a989ea0d2a2f4c02f2c8a0d6406b825b25cd01de15580768a8b00a40b98e2a86f7048464a407786f601dc23d8545261a17a2332c541190917a667a8d088a8b11ec0f8834a8a5718e4553434b8f16134c36d834a86f701dc23d80bf00fa02041bd930d1cc50dee26986ed1bb211ec36d878b06970afc1428cfd13aa1ad418892c303e61514457875485a3194c68b407780ee4614168834b29ee373cad142d186f601fc03b918505a1122e4cc89de8727162c09a841886f701dc8c2834b0dda37649678063181d0d2e03b92cf05a7461491e8c3a81e31c7440c8be280ef03c466580f109fa1b6c1699687247601dc00f81810bd21c5c68640f188f6204c078424781ee44bc29a814f2216086c06541ffa472122a0fdc5270a42256a0edc4d306921f740e6c67b08f103c698680f081ff009419681532c6e02ba078c47b247a29340e684df09a607ec69b8ff1093a03c47308e6304961e1431a9471130225fc4cc892912ce25e45e484cb01ee39b42c5840d02d603fc732814d2d02076c229865281ff4cac000800f01ee09d412381ff025a0c9cb048e5c81e3132c269849d013a137c0d5872900fe36d46dc863501fe3b449dd8e910b1e0dec33281750f021fbc1358981130e25fc4c18999132a259c4c58bfb0bca150c29f868919aa16dc2c3881f1036256c47489ed121603c41a5837710d222aa1bdc4f90996137c23d86db04c2317410281750f1221ac622894d0d0a1a942f2851f27ee25a2102c4cb104a435413540ff81ee162cb3c8cbd1d2205ac09b80ff2c12560465d41fb89a6073426f86db03f639847318e5b093e092c3c2802506f6132ca38898112fe260c4cc892912ce262c31a852913be397439d8e6d0a824caca038481208615fc00780a10d4208121bdc1fb1cc2398c12581cd093e396c2698a4d247a11ec5c98393109a0554a0b837b1cda1d4473985410fde148c5df8b011a26011c52a80a3014234cc5888c8a8a47530c2a885970bc50e4e730824b1cca09d4ad78e5b1cc2399419684d308f639b42a08393027a166c0bf8cc725aa155c3a886931ce50e4e2a08e5b065a009424f8da71b46137c0d28e5d0252164c59a8969134a4cac240840d001e00b4015868903fe249c4969143120649bc05780a70726148c29580ef29fd07ee26981cd09be01fc73d849f0e6216a445982610e8e4d5c74881fb0b1e18d429484190f021aa40ba47478996127c03f847b1da21d1c311858b02421d2454d8615197a25b43c0816b132605d4821845328b922ce0e6807f1d6e0094269832d026a1d1c9ab8e91011a277c3e7c529138d1d1e265849f00fe32dc7684731839a01fc24f8e7b149a48f45c98731282e0dec7688175153643b43f7896d1d22264c6618c548e6301fc75b8261065a56bc24f847b1da21d248768e91027a166c0bf92d5198e155c0ba87510d271fbc64546658f12210c39845ad93be3ca21bdc4d31442320c3d6426b8c761e0428641cd949a48f40e68e69172616b4250837b01fe3a5cb3c8ef50d2607345c985ad06f61284734923d149a03fc74b96791dea1a9429c86a509a61b6c14788b312ba1c840f9874704d50dee2d684a11d9a39a40e68b9301ee3af41258a4d247a0dec332869301ee3bd43e796791bf63a5a332ce69039a2e4c2d680f709a612841bd866508e90dee00c8121025a3a5c9dd960919763bd41bd858b0c4207640b58cbc8ccb1a9429c851f0032128475e8ecd04962e4c73484d3149a48f436d87cf09f24eec74b858f246a257434285e512d225c44cc88f1151216ec30f86371df61e2492b886b0cca2b0615495b90c2d2a2640c8825285a3bea3e7c47b1dea530cb3c85411d2e04dcb048cbb06fa2a222d6ce69039a2e4c2698a4d247a3a043e784a10a52336c2d684790d2611ec77a96790a823a5c09d92e12c1a2bb22d6d23d149a39a45c984d319b62b04255968b0b5a22ce26986db051e275445945ad9cd23bd4b3c86210b5a3a5a560ce81196e2b043498ef499b71b6c2fe873b1dea162c31085ad8b5a32f2560ce8109a632dc77a84f9246a1a9436d859d0a760a3c4ea47cf9d7a3a040128ecd049639a401484eb039a2e4c2698a4d247a00641968135196a25a425084850d0a14a49958ef526ae3a5c0b3808d12ba02bc34989050d4a24bc3ee87cf02a61a845604247a656091c007851f28de080a66ac51f0d2611e207fc14d01ee024482493ff01fe4b9a0e6ca4d247a11ec0e687891a6e3354a0b8e691df63bd4275802909421fbc57a8541090631544b6851f132642fa66ad5af00321d4426b847b1a3e04f42cd817f198e155c75e8e811df6335477a45e18aba1b320e6c4d7149a48f423d86db1a6e34d44268155282e1c7433d86750a061eb42f185e10a5a11c44e68cdb07424ef4a7d81cd02f9336e73484a119b534de18e85369a6b56bc00c84d708f6347c09e859b02fe4b5466385571d9a3af47408ef51df60cb42a087831911) (ReplayFast.packedGroup 6 0x2b3456d4321909a194a0e5c07710fe07348db82bd039645e496f8e370e361a942ec84a729a2222c2318df10961072e03b862f0f420c1442e887f039a46dc15e86ed1bb21fd419094af1af2222c5658a7108aa072c34d8837108e0ee4424852d0f7a27348774849a506300c98987c4877307442ec8a5d0aea34ea0e5d4af1af246dc8de8551077235640e5856b14b9115626992310b723912190c87f10921fcca89428b85161c6c8bc428b8d4a174432941cd8f420af431781cd10ba01dc182887f0cae01dc43f828b08aa2014aa98bbe851701dc5528304839b1e8415e862f10fe01dc0e6828b08c6195c190428b8c5e0af43d081cd0dda376443f8077110e2a943a8880503aa075c1458437005e475a145d28b10fe29c456584d300ee0a2c27f8937262630c2402c4d310fe01dc10a887b0e3e062c1b1835509fe0a2c12d92a4839b01dc0e68e370feb0d2c4be80bf01023b520e6c1cd0e162a920e6c4d310fe01dc182832110b6112c45087f5100a07321b5c87f1af60c14190888106d635e23d0c2bd10fe01dc16c42bd857a18bc43f80770f021e8442e865706091e8615e80770edf4bdc451436b900a0dac33d94e6857b0af43b7885d0c5e21fc03b83050f4246dc43f94af177d1e863768dd910fe01dc5fa95530f422f825facaa508aa2efe3f78d9c8f5f19fca0f445590fe1d42182c87f1afa554c8db87ae857b1e04317887f00ee0af422a91b70e360c1455285d118050c16387871b09a621fc6b787cb1af2222c18286bb178511563178781057a4bdc3768dd910fe01dc4438bbf0ea22f8422a844503ae0c146f192e697c3134c43f8077042a1f9c38f803717c12efe03b862f0f022a94443c87f0642554c8be88a0864321fc44342bd977e0c8455285c50ba201dc15e915f1c8a13fa552c87f0ca50c8643f8077177e134c1908aa50fef1fdca894be1939213fa5dfc4d31c9d221e44387af8f421eba566cee3078a1fbc67f48a391463aca552c87f110e1bf48df8314911b21fc446845e914701f45da48939d12204e780812b1d3d203e0408ed08e3f203c43a8811098d10d632b8463086a33ba356c25f2b1117ce9868ecc88bf0c84620418b90f652b40c54437822e117a1f4d30d1da90f963568c3c85b3204c5df428b8e3e01dc1f490f50516469c20f90b705b238e49ba835700661f6c1f2936d086e02441a243b99afa2d5c2f98d58876b13fc98f43b387662a945fa83b517fd0ece1d983cb077231b21d9cacd07662afa447c1351725223661e888d1811222e44786fd1116228c4498d9c91171bf44478d03111633fa429c3c5077232aa1f4c71f17c20fa426993268cfb04ec08d43e98e3e19f40f590f5234e0aec4068853089e51141f48d5b28b52f86426932e8c4b4454312911a97bf47ac32986fc95b72c8468d8ada9793349469488811a4d1c7e145871e977f1da43c190b48f4321ec43a83550f421fd25a1d4d125e51c7e33f871e9633053407b955c955f13046fc426b899609aa1bbc3771cd1159e31c85668cdf133c3374aabaa2a07b230ac49d0c2919b6267866c8def436c37b423d860a08f2113d169044d27962678be0837754040dd49218fd624823e4c59b16310dde03f8aae83630ddc0d846b58f1a56c22cec4df0d690bfe17f8aaa86631f2419844378fae10da2a5c59d0a95177e39485de92bf5664a32494b89a227923ddc4cf0f751cae3b2872a8eaf01dc3ab48ab8996257a204c37708110d76019835c8b7311c42dc454b812e152a44cced9025a3a522acc7a30f62214a156c0bf209507fe12b820f03fe54ba105c04d113248e206bc02f00e659141ac836d01ae0ab410592e68a373ba473f812b1d2908b628d855880ef08b48c288ab045a252c03b930f0d5115660718558961b01fc5ef8e3c844f27448bb8226871f13d401a8aa7007e4514027433384ae0ccc22580fb071d22866bc88a11af502d605a86312a65221e6be8d7b110e33ba569c4f5006a2a9c0279081041e038ca974abb88ba4934a624ab7961a00621b0c8d906c22342450c8811af92276448801891372b3cb0f403d807e00f244ad60700451ebe3d788951afe22846794895913a226c44a8cf088472bac55d8ad28763108c55b8ac307622ae2576c17500fe39ca35ec6bd186a35fc4438cf0954f1faca744a89944630f42b58c2494af098403f8e6494ab53dcad145cb8b96295c66245cb8b960f0c1db8ca88b9731ac1d88c7286970d2c151c5cb01020a8a1d5d52b19460eac6694a4da25a4202510c8890031252e956822c91233bcc09a8e8091133334779488390d6193c46b46fd911e464c6bc888d19dd0eb61d686fd112231dc1d98cac842b220c10a91911112225468348ab8d3a08b23c5d265288e492a1d6c42d075a1bf201ed41b007a42023acc7ef02e91cc6040813304c11b6e32081748bd3132c5a1451588524f5a26dd1e71d0108162c7812d040910163f787cb0ca635e216ac02f006e13f416a85e9080a01ca116c2ab04590e263f78efa869733d4734422d915608b49e384da845b22ac27a8035069601dc36d84d311de1294398928b254a4204248878b03e20e2406c822d233e57ec3ac44db89b613d425284911295136e36d84db252e4bdc01a88ef094a1454840803f0e8d271e076858092bb58a48ce88d0915722ac1a5807712ba3dcc851807b2095)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8f466e8cff0aea28d2489c02f0caa18b4489804917860bd467783f1105f045c4174913808e2974a8b83f10479036e06d8ec8908f19c45f547a7814231f21bbc4a11ee502ce1bb80b2891b373c6e5827902b2281c00c437792fa0dda1c2c2190e2d02ce05888470166530c29a8eab1dce3a043bc84a10a8203b46888a5308e252540238d5f1ace1aec5de42d5855a41743458d6125865664a8e40b381660dda0c3c5510f4a1edc49b86828167211c05894f7005e3bec6e78ee70ef215040c382d5016609e424640b3a536300c33c850309a2244c49b8c252632084c10c93630046012441980b30bc50b566e784d108e6126c60186691d7a4bbc12582d513ce3be20c3ceab0c5a3b9c2a084e70ef2134474081e51d2e0e1413c818700310e167558ee709ce18b42a08e8103ca3a5c2cd80ed09a211cc24d8c030cd2282494d8913126e3094529821304320fb45de83850f4d28267738ebd0496279c4408ef8891b123400c49e7a79e4d3a49bd64b0aae0d6407187f9042630f42ba8a229227307469882132a21211e05889130caa530c42386212cfe3b9a423c779108d244e32a80b11de6188477387790a8234ec6ac964b0aa2155c52e87a506b215d43fc8d78921f25a49a7429f8caa415c7e68779053e18b4076964b14b904568d98b0f022923762c584cf0c4220ac2db48b9825e2822446d19f0185220627e923490db15047b948578a8241f2424d02512263e8a423c655053d1ffe8f9886d1b6e060c215c3a308550af615e94c30aae11ccb41835909a22b143fbcef30a523a023a0c6511ab1189602580310aae1aa41dcc541057b3444529857d1acd0a7e82b90f70c5a59320acc2771d7902c615e83b921821ddc76880b125be37c4ad6918b28a604847da8ff922f242e4717858f04e620ac4a0849b094a54dc31240b1a18240dc058903709aa1ddc266829f12fa4b7c02e90b92a6e429c0ac814702ba127c7da8ff91c5e03b404686430a1a260447f964f051241c2253c4a31a2d0ee615e807f094e0ee47828f910f0a462c96f8df12b5a514c4be912502423f6c80c80690946163c31243b9857a1dfc03f84a7045a462c96f8df12b5a514c0908e2f07723e2478f8f330b1e237424d84a50b3a18921dcc2bd094e01fc116918b1be256b4a2992df024245e4139897d0512128c717877f07721d0436887f7069e0b844e29101130e1a8a3fbcb8b21191d065d791271fba406c338808d0a5203fa116c77f00fe06b46eb8e6d12fa00bc775849f0e823b0460c95691e0e1a2c0f583a7004634841168d610f4201245e980f505ca274c62f47a1808e298c2af856b1a8a46546ca474185c248ec783471b894a00d44eb93c71be64204af184930fd212ec261847508e6197434084b522d64b5c28b87bd263a48141b483a501ee026a387c4a5276515e601a84a525164e442b6d40d2101158632887ad285e0a9c6158c130ac215b460e45618ca21eb4153942f182630ac2bc85611446467c612462faaf624c400346258c6a1836294841889631ffcb2744a7857a129c0408b5a894f0af44be8d0488bf27948b985be87731354b434361815e4ddc2df42bd86c242c488c87790772446c77a861b1c5e09e48c5905928fa10bc84282bd0496117c49e82fb05524c1483b82b921f21a6cac4868b121e33e222fc671216224a40a987408797045c55d43c5a8ce3eea1dcc36121623bd4519918b0579035e27e89f500ba4e6c83b80d703450dae06f923486c30d8439490b122321de41b583b924b23bd426a83c5210a466c1258671179634b4a928d850d1643e21e2cef509aa0f2c404880d246d0ee6a968ef486d7444485891190ef23bd426a952d1c5e20ac13c95ab187e2704480892b05124214125867113ce2f746c78fcf2312416411e842f1a010d861b0911b222242c488c877906d649647178279078a42148cd824b0ce22f2cabd8c33137a0a9c1dc896709aa43cc89b8f812a4a465424d804721f23634530856b17f50f167248e47078a3bd21e5c85722924a621e2c4d524b21b9c91b81eb051222e440687a521590ee626a84fd00ba202c306914921e50dae40c90b10ef20ee484282770ce20b244de914306d6416477a805f11b60aac8088fcf28b23e021b0d11b222242c488c8779223a0d84717882b04f230fc1e29085054e092c3388bdd1b1e086c651832d1f9e37c411e8655171d0f1688e8361222242c488c87791c5e09e44158c3f05123bd21b0c36106d619521b0c36107733bd426a948086c30d841b5d4531de90d8677a90b1210a092c88c82770ef2416488c90850ce2444431c8d6f18562f0c8ce836107e24b7a15ecf8100f64162145caa510fe01dc14582d9057a0c8642e862b06090af615e828b039618ac03b90b510fe0b641b5884d003210c43fb8cee857b01dc43f828b05b20af442e91eb06090af603b887f05160b640e584d30c4a0af477c91790e1e101215ec07710fe0b64443428b857a2174315807705150af60e5807725ee3be2145c76906090736269942729cd072e43f81cb0cae072c03b887f039a46dc3d082bd09a60a2c42e845506422a942eb85d10b8a2c94601871b0d66117c27f802f0772340c0eb91d7086d0ee617783c504c10a2e43f828b00ee46dc2698321154a175c2e8875125e6300c38d83b922b21fbc5908ca1187a0f2c77143b9911a) (ReplayFast.packedGroup 6 0x48464a90128663195488990fb0a82416c31690870082092c2508d59177614ac687876d008a3e0c91d911e8177416c09f90fb094202ec8dd80191096590205dc13f21f6416c25085410c5a135488986550a563e0c017805d290202ec00c842f0796338a185c0350a2e144c550802285ab0b0401c80b125be37c4ad6918b024205447e89013027e444c00c808d21f6490484384e709aa092c65a89691322150431085290942120459d80fe858300e477b423d8ca20554229823d0f5634aa14fc4bb11dd088e4be8a508137026c11a40c99be62234064422181be1eb201cc77900710876a6185510186300a059c55706b22b1201cc0b3007205de38d80ab894a00d4b3784bb092647fc6f9823b0156144c0618476815744b439d4039816602c401c92df1be256b48c5815122f20a2405540bba986155c879821301c502ae00c804102ee43cc23391490176215c2a090f70156402c10bc6710f7505de00c8669233602ec42b854121ee02ac3dd900a817700646b4882b21063f34125832d177a085c644408f89aa4ebcb4584868083530c2a880c321e500e677380b1016601040478237007202ec60185411abe3bec3288d5902ee359c35d857b177a011c52941778702465482a40bb816202cc020808f046e00e410e817703d6088411280450fba008c28b80bb0a7505de23c8ee7097e15046af8c250df209e46b48177003207ac53a80f72341087677380b10166010404782370072087411180471655088e05880b30082023c11b849b0072087428f85411abe0a7c14380191de6088c46e8e692b82265a111c02f14aa01248b8919504450a7e3f487e50445087614f8ee70356150408a8a531a620e042b88c891ab2194c46588bd0662339c1e18d68807311c4340803908e20b543408ee70a8208746988bbd22da359c17a856f2b5108762a0811514a634c48b485710e8100e616a821d007209e4773801903d6513c0bb4039984a30745b7855f14460bd40f58e390072302210ec21d053f03dc14f421d843a0b048b487f908b20a1c185433194a634c46448ce7066202941a6430b80323b9c2a08a531a62322467385710786356445e8d6885ab011c8ce82c1822a3b9a11bc55703d6038a047c0b1011e083c11b8ee6847b19444228ae4846f3af433885411abd088e6b386a11ac1083e2ab964b06b20da401886f2811f056402080b3016211c423780c30aa2023c07b8047041e0a7a047c0c30aa205640588237011e083e11e82a71a5643fc845854104962ef2047c0b10186154411b8a6b011e0e043e687f9070e0d5414f8dfb0196053400c82a72336088a047c0c30aa229ac0ac80b1047a0a9c16083f529da566c107808f0b4e3bec3ed833507ee0fac1f086831562494c7218db709fd0b0605880c30aa20a7a11ecb6f184a092c42b423782b2467411b94a515120a9c11e8d2b053f05dc773423da1fe3f542a08a531a6202946444237841e1f6c1be821b0d06096c330865f0581083e5449673019504562a08a531ace15d469840c38f4a5a3a020c0b30162030c020811508ee2cac9af83810d6d045605880b3018601040288681022905de3fb85411a6104568b6811480834f9c0bb964b01ee0104107847713b25a2c8e0830a841f4f9c10c820f161e08dc773848d2ad611cc268823c82ef4f9c14f8477298605da14fd3e7041e32fc0bb423798260f9461b417787723b9a061c29f01864f9c0bb9151046e0c2a0bbd3e701620af405940c382ee1e8c32e80c305aa45b435342d58186014214fcee71d7a092c2508ba884470f9c1d640c382ee197433087b714d61ba405980c309a2479c11180f500824544ab7941906c608e404d84c7053e13fc3aa856110f10a7e0c08ec88447030c268847327ce05dc3db8551016602c41118561077243fa111c5c30ad1030e0bb87b70aa2197405980c301ee5a2c14f40c3a7ce05dc3db80b304465a2c06180bb06fa0d7412d40c38aa2056454482a7029a05f406142bd857a1504773422381664f9c0bb87b70aa2088c23942c184662ba20bbc0b3090e05dc34184d10f4a1f342a88223022b04543534223961e088c14fc0f71dce08f63fb823c844702c425d82230c4908f66988d0b08fa3512111c02f283201d20c1c183073619f206bc4cf1de502ce3bc80b301ae04fe26a88ef246245e495283850b71035e05980b125be048406b8223093608f41568f43153625a4488829f20ae133c65b9679027d0a7e83b917f07f22fe47d1423da5be048403d8f7310da18b464a8f2f20ee4e7432a829f1e36356407685292986592c5254223a75e530c111807b07fa0ab2111c86d06ee344206bd2df29ee00bc06b94c304463804156854105aa0f7432a90570c423562111c18708e2530c017917925be0b0429985d302ba0064217823d0092211ca4a91dd105e088c42b8ce6847b011c11e81bf16da28d2160c02f0caa18b411e804917860bd467788e507e22b3a11ec04714ba545c1c183f1022e11720c3c02f22f244dc16092750096479410c836922a1035e01794f722f209cc96f84d521e64ebc24d823d055a15040c3917f02ba006448980492c964dec42480d705a9244e334824513ce28cc82e4187855a150432a90570c4235640c38d3a847b00bc489917f02ba0064217823d0092592c4178ba119ce092c42b821315460fb211ed19d008e)) (q (ReplayFast.packedGroup 6 0x41dc7fa859302de543448889a5027e2a7c85143d787c200e41e580b1215e118432a897d2066189c2c592df0242428c2a081af192a1d847fa90b507fa27d44d283d688c340cc8578627099e45e413992df02423d6402984ef02e604fc85184690caa1504aa181af129e269437886ef0e050ff64cc954487c30f2c01c80b107c20ff409f918b2b5a42947fb862908d2127402a8593169a1cac7ad809521790ff6058803907960f842c5945304c220ac96f812122f209cc1fe8623099a16f48b189850eee43c21fec49b0a1225021f0d18b215e133ca2992df1be256b48bc826102423ec47fa808d051241b4012832d0f9e501a1e5c03902ea02c41e583e107fa3a9431884cd054625f47658749093a1ddc5d281af12fe260c32a8979131621142688a9f1d221ac483d8e7b0a3e271a0d7cd592c964e1c52e81af16ad10563bb84a687fb05dc01c817507960ff411e8ece87fb0f84058803902ea0f2c765845303560ea43a483fd1cc6020c47c89610872105473d852908c20aac461446199ce530c66e44158e925a049c3877719cd0ff624e86230b162d3465e8a9b1d2205ac4b6813b2d0207644c98e7b0673039c82140c9806a1294055833904a203242499081092e12ec96b847486bb053407b8c61012202cc82493ff06ba48e4947890c87eb05340f143e180723b321e5c03902ea02c41e58ecd07c213441fa8ecb054613346ae96870fe90fd626888ef0af20fae2dc923087c30f2c3288ecd09a20f84252803511de48c4945852d149a16e21f0c2610e9218a41f0827b1d6e07ac3bb8cbf1ab10f863a4877718560f846ac43e78fd2125a1f2d12f25de14d40a1809118cd0f8611b82a687970f2c7668ea504c23b3c49d899712f2162c05a84e1054600bc4be8ecb08c21fd44618e350caa28121e5cecd0eee133418c897d1d9635741558ed486333b3c31184e104c20f2c2528035247e0c6473d43dd8a520e4a1e5ce630c2a1aa21dcc339005e07ac14388c500465124a4143a7aa5e0e3a0e9c56515fd069e1448f4e82a3463425c80f3034d0256921945312ed00e60588039012a392c0a881d3073634141d3821d1dda3c3432886290a821e146ac43a780fe3c347768bfd0f0a194431485411e16356434585510aae15346b941d382a200e468280b1007202540a883a72482010603f83b928a638c496f8df10082023c1e586291fae3e2c847832d0f0a15040e9945519110f2e6f892df024201fc24e84e10c46162c1e58f210f0a18321e5c58b0c464b7c090945309c21e141c181d308e24674023811487734b7c0908df109c2440c7e586230b16023c3c2849b0c19074e0178049105e074cab643a782a20254058803904932e747768a511dfe1e1424f858b09c251c46ae897f1e1625e427e927b0819054609f8223012b00e404a83a707360e9c01c8d05012a0e9c0588039248213343bf84e125be37c40908151011e126c314850d130224a403f83b904923d4478e8f690662054a124c77f09c21334286898123aa26642c58249083214a478b43b9a48237c4047849b0efe138426686290a1a260c4c58981125247548bc827325be0544090804116ee26cc1dc83cb0cd243cc28f8467107221f42f885411ab215fc0ea95c90ca50f2e9368fd9171a42421dcc77f09c21334286898123aa26642c5824908320e0c334926d0a523f0a1a1c79f06850e9e09f80948737462c6824385893a10621c1d13721e6147c24d841886fb3c747a88f691f1a0cb413b8007126249b2198c6711ea10c6629484a307250926abd831916d5025601c80951a0a025401c897d0545025601c84cd0efe02c40bb80950662092431483830c2a15047f882c106f909260588039012a0cc4266877f0c46162c1c28469093a18542a08ba50fc239846d193db130225fc494896712f24cac206800b001a00b4015938d082a44ac36a86d310ca27ac4f689ef03f625d41244385816200e40bb809506621aa21c1c07f1ccd0cc60bb802f066a48ec31484cd0efe128c5d2898123aa0cc42a08d5d1e020b541bec21d1ab10d3677886511dd10cd6017858b247613343bf84a3174a26044bf91d51252259c198932b001e00049c68ec5049619c4b4643319d763bbc13b8671297d080e007800104050256058803902ee1dfc03f81ad0c5202541988e670582150411b8d58866305dc314877f099a128c5d2898123aa00bcab481eb24760e9c65f83310a8235646ae82d486633bc46e38ee91dde4a6c32886d10ff2345c6bc8e3b08e235b20c0c49d274502562c5807f0c5213343bf84e109462e943f0897f12ce25e404a8e67247a368c2348541265610346ae85f50902009c005802d005605ac738885b082a1a14ab4936b03d61d5436a8cbf004636dc43280d3200e27b45298e3d01de0d4204ac4cd0efe2e944c1898b12fe259c4c089990b1600bcab4809501ce03d407b923b030215049959043271a3a220c0c5a91b8e39fc4e994072b12060428d4095805e55a42c585a9099a1dfc9a8849b174a26044bf899923aa259c4bc81eb2476008c198932b081a4e340b58de32b12274c89a80951d12224ca034331899a1dfc6e383311db2561c4138e9513be39fa198cb6b13ca147c2948e9513c639fa16acf0f0ca23c02160ce730ca239aa05dcbad119d00e6058803905820b5482d80bb027e0cc487d92df20ee) (q (ReplayFast.packedGroup 6 0x1164a8741d39d9a08fc0388efb03a6048419c859525a9074e0388efb0c9e373c6e5823f03a6505c26b85952646210400c92d50a3e435c0a78e971d02023436e92ff0cd219fc07f8ebc83a701c477d864f047e01dc77c93491cd213c415783fd1086114c46a885b0eda074c0c38ee709421a2ca39920f0e790ff63278077269239a400c84d3090a3b9c279818723fe48c407b83fc890b01dc77c876d09e20abc6e7802909421a2c242896f127e273c4708c3b0e7a3af442d827504961b2c17d87ed189508fe11f8ecc894f114c327834c892f12948ff86eb257e4a2c4a392a488df114c22fc64f0811095e41584690b1e0a3446f8969132e117a11fc0711dee3bec11f82571df211bc19c84f31b9e372c246c4a509a2252c239446fa69239a415784791dcd0ce632782df08a60d3420485fc85bf28849dd889c84af08fc6e78dcb09f20b7c12b91e11b9e372c24b85fc85bf08fc16f8a871a560ce216fd1e10c9e288423785fc847f3bdc11f848d094e0fd422993491cd23be427882af0da21d9c27980350c9e014c77980d7069a1fdc25291ff09261bac34292bf0e72524c4e58c5313ee313c62d8c4923aa16ac54c857705be1c02253d3491cd2123477c84f1055e3bdc11f84f30032129c77984a52cc62762253c6d10ece56ac4de897b0e721a148ff448d847e373c6e584a708a6220c95d883f22da1232253c4a71dee08fc3bc91e109e6373c6e584bf04af25948228256897f006477b8ef30fee059c4158af329422c8a253c23f1b9e372c24bc0f7091b21ac01a864f094a4c74840803f27ca153c8f9423f9dee4d247348ee7047e120677c847d855e11e6250967c88df114c1a6423f9dee4d247348ee709d611a432780531b9e372c27c886b23c23a5c19c845325760d3440c88451d021fdc77980d70b1e16fc4cb914311be006c367816b24ae08fc2e681e0867313e419c8ef308c313441b54409830a04ec0ef41d381ee05340ee8a0d161618440e943fd896a4c721fac4d106e50f863278185282204f41ee80dd03be22bc30b43dd8b2a0614a0890d701ba56ea12bc4a523fe134401e838f0d22095c24343d78dce1d4a1c9c59509a248d21a6c0f707e90ce62d4886b0c9e13e4373830f8ea608fc05dc6990f461ec492c80bb24a90a0e19581c7050501c6033930d00e10b567da8fb91aba3eba160c63507b907363458c9a80e3019c03b845500ce1bb41eb8dd900ee01c40e681751da236ec3a4865110822f1c3148338839b1bb46ec84d305823c246eb8651108208f429b81cd21ae38bc742851f0dba3a6c09492ff011a19a433f80ff1d810b062d496310dda376416a877305823bc46e3834d108218a425181cd061e345a160c7730b52127403f86290a820c043458d5d269e12ac4b7896d139e23844d487370e7217dc42d82a905ca05ac36595890fda2bb41608841119d0b562d486ed1bb2378c78782d51dde18a42a088410f0a0ce65e881cc80e30f5c033807700e206c676a8ed11d9e3b2c078c4cb1ab901c61eb806709a601dc038816f01e23c1c77e8eeb1d0a128c3c2868b0a5234846a2807f298611c47368d61005e1e8402494950bd503c6038806700ee0f5cb1880b50ee603c473f8ee90c5214a4251858b08320e4c28d8ed914fa1aa2078c77300ee134c0b785410d1606c47b18d60816b3c3c7448f011dde18a425185410a521e14265858b21e210641c986151306204c7718e711316114c19c95ec80e30f5c033807701ee01c47838efd1dd6128c3c286a30d1625fc03f89671cda4ceca5c899d22e21e82038c067016603dc03b83d72c621bb46ec878500e202d46e38ee90c52128c265858b0d4626044c3897f1332238435494b9133a438c12291711d2a01541f083fd0a7214c499c80f087fb1a9433486cd0aba15ac52540f189a6147c23880f087c3280c6b093db0e66237a05ac7850d1601fc6ae8541099635847359171133901c607b809d1bc63c3c6f08ddd1e023bbc31484a30996162c87885410c2a25fc7388979005e2674206917102d602d48038071024208cc8f981d887af019c03b84550795054607b815087973bd403b8ef91d9a1db46e78ee70d16150461d8ebd0496083c6b09171177902c631480b0836315043458d61035f592c2ab8c4700920d643df418789a6129447792310cf60c2c29d416fa8c21a54b45847882a3134c25288ef24624c7495680350a6219d46968497153a0da43a340b3a9864bcc05940b59ab235845298aff039207543478b5119ce102448581b08163150424e830108d2162c895941d12d22694240872f0be902563458b1a80cf019c01c80b1216605bc04a9039016a18c4270907722fe04fc7fd8fb7215215040f240b5816a04fc85440b5812a40e485d90b3099601f405a8f5e812b462c85990bb09964b7c6f895ad027e04847db8ffb2152501c02a8919132e3d7ca6780950602431a0a1c14302a105be03380391da502d61558d5d218d019e01c80b107960f840b78067027e4b7c0ae826120ee02fc03e80b5017e45fc83b84cd030e126c3bb8a1f130225fc488897914663fcc54f8d5d1ff902d67ab8f29093a212a033c16f01620f2c1f08039016a195409f83d7017e45e40c3849b00ce1ddc50f81af1302266449d854121490f5e05f807d1eae15043bb81ae82df0f2c1f0803901620f5c819917f1f62) (ReplayFast.packedGroup 6 0x28fc40c80a123b21d4463e8ef516224c7415e42d1a3d60b42141c11f1de61344b3782e883bb1c5c2dc417d823e136c779411f8036047c24d81dc823f006c41084cf02fa0df407381590b5202743fb86371d7a00941c18dcf1b9603d407d877d0506047c01a92a5070b3db41b19152823f006c43f811e870702742d485fd1d2e1704046937886fb006c1be81dc867328fc60983391a4d0df694582e989423b9a08fcee72b8e0e743298ef5023e59320bec17d003607760ac877d10fe3af41c4824b0ce21b348ba88e2838f092c423916917b505f60be80f71d0105f624d801b0efa05642d4828310424d440d6923d009605f401980311d020ba443f814d038e5a049ff89bb03b90d869c088e286730fec1fb87a715cd0a0e43f801910460a9c14142e18ce20b82187c7ef1b350b863bd88212aca09aa148cdb70e310a0e42a8c3e847720844118edc83bb053443f91eb0ca635ec61581dd0a2a0fdc8ed8bdf2bfa032a0e3c14d277602442d291eb0ca64af44278d7a817721fc42a8ef31a0218dc6bd8653239a0b7c5914071a39a35ea00dc0712692006c0e3918b25be56b46f8813f024202ec0ba930d00fe3e3c79c8f251efa3e542c7852909be1dfc31a83848177071c96f812122f2514c26a813f1be256b48c5801b00e24d2411d82831eae3d6c7948f1509be163c2948635093a106414880bb16f50a0e0e3930d0476071c8bc9453027e37c496f918b003601c49a4878500d20a0c1448f8b28a613547a883310176092c1be4283a2f20a249a487850c9e45e413992df0242514c6f895ad2316023c24d82831e420cac79a42838f0a18d41418f1706563caa141c82b061d02ee32780ba8477071c98681c7047601c400d92df22f204fc8c582e1214a42ec01484cd051242ec852864f22f209cca2984d520de19c41de90bd017713e443582830dce0b3405d42e180e2071c00d823b09ca193c09f8df12b5a0ce48548ffb1f6e12744ef832b132e0b845bd433980361ddc0e391790512006c0e392df22f209cc038864f0476514c130882b09ca04846f8918b011e126c31a830f963a35ec25b919b07050b864b385e521362fea11dc07f0035071e00d807126922bb400d81c700ee01c49a4823b08aa398c76a82f31d96128c5e383090d1625ac4c194710dc23fc497f932308e20f5a11dc0710c9e006c0e386ed1bb201dc9a484d308aa01fc91e86a91ce212743b9868b04760b8499188410dba0f5c238871c85c33fc40b786351ae508ee9a482f308aa193c9dd831d094e39747f88a570c6a163c0968d73083251841e741d3825a10620e3c0712692294411d822f02ea074c0389349247a0b8411d81d300e24d2400d8e7b02ea1aa424e830f1daa1b44461849d1cc600a427284cd02ea179c0d592b108f2530434582a900ca0acc4b4896f12d624444e789830e6e51c440188671fe227bc1f0823d11ce3a44130808d0252040c1c892530d2a2c6c5ae81c5038e298c67c80ef080d0c3e9a491e11d2213e473184e50eee0cac1c98ff085c313cc24b423b80e24d2452881d3003601c49a4877f00fe2bb471e864f061e399c26f849d067239c436883611fe20f8434582e11cc207ac94d83d707b2518434d8c0306d22f6411d43d99ae60f640138045122a0b945e943d9804655a406e87f91ac2158c6ca43d7aa4227621b0c07f0efe13349a4852928e20cac4c08e5d123a11bc7d6433980fe1dfc27c91e11cba0cac2308ff0865718d4294858f02561062187c4f3006a2a9c9a4830f00fe36942468e6a861f1294327863508290bde27c836a83a701c40e9831d1d9e01c40e98175094e01c49a48a5103a601c49dd8c5d04c2006c18e8b9d02ea03dc9a4928b0d5211a426f8635093a398c74880530052163c4f282570e56265c3678ed512ce13e443586730bc90ba6225844106dd074e0e9801b00e24d242538aec83a701c400d934915da01c49dd80f700364d24327831d173a294403f8ff114ae4a2c3bf8e5d1cce01a402a858f08d2555473886e709f221ac18740bb81761d4a00dc1d300364c34a298df11f62462c85790b3099e006441581352b5a45e47fa858f011a0a248368025065a14a41b0401b83a64c3400d41018926519c44a401b83a6462c03893490036448472a8e531f0e445c267805325be56b46f8813f28a6048480b8fd521fe00642c7808d08d213acaaa912316fa0404845401b83a6462c038934925be56b46f8813f28a645e409080190036444c7bf900f1f9a43dc11fc08d02020a24841410189421de43388153049603fc493892912ce26dc2f08bfa803745e496f8121027e37c4ad6934900363e0c87d90131fa202342508289005245e4139945300321354843832d04962cd44b492670bca447c34284f910d60f5a00dd179051245e4139945300324b7c090813f1be256b48c5934905d2006c879919b0a5208fa00dd349231656b46f8813f28a64b7c090917904e60ba404780191056133c327851f0686119c238914902020bdc2c785bf133e265c4e28957228656ac00d816b067210b4224845903a20f64973825b065a08cc1959088867357140f042f79fde1de43388d8e85d3006441584cf09aa3f1c7ce8f1b1f5611a4275802900aa163c3bc867104ae24243678fd316521b9487991491b1d08fe13c882b1a9a308417482f905ee315c6708bb70466)))) (q (q (ReplayFast.packedGroup 6 0x134443f8261086e208c10a86fd10a2175c2e8880d15b611cc6018853093619a4ab341dd8036071c3bd80bb014221fc0478751253613440ee815503fe20648ec85230fde1d246b341ff80361dec266887f0ea21aa426f8641093a1fbc5b18d791b36261c32685d111c2300c33486cd0d5e3b420eec77b10fe098441186a909be190424e87ef16c635e46cd89870bae21444ca8b21101a22b41d78cd0838f3b3405dc0a109a2077405d801b0efa028443f808f0ea207fc00d81c71046206405d877d014221fc3a884d11f5a05548ec85230d5208b42a08c2e838f02ec00d877d014221fc0478751038e25f40ffc02f269203ec11681eb247632fc6178541266e3bba0e3c0a109a2071c0eec793246223bc2dc84f52469071e05d84cd00361df4050887f011e1d440e38641050e1aa402c87ef130e30f44ca82ef1159071e3be80690c82128c5b18a57130e10c44ca93888177006c050808f038e02ea0e8d21d0986082423881eb050e48cc1ed8224838f134440c8823003205548ec871b09a22064411801902aa47643be887f0ea2148c773838904d23bd205dc08f01760cd400d877d014221fc0478751038e4d2407d8dcf07123bd452a8d9d10ba3be20e3c1d1014202ec00d808f09a221fc3a881c710761df46e58dcf1cd23b9c1c48d79094219342e885c51dea4d8c57a82372809074600d808f014221fc3a880bb038e4a6c30f81d129ee4d2407d888b07de11041f983df03d648cc71c8dcf044a07fc72041d1814202ec0aa801b09a2372c6e78e691dce18ac77a84a9245212020e3c77d10fe097a07dc7e714aa062a05dc01b0efa028443f808f0ea24a6c268801901f6214440680bb006a4e44952923111de55a41a282190bb20eca05dc0a1003621fc3a8877d01f6278400c8431017621fc1c48d7919fe19342e881d7050503ee0e8801a8177028400d887f011e1d4494d861f017627844288809101a201c445824103d60d6407d925b0b9e48ac23889a28177006c3be80a110fe1d440ee40a1803602ec05088211d9d028600d80bb10fe023c050877b057a0b4436d81c72692194ca8941c790fe071c42a42d1861e006a050c01b10fe023c05d90af10421dd43f782bd1b36028442a40bb811e006c43f80bb05a2206441082bd003621fc3be864117264d24329888711421f9c52a432f8aaa0cba19ac4a5006a1c6c4eb93c72b8e13cc5538493104e581a197d3e726390b4600d808f05a202ec3be8641003621fc15e81eb050e123c197802f269248ec329818b110e222c42783ef0d020892197c87f038e0c3a168c0bb00361df4047887f10aa0b44266801b0efa21fc3208d7b0ca64d2452b86a9172609e421880591a0226044c381d7123e26549a98a6885a3129469389d70e360c94534931d27ce15f46cd40bb803602ec4108ef2817702ec00d808f10fe0b44050c1eb050e123c0e3884f29ee1e7c05042d18efa21fc15e81d183a2366a15ec55513a245dc8b48c1484bf23143fd81dd8712366a05dc01b0efa006441184310175074643f8388838f123c0e3879f109d071e0f582871bd2123c42780a18f4a1e8c19d408f803621fc050918b25be37c4a29812110aa071c3bd81d104c2208c36d8d7b0ca607249a486db22f209cc047849b03aa3d6c3ac8a391b36097c4e89169199241ba0eac4cd163a1cfc25b90d50a19074600d80a1231621fca298855038e04fc8c586410ef6514c03484cd22f209cc43f885509aa37c4047849b0a1a26044c391d5065e238403f81d110460b4483c41d1859235ec19893490ca5071ea298df10036006441181c720da3ec4196877510fe328c4e8830e838f006ca29801910464b7c43f877d086234040e881d514d235ec8be857b1b35028600d80a1038e1dec19a84d1057a48c40ee88ee857b190443f83390c9a1d2415e433990fe1d44a894335814208bc19a8035094a36ec94592a501f603d41c243358036071c050887f0db63adc7678ecb10420b843bd84cd00b2261c4ca88e11302475424e87ef0ce2577426e86cd114e1bec76a86850d5e216c36785190ea50b8626f849f05c1087610e8268838f3b34050c1c701420606268966e8143071c050801b0efa21fc0c08ebb00fe39849a48ec105d3150415ec751043a30ba0c0c1c70142133400d877d00fe060424d82bd269208b44a9898711c20b4215ec4cd0efa399c26f864105a2591c286418189a21df423981810c824d4401784a328322bc468b41819cce12743208d170c9a530c0c08e6c838f02840e38ebf057a25f446442bd80fe39849a483351d81071e050801b04ee071c4be84a500fe2e4c38b82bd1ce2260435142d18efa092c3f784a30ce21b320e3c2770142006c3be887f05a2126c1748ff1269219043f78653038e45dc6bc42e9814201fc13b801b05d24d2419a822c85d3399c26f82e085a3028400d877d10fe0ba47748ff1093a4d2416842e98142133400d877d0c760af44c080590d524d2419a8eea80b3137c02c42bda3aa0d8448f411f89ca138473640a180361df443f8159023e02842528ef30ea23af41c4817d038e30f42388047054e055443f875109a2300c06184a9050715443f78a671a96157c6b3417d8fde19c46c640a1823e056400d877d10fe05f41418ef309a211cc050835f07123492050cc13054e055457384d108e6027400d887f0672) (ReplayFast.packedGroup 6 0x223c0968b6b1c7a386c72e4219905618d40ea403380ee006c02080190066462c26880df1dce373c7348ef71d02128417b8ef5153625a449481531d7a069c74b8129011a083e54d93991355069e94d865109a203042cd93c121ae14b441986e325824fa43a286668067006400d8077008200cc77b8f83222643ec96f95ad1be245e4250812120263f4404689190a524464327886b051201dc8438025065a1b9c057822511f900ce00c801b0ebe00cc1078f7f1cd2069c78d420f80361d7c10e8219008208bcad69179041e3f3411f900e841f45e441584cf0942088c144820f1f563fbc84286e70a52163c327886b045908de4cb864f10d60892117cef301ae1fdc74084a11056247465b89691dea2fec327886b0a7a27a42628589045b0894ac740338032006c3af807700d237c47738e691de6035c250882b00660b7c4448ef51bf6162c3108a9b0a3e4cb42db4033803220ac01480531be212846e48dcd1b9e03dc394801b008221fc3af82231d7a00cc74b858f2cf2095c77a86cf0da61b54327886b044a265c4f285bf0ae215bc0fd89ed10c629bc45d8a6c844b23ac4b385e517f61a1429e8ac10ead00ce06081370065088e41584a10ce2092cabd89bd1382270c4b3898d22c62fec36685630aba17020d3c08f034e45e210ecee71f8e43dc0479179051241f210cc12125be2242107d679196e3e720ffc59324de4acc1c886cf03fd054e338815283ff07ac1b5874b04e1037e32880df231d00ce0f58885162e0244019929f0ffe0dba0eec8d325da0eb20ebc4df28490746272806b274214320e7c9c5130e51c20e5c4e31ec1071e03b84d71082194406082a1282e510c3d6870525da16642cb949111a61f9433b4195806a13d455383a682b3056477b418b893a0caa07dc4a3065502d6b1880b51e0d029676282af1cc10286460947a811f09e4196824b0ce218ba020c79b00ee1e6200dc04100ee1154052808f008201dc00d887f05b2028401793490c82072ca9b84a3214e430c3f780bb04d642e48c58ed081771a2c4c3898311c2262c90b86cb0cd2091435280490a3e039c2c340a580824c3405286a90082006c43f8751011e01dc16c80a1045e48f476a86410fde35e42ef864d180613fc2e19666814b1aa4047804100ee006c0508ed51cc6127c1848ecf12d6260c6b2408f811e3b34050c04100ee1bb400d887f09a60b640508dd9014a4d240e580bb25e619fc8c28b4301f6375c3f786410dba58446bc40bb808201dc05080a52692006c0e5887f05b203ec8c587511d823bac05d8f0681f70284020801b014a4d2443f807705b219043298887295e544a052c04105a602940208077003621fc16c818b23161d4473380fb1cc202ee34587ef0175062e05280a1008201dc00d887f05b203ec98686a91fe23984251868b1aca092c0ca40fba61a39c2052c07f0143010403b801b10fe0b6405280a125e62d0c07d802f2692062cab481c70f6a10dc40285d11115071e43f8b430ca647aca8940fb9bde30ea050c0a5008201dc00d887f05b202848c5875101f6071c9a483ca838f3dcc7a78cc10d1602ee12580ba81f7010400d807710fe0b6405280a10ea243f47c293490fde446c2a0820f1acd0286269887f014203ec9a491eb0dc2101207dc4d300ee3dcc7a7868b04961b8466087cb017736548b88bda814b010403b801b10fe0b6403180fb014a02ec157918b0d521d441c4868b18c656646ca40fb80c60b4c02040bb80c6010403b801b10fe0b6426980a5055e02ecaf586a91d7a1a2c12586e1051e1c84a308c5f186e2f4c17f82ef22ee0e2467f40bb8082029403b801b10fe0b6400c8431261a018c43f8b930d520e24412868b0c6e128445685e512ce27c2052c077261a3be2050c0771f0a4d24145911a811f4c34020c08f0142023c02080a523163b4a052c01b011e010485990bb0c7642a426f849d1da656b4a298ffb040a38c2020c08f0082028609f822280e3129419740418082006c43f80710ea2462c0508787011e392c528807f269203ec3f78bfd1e0a367442e8f0a80e301048c5808f1dda01048c5801b01421e1c047887f14a24d241748f048083010492080a48083006c0508787011e21fc05292df28a638c442a843100fe190403888251f164d24020912480e301c468040a58142023c528934904923c12050c01b0f06023c726801b10fe02848c580a50ea21fbc528934901f6295488c8d9d10ba447a052c0a1011e462c87d801b10fe1d443f78a512692087488c40a1811e006c43f911301424b7ca298e3110aa20942188d01239a18dc6bd40a1811e444c00d887f014a18dc3f782bd0141029604790870036023c889863710fe092c3f780a10aaa27448bb94d1181a2e2450c8bb3014a3f42050c08f003621fc6bc865326922942047c08f2482023c05080bb045e071c26888ef2462129401a928b254a16e412890810fd6467c8229144838f02ec050801b10fe023c3a8929b038e1dec0ee802f269203ec32095692a6e07fc0aa8225093a075c40c821511422f240e781d083af21fc3a8877b044a0554320934901f6134410c81d6844b21fc9a480fb1c1e429c52a87ef252a42aa10cc0630c821dec266887f0ea201644c091d50fde08bc6bc85d1180619a43b18c0f1da9075e6cd8523042a22846b481d70ad629a20ffc77b099a)) (q (ReplayFast.packedGroup 6 0x31c137808907220424748408592fa00bc9a4801b0f2a06bc036804100c61d7c0d58e151c2242bc56490a3216a42c42c586210a824d3c4b4896f12da26644e789a90bee17d40b5885f2b120aa48d787391aae12b436b88cd010a339447b81fb079102ce00d804f0f2a4c34059412d865a150464340b3806625f401793490036013c3ca81af00da01040a880b30316126c0968e2f1dc63b640788edc825b134c0b7887f0ebe02d406581710996134c0968e851d8247bc47494e4825b43c44bf8967017604d49a78e7e817743c44c0899909963574a038e7e81670544019897d2692013c036801b0f2a0104a7680b322e202ec7178ee3019603c476c40bb92fa53b48b89349016602ec065c75f1dd23bf478086290a824d3c34583011aae25bc46682e6817725f48719349099602ec44c812d20ea357474f40bb98ca1d7c4be90e32972126c9a480b329da03dc01780bb21e2032c4bf827512ce3aec9a78ec481773c1c77591ef1d361a8c05d858f12fe10644b3928081971b84122875f0c4643c42c58981130e10644cc893f0a3e17a435288190e26467410d85af019649949a694cb04de077415492ed03920bec63783c30aba2fb20c5c4d3005e4d44026847508e64bec8a8867b0c0e08d20a8c01902a2013c019897d00361e54269934902e23af477c8e811de63b9c77a824b196a243a0b8d2f3068630ea0a8c0190066013c8718a2112fa006ca769171048a52e424d8795269202cc3af8c651df23bcc7738ef51d7a1a2c4f385410c4209d4611866915fa355c35281c929da03dc0179589046609749a6802301720762027c2ab0067013c0b8804f003600cc09cc4550f2903fe26992310cea03dc98e813902a100ce00d8041009e00cc13080c100ee13d48ff8743251a03fa027c18b23161aa40198261009e062c0d3801b0082194426887951082435c06f918b1daa48f473d8e631d220c24094808d169a25a476888ff18764c8c75b851f24f9069e8c58ecc8317013c00d8795261a00cc027818b0d523b547678e63032b1a8c95583088317006c2f98794809f013c268918b00ee00cc00d8a511d9a010426686a90ebe0bdc73186151da1013e03b803304c2006c3af8041009e4b7cad68df10242062c0eb8195217642a424e8ffb06563eda0cac07722f209cc0c5819510d6193c0d38f5b214a3ecc7fb808d051212748bc827320de1b9c3388025065a08944de88fd12fe02bc05385711529069e139822c832b06547af90bb215243042658614832b13341168f5b214a185485c418b80ee3d6485790a321663ec47fa8053005220ac26784a109d614a42c7891904ae16fc85886cf046d013e019801b008201dc130875f1da6013c8f0818b03ae2e742518ecf1d2251c44158c5d0c6a163c86a418b80663b32027c0331d9a2e7400d80330ebe0c647684033806600d42528171009e00cc0b8813f0036030403b84f5008247fc3a1928d1f5a03fe07f8194809f013c0c541a5894a00d48ff95e306a60a7a0cac4f523fe1a4401a8aa7094a420401f813f01560a9ca92864f23c21bac2a78c0102ce4afc8f9838f25e24f9c1e092f90eb5062e3ca801a82e3129426889d911de16e426888ef0a5a14cc3c980350036030427a8aa726f9013e2698187246203dc0a88675009e04e62798d2d23fd03fe38d80a5894a00d484084f50a9e1bac95f819480d318a48f64033814a462c7d68069014a462c03f8e6700361d7c019879500d202948c580410ca2134c42090d701be01fc91e8b0d094638f473881a50d1630ec73081db04ea092c1968b3512d226dc99d86cb0ad6158c5148c79008e2e12052c069003600cc3af80ff00fe02947b28ad11ed23c5c24e8a57065656b479540a5803600cc3ca806901fe01fc3af80a51eea128c78c8f7b09c60cac79681391ccd029600d80330f2a01a407f807f261a137c00d879509a61d7c2518e5b1fe248f47388529026a18d4a38868b083226044c384b7139e1ce461d82e5196a029207fc069003600cc3ca875f1be201fc7f886a905e6128c73884cb0c6a3574a388e6d12fe4eec4b38e5d29824cec2c78027017615740e98a5680d3006c019879509a6010400c80692316210432890d701be3a0473484d31dce373c77c8e97094204a4046947312d223fc4948c3b1d7a092c0fb40df8a6a567a034c019003600cc3ca84d30ebe01a47bf8f851ee637bc345837718763d3c12580df02de3c6c0ed832d196a2e1c63d8969136e011c99d86cb0ad628aa06fcdf11cd101a600c801b00661e543af930d09a63b9c6e78ef31df21a2c25084eb00520abc48a9473095a12dc4b4896f12e230ec4cc893f11c223c475e806b04ea092c0b58cb505f61b24740842d0cd203dc0f081d90d4a187c0b84033803601043af8077006601a48c584d101be128c03f8e671cca39bc6d48e5b099a0bdc7368ba5130225fc488892902a639840d38b0d03fe3972034c03300361d7c03b806900fe0874ad68df1045e03fc7b28f691e56062c78b422f9ef23e2c79a818b1e4103fe8bc827325be048407f8f75045b128c10c40ffa2f209cc96f812109aa37c4ad6849d04323cc478e808d051208642668f5106620094125832d02a603fc59a892d1302240c28682238ae2029a10ec01b0ebe01dc034803300fe128c7358b9d1cca39bca38863504f2260410c899923aa) (q (ReplayFast.packedGroup 6 0x273410341f7a5da1ff4421840083bb1e3c36141d38a6a1d320e5c6291e09072631491ee838f1b84142965d095d06be0d78b1c838b134c370828f14be13249d48b7e836313940e541af89361bfa0d3c49f29c9062e3b58309093e4c820bbc81902e31b84b0941598f6214920a8c09126364b2c9c940ad88a20c3200bd12b17c6005c40c8789015904e63b284cb1cca0c7c31a926b00b1047e7368981051a571c72e4109a5ba3aea07fd2dd1cdd03c677792f72219036e26a880b1072466c87940cb905604d413d81d4819309ec17040c7a78a4ddc9ad40c19e6e01dc79a40bb9ef601dc7bc40b582622cc408340ab848a5732052c9111332049ca1b93c5051a0424a2085270a421b5c36c879c80d30a14100404f873a02440a094bd27fe11fa026c02f105a20bc024403d805e065c36f8b16806709e477b401b8b424ec2003c033003603040208453009e001c2688155108a1eb401e81c7015500f6003801b008200cc0638794800f013c026801b008200cca29875f000e4d242378069030e006c3af803328a60134027800726920104237806901821e54052803c80d3128c05984df00d23fc473d832b1d2102ce73f8ee91cce3a54042c4e5065501a626f807f00c23fc2003c04f000e061c0bb40619cb60cac72e4007809e0134019801b0082114c43f94530ebe001c03b84d3108658c40b784a3036202d4030802f035e032c0348eeb01760484059851a80d3514c251963100d23a1419580851d3501a626584a321e225fc4b383012656002ca6740618066514c026800700ee006c020804f10fe02d4354807f1fe203c47364007809e0134019945300361d7c3ca8b9d0946001c7678ecb1cf63b44a9b86150656398ca458e90800f006c3ca82ab000e00cca29804d00361e54027875f023e128c03f8ff11c7a0cac5978e5c800f006c3ca82ab0066514c354804d0066514c08f84a3173a013c00d875f00fe3fc471e8a511cda01a4730852928e21abc2a082770ce205444c089831252262c003404f803601040198b950036010401984a70066053407b804f263a032403b80fe809f00cc026945301b601dc0d8803301b6006c020804f00c1036e019801b009a514c3af8795173a036c7658ed10c2a037e1558e6281b7006c3ca82ab00c3006c026803328a6010425184530ebe1aa408f807f1fe25a04736806902d61504a38858b00c1013e3dc8843009d02ae1478ab50d8a100c1ad91aa810b04ec059404f851e16bc06f403d806a13d4553803c809b006c0199453009a3b9c09c803328a60134773801b0082373c03b8335007b13d48ff86910e86129401a908108a6030405595250c9e152425e8c01106a26bc01e875b07160e3a026c01b008200cca29875f1d9a01343ca8ef909a6210c027934903163bd40b88ebc809f00cca29804d1df2006c02087951d9a1d7c734841d1d7a1a2c42184d304961b8414787250cd2128493f9472809b0aac019801b0082031c01994531cd2373c00d80410182013477a864f10d6036c019945300360104435864f00ee3bdc76684530ebe3af40ac824b0ce21b9c2508225137a26d416486cd10322ee2026c03328a639a40268b2f009e3a5c2fe8e81011a1c9c8a0404d8066514c7798e691d9a006c060804d009e02120c5c01b0f2a10740194171849612844f386690dc2291a06fd4ed1036512a06dc6e7289a23140f582cd06520a440718616818f134411040b3851e53e2050c4d11721021674b89191d01013e6f88ef31cd232e474b404d80ee56b477b8ef31cd2056475e80d70052092c338839d009a3a043fb85410c4212849958cb712d225b44948993000f2b74003404d8b1656b46e785e708f60d74589849b02d659d2019c08509a2462c019897d0036010432880a1009e1e5442090d7018e0134765897d005e02cc9a481af23163b5476887490d1618a46ab40b3a8c21a6c3e086a506d2389a026c08500360104328804f0f2a00cc4be802f269206bc8c5804d1db238bc771868b156e15046ab9171235e2eec1728c58809b031c042801b00821944268804f0f2a210486b803308221944050918b269225f40ed804d1dd639fc75d862904ea092c1968bef170a1c4c8b886a5191a323c8ca86a119250136050865109a2210486b804d0936076c4be802f269206bc8c580c10ebe037c06d8f071bae3a6c760868b0252023413a824b065a2cd449e8969136e02cc99d86cb0ac615ac55e81c51451036e4be9349005e06bc8c586510142076c4be934901be05c44d980db02424b543148541262e227a06dc68b005e25f431485411aae2beca30869b235e1f0406d86a482e33b1431485412b19037e7448e791d0a18a42a0868b0496355c8b88bba818f02148c58ecd010a006c020865109a2013c3ca884121ae104400c808500360104027879500664d248c58ef50ca2134442090d70142462c4be8ef91dce3a0474b8ebd269e04a4046827504960cb468e40b39366562415482cb05f6451497a409b8ae202ba026c02f26a201343e2915301ea14b404d40a18ca203dc0a780a101bd0216019934912fa006c3af804f0f2a01b40598261010a031c0c5849b261a3b3c13084cb05aa0b0476840c79be23b3ca5c849b21c653b46f880f72692031a0a8c62316d1031e76886e118ba1d7c31190f10b16260420c89110a3e1a94389821b24ca) (ReplayFast.packedGroup 6 0x2fc40f80810ede3d8200dc001005a001c04180090dda37d405b80bb09be127c22784d30dc215cc10e809d00363c8a04ec0070dda376404e832b014a0302041c009005a000404195eb000e139422784d309961b842b98f0f0f02185478395c71d3e03ec00d8e888107001c37680b701e100b600080090ede002a000c0090002001c14286e113aa02dc01680b3023e4cbc97b82db0356138c26984cb010639941038e6111e61a2c24f891b240235743518e6d130e25fc47089670212530473987f3005608143f78e5d02f613740c28b38823f4bdc73340b38002002401680b701661a8a084c2850f1e59749da80ff8cd2091454240b392fe259c18489811332138c05980fe819f03dc9978cbb06b6033a07fc007050a1b8497b84d30996371c76c86351cfe128c06788991d2a163c10285bd1de220649c140cf89a637ec53c8091026e11c498d81c68167001c4cc92f71db218d409a8285099614a47e088ab0b821624778881914be1e3c874402d816e0024000802d0166001c22792f7040e033c00d8e5a819f4bdc24f844f09c6132c04e8d5d0d4601842948e6d130604ec204864f030a262c739841703b102ce003844f0166006c78c40b38ed6001c6f584e30dda376404e84a306560294796402d832a0004003844f00124bdc05b8dc7005a39fc00dc34d2d02134c3708573003500b63b5863509c6132c01680b189461432016c09d000e4bdc3768dd9130200b4052c29b135a4b842d18282805b26644ef8e948037194c2ff860914bd0006004800100234c341a5400b9c6e0d2a000c0090022005c97b80b716f202fc26582071cce069c4c0897f11fe259ca60802700020034545820d0016398412a81b72405002e97b84cb034e25fc4b394c10016138c26980b11cda127c99d853d005600b40068027130e23844c084691cca04cc6d38da91b461bb46ec86e1050a275400d8e5d04a22f3c052401b81222c5c2d0819903e659841d2801b04da064cae589dd15ad005e05b881e802302dc00480bf00fa4bdc5bc84cb1b52081c733868b093e53944c0897f11fe259ca608001001a004473081bb15160832008c4cb25ee53944c388e10536134c00b86cf0ae6004200bc4cb25ee53944c388e1139e0a6c27184d30e720aa4af880119ce619643f784dd2d1230b2004c0b7036202fc003800900224b747854011801202dc0d880bf000e004400b8f7b09be02dc05f8007176a4e540598bb0802f02dc05f800709ca005c05992dd09ca132c7718ec510561ddc24f86350c2a51c478389812bbe26648ea866913ca1bec74f84b7277616dc2948e88816702dc003801725ba3b8c415827b0eee127c33881cf0591005e96e8eee8023514c73894531dde07c4a2987771bc6113c26586350c2a0164783898113320a04ae38e9f13be3a24b4084a7031e06243c889dd21b9002605b81b1017e001c00480ff000e4b7427184cb1dda18d40c54009816e06c405f800725ba002405b81b1017e004400380b71cce1d9436884cb1cca20ac00b920116a6016200bce6702723982008c0b7036202fc0048e6708d21b4427184cb1aba047c3514009832a02dc0d880bf000e4b743b286d1016e06c405f800709960424351898123aa002476c882b169d00263688765016e06c405f800702120954351898123aa19bc4c389cf11fe266425186351b8a370402984e30996113c1498c992b6a2c6415487911cfe02cc80292270a5204ec237868d0d0e3bac124886110be0024008846b002e07443ce80cf01de2522084c0bf0c6a371c3b284e3099604240bc8ed910560c7c4e189c522c6261c4f2850d1d2a126c53c8e7f026a4aba0bcc1090c6a128c33880bf089e0ea46e28dc10eca1b4427182db099614344c0897f23aa19bc4d386fb1de2206440e82b51d2a0a34236846b0f3a239c21c89ff13f227ec45a864f28c2280477589fd0e6a05e215ac44f050238fa0d8c4cb016e06ac31e82b501020d2c03e917925be06c47af8f611eae09cc09086d10eca11a424f81a7163a2604667828d028a3ca216fc9ed29550ad60d582b505a74b7445142b5a5ba0ad43b28708856b4b7427182db0c7a132c05b807d1b4e368c73387090da21a2c24f81a71302261c4bf898323aa273c4b3866f200a1cdca60933b0826003c016938d0a1e0ad42c6893912b619ac32d40b785a602da16ac35707d90b4e25280350442001c0f89009247e4a941b28363034a4b5c696829fad1611da05bc4a5016e4a2c16096630b720a7a168c27f04aa00d40f58e3905e20dfc17e42cd894a07cca3384bb2a490b2e01a84a52cde12ec8ff83c509250b0601a84a512a102de01a84a509e6124c2a7928b2cc64794a3380b708ed0af64be813f05450a864808a8a851718d43218eac8203129401a84f3092615248ff822109aa44dc9d7865d0fb24eac3de403b807604048b58b3285071b8426987250faa1a92138c8411e1d07de14d81f710861e3c4ae90d284d320f43e3425f908209763c7817084a326642c78e2d05190926775876b225509060aa84a8847f505c5cb423784f60d3c8e4830882f323ac272859302f24e34035423584f60d3a117c32d143502662278098845b134414d884d02aa2e7a112c18529f50266140809884431fac1f3421d8ed61e047cb42078ed639c20ffc76b1e0107ee8688c55074214cc296834706b6))))) (q (q (q (ReplayFast.packedGroup 6 0x25c447088f100d60aa4a2f830d01fe02ca05dc6411cda0fd47394099801200dc23d8099017e00ac16e4099801211ec00084a3050200dc26880bb1b5239bc04c84cd0d1602cc6ae94611cda193412084711a2902ee22780090002128c14084e300521a2c0c58309095612b4266896d122a26a41548065081a0c4478283f50f2100ae23d84a3006e0b6c27180bf00fa1c243458da71b461334368867100b2261c4bf89cf11c2259cb3d87370d920934a60822b15dd00560159072801302ec00a8455261a002205dc01508aa000401b92f701760364123886881b3000429a92f708aa1bb46ec84d1109a0a6c0ad85e31b8e1b1205dc015052e005497b803708aa1bb46ec800101b219d433d8285017602fc0ee87f301e2076c6e3850322be13fc32681090c823bc2084cebb117e39fa078c6ed1bb20a1400092f7006e11546e3823e81b34bdc3768dd909a2300c299852d0dc20a149938725106e371c3de81f321de03068d7931481774bdc052400d894a003405d896301b20d5c34b81a48177578c16a92d6802b005492080ba802b00540418001017603041cd90a881830054000808301761e5400380bf0ed6186c078839b018245fc83582611f5e27cc4ac806681e300540418007017e0204338906a8183001c05f839b00fa3d5a05dc0150106002201dc4f700764eca04ec06710fe191c21a40158002020c04e80bf23163bb4041809d017e000400a80a104aa442c3b286d1099a462c0f8803709c6399c6e395df04fe38e45419209061a4dec3c882a9240601443288027016f11c40f08e3b02d633dc4de40a184aa00dc0008155089e3264ada87910ca24fcc1fa80a10de900568c58dc7231607c475d84a3002a39fc07b910b048e14d40a78fc4802b462c33887650da2133401280b71db209ec5478235065a3bc44e089c5120224ac4c394cd174a539400a8eeb07c23a5409482230bd902de8c580371cce1d9426684d1089e0a0404c8e95011a02dc4c094f1174a3bc41fa8eea816f05548ea89112bba20648ec84011dd60e442c9810a8167113c0008155006e134460189d90a6602ac2e8884503c61e4402390dc8157113c0aa94f523b21724b0e8346814b00dc459409d8002020c01b84d1012b01f49cb8e6681070004268801787d623ba006d4671f7a2a82000c0b7000200dc00380bf001a005c04090bc802f00340008037000e005c986818c802f003405b8001006e001c05f8017010242ec266849f0c8653946ae89872172273c27d96012cf5005e00680b7000200dc00380bf01024292006c0b7000200dc00380bf001a005c03fc08107d1005e00680b7000200dc00380bf0102431c3bb800d000200dc05b8007017e005c04090c700fe09844158ed525be04848bc827316f2127c0ea407f801a000401b80b7000e02fc016c0812a5a3b5200bc00d016e000401b8007017e0204855400d816e000403f8017261a00dc00380bf01022de4265802f093e069c4c0897f1222259ca60933b001a1d2495487e3274d005e05b8001006e001c05f808116f6000401b8007002e01fc01692df22f2013405b80bf010209842718b79099600bc15c82890f2a1a6c8a9849b0a1a26044bf899923aa24444b385b50d1653046ae8cf9001a43040d992a9286e3fea016c0b7000200dc00380bf00fe020400b8731005e3b4c3b2879505721a2c016869b163607ac0b28b1702d101fe05b8001006e001c05f9505261a02dc0008037000e02fca8280b7000200dc3b58017000e2de426580bf22f24b7c13981210102098485486d1035d005e05b8001006e001c5bc84cb017e53dc00b808100fe38dc108849f29ca25fc4b3933b00361d2203fc0b7000200dc00380bf002e0204a7b802f057254b41088ed3005a1d944138b2d114a05843ca869b012900b605b8001006e001c05f808108d2138c5bc84cb005e3b4c36887650f2a1a6c8a9849b0d1653946b989810caa0a349548e90803713ec0e24017816e000401b952d0013001ca8280be800300040048f8d00fe42f496e8f008013000400480b7002e001c96e8e6a802f02fc0408f5b25ba0632004c017000e002400080b7003600a401684d325ee4cbc0ff8ebf0d16127c184896f12d623844c186e1050a04244ea8f030fe653c43f784ad09ba245461c82a925864c52016c0b70002005c00d8007220a00b496e8029000e2e7477f8ebf0da21d9412a868b093e062c48a864105523c0c13f9690805b02dc0008009002e006c00392dd1dba3bfc36882368037001c96e8ee88013000400494531e020024a298001003639ac003844f28a600a401684d3053607fc24e868b061225bc4b588e11306042478194f10fde12b436580ab122900b6a2980071dfe00b475f8c990552127cb3e402da8a63bfc3b28007089e0a04251967d28e61a2c33882a912de0c34470953c80370024a2980b700023ba2004c001016e02fc03e80bf01023d6c14c818c800302dc0048001005a001c97b8e71001202dc000801b005a001c97b932f0dda376426984e50106378c7718ec5093e0a1431a809d1d12033c74f82051e1e116c3c7965d276a0c440b885010cea094c10d82bb10624b2c3c5409d8c6a127c27281350a520cb4012809d133e265c4cd9163125e259c48089850bca02bca3886ab0d3e2e0a04ec4cb11561704787881904b9020e37680f0805b) (ReplayFast.packedGroup 6 0x3c2c6f18029099a1ddc30a8f07000219342ca84cd001e0954953824703e21344aef827f150602cc05b8e3924120aec367937b0f22082c84e81e307c211c419f85da801f000412380090302462c777918b006e0c5c5da8f0b1bc23a247628ee3099a1ddc30a8f070c9a002c74f83e128220614112898f01ba185a005c025065a1ddc26684a30252023400585e517f61a2434785430a7e003c057855f014d003e046812904f619c43bb84a3120a23f44e288e1228608d4164824d096e1b54414926f29fe0412005c96912d623fc4c1809b00b10026000800908f6003c3768dd9002a001c05f808100220a94005821124ee39ec23d8007017e02040a489891d22203c0918c9480230054003800f0dda376400891850546084454b4011801211ec00a8007017e0204130800f000200448bf92ef0546128c748884b13123b42008c00f261a0004004800f002a11ec00380bf0102098400881db0dda37641088eb71cf61dac3458643065a04bc0158799108202ac060946117e6327c64783c7119a31d2055c71313120ae4601874929861a6c6434011800e004200ac00f052e003c97b80370dda3764004847b0002134400a884d0536027405f807d1b521b140558535266102ae000800f0dda376400a884d053600dc004847b013a02fc03e92f71b520304345820d015603b41c08069017658a43f78a448183134460186dd0e4902eea3091ab06fe2992055c001006e002423d800f0dda376400a809d017e01f497b820d01da398424f868b09a24bdc14d8ab504be51848b48a450fde348c61c8c9d14ca07e40238bd4813b0a6c4268037282e113c0aa8705080607ec04e836d06b60d9c3cf81a92d020d1a04ec29b109a113c3828155080607ec01b84d11a6e08b429980aa80d352945888c028057326c6488abf28c2174c6014015800200dc004847b002a02fc03e800f25ee1a2c3b5913909a20a1412f8751148a00ac21987ef225e51842ef8711187233ec6cc8303079a01a453b8c9c8057076c01540158ed60004004800f002a091c0ed86ed1bb20a140ee875100574bdc01b847b1cc2399472d8e730d160cb43f78ca1193a4b0c0604015801e005400480010946091c0ed828500524bdc01b847b09c61a2c184818b12d212ac2568911122a0aa4032931500d232f40109197072202740158e7d28723a4a04ec59b282232ba015c02b1d36290c742402b8c9a03646148b55079a4be46bb4015801200544b48308802b003c3768dd900020a140ee8009048e11ec47f861f25ee1904314814b1d8e3a2c784832d004a165404d8ea1027a05fc1ee8185160e241c8e291a90c2d003e004800f002a45e4144802a8133001c04e402b801211ec0078007017e0204000801525be0574130907700fa00ac7af8ffb093a27cc42590c08057003c0008009002a11ec00380bf01024b7c0ae826120ee45fc27184cd0eca009c4f987950139009e23d8007017e020403e8f151e523d3424e864301da023418d401588f6001c05f80811da611ec00380bf0c8612743b284e3099a14344c389cf054600bc0408d5d2cf60b14768400f801211ec271800105b600dc007917f225e479c334849b004e095488580bf00fa190c384876b0d16369c6d184cd0da214344c3897f139e23844b3967b0e6e485c54294c108261fc41158014804f000400791e7093614d4897800922fe00dc234847b09a2030c01380f72216091c18e844f241a2f948ce8d2b09fe154438f861f0f220cf4341865f27d20e542c482150056087408a8f928057014c3958f0c804f1dac015400f800213449cb800900020264007876b253600dc27184a301fe39bc34584cd0da2009c2868987139e02ec39c40278da211ec32180bf04aa07ac13f80b3043e0aa41a28915004e55a207fc4a309c600a407f868b031602cc25682a9122902de54180b681ff11ec03e80bf0946095407f8e3103963a1c32083091e1a25a44b783e111fe238474e95df03d609fc0948669043e485c193856f0af6001207fc4a301fd02de12a95df03d609fc059821f05520aec9bd80b7041503feb3e80bb855202ce12a8b60801f1dac04c80370012000401580b30a0a02ec72d8e651cc239bc012832d04f619c4368834f077a2704007940e8177141430f802b08f607c427184d101763ae47618db31cf21b44314864108f24ac434583091d823b1c15480650b1225a44b783e11222273c7478737011a04a442d81030722494c07f90eb180503fe299852d12961ef44199366817700ac23d80bb1c623a1c0e58641004a0cb41848f0d12d20f8447f8e9d01370234094809b014d02ee28284a30da20c24338967d12d225bc15491d511c208d41a795dd242e2a141398897048a53bc18640b38946138c0598e651cc239bc13d84cd0da255fc1a740b38012138c05d80b31d8502ee004802908f6000425180f109c602ec7188e87065a1a2c0c58309095612b44b6891513520aa4032840d1e0a193406c40f1a6660d242998c0281b3323c59f8695030a063c0ac40bb89c602ce266818a805700dc23d80bf00fa190c0158e60813300dc004847b09c6026412a8293014202fc3b5849f0c861c24266850d130e273cb3d82a92c4d02663b580990012141430f803708f6000432180bf089e05540ef816b0166357405d40b3850200040aa844f0012138c014830912de)) (q (ReplayFast.packedGroup 6 0x3c01b8815001e00dc89c84a30002002c00780770022129404d80352102020c41584f523fe1a44b3784bd044200fc14581f1010a02ac09080a4815712e40a8941b231902963bb882b006e075413d8e6100fa3a8a042c87102ca021204dc08310560a2c3ef81690946021204ac529065a03b405a408580ee2bac570885516ea1952041c0371cd601f47564011817e063401b91390266128c03e8e610eee09ec10c400f800201dc00892a709ea47fc3489525097a4a2c0f884a5006a088401f9145088a4a1c07a95fb0ab648fca3c86e9254a002c04a809b02ce0adc0078e310946108a007c1f100224a94953800100ee1294374803504424a2c01f9145250e03d4afd84f523fe1a44a9284bd0136002c04a84450ab648fca3c9081006e020c050800f1cca39f474984a301090286415809881374a441d183748133059c15b960707622b7c561956f04c60efc5544095a33621545ba82c081073b7475f8e830eee09ec251832d18fa0c1c5f44011a5ba002c0008077002224947748eed0c6a1a7476c882b0eee00dc73384e51d7609ec33882c9138a261c0584011a5ba000434e801080ff39ac77e87770c2901a631a8bd6805b1e3422d886b0c9e2eaa008c001057e01dc0058b9d09be07c401b84a3005a07240088eff1bb639bc782858b15362d342a0861512da3a743c089a91e1a17d4964885b0fa2221490f83a313b9004600581c9000201dc01b8083002239940348e6080232e743bb807f0022185413d8e2e8107002c0e4800100ee2e7401b878d08b60c4413980831cca39847358e6d0eee19c441595651749020e000807700ff2e7426f87770022143430a867113023bf42078e2e805b0004005803700ee2dd40168e651cc239bc034ce73019239aa016c00116ea0afc373800b005a00045ba84f9057e1b9c26f800b00ee3bfc7188f0d0fde18d413588250f02261c4bf899512ce229caa085e4805b1ddc27c80691e063b1c0a5802d0c6a19c43dd93bb1d4101a626f86410fde2d8c4c3897f132a259c2f286850eba216c11d88a6805b3c0c7458ec7029618d4065400b801600ae34e8000802b1e341bc400b800201dc0c0800b2446005475d802b014a02fa015d223000201dc77684cd03e2113c01684a31dd61ddc3388ba5130e238414082bf2b660c343c6824525423bc200ac00b244600dc0008077002a02fc03e87090c861ddc266805912fe1b9c701897927aa2c7a00ac00b000207c401b844f02aa00b400a853525de03dcb4080f3018a06a40108a3a802b00040f8800b005a113c91184a3006e01dc00a802b1cde39b43388777099a18a43578059130e2384ad986cd0f1a1fbc739402b801600040f8802d244601dc0158f05169a380c74e402b899a00aa016c4d109f21654120864d170100ae0aa844f000207c491180770dce0a0415f95b32bce4f54186875f03e601a430a94f51bae4dfca42852d1805005600081f12446134401b80771b663984015801124520902005c4d1006e002c05f8095001602fc2688037272e01f424e800100ee44e438486431cc219c43bb84cd04f601644c0897f1252259c37393d51cda1abc101932a80171344000824701e2002c8c584a300ee3bb475d8ed91cfe133413d86710eee0cb48878eeb0c522e9400a89811de24754aed400b848e03c48c584d1006e000403b800b0a1601fc01687771cdd01fe3bb8e86805b01dc8c5802b001e0cb4887802d169a15043bb8e9d0f0204f42cd817f1e1a155c3288c84805b1ddc782402b8eee3b0a007c7771c61002e8c584a3048e00dc0008077001639947308e6f1cb60cb4266827b0ce2003c73686af16e62e92007caf90001002e123918b09a2000403b800b1d0e133430a910f1d09002e0008077001638c4266861515f238ba005c4d10002443c005824701e2462c000807700220cb400a8751001e00ac6018a6b219e00b43e48b4d0c2a133474e402b801e530c01585d1005a1504349402d9e0a1fbc4118ca4801f3c340078f088057321464985412c7100563c68651192100467618ec1001f133430a400b800219040058ab716ea052a005c00123161904314800f048e03c425184d1221e0cb431486410c3e462c268800100ee072c7848dd31baa19c4005878d192e3a6c63e84712781003e7638b751d8100269f283148003000422a800f0012001c03f80be8003020c0078007017e000400780090059000600780010f2a001c00482bd017e01f40408f611daa2dec4f98098801f0024000800f08aa00443b781f1052e0272008c00f00121dbc0008247001e4cbc0ed92f708aa07c401b800909a2378c7718ec51d120cb400886750cf6140c00a802b01363c3c3a887810fde324c650864d0e0e0ed204dc8410ca2176a015c61f0c8209c42ed401583e2003c008867b25ee00246f180010cea140c22a84a3006e1b74238900906aa4c7c3fc84ff088e31fc3f78f0e8023003c97b80090002378c22a81f1006e300c36e80111e1e1d4432087ef192619342e183b480231e3c97f400f80120004007922311460044000800f2446002405081811ddd0046007800102aa113c911800909a22ed478584cd0eee185478383f50c9a476478787910ea2077c53986410df90036268939111de48c498e86790019003e007800905a5003e00792a70002462c0048eef09be00048c58009176a) (q (ReplayFast.packedGroup 6 0x42c20a4c00120650516000905e8277000482b413980023cba094c0012029048e0008fee823f000480741158002405a085c0011fe90426000907c8207000477340ff800243da07dc001214503d600090fe81e7000484240ef800241b2075c00121150396000902481bf00047d540d980023af2068c0012111032e0008ecc819300046e740c580023c6a05fc0011f0902ee0008f42816f00047c040b380023d3a058c0011efd02be0008dec815700047b940a5800239a204ec0011f05026e0008f5881172174182407f89e61654263405980fe0b6c02c813f00f901fe02c80ab000201fc000808b1b9e3aac76682951391022e00087971d9901660458059013a0b6c8bf807c811700040459057011601640008df11de5022e0458058808b053c022408b800245fc14a8eab1b9e34dc000917f1d56053c7738ecd01ee44bc9f98081a2d2020202cc059261a022a02cc0590136029204ec001013a415a052c00121ee02747a2847d20c1027616d800681370164045918b00023d0c157809a8117016416d807d8002001c7554069a32e566498a405980b201a4986806480d301a402c930d00b2000434582951d9a39a401484a124ce25bc47080011b9e07b475e8e811d56135c04e80f100320cb412f828500fa0e243a8876909ba2fda02cc059015501960008ef280b30164000808711e601a404d80a500023bdc6e68dc91cd23a0477a8761094200a415882b300ca2a6c2a0896f12da25c44708993011625143f880ef0b06595490b408b81d6022c068405980b202ae00090af25ba3bca052c00100ff462c96e903280b301fc02c82a901370004034808323163d0c23c905a8107000477b84791cd101fe038807f00d1020600087290f223bdc1c487610bbd01fe000887f0e521e443a894151dee0e243b085df2bbe05f475e40598002021c47d89b10bce192402c807d8002417c8c58efa80b30164034c001055a462c77340598c96016403480718002001c819406980021ca4a0a8eab1dee1d84345845b1ae645c418940598c96016439484a10d162764a308d1480b30004394849b0f2a4b7477b8e692cfa019474080010c961ca43ca84d125ba3aac3458373003202cc75e80f1065a0362028c8cd0081011611891a4804f001c1a5401d81da12c2008c5290a8d002e16d829500210006013801d0016001c0008077057a02fc04082ab1ebd009e0058007057a009a021c035094a08841dd8180804f002c00380bf01021ddc0219179051213340008027008a0aac96f812122f209cc26a800b000e02fc32184cd003a3d5c24e80590432260413089992c0a05142d68f14808b002c00e800105563d6a013d2df003a002c0038001146641dc8bf815d03ae3d5c0138cce8087002c00e80df000100b627a91ff0d2200d4252908109aa44dc9d7892106161b948cf948f15a5007603e801c805707ac14486f6803b002c00382bd017d00562279681029a03dc0c7809b2825003e3c6823c8017000403b800f0532005401b88150002007427a91ff0d2200d425290810a7a01dc0078299002a128c0058eff0c6a376c0f89009228e48fc94595251d0e039c25e85290306160474e848b132100760008077001e0a6400a84a300163bfc31a80371cde376c0f886b9017e007480482c7005a4f9c0158f0d0fde3464628865300ca063c5a4402b86c60a647768eff00561ad407b8699161e0a7a016c077006e39bc27280512ce2498c07b90490ebe00b200ec00f000201dc01b8299002a1ae405f844f1dda128c0058eff0c6a39bc2728ddb173a07c400e8047008a00ac78687810c2a3c14a0981d92d0204ec016ce8701f63a72015c0371cde01c4034802c803b003c0008077006e0a6400a86b9017e113c77684a300163bfc31a8e6f09ca376c5ce81f100560074021807f1e1a1e0430a8f051ee23a741958e87029a5a049ff818f25cd01fe01b8e6f0f1a4ed403480719e0a162cb3c8cbd1d3a05ac09d92d280d3113c176864f05c500ae007800100ee00dc14c80150d7202fc2278eed00163bfc31a8ddb173a07c4943804922ce039c07a8e872bf614a418992c90ebe3c3402c946915010056015801480c314a44e34015801e000414090cb0732380c15f807700c213d48ff86912a4a12f401a84a521020a640058015051600dc3bb84a300d219540d08d17189a2d1c3c6807100ca4424739406989ea2dd42a78659033e345c3a1861880c3003c14c800b002a02fc0c684a30eee003c000828121960e641cf95e703e607bc701829903e200dc03e8e671b52137c03092cb0bde0f8c3c54015801e0a6400581f1000201dc03482550526326400a822716320b1c16183332b6e1e7c3d48dd1068636ac6f2884f0a5220843f78d5080d3003c0f8800100d2129401a803f25160884041914480d301a403f409b803a21ba034c00f0532128c227800100ee002c5ce81f1006e1b9c14082bf1c06579cad990cb061a4b0c0f9875f0f1a45dc1c88069002216748d886530a1a1d744c084bb1222121c02381e103c605ac21d81210d7a4b347504011857e1b9c27c8a41002101fe0078299001607c40008dd100fe0216252900901070a041cc90ca80ff374403b8b9d006e3ba403f801189f2113c3738281057e579c865830d0042007c96181ef073227743ae91450312039430181e0801f00ac96e800100ee) (ReplayFast.packedGroup 6 0x18c1a54089a2fe064a041c14101520a0404893f52bf216940a0839d098a168c15d811d297a09bc1b6904080d30954168931c802b4ccc1a487dd21e5003610680188013002405a807d00c64e5403481b1001a18e49ca80c903620954278827f18ca07aca8d833718d206ec00c81af10e21b4406b80148013087c00480b480b319c43b087ba802b27940b6962280134b7402c872908aa0164370828503fa134c03180150c7203642d4807d0e52040c34d80ad0d1612844b4896f0a562664470817f018200242b9865903a22f32004c6e1050a134c39086750cd21c8c40c80c905b60a542648a5f03fa033c31c80190266076c28f80830ed206a441887bd2632152c307860108ae0022041c4a10d16485c6b9855d0c02358202cc1bb0ec2036433886d100c6005431c84f10e52016408184a5006a0b2c16686e9004613cc58b808923fe06bc34281270b1e1eec0b681050032245cb10962480b316a40dd80d700c600a402c8083256209cc13d82a90b1e0064afa81ae816b05dc0fc9395016a0a5c0dd40b580fa4e540d88161026203b4294863904aa09fc0f58e39064e02d4002801911fa23144b383ed015a4c7408141f980c64e540344177843e16a4031872903f24bdc2698187002a03640b0816f020618e42948131015a12844b4896f133223840ed80c102ed07e696e816101b214a40dd85a900c60054076813100fa1ca40fc8103094a00d494582cd05e247920fcc02900b21d84056868b094219c44b4896f11fe238400281f90d91087e03192dd00d10876394832080731d7c3b880388437133cad5882b149d0866a298018841b00a4106407d8356018c019807c841b133c12b404d87e20132105c4a113cd010ea7b804282034f1c08040618c720182008c4cf0021081e2678546811f1de4047420589ce570a101d4f7077100b69e3802c80730b6c01c41ff898a2aba0fec1ef2695074e26881d283f7168ca0241f7a9ee2a5a0f9c3230f15078627d880082fb46dc43a88110bb501f600a807d00d205f414b817f0b1606ec26792b103c105f614b817d03c34a9c081417d83761d843688069099e13c4056868b256211e44b4896f0b12163c1548999139e09fc0d791a32a061cdc9dd81850986006442d81610c32187c008414d904205f433894af1b1d033e33d85390d49021e46b843d11b102067df8996802b00540d8405981ae141a00ac00700d2036404080590029005e2df91730b7900560d680c90e5203dc043844f029a0054b07865303ee005a043c017003203dc0d680c90e524a2c2698103015a1a2c250896f11c2033c14281af2cf205fc0f081a92d12074441280871872310c2ac869483c30a1422d864f0f1e0784280801f2825020604081b083b7170425585ba8103020400340878ed21fbc26e408180b201a40b0852901b20b6c394801709a6061c0b78103015a1a2c250896f11c2030404081db010d02063458285264e02042388c1a83b723d449a816101b2134c37682db264e09f41d4832d03b632042388c7a81831a2c3af878f03a2485c26e86cb050a07f461c89d117e5005e06c87290376030408192a5002e129494584bb28ce0b2c192956e81831d8433886d1099e13c402980290942030495883bd15ee07442c7827b02fe116c0d7845f003101662d48058828f051c0d5801903f607fc097832d085e07cc55c41ff828e006445c81fb89b20d243eb87dd2a0d07ce42c961e83db41dc085401da48250540f680b301364c34125876d03020274055867104ee1a2c25086c9136e186c47f8929003200748bf80c483e345fc0ac41eda82a4c340f681810e521e5427881f10d1601ec056819912d225bc36887610ce214bc8ea89cf01820b2439b87ed0fde206442d817500ce192c46741f180f603ea0f6c07b01dd077e076822e819b2d041db8b3c80d301a403240c1894202b44b788e1242d02b6250947281031a2c2508c1080d30164006c1ab06960b6c03481f5014a06b406481c9038a06ac3948255155600340dd81030ec21a2c2509473010625bc15482b30562577c13f81eb11c219a4040946104861b2490b87f1049e24cc4a280cd08ae0c32034c1ab069603640d680a501921ca40348019015a213422a829b0182040ca30868b094251cc4b788e10536134412f870b03a21d443af844c815b036405281bb03021d8433881030d161284a39808312de0aa414088e10d921b1c12280ad03a101a626880d90e52077c22a81030d161284a39896f11c20a1412f81a903a21d443b484dd00d230e20efc4d101b206ec0c087610ce209ec08184a128e600a44b4896f077a475447f892911c212ac164801d242e151440c816103a205fc29a8ba680674b740034001800200ca06bc00101ad07760008a2083af000444e41d5800232ca0e8c0010711073e0008ac88397000488f4019800200620e4c0011b91071e0008ef8838b00046e641bb80023bda0dbc00120b906c60008eaa835f000474b41a980023bea0d3c0011ca906960008dee810f000404341a1800244820cfc00120b5066600090b2832b000485a4193800242ba0c7c0011c2906360008e108317000488941898002445a0c1c001222105fe0008ef482f7000488e4179800241620b8c0011f9d05860008e8082bb00047d1415980023ec20aac001223505460009114829f0004891414b8002)))) (q (q (ReplayFast.packedGroup 6 0x4065801f09aa052431c8199032a006492080ef274a01640854001803e006400080170c7210bc01492df22f2058c3ca804d255200e432a8cee805306ec0e381612b5647d40084017836e067c00b815d138614a409a9163043623742c7817925520fe2000c01f003200a431c800100320ae4920802b039603449ce8779042e04a2015d4f7005e006421792df22f21e543b6804d19de196432a8a7f09f64e9c9b980db0c16014c4684001826606ec0e380012b561b443b389c3151a3f248b1817f001627941c889b9035d00a600c81b1036e067c24a84cf105613544be93a500ae0ab41fc84692af9007e00f930d0195007e00f802b261a006421781330c72071c0b481610a5203b4019968b030e1a54081876d0d1600a2019ca0b11362b52015d30d003e006421781330c72071c064897d02061db434581f70572036434d824b0052059401e865517824d34676402996362b640288b08803f4c340d84017836e56ac0cf400fa78e126427b8a5f072e167c387400da58207ac143833b1ece5a2a005c42f10560f52004c00900d201dc005800980660022005c1bb0012001c0078017001a0024032801f035e2dd40d487750c6e1a7400580d9042e006200fd3bb23c205840d485290eea208431b869d0016036400c867104f6560c10340178012001c004800d09f2003c00b801f093600ac014869d09220b6c14a928d254a4a2c01a80852012124c00c8855116e1114050402b89f2124416d8295251a4a949458035254e0214804849316ea006442a88b7088a06244118098803f0024006800f002e13e4014869d05b60a54252928d254a4a2c01f849104b245140428341003d00a65ba800c803f00640ee885502ce11142114017830a13e42d0921505b60a542529009057e1114439842a801f2be4006c1bb0012001c006817f0c4213bc06484cf0b520304081802909422a6c5a58971035e23c40078e0302c2075c65b400f801203dc16d8295026e08c40f181d90ca605ac948801700d50036032817f001e06a431584ef001203043a881d102061dd4014854109422a6c006896912de25b4073891111c2264c056851f180619a43668245221601240b0801f0146027c65f89ab160204f40d7401785524b22007c0090ca21e3422d817f09de03240608045001e040c0b0801900521504250848312d224a434e82bf01b20c4c338827b065a2d7a004c0090056005c0db402d918a0a4200bc091005601dc0cf80c3029202d409d802d055a13ac01484d50ef2133c8bc92df2a5a09cc144812100320394415808f0ce20b240ae89bd13864e944b3916307f2163c00b40c3a5ba0242060c4f5006a1294953928b09260b04061912c816b00ac00481b7012213648878077012245fc048802b02f2057401682ad094241dc1fc808d25d2083a056c4a10e59024601581b080fb166c263407b929a21e40ff8363236500ae01580ad01224bdc03d807c815b01a4048c077005701ec015408384960422029c0f907160122015c053005601f60048194805701f401584d9221e01f4029802b029600b407d81f10a8213bc31681e503d901f6065805380a65054015405380a601a600481c680a700aca0a805280c72854507855d1421014e015806300a6479c29a93910936040c57c817f0a8a16242c98143035d014e015805300d20602029c1030942040c01484eb02c203b40e481c500560024029817f0c5a05cc2a28a9b0a8216444b68971001a264c4d488f101d2074436085810bf601ac3c687f10a3e216c154841327d6300c3aa89ed045246ca029caf90057014c0c980530012032c0ca8199099e1354015814b00fa056401680fb016a26944cc960512760062016c4d5005a144203ec1730c7204c4a038997027e25e410280fa8057032c26a8009032a18e403e802b09aa0664077855b0ce203ec9ce960502160064373816d0f7625cc3af877511da05d4244943280fb49040cc81590c7203bc04a8061aa5a0062015c1570055014e02992dd00c9014e02992dd0375014e96e86390012071c02980610caa05fc0b9807d0206129401a9081010614c423b92a70185020e6f984a50aa644b4070931d12862d1c5ac8a1280fb128429540618122014c06c86710012071c31c80610ebe1e340d481d1104201f400c843312e6255203ec06301060a0486581af072212cc4d0930680c300240e3863916ea06a40e886590eea01848b48d7880a7133c03e805302fd0246004869d038d01f60b08529026200240e3863902e64adc4cb807d12f20814081405382c200240e3807d00a6040a03ec4a5006a15b494540538012071c250805316ea06a2029c529026203b402940618eea0532029d6150b8e18fa006c48312da264c2c2400981224c3403e8009001a02440a482af033e04fc23c82ac801b014c060800d00f6179c048800909e21ca4031818d031e05640cc86d10ec2040407d81cf094202b44b4896f12da26644e789930e6e041423c80610ace18e4098852905620acc2a187ef0fe2076c1a882de820b00740c940d780be042a060c05300f6002403e87290332052c3ca80670ec221fc32b821c801b01ec00640b582e6550a054c127035d02262d480d7037500360068053a61a0242006c091001213c4029819909aa1b44044813f25be4e74b0280fb02420034085408980120222048c00900fa) (ReplayFast.packedGroup 6 0x19d433d94610026175401ec0191562140c2f1803d0a82339c6728039233a1aac5cd403999d623449768ca700720edc05e8c70807b052c0aa876d0d1633e2009cc030cf62104979807700021c4c46688c72306004cac4403999d228bc2ba8cd6802700640008037000e00bc0098073041202f41d68265227e0444011401389a223bc601946100320004017803700924cfc00981bd180e0f346384035800200dc01780319152000a016c001006e001c0178031005a00d48ce87cd156500d600080370c5a052c01789a3008e56240398bc5098213f40da82eb0bb6000c0438715166d00c6926845d070e268a016ccd919c615742af8cf1295228c2015c00d09a223bc0008037000e118c0ea814501ea00ac01685570cae05ec3168cb0805b4d1c000402b800200dc0ba84d111de1d440208007001a0754231802b131206843bc8cdd19fe15742b78ce70c0a33ba015c1a7000200dc268804111de300ca7b80070aae068c32b806703f6166c9e985da801b0034015800109a216cc01b80070352211483d8ba7034500ae000803710fe00443f7802a80230b6403b8010805713444778473000221fc3a880370082300c6a5802d0ea2000401b804109a2001c15685df036e01dc015402d800200dc43f8041000e00bc3228d790c0a195c3058d6709f616542af84c714ce011c5638075042a33fc33185d703720462015c4fd2a3222043738a6b0b2a01ea006c001005e4e9c00640118f061dd40cc400f89f6165426391870c3a192c3a7801110ed00362688c0311de0004a7b802f006e155c006800f134601cc26084fd2506176c0ad9133108a21348db86bf003b222c001400f89a21f943a887cd17e221142ed82392512140a006c4d1000200dc0038657108a41ec43f88ef0aae11cc601802f00e613f410480030242056c979800d009244cc07e838d051e003c00e8b9905d6302c603855d1809007617782f516ce2d942ae8b70801f000401b810b029601c464a80fa801b1bb4000802f00e613f4a3080372b120ea48ce80470466096c9a6828f001e0dc445a800d002700742af855d144a28dc0098a64803b00742b58d47183e004c66f401d945a28740098a48801b00740068c1719ae004c697401d984e33a46b1801385de073a006c7c30aea28bc50b8a5900c606cc205400ba7c62c9c1f640018056001c1a5800d001200ac00380010162490400581390176026c97780090166031407681468017002c00c800d8012000430d80b08017002400080b122fe00240158007017600040589241024a02cc04d80c501da0094196808d014e2414497801d02a602fc03b809c800300242d4800100ee0274267802b000e02ec00580b3001a006402f81390026236c06240138c7203b40128529018d003600485a9000201dc04e802b0136001c05d8639012a03143bc86710f76004a005c0090b5200043738077013a00ac00380bb0c72026c91b8391001a00643bc800a801b00240f585a900020694057802d091e00c4011809709aa00349b1400b84f204cc00589571f92267c4e18a928067217427686330bf100ae00492dd014900a60048000804f00bc91d8000803f092c105401b8e52179c319808a802f1ecc2cf8011155a184a008c59f1dc1003e370828f2935000e3ca80668003000496e8002800300040524003800202c405f809b000600440628529002e02ec31c801b261a0274007805f0031006e0008003002203140588017017618e429480bf027201542c7808d0036027426793c526aa265c05b8fbf020202aa00dd30d0005005e05f80172b5a04e200bc0c50a52026c2c7812b261a027410d821880230044009d39d027100460588df1017618e404d80bf0b1e4c3404e801111b60062008d5ab23ea19b2007c10723ea56aa001c027000300dc003800102760194001813f09aa4b7c8bc80ff02de0134030819302a21db4345842f19f24c343ca400380ca04ec0c98151261a062c3b3813f09aa4b7c8bc88db273a03fc0908795009a006408f868b192a10bc0c18cf909f6257a000c0070002003c0018149033218e400881590a52032c06b84cf032a01542c7808d278a4d544cb814b1f7e040407d4011801e0664008810b273a032a008c58f029201542678195005e25f407d8a7b134a272c54f814b09f601d4154967a8007001c000801b00be071c003800f0022000400b801b0376022401786d112fa531c0b0810302fe01b4294813108d2501c14e899b0006004c150401b800254b40e3800f0022000400b81bb011218e44be8161035e040c29480550b1e02049e24017aa5a06c2008c00111b6071c00088db0022003ca7b802f002e2c5c0f780c9009d005e46d801700360844101401b815206bc06c82770b1e0154044801b020611a427486711211006e3b3802f09ee12948ff8795059a19c4125801b162a12d4548401b804644fc05c8edb096a11da00bc8db0375004600088db0361003e000800f1c6e032a007c001001e004431c84d31c6e53dc0c38161038e040c0b780ed0d16032420e828f0b5e006c06c86550496296c8a88bc08023000471b81b0801f00040088e230192033c01791f10dc20a3c007843f0036040c0d780a9192a05fa008c0011c4606c2000c019003e00040ca80cb0292066431c84cf10561b4426a801702b200444cf89c500ba09cc3b08700802f)) (q (ReplayFast.packedGroup 6 0x1601b80008007001400c800d0052186c0d6800d000200dc06580290016001400c800f08e22ad4001400f8016003401484d1035a071c0008037019603244ec8669002606ec36e92fb001e26fc06c81030eda092c105817e80271bb40d68001006e032c00680290006002a008c0010556002c29a8028800b0014000800b006e002400894f728fa004c00b929b0a6a0074296853509a206ac0b080c9025e000c27e92290dc601f4016400383761de406481ab0f2a071c581800302fe21fc32b801a803b134401780432462129401d4017802251f40648c3a802751f400080370195004606c8001006e45fc83b82ab13e64c3406f812301a203cc0198002800b00240d58001001600dc002917f20ee500c26c85d30bb2017402689f3075207d40058a3d000206ac00885cb038206fc0098017065a289c9f180d526d1005e31681708027172c0da81c1019a2d12008c02f0d5a044c1318022800b002c29a8004801f135c03f93b2800b000401b80cb03ea000401b83a900220a9c4c4800b147a003c28f842f02c204bc19680ed000a241447e890112ae450c49183d3072205fc31694d9038606bc0b5859b13b6046ca6181030ba61992008c3a903ea002c51e8001006e003c1d481ab02c2032c19681df085e226c5f3400f84ea032a004c009001d002e004800b001f009c000400d85560002005c00129ee00dc00384d1180623bc006835906ca0db400580410ea21194007929b25e619e4281801109fa4fa4371854b002500461ac8001006e001c1b284650082004443d8657003900461b684fb0a961f1a007c359000200dc003836508ca1d44020836923660db433484d129ee004400b84fb0b2a07849f482670336038c0074017800200dc020800710f6195c44580f502ea05ec075801f029d004600084d129ee00444fa401380ce195c582888a80230db41b4835926e607fc440400b800200bc91d887f001a0db42688c03000253dc01b80110c96000c42086750cf6140c2f1800b06b2300c0ad87af288d002e000887f09a200dc008864b00064c340038c03001a4bcc1ac836904b621041b694f70cea19ec28185e30016004c0af81912b11004e000887f09a200dc008864b0006001c601800d25e60d641b4825b10820db4a7b86750cf6140c2f1800b11de0a3c10094cb073e00844e6851d0c0a5622005c36d29ee19d433d850310820da41b2835922be4c34037938b25ce0fb48d580d30016099487483d1119a0ffa008c87f001a0db42688c03000253dc01b8011000613ec2ca854b04d2176a008c4d1006100362688c03000253dc01b802f001a0d9c0098011002e21fc015800300632104a13402b85ae4fc200bc4d111de300c00683632366000401780370082005c16b8ba30ea9005e2688751000200dc020801111de00bc00680130aae0d54003817d134603f408b964503a6222c941814501ea04541bd817a80230004017800d002600dc00380110cad004e27d819d059e01e2008c0010022300c006835529ee00dc017887f108a110c32580130852108400b802b000613f4b22402d8362040c0bf8c95035d00ae1aa836725e649dc389962c8027192c008800d10fe00041aa836306ce53dc01b8007005e079c00192f324ee096cb194011801a0d5426888ef1806000401b802f00320044009864b0aae00b40f38003006210b40158841180619ec1aa87f911a2109cac4403186aa134460180130c9600440008037005e00b40f380030cf61fe4a7b867506c64bcc12d884111de46cc01a81170c9600f40188b98806b0044009864b005a0d546018001006e00bc0f38003003200ae015841f2b1100c604180fa805b004c32580110032300c1aa8001006e106c21284290842005c01593f1000500ae46087af0069005e03388410cf61fe44684013800200dc00393850cad00462688c03000200dc003802f10fe01043a88657002e4e9a006c4d11806000401b8007005e0034009887f08c60754020875100223374016802b274e195a015c001006e001c43f846303aa00ac67f402d800200dc003887f08c6075467f8cdd002e00ae2b78cee802f000401b800710fe118c32b860b09f6165410a880b0fa61acc4284013801a006426888ef18060004a7b8037000e00bc0158013002e155c0d190770b360f940fd802d006201dc97988410cea19eca3080f10bc6043c01a803f0e1a013455887bd102e22c401c804505f203ec0a581cf02b204b40774045800200dc01e810280730eac01c8cdd0aba33fa01fd0e9075a16c499440358e2623341d640318002166c01b8007002e13444408002805b0004017859b09a2300ca7b803715c61774419883d1082043400192892a8e1ef200bc4d111de300ca7b84fb032e16543259323002e4fa42ed85dd2422197c41e86830f7a00b404989f302bd00b6017802326da07a410981f300ba057a009c02b09a223bc6018001005e004c27d859528ae192c99193e90bb6003c32f883d01ba4a4c3414013802600d426888ef261a040a009c4d111de155c015800d08e6300c3348001006e001c0178013007e01c40bc802d006100fe00c849b000200dc217814b1096042c83b80ca8027300c3348001006e001c009807102f200d4016c07725e606dc072801f8eda007a009c4d108e623bc601800129ee00dc003802f005a00d403b92f31082) (q (ReplayFast.packedGroup 2 0x484002800f00060064072801107f20cb40128015011a003407380a7120a24bc0a9400d801e001400181b70ece005c00984a522e20ab400681cc803b4c34003801b800606c200bc00b0095004e0058048802300440ae400f8006067a002c003000a01c2000d23b000100360028794801700bc0004007800e) (ReplayFast.packedGroup 0 0x12001c00d800b003a13648bf861b0002017402d90770512)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36649 : (runProg 6 (evenMask 217) (s36649,get4 s36649 0) p36649).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 49] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 50] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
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
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h44 h52 h66 h68 h85 h98 h104 h108
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s36649 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 Z3112 57),(R Z7345 u104 104),(R u1 Z3 1)⟩,⟨Z905,Z4551,Z905,Z905⟩,⟨Z1550,Z5451,Z1550,Z1550⟩,⟨Z2413,(R Z6320 u104 104),Z2413,Z2413⟩⟩,⟨⟨(R u8 Z373 8),Z3265,Z7536,(R u8 Z373 8)⟩,⟨(R u85 Z1123 85),Z5074,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1786,Z5620,Z1786,Z1786⟩,⟨(R u98 Z2587 98),(R (R Z6909 u6 6) u104 104),(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨Z621,Z3415,Z7782,Z621⟩,⟨Z1234,Z5169,Z1234,Z1234⟩,⟨(R u8 Z2020 8),Z5748,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2777,(R Z7025 u6 6),Z2777,Z2777⟩⟩,⟨⟨Z752,Z3690,Z752,Z752⟩,⟨(R u91 Z1424 91),Z5338,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2245 44),Z5851,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u52 Z2876 52),(R Z7147 u104 104),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3172,Z7400,(R u65 Z31 65)⟩,⟨(R Z932 u66 66),Z4961,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u91 Z1591 91),Z5479,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u44 Z2436 44),Z6491,(R u44 Z2436 44),(R u44 Z2436 44)⟩⟩,⟨⟨Z471,Z3282,Z7642,Z471⟩,⟨Z1139,Z5093,Z1139,Z1139⟩,⟨(R u52 (R u44 Z1826 44) 52),Z5647,(R u52 (R u44 Z1826 44) 52),(R u52 (R u44 Z1826 44) 52)⟩,⟨(R u52 Z2649 52),(R Z6931 u6 6),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z671,Z3470,(R Z7816 u104 104),Z671⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5187,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2118 44),Z5779,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2802,Z7050,Z2802,Z2802⟩⟩,⟨⟨Z772,Z3749,Z772,Z772⟩,⟨Z1483,Z5369,Z1483,Z1483⟩,⟨(R u101 Z2317 101),Z5872,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2931 121),Z7193,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3198,(R Z7436 u104 104),(R u68 Z175 68)⟩,⟨(R u91 Z982 91),Z5018,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1635,Z5505,Z1635,Z1635⟩,⟨(R u44 Z2452 44),Z6590,(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨Z501,Z3304,Z7679,Z501⟩,⟨Z1180,Z5124,Z1180,Z1180⟩,⟨(R u101 Z1895 101),Z5687,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u52 Z2665 52),(R Z6954 u6 6),(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z703,Z3564,Z703,Z703⟩,⟨Z1354,Z5247,Z1354,Z1354⟩,⟨(R u44 Z2175 44),Z5803,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2836,Z7073,Z2836,Z2836⟩⟩,⟨⟨(R u8 Z797 8),Z3813,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1512,Z5398,Z1512,Z1512⟩,⟨Z2355,(R Z6065 u6 6),Z2355,Z2355⟩,⟨(R u57 Z2947 57),Z7245,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3231,Z7476,(R (R Z298 u66 66) u69 69)⟩,⟨(R u85 Z1072 85),Z5043,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1655,Z5579,Z1655,Z1655⟩,⟨(R u121 Z2523 121),(R Z6887 u6 6),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u91 Z557 91),Z3326,(R Z7711 u104 104),(R u91 Z557 91)⟩,⟨(R u8 Z1204 8),Z5150,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u37 Z1960 37),Z5723,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6989 u6 6),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z719,Z3618,Z719,Z719⟩,⟨(R u91 Z1385 91),Z5308,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2228 44),Z5828,(R u44 Z2228 44),(R u44 Z2228 44)⟩,⟨(R u52 Z2860 52),Z7116,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R Z828 u72 72),Z3873,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1531,Z5428,Z1531,Z1531⟩,⟨Z2379,(R Z6095 u6 6),Z2379,Z2379⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7295,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z3136 121),Z7352,(R u1 Z7 1)⟩,⟨Z909,Z4908,Z909,Z909⟩,⟨(R u27 Z1559 27),Z5460,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2417,Z6393,Z2417,Z2417⟩⟩,⟨⟨Z406,Z3269,(R Z7544 u104 104),Z406⟩,⟨(R u85 Z1127 85),Z5080,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1797,Z5628,Z1797,Z1797⟩,⟨(R u52 Z2597 52),(R Z6915 u6 6),(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨Z643,Z3430,Z7788,Z643⟩,⟨Z1242,Z5173,Z1242,Z1242⟩,⟨(R u8 Z2030 8),Z5752,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2781,(R Z7030 u6 6),Z2781,Z2781⟩⟩,⟨⟨Z757,Z3696,Z757,Z757⟩,⟨(R u91 Z1428 91),Z5348,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2276,Z5855,Z2276,Z2276⟩,⟨Z2887,Z7158,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3176,Z7406,(R u1 Z101 1)⟩,⟨Z936,Z4984,Z936,Z936⟩,⟨(R u91 Z1598 91),Z5489,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u44 Z2440 44),(R Z6502 u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩⟩,⟨⟨Z481,Z3288,Z7657,Z481⟩,⟨Z1148,Z5100,Z1148,Z1148⟩,⟨(R u37 Z1874 37),Z5656,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R u52 Z2653 52),(R Z6937 u6 6),(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨Z677,Z3489,Z7836,Z677⟩,⟨Z1321,Z5191,Z1321,Z1321⟩,⟨(R u44 Z2130 44),Z5785,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2806,Z7056,Z2806,Z2806⟩⟩,⟨⟨Z776,Z3754,Z776,Z776⟩,⟨Z1500,Z5378,Z1500,Z1500⟩,⟨Z2329,(R Z6032 u6 6),Z2329,Z2329⟩,⟨(R u121 Z2935 121),Z7200,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3202,Z7443,(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨Z1000,Z5024,Z1000,Z1000⟩,⟨Z1642,Z5538,Z1642,Z1642⟩,⟨Z2459,(R Z6612 u104 104),Z2459,Z2459⟩⟩,⟨⟨(R Z510 u66 66),Z3308,Z7686,(R Z510 u66 66)⟩,⟨Z1184,Z5129,Z1184,Z1184⟩,⟨Z1905,Z5694,Z1905,Z1905⟩,⟨(R u52 Z2670 52),(R Z6971 u6 6),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z707,Z3579,Z707,Z707⟩,⟨Z1358,Z5274,Z1358,Z1358⟩,⟨Z2207,Z5809,Z2207,Z2207⟩,⟨Z2841,Z7079,Z2841,Z2841⟩⟩,⟨⟨Z807,Z3818,Z807,Z807⟩,⟨Z1516,Z5403,Z1516,Z1516⟩,⟨Z2361,(R (R Z6069 u6 6) u104 104),Z2361,Z2361⟩,⟨(R u57 Z2956 57),Z7260,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3237,Z7486,(R u8 Z310 8)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5052,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5587,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2541,(R (R Z6893 u6 6) u104 104),Z2541,Z2541⟩⟩,⟨⟨Z566,Z3341,Z7722,Z566⟩,⟨(R u8 Z1211 8),Z5154,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u37 Z1970 37),Z5729,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7003 u6 6),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z723,Z3644,Z723,Z723⟩,⟨(R u91 Z1390 91),Z5320,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2232 44),Z5833,(R u44 Z2232 44),(R u44 Z2232 44)⟩,⟨(R u52 Z2864 52),Z7122,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R u65 Z859 65),Z3881,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1536,Z5433,Z1536,Z1536⟩,⟨Z2385,Z6122,Z2385,Z2385⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7301,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z3143 121),(R Z7372 u104 104),(R u1 Z11 1)⟩,⟨Z914,Z4929,Z914,Z914⟩,⟨(R u27 Z1566 27),Z5468,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2427,(R Z6461 u104 104),Z2427,Z2427⟩⟩,⟨⟨(R u65 Z437 65),Z3273,Z7555,(R u65 Z437 65)⟩,⟨(R u85 Z1131 85),Z5084,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z1812 u97 97),Z5634,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2632,(R Z6920 u6 6),Z2632,Z2632⟩⟩,⟨⟨Z650,Z3443,(R Z7803 u104 104),Z650⟩,⟨(R Z1251 u72 72),Z5177,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2086,Z5764,Z2086,Z2086⟩,⟨Z2790,Z7037,Z2790,Z2790⟩⟩,⟨⟨Z761,Z3726,Z761,Z761⟩,⟨Z1447,Z5358,Z1447,Z1447⟩,⟨(R u37 Z2290 37),Z5860,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7164,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3186,Z7425,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z964 91),Z5005,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1621,Z5494,Z1621,Z1621⟩,⟨Z2444,Z6522,Z2444,Z2444⟩⟩,⟨⟨Z485,Z3296,(R Z7662 u104 104),Z485⟩,⟨Z1167,Z5109,Z1167,Z1167⟩,⟨(R u37 Z1880 37),Z5670,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u52 Z2657 52),(R Z6943 u6 6),(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨Z684,Z3496,Z684,Z684⟩,⟨Z1330,Z5201,Z1330,Z1330⟩,⟨(R u98 Z2152 98),Z5792,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2815,Z7062,Z2815,Z2815⟩⟩,⟨⟨Z783,Z3764,Z783,Z783⟩,⟨Z1504,Z5385,Z1504,Z1504⟩,⟨Z2343,(R Z6046 u6 6),Z2343,Z2343⟩,⟨(R u121 Z2939 121),(R Z7230 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3206,Z7458,(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u68 Z1018 68),Z5029,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1647,Z5548,Z1647,Z1647⟩,⟨Z2477,(R Z6622 u104 104),Z2477,Z2477⟩⟩,⟨⟨Z534,Z3312,Z7700,Z534⟩,⟨(R u85 Z1189 85),Z5136,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 (R u98 Z1936 98) 101),Z5702,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨(R u37 Z2703 37),(R Z6977 u6 6),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z711,Z3595,Z711,Z711⟩,⟨(R u27 Z1377 27),Z5288,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2217 u108 108),Z5814,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2850,Z7089,Z2850,Z2850⟩⟩,⟨⟨Z815,Z3833,Z815,Z815⟩,⟨Z1520,Z5407,Z1520,Z1520⟩,⟨Z2367,(R Z6080 u6 6),Z2367,Z2367⟩,⟨(R u121 Z2976 121),(R Z7269 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3251,Z7507,(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5057,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u98 Z1752 98),Z5600,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u52 Z2554 52),(R Z6899 u6 6),(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨(R Z586 u4 4),Z3390,Z7730,(R Z586 u4 4)⟩,⟨Z1216,Z5159,Z1216,Z1216⟩,⟨(R u37 Z1974 37),Z5735,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2755,(R Z7008 u6 6),Z2755,Z2755⟩⟩,⟨⟨Z731,Z3651,Z731,Z731⟩,⟨Z1394,Z5324,Z1394,Z1394⟩,⟨(R u44 Z2236 44),Z5841,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2868,Z7127,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z872 65),Z3887,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1540,Z5437,Z1540,Z1540⟩,⟨Z2394,Z6158,Z2394,Z2394⟩,⟨(R u52 (R u44 Z3072 44) 52),Z7332,(R u52 (R u44 Z3072 44) 52),(R u52 (R u44 Z3072 44) 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3158,Z7389,(R u1 Z17 1)⟩,⟨Z922,Z4948,Z922,Z922⟩,⟨(R u91 Z1584 91),Z5474,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2432,Z6482,Z2432,Z2432⟩⟩,⟨⟨(R u65 Z450 65),Z3277,Z7637,(R u65 Z450 65)⟩,⟨Z1135,Z5089,Z1135,Z1135⟩,⟨(R Z1817 u97 97),Z5641,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2644 u116 116),(R Z6926 u6 6),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R Z666 u69 69),Z3449,(R Z7809 u104 104),(R Z666 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5181,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2102 121),Z5771,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2796,Z7044,Z2796,Z2796⟩⟩,⟨⟨Z766,Z3743,Z766,Z766⟩,⟨(R u85 Z1475 85),Z5364,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z2310 101),Z5866,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7173,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3193,Z7431,(R u65 Z126 65)⟩,⟨(R u91 Z973 91),Z5010,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1630,Z5500,Z1630,Z1630⟩,⟨(R u44 Z2448 44),(R Z6570 u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩⟩,⟨⟨Z492,Z3300,Z7673,Z492⟩,⟨(R u85 Z1175 85),Z5116,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1888 37),Z5677,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u52 Z2661 52),(R Z6948 u6 6),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z699,Z3539,Z699,Z699⟩,⟨Z1350,Z5219,Z1350,Z1350⟩,⟨(R u98 Z2163 98),Z5797,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨Z2829,Z7067,Z2829,Z2829⟩⟩,⟨⟨(R u8 Z791 8),Z3795,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1508,Z5389,Z1508,Z1508⟩,⟨Z2351,(R Z6055 u6 6),Z2351,Z2351⟩,⟨(R u121 Z2943 121),Z7236,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z3210,(R Z7463 u104 104),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u68 Z1032 68),Z5035,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨Z1651,Z5559,Z1651,Z1651⟩,⟨(R (R Z2487 u104 104) u108 108),Z6701,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨(R u91 Z548 91),Z3316,(R Z7706 u104 104),(R u91 Z548 91)⟩,⟨Z1199,Z5143,Z1199,Z1199⟩,⟨(R u101 Z1940 101),Z5718,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u37 Z2714 37),(R Z6983 u6 6),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z715,Z3604,Z715,Z715⟩,⟨(R u91 Z1381 91),Z5295,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2222,Z5819,Z2222,Z2222⟩,⟨Z2856,(R Z7110 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R Z824 u72 72),Z3854,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1526,Z5411,Z1526,Z1526⟩,⟨Z2374,(R Z6090 u6 6),Z2374,Z2374⟩,⟨(R u121 Z2980 121),Z7281,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3260,Z7516,(R Z352 u69 69)⟩,⟨Z1110,Z5070,Z1110,Z1110⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z5610,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨(R u98 Z2577 98),(R Z6903 u6 6),(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨(R u68 Z605 68),Z3397,(R Z7771 u104 104),(R u68 Z605 68)⟩,⟨(R u8 Z1221 8),Z5164,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u101 Z1998 101),Z5743,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2771,(R (R Z7014 u6 6) u104 104),Z2771,Z2771⟩⟩,⟨⟨Z739,Z3666,Z739,Z739⟩,⟨(R u27 Z1403 27),Z5333,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2241 44),Z5847,(R u44 Z2241 44),(R u44 Z2241 44)⟩,⟨(R u52 Z2872 52),Z7142,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z894,Z4527,Z894,Z894⟩,⟨Z1545,Z5441,Z1545,Z1545⟩,⟨Z2406,Z6225,Z2406,Z2406⟩,⟨(R (R Z3102 u108 108) u116 116),Z7338,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 Z3117 57),Z7347,(R u1 Z4 1)⟩,⟨Z906,Z4635,Z906,Z906⟩,⟨Z1552,Z5452,Z1552,Z1552⟩,⟨Z2414,Z6341,Z2414,Z2414⟩⟩,⟨⟨(R u8 (R (R Z374 u4 4) u6 6) 8),Z3266,(R Z7540 u104 104),(R u8 (R (R Z374 u4 4) u6 6) 8)⟩,⟨(R u85 Z1124 85),Z5076,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1787,Z5623,Z1787,Z1787⟩,⟨(R Z2589 u116 116),(R Z6911 u6 6),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z639,Z3417,Z7784,Z639⟩,⟨Z1236,Z5170,Z1236,Z1236⟩,⟨(R u8 Z2021 8),Z5749,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2778,(R Z7026 u6 6),Z2778,Z2778⟩⟩,⟨⟨Z753,Z3691,Z753,Z753⟩,⟨(R u91 Z1425 91),Z5339,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2247 44),Z5852,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u52 Z2877 52),(R Z7149 u104 104),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z3173,Z7402,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨(R Z933 u66 66),Z4962,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u91 Z1592 91),Z5483,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2437,Z6492,Z2437,Z2437⟩⟩,⟨⟨Z472,Z3283,(R Z7652 u104 104),Z472⟩,⟨Z1140,Z5095,Z1140,Z1140⟩,⟨(R u52 (R u44 Z1835 44) 52),Z5648,(R u52 (R u44 Z1835 44) 52),(R u52 (R u44 Z1835 44) 52)⟩,⟨(R u52 Z2650 52),(R Z6932 u6 6),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨Z672,Z3471,(R Z7817 u104 104),Z672⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5188,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2121 44),Z5780,(R u44 Z2121 44),(R u44 Z2121 44)⟩,⟨Z2803,Z7051,Z2803,Z2803⟩⟩,⟨⟨Z773,Z3750,Z773,Z773⟩,⟨(R u85 Z1487 85),Z5370,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u101 Z2320 101),(R Z6029 u6 6),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2932 121),(R Z7194 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3199,Z7439,(R u68 Z176 68)⟩,⟨Z985,Z5021,Z985,Z985⟩,⟨Z1636,Z5506,Z1636,Z1636⟩,⟨(R u44 Z2453 44),Z6592,(R u44 Z2453 44),(R u44 Z2453 44)⟩⟩,⟨⟨(R Z506 u66 66),Z3305,Z7680,(R Z506 u66 66)⟩,⟨Z1181,Z5125,Z1181,Z1181⟩,⟨(R u101 Z1896 101),Z5690,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u52 Z2666 52),(R Z6956 u6 6),(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨Z704,Z3569,Z704,Z704⟩,⟨Z1355,Z5251,Z1355,Z1355⟩,⟨(R u44 Z2179 44),Z5805,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2837,(R Z7074 u104 104),Z2837,Z2837⟩⟩,⟨⟨Z800,Z3814,Z800,Z800⟩,⟨Z1513,Z5399,Z1513,Z1513⟩,⟨Z2356,(R Z6066 u6 6),Z2356,Z2356⟩,⟨(R u57 Z2949 57),Z7246,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨Z300,Z3232,Z7477,Z300⟩,⟨(R u85 Z1073 85),Z5047,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1656,Z5581,Z1656,Z1656⟩,⟨(R u121 Z2525 121),(R Z6889 u6 6),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u91 Z558 91),Z3327,Z7718,(R u91 Z558 91)⟩,⟨Z1205,Z5151,Z1205,Z1205⟩,⟨(R u37 Z1961 37),Z5725,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u101 Z2738 101),(R Z6990 u6 6),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z720,Z3619,Z720,Z720⟩,⟨(R u91 Z1387 91),Z5311,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2229 44),Z5829,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2861,Z7117,Z2861,Z2861⟩⟩,⟨⟨(R Z829 u72 72),Z3875,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1532,Z5429,Z1532,Z1532⟩,⟨Z2380,(R Z6096 u6 6),Z2380,Z2380⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7296,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u121 Z3137 121),(R Z7362 u104 104),(R u1 Z8 1)⟩,⟨Z910,Z4912,Z910,Z910⟩,⟨(R u27 Z1560 27),Z5461,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2418,Z6450,Z2418,Z2418⟩⟩,⟨⟨(R u1 Z408 1),Z3270,(R Z7545 u104 104),(R u1 Z408 1)⟩,⟨(R u85 Z1128 85),Z5081,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1799,Z5629,Z1799,Z1799⟩,⟨(R u52 Z2600 52),(R Z6916 u6 6),(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨Z644,Z3432,Z7789,Z644⟩,⟨Z1245,Z5174,Z1245,Z1245⟩,⟨(R u8 Z2031 8),Z5757,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2784,(R Z7034 u6 6),Z2784,Z2784⟩⟩,⟨⟨Z758,Z3697,Z758,Z758⟩,⟨(R u91 Z1429 91),Z5354,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2278 37),Z5856,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2889,Z7160,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3178,Z7408,(R u1 Z103 1)⟩,⟨(R u27 Z941 27),Z4986,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1603,Z5490,Z1603,Z1603⟩,⟨(R u44 Z2441 44),(R Z6503 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩⟩,⟨⟨Z482,Z3289,Z7658,Z482⟩,⟨Z1154,Z5105,Z1154,Z1154⟩,⟨(R u37 Z1875 37),Z5659,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u52 Z2654 52),(R (R Z6938 u6 6) u104 104),(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨Z678,Z3491,Z7846,Z678⟩,⟨Z1322,Z5192,Z1322,Z1322⟩,⟨(R u44 Z2133 44),Z5789,(R u44 Z2133 44),(R u44 Z2133 44)⟩,⟨Z2807,Z7057,Z2807,Z2807⟩⟩,⟨⟨Z777,Z3756,Z777,Z777⟩,⟨Z1501,Z5379,Z1501,Z1501⟩,⟨Z2332,(R Z6036 u6 6),Z2332,Z2332⟩,⟨(R u121 Z2936 121),(R Z7207 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3203,(R Z7453 u104 104),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u52 Z1002 52),Z5025,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1644,Z5540,Z1644,Z1644⟩,⟨Z2464,(R Z6618 u104 104),Z2464,Z2464⟩⟩,⟨⟨(R Z511 u66 66),Z3309,Z7687,(R Z511 u66 66)⟩,⟨(R u85 Z1186 85),Z5131,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1907 37),Z5695,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u52 Z2672 52),(R Z6973 u6 6),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z708,Z3589,Z708,Z708⟩,⟨(R u27 Z1363 27),Z5278,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2209,Z5811,Z2209,Z2209⟩,⟨Z2842,Z7080,Z2842,Z2842⟩⟩,⟨⟨Z809,Z3820,Z809,Z809⟩,⟨Z1517,Z5404,Z1517,Z1517⟩,⟨Z2362,(R (R Z6070 u6 6) u104 104),Z2362,Z2362⟩,⟨(R u121 Z2973 121),Z7262,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨Z326,Z3245,Z7503,Z326⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5054,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5591,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u52 Z2542 52),(R Z6895 u6 6),(R u52 Z2542 52),(R u52 Z2542 52)⟩⟩,⟨⟨(R u44 Z569 44),Z3382,Z7724,(R u44 Z569 44)⟩,⟨(R u8 Z1213 8),Z5155,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u37 Z1971 37),Z5730,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7004 u6 6),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z724,Z3645,Z724,Z724⟩,⟨(R u91 Z1391 91),Z5321,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2233 44),Z5837,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u52 Z2865 52),Z7123,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z3882,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1537,Z5434,Z1537,Z1537⟩,⟨Z2388,Z6136,Z2388,Z2388⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7304,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u121 Z3144 121),(R Z7374 u104 104),(R u1 Z12 1)⟩,⟨Z916,Z4930,Z916,Z916⟩,⟨(R u27 Z1571 27),Z5469,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2429,(R Z6462 u104 104),Z2429,Z2429⟩⟩,⟨⟨(R u65 Z441 65),Z3274,Z7559,(R u65 Z441 65)⟩,⟨Z1132,Z5085,Z1132,Z1132⟩,⟨(R Z1813 u97 97),Z5635,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2639,(R Z6921 u6 6),Z2639,Z2639⟩⟩,⟨⟨Z656,Z3445,(R Z7805 u104 104),Z656⟩,⟨(R Z1252 u72 72),Z5178,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u121 Z2093 121),Z5765,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2792,Z7038,Z2792,Z2792⟩⟩,⟨⟨Z763,Z3727,Z763,Z763⟩,⟨Z1457,Z5359,Z1457,Z1457⟩,⟨(R u37 Z2291 37),Z5861,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z2907 u116 116),Z7166,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3187,(R Z7426 u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z967 91),Z5007,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1622,Z5495,Z1622,Z1622⟩,⟨Z2445,Z6525,Z2445,Z2445⟩⟩,⟨⟨Z486,Z3297,(R Z7664 u104 104),Z486⟩,⟨Z1168,Z5111,Z1168,Z1168⟩,⟨(R u37 Z1881 37),Z5672,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u52 Z2658 52),(R Z6944 u6 6),(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨Z687,Z3508,Z687,Z687⟩,⟨Z1344,Z5203,Z1344,Z1344⟩,⟨(R u98 Z2160 98),Z5793,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2817,Z7063,Z2817,Z2817⟩⟩,⟨⟨(R u8 Z785 8),Z3769,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1505,Z5386,Z1505,Z1505⟩,⟨Z2345,(R Z6048 u6 6),Z2345,Z2345⟩,⟨(R u121 Z2940 121),Z7232,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3207,Z7459,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u68 Z1021 68),Z5032,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1648,Z5555,Z1648,Z1648⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6626 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨(R u91 Z541 91),Z3313,Z7702,(R u91 Z541 91)⟩,⟨(R u85 Z1190 85),Z5138,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 (R u98 Z1937 98) 101),Z5703,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨(R u37 Z2706 37),(R Z6979 u6 6),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z712,Z3596,Z712,Z712⟩,⟨(R u91 Z1378 91),Z5292,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2219 u108 108),Z5815,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2853,Z7093,Z2853,Z2853⟩⟩,⟨⟨Z816,Z3835,Z816,Z816⟩,⟨Z1521,Z5408,Z1521,Z1521⟩,⟨Z2368,(R Z6081 u6 6),Z2368,Z2368⟩,⟨(R u121 Z2977 121),(R Z7270 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3257,Z7511,(R (R Z348 u69 69) u72 72)⟩,⟨Z1095,Z5065,Z1095,Z1095⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5601,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨Z2559,(R Z6900 u6 6),Z2559,Z2559⟩⟩,⟨⟨(R u68 Z593 68),Z3392,Z7731,(R u68 Z593 68)⟩,⟨(R u8 Z1217 8),Z5161,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u101 Z1995 101),Z5736,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2758,(R (R Z7010 u6 6) u104 104),Z2758,Z2758⟩⟩,⟨⟨Z733,Z3661,Z733,Z733⟩,⟨(R u27 Z1397 27),Z5325,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2237 44),Z5843,(R u44 Z2237 44),(R u44 Z2237 44)⟩,⟨Z2869,(R Z7137 u104 104),Z2869,Z2869⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z3888,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1541,Z5438,Z1541,Z1541⟩,⟨Z2401,Z6161,Z2401,Z2401⟩,⟨(R (R Z3099 u108 108) u116 116),Z7334,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3161,Z7390,(R u1 Z18 1)⟩,⟨Z924,Z4953,Z924,Z924⟩,⟨(R u91 Z1585 91),Z5476,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2433,Z6485,Z2433,Z2433⟩⟩,⟨⟨Z455,Z3278,Z7638,Z455⟩,⟨Z1136,Z5090,Z1136,Z1136⟩,⟨Z1818,Z5643,Z1818,Z1818⟩,⟨(R Z2645 u116 116),(R Z6927 u6 6),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R Z668 u69 69),Z3460,(R Z7810 u104 104),(R Z668 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5183,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2106 121),Z5774,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2797,(R Z7045 u104 104),Z2797,Z2797⟩⟩,⟨⟨Z768,Z3745,Z768,Z768⟩,⟨Z1476,Z5365,Z1476,Z1476⟩,⟨(R u101 Z2311 101),Z5869,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R (R Z2911 u104 104) u116 116),Z7176,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3194,Z7432,(R u65 Z127 65)⟩,⟨(R u91 Z977 91),Z5013,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1631,Z5501,Z1631,Z1631⟩,⟨Z2449,(R Z6572 u104 104),Z2449,Z2449⟩⟩,⟨⟨Z495,Z3301,Z7675,Z495⟩,⟨(R u85 Z1176 85),Z5117,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1889 101),Z5678,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u52 Z2662 52),(R Z6950 u6 6),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z700,Z3545,Z700,Z700⟩,⟨Z1351,Z5233,Z1351,Z1351⟩,⟨(R Z2166 u108 108),Z5798,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2830,Z7068,Z2830,Z2830⟩⟩,⟨⟨(R u8 Z792 8),Z3799,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1509,Z5390,Z1509,Z1509⟩,⟨Z2352,(R Z6056 u6 6),Z2352,Z2352⟩,⟨(R u121 Z2944 121),Z7237,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z3211,(R Z7465 u104 104),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R Z1037 u116 116),Z5037,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1652,Z5568,Z1652,Z1652⟩,⟨Z2511,(R Z6884 u6 6),Z2511,Z2511⟩⟩,⟨⟨(R u91 Z550 91),Z3317,(R Z7707 u104 104),(R u91 Z550 91)⟩,⟨Z1201,Z5144,Z1201,Z1201⟩,⟨(R u101 Z1941 101),Z5720,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u101 Z2729 101),(R (R Z6984 u6 6) u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z716,Z3613,Z716,Z716⟩,⟨(R u91 Z1382 91),Z5296,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2224 44),Z5820,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2857,Z7112,Z2857,Z2857⟩⟩,⟨⟨(R Z825 u72 72),Z3861,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1527,Z5412,Z1527,Z1527⟩,⟨Z2376,(R Z6092 u6 6),Z2376,Z2376⟩,⟨(R u121 Z2981 121),Z7284,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3262,Z7521,(R u8 Z361 8)⟩,⟨Z1113,Z5071,Z1113,Z1113⟩,⟨Z1765,Z5612,Z1765,Z1765⟩,⟨(R u98 Z2584 98),(R Z6905 u6 6),(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨(R u68 Z608 68),Z3399,(R Z7773 u104 104),(R u68 Z608 68)⟩,⟨Z1223,Z5165,Z1223,Z1223⟩,⟨(R u101 Z1999 101),Z5744,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2774,(R (R Z7015 u6 6) u104 104),Z2774,Z2774⟩⟩,⟨⟨Z746,Z3668,Z746,Z746⟩,⟨(R u91 Z1421 91),Z5334,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2242 44),Z5848,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2873,Z7143,Z2873,Z2873⟩⟩,⟨⟨Z896,Z4531,Z896,Z896⟩,⟨Z1546,Z5443,Z1546,Z1546⟩,⟨Z2407,Z6285,Z2407,Z2407⟩,⟨(R (R Z3103 u108 108) u116 116),Z7340,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z3118 57),Z7348,(R u1 Z5 1)⟩,⟨Z907,Z4657,Z907,Z907⟩,⟨Z1553,Z5455,Z1553,Z1553⟩,⟨Z2415,Z6354,Z2415,Z2415⟩⟩,⟨⟨(R u8 (R Z378 u4 4) 8),Z3267,(R Z7541 u104 104),(R u8 (R Z378 u4 4) 8)⟩,⟨(R u85 Z1125 85),Z5078,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1788,Z5625,Z1788,Z1788⟩,⟨Z2594,(R Z6912 u6 6),Z2594,Z2594⟩⟩,⟨⟨Z640,Z3418,Z7785,Z640⟩,⟨Z1238,Z5171,Z1238,Z1238⟩,⟨(R u8 Z2026 8),Z5750,(R u8 Z2026 8),(R u8 Z2026 8)⟩,⟨Z2779,(R Z7028 u6 6),Z2779,Z2779⟩⟩,⟨⟨Z754,Z3692,Z754,Z754⟩,⟨(R u91 Z1426 91),Z5345,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2248 44),Z5853,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u52 Z2878 52),(R Z7150 u104 104),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3174,(R Z7403 u104 104),(R u1 Z43 1)⟩,⟨(R Z934 u66 66),Z4963,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u91 Z1596 91),Z5484,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2438,Z6500,Z2438,Z2438⟩⟩,⟨⟨Z475,Z3284,Z7654,Z475⟩,⟨Z1141,Z5098,Z1141,Z1141⟩,⟨(R u98 (R u68 Z1848 68) 98),Z5650,(R u98 (R u68 Z1848 68) 98),(R u98 (R u68 Z1848 68) 98)⟩,⟨(R u52 Z2651 52),(R Z6934 u6 6),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z674,Z3475,Z7834,Z674⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5189,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2124,Z5783,Z2124,Z2124⟩,⟨Z2804,Z7052,Z2804,Z2804⟩⟩,⟨⟨Z774,Z3752,Z774,Z774⟩,⟨(R u85 Z1493 85),Z5376,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z2322 101),(R Z6030 u6 6),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2933 121),Z7197,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3200,Z7441,(R u68 Z177 68)⟩,⟨Z989,Z5022,Z989,Z989⟩,⟨Z1640,Z5507,Z1640,Z1640⟩,⟨(R u44 Z2454 44),Z6593,(R u44 Z2454 44),(R u44 Z2454 44)⟩⟩,⟨⟨(R Z507 u66 66),Z3306,Z7681,(R Z507 u66 66)⟩,⟨Z1182,Z5127,Z1182,Z1182⟩,⟨(R u101 Z1901 101),Z5691,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u52 Z2667 52),(R Z6957 u6 6),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z705,Z3572,Z705,Z705⟩,⟨Z1356,Z5266,Z1356,Z1356⟩,⟨Z2181,Z5807,Z2181,Z2181⟩,⟨Z2838,Z7076,Z2838,Z2838⟩⟩,⟨⟨Z804,Z3816,Z804,Z804⟩,⟨Z1514,Z5400,Z1514,Z1514⟩,⟨Z2358,(R Z6067 u6 6),Z2358,Z2358⟩,⟨(R u57 Z2952 57),Z7247,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3233,Z7480,(R u8 Z308 8)⟩,⟨(R u85 Z1079 85),Z5048,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1657,Z5582,Z1657,Z1657⟩,⟨(R u121 Z2529 121),(R Z6890 u6 6),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z560,Z3337,Z7720,Z560⟩,⟨(R u8 Z1207 8),Z5152,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u37 Z1962 37),Z5727,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u101 Z2740 101),(R Z6991 u6 6),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z721,Z3620,Z721,Z721⟩,⟨(R u91 Z1388 91),Z5318,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2230 44),Z5831,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2862,Z7119,Z2862,Z2862⟩⟩,⟨⟨Z830,Z3879,Z830,Z830⟩,⟨Z1533,Z5431,Z1533,Z1533⟩,⟨Z2381,(R Z6100 u6 6),Z2381,Z2381⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7298,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z3138 121),Z7365,(R u1 Z9 1)⟩,⟨Z911,Z4917,Z911,Z911⟩,⟨(R u27 Z1564 27),Z5462,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2420,Z6452,Z2420,Z2420⟩⟩,⟨⟨(R u1 Z411 1),Z3271,Z7552,(R u1 Z411 1)⟩,⟨(R u85 Z1129 85),Z5082,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1801,Z5632,Z1801,Z1801⟩,⟨(R u52 Z2601 52),(R Z6917 u6 6),(R u52 Z2601 52),(R u52 Z2601 52)⟩⟩,⟨⟨Z645,Z3437,Z7794,Z645⟩,⟨(R Z1248 u72 72),Z5175,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2032,Z5760,Z2032,Z2032⟩,⟨Z2786,(R Z7035 u6 6),Z2786,Z2786⟩⟩,⟨⟨Z759,Z3701,Z759,Z759⟩,⟨(R u91 Z1430 91),Z5356,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2284 37),Z5857,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2894,Z7161,Z2894,Z2894⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3180,Z7409,(R u1 Z104 1)⟩,⟨(R u27 Z945 27),Z5003,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1606,Z5491,Z1606,Z1606⟩,⟨(R u44 Z2442 44),(R Z6504 u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩⟩,⟨⟨Z483,Z3290,Z7659,Z483⟩,⟨Z1156,Z5106,Z1156,Z1156⟩,⟨(R u37 Z1876 37),Z5661,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u52 Z2655 52),(R Z6940 u6 6),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z681,Z3493,Z681,Z681⟩,⟨Z1324,Z5194,Z1324,Z1324⟩,⟨(R u98 Z2148 98),Z5790,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2808,Z7059,Z2808,Z2808⟩⟩,⟨⟨(R u8 Z779 8),Z3757,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1502,Z5382,Z1502,Z1502⟩,⟨Z2341,(R Z6042 u6 6),Z2341,Z2341⟩,⟨(R u121 Z2937 121),Z7227,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3204,Z7455,(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R u52 Z1004 52),Z5026,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨Z1645,Z5544,Z1645,Z1645⟩,⟨Z2465,(R Z6620 u104 104),Z2465,Z2465⟩⟩,⟨⟨Z512,Z3310,(R Z7697 u104 104),Z512⟩,⟨(R u85 Z1187 85),Z5134,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1908 37),Z5698,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u52 Z2673 52),(R (R Z6974 u6 6) u104 104),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z709,Z3591,Z709,Z709⟩,⟨(R u27 Z1365 27),Z5282,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2211,Z5812,Z2211,Z2211⟩,⟨Z2845,Z7083,Z2845,Z2845⟩⟩,⟨⟨Z810,Z3823,Z810,Z810⟩,⟨Z1518,Z5405,Z1518,Z1518⟩,⟨Z2365,(R (R Z6071 u6 6) u104 104),Z2365,Z2365⟩,⟨(R u121 Z2974 121),(R Z7266 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨Z343,Z3246,(R Z7504 u104 104),Z343⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5055,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5594,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2548,(R Z6896 u6 6),Z2548,Z2548⟩⟩,⟨⟨(R u44 Z578 44),Z3384,Z7725,(R u44 Z578 44)⟩,⟨Z1214,Z5157,Z1214,Z1214⟩,⟨(R u37 Z1972 37),Z5733,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2753,(R Z7006 u6 6),Z2753,Z2753⟩⟩,⟨⟨Z726,Z3647,Z726,Z726⟩,⟨(R u91 Z1392 91),Z5322,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2234 44),Z5838,(R u44 Z2234 44),(R u44 Z2234 44)⟩,⟨(R u52 Z2866 52),Z7125,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R u65 Z866 65),Z3883,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1538,Z5435,Z1538,Z1538⟩,⟨Z2389,(R Z6138 u104 104),Z2389,Z2389⟩,⟨Z3052,Z7305,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z3150 121),(R Z7375 u104 104),(R u1 Z15 1)⟩,⟨Z918,Z4934,Z918,Z918⟩,⟨(R u27 Z1572 27),Z5470,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2430,(R Z6463 u104 104),Z2430,Z2430⟩⟩,⟨⟨(R u65 Z443 65),Z3275,Z7634,(R u65 Z443 65)⟩,⟨Z1133,Z5086,Z1133,Z1133⟩,⟨(R Z1814 u97 97),Z5636,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R Z2641 u116 116),(R Z6923 u6 6),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z660,Z3446,(R Z7806 u104 104),Z660⟩,⟨(R Z1253 u72 72),Z5179,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u121 Z2096 121),Z5769,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2794,Z7041,Z2794,Z2794⟩⟩,⟨⟨Z764,Z3729,Z764,Z764⟩,⟨(R Z1469 u21 21),Z5360,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2304 101),Z5863,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R (R Z2908 u104 104) u116 116),Z7171,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3188,Z7428,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z970 91),Z5008,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1626,Z5496,Z1626,Z1626⟩,⟨(R u44 Z2446 44),Z6530,(R u44 Z2446 44),(R u44 Z2446 44)⟩⟩,⟨⟨Z488,Z3298,(R Z7665 u104 104),Z488⟩,⟨(R Z1169 u21 21),Z5112,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1883 37),Z5673,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u52 Z2659 52),(R Z6945 u6 6),(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨Z690,Z3528,Z690,Z690⟩,⟨Z1345,Z5205,Z1345,Z1345⟩,⟨(R u98 Z2161 98),Z5795,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2824,Z7065,Z2824,Z2824⟩⟩,⟨⟨(R u8 Z786 8),Z3793,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1506,Z5387,Z1506,Z1506⟩,⟨Z2348,(R Z6053 u6 6),Z2348,Z2348⟩,⟨(R u121 Z2941 121),Z7233,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3208,Z7460,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u68 Z1027 68),Z5033,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1649,Z5556,Z1649,Z1649⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6628 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨(R u91 Z544 91),Z3314,Z7703,(R u91 Z544 91)⟩,⟨Z1193,Z5139,Z1193,Z1193⟩,⟨(R u101 (R u98 Z1938 98) 101),Z5705,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨(R u37 Z2708 37),(R Z6980 u6 6),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z713,Z3602,Z713,Z713⟩,⟨(R u91 Z1379 91),Z5293,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2220 u108 108),Z5816,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2854,Z7107,Z2854,Z2854⟩⟩,⟨⟨Z819,Z3837,Z819,Z819⟩,⟨Z1524,Z5409,Z1524,Z1524⟩,⟨Z2369,(R Z6083 u6 6),Z2369,Z2369⟩,⟨(R u121 Z2978 121),(R Z7271 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3258,Z7513,(R (R Z349 u69 69) u72 72)⟩,⟨Z1106,Z5066,Z1106,Z1106⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z5603,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨(R u98 Z2573 98),(R Z6901 u6 6),(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨(R u68 Z596 68),Z3393,Z7732,(R u68 Z596 68)⟩,⟨(R u8 Z1218 8),Z5162,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z1996 101),Z5737,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2764,(R (R Z7011 u6 6) u104 104),Z2764,Z2764⟩⟩,⟨⟨Z735,Z3663,Z735,Z735⟩,⟨(R u27 Z1399 27),Z5328,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2239 44),Z5844,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u52 Z2870 52),Z7139,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z883,Z3891,Z883,Z883⟩,⟨Z1543,Z5439,Z1543,Z1543⟩,⟨Z2403,Z6164,Z2403,Z2403⟩,⟨(R Z3100 u116 116),(R Z7335 u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3166,Z7395,(R u65 Z25 65)⟩,⟨Z927,Z4957,Z927,Z927⟩,⟨(R u91 Z1586 91),Z5477,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2434,Z6489,Z2434,Z2434⟩⟩,⟨⟨Z459,Z3279,Z7640,Z459⟩,⟨Z1137,Z5091,Z1137,Z1137⟩,⟨(R u44 Z1823 44),Z5644,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2646,(R Z6929 u6 6),Z2646,Z2646⟩⟩,⟨⟨(R Z669 u69 69),Z3465,(R Z7811 u104 104),(R Z669 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5184,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2112 u97 97),Z5775,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2800,Z7047,Z2800,Z2800⟩⟩,⟨⟨Z770,Z3746,Z770,Z770⟩,⟨(R u85 Z1481 85),Z5367,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z2313 101),Z5870,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2929 57),(R Z7180 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3196,Z7433,(R u65 Z129 65)⟩,⟨(R u91 Z979 91),Z5014,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1632,Z5503,Z1632,Z1632⟩,⟨Z2450,Z6578,Z2450,Z2450⟩⟩,⟨⟨Z497,Z3302,Z7676,Z497⟩,⟨(R u85 Z1177 85),Z5120,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1891 101),Z5680,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u52 Z2663 52),(R (R Z6951 u6 6) u104 104),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z701,Z3546,Z701,Z701⟩,⟨Z1352,Z5236,Z1352,Z1352⟩,⟨Z2170,Z5799,Z2170,Z2170⟩,⟨Z2831,Z7070,Z2831,Z2831⟩⟩,⟨⟨(R u8 Z794 8),Z3810,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1510,Z5393,Z1510,Z1510⟩,⟨Z2353,(R Z6058 u6 6),Z2353,Z2353⟩,⟨(R u121 Z2945 121),(R Z7240 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z3219,(R Z7466 u104 104),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R u85 Z1069 85),Z5038,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1653,Z5574,Z1653,Z1653⟩,⟨(R u121 Z2516 121),(R Z6885 u6 6),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u91 Z554 91),Z3319,(R Z7709 u104 104),(R u91 Z554 91)⟩,⟨Z1202,Z5145,Z1202,Z1202⟩,⟨Z1958,Z5721,Z1958,Z1958⟩,⟨(R u101 Z2732 101),(R Z6986 u6 6),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z717,Z3614,Z717,Z717⟩,⟨(R u91 Z1383 91),Z5303,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2226 44),Z5823,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2858,Z7113,Z2858,Z2858⟩⟩,⟨⟨Z826,Z3866,Z826,Z826⟩,⟨Z1528,Z5413,Z1528,Z1528⟩,⟨Z2377,(R Z6093 u6 6),Z2377,Z2377⟩,⟨(R u121 Z2982 121),Z7285,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u8 Z362 8),Z3263,(R Z7531 u104 104),(R u8 Z362 8)⟩,⟨(R (R Z1119 u6 6) u21 21),Z5072,(R (R Z1119 u6 6) u21 21),(R (R Z1119 u6 6) u21 21)⟩,⟨Z1773,Z5613,Z1773,Z1773⟩,⟨Z2585,(R Z6906 u6 6),Z2585,Z2585⟩⟩,⟨⟨(R Z614 u108 108),Z3412,(R Z7774 u104 104),(R Z614 u108 108)⟩,⟨Z1229,Z5167,Z1229,Z1229⟩,⟨(R u101 Z2000 101),Z5745,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2775,(R Z7022 u6 6),Z2775,Z2775⟩⟩,⟨⟨Z749,Z3670,Z749,Z749⟩,⟨(R u91 Z1422 91),Z5335,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2243 44),Z5849,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2874,Z7144,Z2874,Z2874⟩⟩,⟨⟨Z898,Z4535,Z898,Z898⟩,⟨Z1547,Z5447,Z1547,Z1547⟩,⟨Z2411,Z6302,Z2411,Z2411⟩,⟨(R u57 Z3106 57),Z7341,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z3132 121),Z7350,(R u1 Z6 1)⟩,⟨Z908,Z4693,Z908,Z908⟩,⟨(R u27 Z1558 27),Z5456,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2416,(R Z6370 u104 104),Z2416,Z2416⟩⟩,⟨⟨(R u8 (R (R Z379 u4 4) u6 6) 8),Z3268,(R Z7543 u104 104),(R u8 (R (R Z379 u4 4) u6 6) 8)⟩,⟨(R u85 Z1126 85),Z5079,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1791,Z5627,Z1791,Z1791⟩,⟨(R u52 Z2595 52),(R Z6914 u6 6),(R u52 Z2595 52),(R u52 Z2595 52)⟩⟩,⟨⟨Z642,Z3420,Z7786,Z642⟩,⟨Z1240,Z5172,Z1240,Z1240⟩,⟨(R u8 Z2029 8),Z5751,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2780,(R Z7029 u6 6),Z2780,Z2780⟩⟩,⟨⟨Z755,Z3694,Z755,Z755⟩,⟨(R u91 Z1427 91),Z5347,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2249 44),Z5854,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z2879,(R Z7151 u104 104),Z2879,Z2879⟩⟩⟩,⟨⟨⟨Z88,Z3175,Z7405,Z88⟩,⟨(R Z935 u66 66),Z4980,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u91 Z1597 91),Z5485,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2439,(R Z6501 u104 104),Z2439,Z2439⟩⟩,⟨⟨Z480,Z3285,Z7655,Z480⟩,⟨Z1147,Z5099,Z1147,Z1147⟩,⟨(R u37 Z1873 37),Z5655,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u52 Z2652 52),(R Z6935 u6 6),(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨Z675,Z3488,Z7835,Z675⟩,⟨Z1307,Z5190,Z1307,Z1307⟩,⟨(R u44 Z2129 44),Z5784,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2805,Z7053,Z2805,Z2805⟩⟩,⟨⟨Z775,Z3753,Z775,Z775⟩,⟨Z1496,Z5377,Z1496,Z1496⟩,⟨Z2325,(R Z6031 u6 6),Z2325,Z2325⟩,⟨(R u121 Z2934 121),Z7199,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3201,Z7442,(R u68 Z187 68)⟩,⟨Z990,Z5023,Z990,Z990⟩,⟨Z1641,Z5529,Z1641,Z1641⟩,⟨Z2455,(R Z6610 u104 104),Z2455,Z2455⟩⟩,⟨⟨(R Z509 u66 66),Z3307,Z7685,(R Z509 u66 66)⟩,⟨Z1183,Z5128,Z1183,Z1183⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z5693,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨(R u52 Z2668 52),(R Z6958 u6 6),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z706,Z3575,Z706,Z706⟩,⟨Z1357,Z5270,Z1357,Z1357⟩,⟨Z2188,Z5808,Z2188,Z2188⟩,⟨Z2839,Z7077,Z2839,Z2839⟩⟩,⟨⟨Z806,Z3817,Z806,Z806⟩,⟨Z1515,Z5401,Z1515,Z1515⟩,⟨Z2359,(R Z6068 u6 6),Z2359,Z2359⟩,⟨(R u57 Z2954 57),(R Z7257 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3234,Z7481,(R u8 Z309 8)⟩,⟨(R u85 Z1081 85),Z5051,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨Z1658,Z5584,Z1658,Z1658⟩,⟨(R Z2537 u97 97),(R Z6892 u6 6),(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨Z565,Z3339,Z7721,Z565⟩,⟨(R u8 Z1209 8),Z5153,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u37 Z1969 37),Z5728,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7001 u6 6) u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z722,Z3642,Z722,Z722⟩,⟨(R u91 Z1389 91),Z5319,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2231 44),Z5832,(R u44 Z2231 44),(R u44 Z2231 44)⟩,⟨Z2863,(R Z7120 u104 104),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z833 1),Z3880,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1535,Z5432,Z1535,Z1535⟩,⟨Z2382,Z6110,Z2382,Z2382⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7299 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u121 Z3142 121),(R Z7371 u104 104),(R u1 Z10 1)⟩,⟨Z913,Z4928,Z913,Z913⟩,⟨(R u27 Z1565 27),Z5467,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2425,Z6460,Z2425,Z2425⟩⟩,⟨⟨(R u65 Z434 65),Z3272,Z7554,(R u65 Z434 65)⟩,⟨(R u85 Z1130 85),Z5083,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1811,Z5633,Z1811,Z1811⟩,⟨(R u52 Z2604 52),(R Z6918 u6 6),(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨Z647,Z3441,Z7795,Z647⟩,⟨(R Z1250 u72 72),Z5176,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u57 Z2076 57),Z5761,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2788,(R Z7036 u6 6),Z2788,Z2788⟩⟩,⟨⟨Z760,Z3725,Z760,Z760⟩,⟨Z1446,Z5357,Z1446,Z1446⟩,⟨(R u37 Z2285 37),Z5858,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2900,Z7162,Z2900,Z2900⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3181,Z7423,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u27 Z954 27),Z5004,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1620,Z5492,Z1620,Z1620⟩,⟨Z2443,Z6514,Z2443,Z2443⟩⟩,⟨⟨Z484,Z3294,(R Z7661 u104 104),Z484⟩,⟨Z1158,Z5108,Z1158,Z1158⟩,⟨(R u37 Z1879 37),Z5663,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u52 Z2656 52),(R Z6941 u6 6),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z683,Z3495,Z683,Z683⟩,⟨Z1327,Z5199,Z1327,Z1327⟩,⟨Z2150,Z5791,Z2150,Z2150⟩,⟨Z2811,(R Z7060 u104 104),Z2811,Z2811⟩⟩,⟨⟨(R u8 Z782 8),Z3763,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1503,Z5383,Z1503,Z1503⟩,⟨Z2342,(R Z6044 u6 6),Z2342,Z2342⟩,⟨(R u121 Z2938 121),Z7229,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3205,Z7456,(R u68 (R Z191 u66 66) 68)⟩,⟨(R Z1010 u4 4),Z5027,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1646,Z5547,Z1646,Z1646⟩,⟨Z2471,(R Z6621 u104 104),Z2471,Z2471⟩⟩,⟨⟨(R u27 Z518 27),Z3311,Z7699,(R u27 Z518 27)⟩,⟨(R u85 Z1188 85),Z5135,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1913 37),Z5700,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2700,(R Z6976 u6 6),Z2700,Z2700⟩⟩,⟨⟨Z710,Z3593,Z710,Z710⟩,⟨(R u27 Z1372 27),Z5283,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2214,Z5813,Z2214,Z2214⟩,⟨Z2847,(R Z7087 u104 104),Z2847,Z2847⟩⟩,⟨⟨Z813,Z3824,Z813,Z813⟩,⟨Z1519,Z5406,Z1519,Z1519⟩,⟨Z2366,(R (R Z6072 u6 6) u104 104),Z2366,Z2366⟩,⟨(R u121 Z2975 121),(R Z7267 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨Z346,Z3247,Z7506,Z346⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5056,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u98 Z1750 98),Z5596,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u52 Z2552 52),(R Z6898 u6 6),(R u52 Z2552 52),(R u52 Z2552 52)⟩⟩,⟨⟨(R u44 Z581 44),Z3386,Z7726,(R u44 Z581 44)⟩,⟨(R u8 Z1215 8),Z5158,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z1973 37),Z5734,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2754,(R Z7007 u6 6),Z2754,Z2754⟩⟩,⟨⟨Z728,Z3649,Z728,Z728⟩,⟨(R u91 Z1393 91),Z5323,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2235 44),Z5839,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2867,Z7126,Z2867,Z2867⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z3886,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1539,Z5436,Z1539,Z1539⟩,⟨Z2392,(R Z6140 u104 104),Z2392,Z2392⟩,⟨(R u52 (R u44 Z3069 44) 52),(R Z7312 u104 104),(R u52 (R u44 Z3069 44) 52),(R u52 (R u44 Z3069 44) 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3155,(R Z7376 u104 104),(R u1 Z16 1)⟩,⟨Z920,Z4935,Z920,Z920⟩,⟨(R u91 Z1580 91),Z5473,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2431,Z6470,Z2431,Z2431⟩⟩,⟨⟨(R u65 Z447 65),Z3276,(R Z7635 u104 104),(R u65 Z447 65)⟩,⟨Z1134,Z5087,Z1134,Z1134⟩,⟨(R Z1815 u97 97),Z5639,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2642 u116 116),(R (R Z6924 u6 6) u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R Z665 u69 69),Z3447,(R Z7807 u104 104),(R Z665 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5180,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2100 121),Z5770,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2795,Z7042,Z2795,Z2795⟩⟩,⟨⟨Z765,Z3742,Z765,Z765⟩,⟨Z1470,Z5361,Z1470,Z1470⟩,⟨(R u101 Z2307 101),Z5864,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z2909 u104 104),Z7172,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3192,Z7429,(R u65 Z125 65)⟩,⟨(R u91 Z971 91),Z5009,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1629,Z5499,Z1629,Z1629⟩,⟨(R u44 Z2447 44),Z6532,(R u44 Z2447 44),(R u44 Z2447 44)⟩⟩,⟨⟨Z489,Z3299,(R Z7666 u104 104),Z489⟩,⟨(R Z1170 u21 21),Z5115,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1885 37),Z5676,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u52 Z2660 52),(R Z6947 u6 6),(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨Z698,Z3538,Z698,Z698⟩,⟨Z1347,Z5211,Z1347,Z1347⟩,⟨Z2162,Z5796,Z2162,Z2162⟩,⟨Z2827,Z7066,Z2827,Z2827⟩⟩,⟨⟨(R u8 Z788 8),Z3794,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1507,Z5388,Z1507,Z1507⟩,⟨Z2350,(R Z6054 u6 6),Z2350,Z2350⟩,⟨(R u121 Z2942 121),Z7235,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨Z293,Z3209,(R Z7462 u104 104),Z293⟩,⟨(R u68 Z1029 68),Z5034,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1650,Z5557,Z1650,Z1650⟩,⟨(R (R Z2486 u104 104) u108 108),Z6665,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨(R u91 Z546 91),Z3315,Z7704,(R u91 Z546 91)⟩,⟨Z1194,Z5140,Z1194,Z1194⟩,⟨(R u101 Z1939 101),Z5717,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u37 Z2712 37),(R Z6981 u6 6),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z714,Z3603,Z714,Z714⟩,⟨(R u91 Z1380 91),Z5294,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2221 u108 108),Z5818,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2855,Z7109,Z2855,Z2855⟩⟩,⟨⟨Z822,Z3841,Z822,Z822⟩,⟨Z1525,Z5410,Z1525,Z1525⟩,⟨Z2371,(R Z6084 u6 6),Z2371,Z2371⟩,⟨(R u121 Z2979 121),Z7280,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3259,(R Z7514 u104 104),(R (R Z350 u69 69) u72 72)⟩,⟨Z1108,Z5067,Z1108,Z1108⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z5606,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨Z2574,(R Z6902 u6 6),Z2574,Z2574⟩⟩,⟨⟨(R u68 Z602 68),Z3394,(R Z7770 u104 104),(R u68 Z602 68)⟩,⟨(R u8 Z1220 8),Z5163,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u101 Z1997 101),Z5739,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2768,(R (R Z7013 u6 6) u104 104),Z2768,Z2768⟩⟩,⟨⟨Z738,Z3665,Z738,Z738⟩,⟨(R u27 Z1400 27),Z5331,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2240 44),Z5845,(R u44 Z2240 44),(R u44 Z2240 44)⟩,⟨(R u52 Z2871 52),Z7140,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z885,Z4407,Z885,Z885⟩,⟨Z1544,Z5440,Z1544,Z1544⟩,⟨Z2404,Z6186,Z2404,Z2404⟩,⟨(R Z3101 u108 108),Z7337,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3170,Z7399,(R u65 Z26 65)⟩,⟨(R Z930 u66 66),Z4959,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u91 Z1590 91),Z5478,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2435,Z6490,Z2435,Z2435⟩⟩,⟨⟨Z463,Z3281,Z7641,Z463⟩,⟨Z1138,Z5092,Z1138,Z1138⟩,⟨(R u52 Z1824 52),Z5645,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2648 52),(R Z6930 u6 6),(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨(R Z670 u69 69),Z3469,(R Z7815 u104 104),(R Z670 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5185,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2117,Z5776,Z2117,Z2117⟩,⟨Z2801,Z7048,Z2801,Z2801⟩⟩,⟨⟨Z771,Z3747,Z771,Z771⟩,⟨(R u85 Z1482 85),Z5368,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u101 Z2316 101),Z5871,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2930 121),Z7190,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3197,Z7435,(R u65 Z130 65)⟩,⟨(R u91 Z980 91),Z5017,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1634,Z5504,Z1634,Z1634⟩,⟨Z2451,Z6580,Z2451,Z2451⟩⟩,⟨⟨Z498,Z3303,Z7677,Z498⟩,⟨(R u85 Z1178 85),Z5123,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1892 101),Z5684,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u52 Z2664 52),(R Z6953 u6 6),(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨Z702,Z3550,Z702,Z702⟩,⟨Z1353,Z5240,Z1353,Z1353⟩,⟨(R u44 Z2172 44),Z5800,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2833,Z7071,Z2833,Z2833⟩⟩,⟨⟨(R u8 Z795 8),Z3811,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1511,Z5394,Z1511,Z1511⟩,⟨Z2354,(R Z6060 u6 6),Z2354,Z2354⟩,⟨Z2946,Z7243,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3225,(R Z7467 u104 104),(R (R Z297 u69 69) u72 72)⟩,⟨(R u85 Z1070 85),Z5039,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1654,Z5577,Z1654,Z1654⟩,⟨(R u121 Z2519 121),(R Z6886 u6 6),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u91 Z555 91),Z3323,(R Z7710 u104 104),(R u91 Z555 91)⟩,⟨Z1203,Z5146,Z1203,Z1203⟩,⟨(R u37 Z1959 37),Z5722,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u101 Z2734 101),(R Z6987 u6 6),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z718,Z3615,Z718,Z718⟩,⟨(R u91 Z1384 91),Z5307,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2227 44),Z5824,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2859,Z7115,Z2859,Z2859⟩⟩,⟨⟨(R Z827 u72 72),Z3868,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1530,Z5424,Z1530,Z1530⟩,⟨Z2378,(R Z6094 u6 6),Z2378,Z2378⟩,⟨Z2998,Z7293,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u8 Z363 8),Z3264,Z7533,(R u8 Z363 8)⟩,⟨(R u85 Z1122 85),Z5073,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1782,Z5614,Z1782,Z1782⟩,⟨(R u98 Z2586 98),(R Z6908 u6 6),(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨Z618,Z3413,(R Z7775 u104 104),Z618⟩,⟨Z1232,Z5168,Z1232,Z1232⟩,⟨(R Z2009 u104 104),Z5747,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2776,(R Z7024 u6 6),Z2776,Z2776⟩⟩,⟨⟨Z751,Z3689,Z751,Z751⟩,⟨(R u91 Z1423 91),Z5337,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2244 44),Z5850,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2875,(R Z7146 u104 104),Z2875,Z2875⟩⟩,⟨⟨Z904,Z4539,Z904,Z904⟩,⟨Z1548,Z5450,Z1548,Z1548⟩,⟨Z2412,(R Z6318 u104 104),Z2412,Z2412⟩,⟨(R u57 Z3111 57),Z7342,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36649 ok36649)

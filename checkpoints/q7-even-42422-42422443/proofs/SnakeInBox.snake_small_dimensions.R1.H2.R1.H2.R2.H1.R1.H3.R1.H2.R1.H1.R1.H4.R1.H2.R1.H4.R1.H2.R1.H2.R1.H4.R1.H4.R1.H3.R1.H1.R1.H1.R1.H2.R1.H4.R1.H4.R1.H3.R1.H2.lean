import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s28846 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107266112) (lf 57349) (lf 57349)) (node (lf 4362461225) (lf 1117024664285020260) (lf 4362461225) (lf 4362461225)) (node (lf 14698569883) (lf 666609716973174796) (lf 14698569883) (lf 14698569883)) (node (lf 3162395) (lf 107758314192964) (lf 3162395) (lf 3162395))) (node (node (lf 1122313) (lf 1144052853146370172) (lf 1122313) (lf 1122313)) (node (lf 16711622837) (lf 806225706689396750) (lf 16711622837) (lf 16711622837)) (node (lf 8120770601) (lf 666610816350584846) (lf 8120770601) (lf 8120770601)) (lf 3342673)) (node (node (lf 5838675991) (lf 1135017065582231580) (lf 5838675991) (lf 5838675991)) (node (lf 11953940559313576148996) (lf 1062957276212330564) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2056437) (lf 693635715065659412) (lf 2056437) (lf 2056437)) (lf 136352529055768)) (node (node (lf 125905424130181) (lf 116559775957056) (lf 125905424130181) (lf 125905424130181)) (node (lf 6376005711) (lf 693629117995892744) (lf 6376005711) (lf 6376005711)) (node (lf 70926889361469) (lf 84670986027034) (lf 70926889361469) (lf 70926889361469)) (lf 95669055479854))) (node (node (node (lf 1138823) (lf 131954818703432) (lf 1138823) (lf 1138823)) (node (lf 1482805) (lf 1112470480947937288) (lf 1482805) (lf 1482805)) (node (lf 7181475939) (lf 738667310071709708) (lf 7181475939) (lf 7181475939)) (node (lf 3260715) (lf 108860241739846) (lf 3260715) (lf 3260715))) (node (node (lf 17985282052) (lf 116553870213144) (lf 17985282052) (lf 17985282052)) (node (lf 35738222026805) (lf 1062927585371848718) (lf 35738222026805) (lf 35738222026805)) (node (lf 200118431989860) (lf 738668410388643854) (lf 200118431989860) (lf 200118431989860)) (lf 3309929)) (node (node (lf 10404369013426501148690) (lf 131954817695774) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 7896134315035445444742) (lf 12013535312) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121131061) (lf 7305793440084505690132) (lf 8121131061) (lf 8121131061)) (lf 116561319460892)) (node (node (lf 11745435815) (lf 136355549380728) (lf 11745435815) (lf 11745435815)) (node (lf 22549241934) (lf 8781496930589865377800) (lf 22549241934) (lf 22549241934)) (node (lf 140204578824383) (lf 891802892347424804) (lf 140204578824383) (lf 140204578824383)) (lf 136352529481848))) (node (node (node (lf 1409392645) (lf 1144030866671910996) (lf 1409392645) (lf 1409392645)) (node (lf 9002857885867424759956) (lf 1071955126732570632) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 125909316706469) (lf 882782498953134092) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359035) (lf 129750962896976) (lf 3359035) (lf 3359035))) (node (node (lf 9530605704) (lf 102266124582940) (lf 9530605704) (lf 9530605704)) (node (lf 139100905971885) (lf 1062947928283119636) (lf 139100905971885) (lf 139100905971885)) (node (lf 139104127393965) (lf 882783598598979598) (lf 139104127393965) (lf 139104127393965)) (lf 3408249)) (node (node (lf 10478164998020038606868) (lf 9371729708147047514152) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 13490512069) (lf 8707493781512778776584) (lf 13490512069) (lf 13490512069)) (node (lf 9298276040562678857908) (lf 81370169442324) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 9328656414)) (node (node (lf 101166412513444) (lf 1135039059573309492) (lf 101166412513444) (lf 101166412513444)) (node (lf 117112149942421) (lf 74773099577352) (lf 117112149942421) (lf 117112149942421)) (node (lf 3252619) (lf 1062939680603734052) (lf 3252619) (lf 3252619)) (lf 107214463828020))) (node (node (node (lf 1105927) (lf 131956831969382) (lf 1105927) (lf 1105927)) (node (lf 1564839) (lf 891811141905858572) (lf 1564839) (lf 1564839)) (node (lf 131407143526567) (lf 76972122931212) (lf 131407143526567) (lf 131407143526567)) (lf 3293509)) (node (node (lf 29139004465171) (lf 131953475354652) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362592317) (lf 90166127910948) (lf 4362592317) (lf 4362592317)) (node (lf 140203907735727) (lf 1062927584633520142) (lf 140203907735727) (lf 140203907735727)) (lf 13086457880)) (node (node (lf 55528894275589) (lf 1080990365681238056) (lf 55528894275589) (lf 55528894275589)) (node (lf 1695939) (lf 6936642379230459625480) (lf 1695939) (lf 1695939)) (node (lf 8389615675) (lf 8707709964190497603610) (lf 8389615675) (lf 8389615675)) (lf 900812293779554344)) (node (node (lf 1062952877763625100) (lf 1080981571735568456) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1761481) (lf 6936615359831718608908) (lf 1761481) (lf 1761481)) (node (lf 3293453) (lf 1062952873400860732) (lf 3293453) (lf 3293453)) (lf 1026922978950807610)))) (node (node (node (node (lf 155655) (lf 138547794247744) (lf 155655) (lf 155655)) (node (lf 20401618990) (lf 1144046262183510118) (lf 20401618990) (lf 20401618990)) (node (lf 68725718556701) (lf 6051225687487578062860) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326235) (lf 107760730112068) (lf 3326235) (lf 3326235))) (node (node (lf 9740205152082650513412) (lf 109955994845208) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4094124059) (lf 846775145766289422) (lf 4094124059) (lf 4094124059)) (node (lf 1925227) (lf 6936669404126758780942) (lf 1925227) (lf 1925227)) (lf 3539287)) (node (node (lf 117657878806662) (lf 1035953265466703900) (lf 117657878806662) (lf 117657878806662)) (node (lf 7822338331541218279556) (lf 135802974355526) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2056439) (lf 738671708118220820) (lf 2056439) (lf 2056439)) (lf 13086474268)) (node (node (lf 125906229436549) (lf 136350985551936) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449731143) (lf 738665111048454152) (lf 7449731143) (lf 7449731143)) (node (lf 139105067180221) (lf 846766895268331556) (lf 139105067180221) (lf 139105067180221)) (lf 11543863360))) (node (node (node (lf 1204363) (lf 1135017070347386952) (lf 1204363) (lf 1204363)) (node (lf 93091568025198314593337380) (lf 806234502379896840) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8634112179769926238370) (lf 8781388846397831544844) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211569) (lf 1062958370959114310) (lf 3211569) (lf 3211569))) (node (node (lf 918828891447050372) (lf 138554572242968) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 68723570860085) (lf 846758097833058324) (lf 68723570860085) (lf 68723570860085)) (node (lf 139104127639781) (lf 738668412804562958) (lf 139104127639781) (lf 139104127639781)) (lf 3260781)) (node (node (lf 119859250946186) (lf 900814494748966952) (lf 119859250946186) (lf 119859250946186)) (node (lf 1646665) (lf 129754385449054) (lf 1646665) (lf 1646665)) (node (lf 7852564533) (lf 882786899415564308) (lf 7852564533) (lf 7852564533)) (lf 126453166161948)) (node (node (lf 15503515783) (lf 1144050656337707128) (lf 15503515783) (lf 15503515783)) (node (lf 14295916691) (lf 882780299929878536) (lf 14295916691) (lf 14295916691)) (node (lf 140204243271870) (lf 891802894763343908) (lf 140204243271870) (lf 140204243271870)) (lf 107214061174830))) (node (node (node (lf 4630683653) (lf 1117010364661170262) (lf 4630683653) (lf 4630683653)) (node (lf 516147) (lf 806225706555179020) (lf 516147) (lf 516147)) (node (lf 134705543946405) (lf 882782501369053196) (lf 134705543946405) (lf 134705543946405)) (node (lf 3277117) (lf 129750962896988) (lf 3277117) (lf 3277117))) (node (node (lf 5570207763) (lf 125355869110300) (lf 5570207763) (lf 5570207763)) (node (lf 138551150198956) (lf 882803943590625306) (lf 138551150198956) (lf 138551150198956)) (node (lf 9298240007368015970476) (lf 891790796914212878) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3187075)) (node (node (lf 52228882882575) (lf 900812289283194920) (lf 52228882882575) (lf 52228882882575)) (node (lf 110514207752328) (lf 6051171642093026263048) (lf 110514207752328) (lf 110514207752328)) (node (lf 974935) (lf 1062930884510711828) (lf 974935) (lf 974935)) (lf 16107266078)) (node (node (lf 7181131823) (lf 9371846811632964010042) (lf 7181131823) (lf 7181131823)) (node (lf 134704470204565) (lf 74773099675656) (lf 134704470204565) (lf 134704470204565)) (node (lf 3514795) (lf 882808887232200764) (lf 3514795) (lf 3514795)) (lf 1035926879670681652))) (node (node (node (lf 4764803079) (lf 1135033563021803622) (lf 4764803079) (lf 4764803079)) (node (lf 2023591) (lf 76973800554508) (lf 2023591) (lf 2023591)) (node (lf 1108012517094375590) (lf 1062926485121908748) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3293511)) (node (node (lf 46730922074117) (lf 900822184887795740) (lf 46730922074117) (lf 46730922074117)) (node (lf 11806492703664705601592) (lf 891816092325429308) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8855513644349823500462) (lf 1071934784022495246) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 9328656408)) (node (node (lf 10773348927598900822020) (lf 1144046258022760488) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1794243) (lf 666607517815701512) (lf 1794243) (lf 1794243)) (node (lf 16980599003) (lf 882790195534528538) (lf 16980599003) (lf 16980599003)) (lf 1026927928699289640)) (node (node (lf 385039) (lf 9150611991234194735176) (lf 385039) (lf 385039)) (node (lf 2040021) (lf 639588119074684940) (lf 2040021) (lf 2040021)) (node (lf 3244303) (lf 1062952873400959036) (lf 3244303) (lf 3244303)) (lf 1116994971498381370)))) (node (node (node (node (lf 548883) (lf 954873085252239432) (lf 548883) (lf 548883)) (node (lf 434227) (lf 16576544819) (lf 434227) (lf 434227)) (node (lf 1567320846287716380) (lf 693631313797922828) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3178789) (lf 1062957271447486532) (lf 3178789) (lf 3178789))) (node (node (lf 13490004103) (lf 11543248920) (lf 13490004103) (lf 13490004103)) (node (lf 138001394393243) (lf 78070694699022) (lf 138001394393243) (lf 138001394393243)) (node (lf 1007723) (lf 693632414249074702) (lf 1007723) (lf 1007723)) (lf 3293533)) (node (node (lf 1261038683667218440) (lf 1117019159478976540) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1630279) (lf 12013240400) (lf 1630279) (lf 1630279)) (node (lf 2056371) (lf 738671711339446292) (lf 2056371) (lf 2056371)) (lf 95666840125468)) (node (node (lf 8412526037914533249156) (lf 1117002670294368328) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7449731087) (lf 8781388844198808289288) (lf 7449731087) (lf 7449731087)) (node (lf 139105000128700) (lf 7305793448880598712356) (lf 139105000128700) (lf 139105000128700)) (lf 109964250415176))) (node (node (node (lf 1597587) (lf 1026937276360065108) (lf 1597587) (lf 1597587)) (node (lf 103916265447573) (lf 1112497968739041288) (lf 103916265447573) (lf 103916265447573)) (node (lf 7315693637) (lf 846753701128798220) (lf 7315693637) (lf 7315693637)) (node (lf 3375413) (lf 6308986960) (lf 3375413) (lf 3375413))) (node (node (lf 1216014783430770703) (lf 837761893560287260) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 68723839311901) (lf 81369229582356) (lf 68723839311901) (lf 68723839311901)) (node (lf 132507057823949) (lf 846754801445732366) (lf 132507057823949) (lf 132507057823949)) (lf 3244399)) (node (node (lf 51129237069845) (lf 131952939434024) (lf 51129237069845) (lf 51129237069845)) (node (lf 5436416071) (lf 5682227753418909384712) (lf 5436416071) (lf 5436416071)) (node (lf 16712114389) (lf 8707754996888236507156) (lf 16712114389) (lf 16712114389)) (lf 136352529055772)) (node (node (lf 2751766537) (lf 1080989266572247086) (lf 2751766537) (lf 2751766537)) (node (lf 8043744303020015894674) (lf 882780302345797640) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926889590849) (lf 1071946878650286116) (lf 70926889590849) (lf 70926889590849)) (lf 131953073414190))) (node (node (node (lf 11074084997) (lf 131956697292900) (lf 11074084997) (lf 11074084997)) (node (lf 1515699) (lf 738667308125552652) (lf 1515699) (lf 1515699)) (node (lf 1099004218327990436) (lf 8707754992490189996044) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3375425)) (node (node (lf 14161191059) (lf 138550008840220) (lf 14161191059) (lf 14161191059)) (node (lf 4362592287) (lf 84668569772058) (lf 4362592287) (lf 4362592287)) (node (lf 13503584176538450182222) (lf 8781541969884674048014) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3539325)) (node (node (lf 303139) (lf 1080973873006575656) (lf 303139) (lf 303139)) (node (lf 876611) (lf 639585919246123016) (lf 876611) (lf 876611)) (node (lf 2023639) (lf 738675007458410522) (lf 2023639) (lf 2023639)) (lf 138547794247710)) (node (node (lf 163834346553378) (lf 131955757334592) (lf 163834346553378) (lf 163834346553378)) (node (lf 12618104422856248672278) (lf 1062924286098653192) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211529) (lf 891816085681651772) (lf 3211529) (lf 3211529)) (lf 1116991672963498036))) (node (node (node (lf 11208302727) (lf 138554572365948) (lf 11208302727) (lf 11208302727)) (node (lf 3825639449) (lf 135799082041356) (lf 3825639449) (lf 3825639449)) (node (lf 6913040457) (lf 1062926486464200716) (lf 6913040457) (lf 6913040457)) (lf 3260747)) (node (node (lf 117110136283283) (lf 116553870213148) (lf 117110136283283) (lf 117110136283283)) (node (lf 1614019) (lf 103360401735731) (lf 1614019) (lf 1614019)) (node (lf 16175186156) (lf 1071934785230585870) (lf 16175186156) (lf 16175186156)) (lf 116561319460888)) (node (node (lf 125905424130211) (lf 131953476337716) (lf 125905424130211) (lf 125905424130211)) (node (lf 1925259) (lf 666607520231620616) (lf 1925259) (lf 1925259)) (node (lf 17114816699) (lf 891797394789285914) (lf 17114816699) (lf 17114816699)) (lf 131952670171176)) (node (node (lf 7449468943) (lf 1117024662405972040) (lf 7449468943) (lf 7449468943)) (node (lf 1794139) (lf 639588121490604044) (lf 1794139) (lf 1794139)) (node (lf 3391763) (lf 1062952874743267388) (lf 3391763) (lf 3391763)) (lf 109964249595968)))) (node (node (node (node (lf 1138821) (lf 1035937874786959432) (lf 1138821) (lf 1138821)) (node (lf 1482931) (lf 806222407751811080) (lf 1482931) (lf 1482931)) (node (lf 12913288357382577635406) (lf 8781343810401557757964) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3326245) (lf 108857825820742) (lf 3326245) (lf 3326245))) (node (node (lf 1171595) (lf 139649520484376) (lf 1171595) (lf 1171595)) (node (lf 9224227824150620029082) (lf 78071634223118) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040943843) (lf 6936714440123032567822) (lf 16040943843) (lf 16040943843)) (lf 3277151)) (node (node (lf 50031738724379) (lf 1135043453861691420) (lf 50031738724379) (lf 50031738724379)) (node (lf 127007486189767) (lf 129754385449040) (lf 127007486189767) (lf 127007486189767)) (node (lf 9224480056518695862450) (lf 846758099980615700) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 107214866432028)) (node (node (lf 3154452519) (lf 1144030865128407124) (lf 3154452519) (lf 3154452519)) (node (lf 130855776862350) (lf 846751502105542664) (lf 130855776862350) (lf 130855776862350)) (node (lf 2089087) (lf 8707745998485074772004) (lf 2089087) (lf 2089087)) (lf 16107536523))) (node (node (node (lf 872488965) (lf 1117009265149542484) (lf 872488965) (lf 872488965)) (node (lf 134702859460757) (lf 98415418245128) (lf 134702859460757) (lf 134702859460757)) (node (lf 59930162274341) (lf 8781496932788888633356) (lf 59930162274341) (lf 59930162274341)) (node (lf 3359031) (lf 129749620605008) (lf 3359031) (lf 3359031))) (node (node (lf 9597722761) (lf 131952669949980) (lf 9597722761) (lf 9597722761)) (node (lf 11658900734477227950108) (lf 81371847163924) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 132507057627309) (lf 846754803861651470) (lf 132507057627309) (lf 132507057627309)) (lf 3391859)) (node (node (lf 33537050976269) (lf 783718698434543656) (lf 33537050976269) (lf 33537050976269)) (node (lf 44535120437257) (lf 7305541231908302716936) (lf 44535120437257) (lf 44535120437257)) (node (lf 16980549813) (lf 81370169344020) (lf 16980549813) (lf 16980549813)) (lf 92368305192990)) (node (node (lf 335881) (lf 131953475452980) (lf 335881) (lf 335881)) (node (lf 12544308438262509879316) (lf 8707754990291166740488) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3162371) (lf 1071946878650384420) (lf 3162371) (lf 3162371)) (lf 1135002772938129454))) (node (node (node (lf 13221601413) (lf 1135032459752079460) (lf 13221601413) (lf 13221601413)) (node (lf 2023609) (lf 846775145632071692) (lf 2023609) (lf 2023609)) (node (lf 6913024071) (lf 76972122832908) (lf 6913024071) (lf 6913024071)) (lf 3178821)) (node (node (lf 7748434236364146507923) (lf 131953072652316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819325103) (lf 882803944261713956) (lf 12819325103) (lf 12819325103)) (node (lf 140203907735787) (lf 1062927584633421838) (lf 140203907735787) (lf 140203907735787)) (lf 3211649)) (node (node (lf 1017911383462019235) (lf 1080980470076440616) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1679555) (lf 8781289765007005958152) (lf 1679555) (lf 1679555)) (node (lf 16712114361) (lf 7305757414586021543962) (lf 16712114361) (lf 16712114361)) (lf 783718703467708456)) (node (node (lf 130304812884109) (lf 138554572243008) (lf 130304812884109) (lf 130304812884109)) (node (lf 1108003719927611542) (lf 1062924287440945160) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178765) (lf 8781541995173441486908) (lf 3178765) (lf 3178765)) (lf 1144021519816441908))) (node (node (node (lf 13355835527) (lf 1135043454868357240) (lf 13355835527) (lf 13355835527)) (node (lf 8120705081) (lf 1071955127001006092) (lf 8120705081) (lf 8120705081)) (node (lf 6912811049) (lf 6936642382528994508814) (lf 6912811049) (lf 6912811049)) (lf 3211601)) (node (node (lf 954862087049461892) (lf 139646432968732) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1613893) (lf 1112497972765573188) (lf 1613893) (lf 1613893)) (node (lf 958515) (lf 7305604288900155785236) (lf 958515) (lf 958515)) (lf 126456924258328)) (node (node (lf 99517413531813) (lf 102266124632122) (lf 99517413531813) (lf 99517413531813)) (node (lf 15906480269) (lf 693629114774667272) (lf 15906480269) (lf 15906480269)) (node (lf 70926889607277) (lf 1071941381092147226) (lf 70926889607277) (lf 70926889607277)) (lf 1134999474403246120)) (node (node (lf 130854635823270) (lf 1135039061720793172) (lf 130854635823270) (lf 130854635823270)) (node (lf 6241869851) (lf 7231790286609372577804) (lf 6241869851) (lf 6241869851)) (node (lf 3408153) (lf 891820484667686980) (lf 3408153) (lf 3408153)) (lf 117660831105088))))) (node (node (node (node (node (lf 155653) (lf 16107724864) (lf 155653) (lf 155653)) (node (lf 167130062766120) (lf 1135039062794535012) (lf 167130062766120) (lf 167130062766120)) (node (lf 16846119067) (lf 8707529812508821061644) (lf 16846119067) (lf 16846119067)) (node (lf 3195163) (lf 107758448410692) (lf 3195163) (lf 3195163))) (node (node (lf 40134926082057) (lf 1144052856904466556) (lf 40134926082057) (lf 40134926082057)) (node (lf 16711622825) (lf 693632411363393550) (lf 16711622825) (lf 16711622825)) (node (lf 1621361843396968488) (lf 8707529813608332689422) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3391829)) (node (node (lf 5838725143) (lf 131955623100444) (lf 5838725143) (lf 5838725143)) (node (lf 11953940565910645915652) (lf 108863664291910) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2007267) (lf 6936714443421567451156) (lf 2007267) (lf 2007267)) (lf 138547794247704)) (node (node (lf 99517413499013) (lf 125355869110336) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449747535) (lf 6936714436824497684488) (lf 7449747535) (lf 7449747535)) (node (lf 68726792364093) (lf 84670986043418) (lf 68726792364093) (lf 68726792364093)) (lf 98967590363188))) (node (node (node (lf 1204359) (lf 1117002668079775816) (lf 1204359) (lf 1204359)) (node (lf 31339638464533) (lf 693629112828510216) (lf 31339638464533) (lf 31339638464533)) (node (lf 15504023779) (lf 738667310877016076) (lf 15504023779) (lf 15504023779)) (node (lf 3309867) (lf 1062958370959097926) (lf 3309867) (lf 3309867))) (node (node (lf 17985404941) (lf 16106651672) (lf 17985404941) (lf 17985404941)) (node (lf 35738222026781) (lf 1071934784022142990) (lf 35738222026781) (lf 35738222026781)) (node (lf 200119438647402) (lf 738668410522861582) (lf 200119438647402) (lf 200119438647402)) (lf 3178861)) (node (node (lf 120409073868947) (lf 783720904437121064) (lf 120409073868947) (lf 120409073868947)) (node (lf 8486430125394151096454) (lf 16576938064) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389566565) (lf 882786896194338836) (lf 8389566565) (lf 8389566565)) (lf 117660831105052)) (node (node (lf 15503532199) (lf 138554572636284) (lf 15503532199) (lf 15503532199)) (node (lf 22549241928) (lf 846751505326768136) (lf 22549241928) (lf 22549241928)) (node (lf 140204511772910) (lf 891802892481642532) (lf 140204511772910) (lf 140204511772910)) (lf 138550008963196))) (node (node (node (lf 2483134469) (lf 1026938375871692886) (lf 2483134469) (lf 2483134469)) (node (lf 9002839869819446395028) (lf 806222408020246540) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134706081079493) (lf 882782499087351820) (lf 134706081079493) (lf 134706081079493)) (node (lf 3440955) (lf 130850474541136) (lf 3440955) (lf 3440955))) (node (node (lf 1204243) (lf 11543248924) (lf 1204243) (lf 1204243)) (node (lf 103916332548268) (lf 1071938082557026324) (lf 103916332548268) (lf 103916332548268)) (node (lf 9298240007368016167116) (lf 8707745986390446866446) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3424633)) (node (node (lf 10478164998020038606860) (lf 7379508369780556333096) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 110514274869385) (lf 8781280757807751200776) (lf 110514274869385) (lf 110514274869385)) (node (lf 991351) (lf 1062930883168403476) (lf 991351) (lf 991351)) (lf 13086752798)) (node (node (lf 92919873962120) (lf 131953878106170) (lf 92919873962120) (lf 92919873962120)) (node (lf 16443416773) (lf 1062924286098538504) (lf 16443416773) (lf 16443416773)) (node (lf 3293443) (lf 1071946879858491428) (lf 3293443) (lf 3293443)) (lf 900827139937992756))) (node (node (node (lf 1006706695) (lf 1117019160754192486) (lf 1006706695) (lf 1006706695)) (node (lf 1564823) (lf 1112497969007476748) (lf 1564823) (lf 1564823)) (node (lf 131407143297191) (lf 1062926485121892364) (lf 131407143297191) (lf 131407143297191)) (lf 3342661)) (node (node (lf 46732801122323) (lf 1116991671687872540) (lf 46732801122323) (lf 46732801122323)) (node (lf 4362575929) (lf 98417297309732) (lf 4362575929) (lf 4362575929)) (node (lf 140203773452463) (lf 1071934784022478862) (lf 140203773452463) (lf 140203773452463)) (lf 92368305192984)) (node (node (lf 10773132748219717271556) (lf 9150620980841263448104) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1794255) (lf 7231790284410349322248) (lf 1794255) (lf 1794255)) (node (lf 8255266875) (lf 846761400931418138) (lf 8255266875) (lf 8255266875)) (lf 900812289283219496)) (node (node (lf 1433647) (lf 9371909869724328706120) (lf 1433647) (lf 1433647)) (node (lf 2040023) (lf 7231763265011608305676) (lf 2040023) (lf 2040023)) (node (lf 3326221) (lf 1071960072789819452) (lf 3326221) (lf 3326221)) (lf 1035930178205564986)))) (node (node (node (node (lf 286727) (lf 138551552344128) (lf 286727) (lf 286727)) (node (lf 167130062766120) (lf 1135043461646352504) (lf 167130062766120) (lf 167130062766120)) (node (lf 1567320846287716436) (lf 6936669403027247153164) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3490077) (lf 107758448508996) (lf 3490077) (lf 3490077))) (node (node (lf 9740205152083657170950) (lf 16106356760) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 94905178124558541550665754) (lf 882803942785318926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7449976939) (lf 7231817309306648477710) (lf 7449976939) (lf 7449976939)) (lf 3178845)) (node (node (lf 1261021641035644936) (lf 131956696973340) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8412634141899923931268) (lf 1062958375723958342) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2023603) (lf 738671708923527188) (lf 2023603) (lf 2023603)) (lf 92368305192988)) (node (node (lf 6641602578041397330052) (lf 138550008840256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5302181903) (lf 738665111853760520) (lf 5302181903) (lf 5302181903)) (node (lf 139104664527037) (lf 8707709969688055742500) (lf 139104664527037) (lf 139104664527037)) (lf 11543273536))) (node (node (node (lf 1335435) (lf 1144024265844047944) (lf 1335435) (lf 1335435)) (node (lf 93091568025198314593337364) (lf 846751500763291656) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1876069) (lf 738667313292935180) (lf 1876069) (lf 1876069)) (node (lf 3244337) (lf 1071965570348073030) (lf 3244337) (lf 3244337))) (node (node (lf 1171471) (lf 11542970396) (lf 1171471) (lf 1171471)) (node (lf 68723570860061) (lf 882803943187972116) (lf 68723570860061) (lf 68723570860061)) (node (lf 130307900350637) (lf 7231970431693979353102) (lf 130307900350637) (lf 130307900350637)) (lf 3309933)) (node (node (lf 981886983751221386) (lf 954857690277511208) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 44535120453701) (lf 130849870561374) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852433461) (lf 891794095449096212) (lf 7852433461) (lf 7852433461)) (lf 16107266076)) (node (node (lf 8486285992611741450374) (lf 1144052855360962684) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698602707) (lf 882780300064096264) (lf 14698602707) (lf 14698602707)) (node (lf 70927023841401) (lf 90166128148516) (lf 70927023841401) (lf 70927023841401)) (lf 900815592314437678))) (node (node (node (lf 4630814725) (lf 1117010368419266646) (lf 4630814725) (lf 4630814725)) (node (lf 417815) (lf 666609718650896396) (lf 417815) (lf 417815)) (node (lf 1099008066820260036) (lf 891789697402585100) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3309885) (lf 1071986461069115486) (lf 3309885) (lf 3309885))) (node (node (lf 82814444134824463330082835) (lf 126455380754460) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 138551150149804) (lf 891811142845382682) (lf 138551150149804) (lf 138551150149804)) (node (lf 9298226494919463764140) (lf 891790797719519246) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3219847)) (node (node (lf 52231030431759) (lf 131952670146600) (lf 52231030431759) (lf 52231030431759)) (node (lf 745551) (lf 6936615357632695353352) (lf 745551) (lf 745551)) (node (lf 2040055) (lf 7231862351899992031258) (lf 2040055) (lf 2040055)) (lf 16107724830)) (node (node (lf 163831125229602) (lf 131954817695808) (lf 163831125229602) (lf 163831125229602)) (node (lf 1098995421161226388) (lf 1062924286098636808) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3547567) (lf 882808887366418492) (lf 3547567) (lf 3547567)) (lf 1035935128759353396))) (node (node (node (lf 4764852231) (lf 1144040762276560998) (lf 4764852231) (lf 4764852231)) (node (lf 9076653869361316282518) (lf 135799081926668) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1108016365720617126) (lf 1071933684510867468) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3539273)) (node (node (lf 46732801155093) (lf 131953878056988) (lf 46732801155093) (lf 46732801155093)) (node (lf 1597507) (lf 103366106153020) (lf 1597507) (lf 1597507)) (node (lf 9372026984762365821102) (lf 78073916276750) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 13086752792)) (node (node (lf 10773348927599102173188) (lf 131953073684526) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1925315) (lf 666607517949919240) (lf 1925315) (lf 1925315)) (node (lf 16980598971) (lf 882790195668746266) (lf 16980598971) (lf 16980598971)) (lf 1035920282600914984)) (node (node (lf 909359) (lf 9371972920119112007752) (lf 909359) (lf 909359)) (node (lf 16711852233) (lf 639588119208902668) (lf 16711852233) (lf 16711852233)) (node (lf 3260687) (lf 1071960072789917756) (lf 3260687) (lf 3260687)) (lf 1116999922454822970)))) (node (node (node (node (lf 548899) (lf 963880284506996808) (lf 548899) (lf 548899)) (node (lf 483379) (lf 806221308240166920) (lf 483379) (lf 483379)) (node (lf 12839492372788973043740) (lf 693631314603229196) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3195173) (lf 1071964470836445252) (lf 3195173) (lf 3195173))) (node (node (lf 13490266249) (lf 109962706092056) (lf 13490266249) (lf 13490266249)) (node (lf 138001528610971) (lf 98415820800014) (lf 138001528610971) (lf 138001528610971)) (node (lf 16040960235) (lf 8707556835206096961550) (lf 16040960235) (lf 16040960235)) (lf 3342685)) (node (node (lf 1261038683667202056) (lf 136355548954652) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 56630687899719) (lf 16576643152) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859795) (lf 7231970434992514236436) (lf 1859795) (lf 1859795)) (lf 95662008287260)) (node (node (lf 8412526040113556504708) (lf 1135017068803883080) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040714439) (lf 738665114269679624) (lf 16040714439) (lf 16040714439)) (node (lf 139105000063164) (lf 882795692287361060) (lf 139105000063164) (lf 139105000063164)) (lf 125355869429860))) (node (node (node (lf 1597603) (lf 1035944475614822484) (lf 1597603) (lf 1597603)) (node (lf 101716973625493) (lf 98415418146824) (lf 101716973625493) (lf 101716973625493)) (node (lf 7315693605) (lf 846753701934104588) (lf 7315693605) (lf 7315693605)) (node (lf 3391797) (lf 129749620588624) (lf 3391797) (lf 3391797))) (node (node (lf 9961593105864873598982) (lf 900812289282998300) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 68723570810909) (lf 98416223453204) (lf 68723570810909) (lf 68723570810909)) (node (lf 132507057823917) (lf 846754801579950094) (lf 132507057823917) (lf 132507057823917)) (lf 3285391)) (node (node (lf 33537051025421) (lf 1135001675372658728) (lf 33537051025421) (lf 33537051025421)) (node (lf 44535120453641) (lf 6051162634893771505672) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712114357) (lf 8781541973183208931348) (lf 16712114357) (lf 16712114357)) (lf 138547794247708)) (node (node (lf 335909) (lf 1135039059170656302) (lf 335909) (lf 335909)) (node (lf 1744981) (lf 891787498379329544) (lf 1744981) (lf 1744981)) (node (lf 1729453183866994808) (lf 90168544067620) (lf 1729453183866994808) (lf 1729453183866994808)) (lf 131954482987054))) (node (node (node (lf 13221568645) (lf 131956697751652) (lf 13221568645) (lf 13221568645)) (node (lf 1564857) (lf 806234502648332300) (lf 1564857) (lf 1564857)) (node (lf 9003074083391570215076) (lf 8781541968785162420236) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440961)) (node (node (lf 10403111059) (lf 139649520484380) (lf 10403111059) (lf 10403111059)) (node (lf 4228341791) (lf 1062947928685772826) (lf 4228341791) (lf 4228341791)) (node (lf 13503516619794991923246) (lf 891790800135438350) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3359103)) (node (node (lf 11208532131) (lf 9150485872852442087464) (lf 11208532131) (lf 11208532131)) (node (lf 876635) (lf 639585920051429384) (lf 876635) (lf 876635)) (node (lf 2039929) (lf 8781388854094412939290) (lf 2039929) (lf 2039929)) (lf 139651063988254)) (node (node (lf 103915460010125) (lf 131956696973376) (lf 103915460010125) (lf 103915460010125)) (node (lf 12618104419007622332438) (lf 1071931485487611912) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227913) (lf 891816086486958140) (lf 3227913) (lf 3227913)) (lf 1116999922052169780))) (node (node (node (lf 13355786375) (lf 138554572824700) (lf 13355786375) (lf 13355786375)) (node (lf 8120639541) (lf 1062947927746248716) (lf 8120639541) (lf 8120639541)) (node (lf 6913040425) (lf 1071933685718958092) (lf 6913040425) (lf 6913040425)) (lf 3293515)) (node (node (lf 98966046916740) (lf 16106651676) (lf 98966046916740) (lf 98966046916740)) (node (lf 1630403) (lf 1062952878165819452) (lf 1630403) (lf 1630403)) (node (lf 16175186156) (lf 6051225691885624573972) (lf 16175186156) (lf 16175186156)) (lf 125353654517784)) (node (node (lf 99517413499043) (lf 1116991675178090548) (lf 99517413499043) (lf 99517413499043)) (node (lf 8634058124478226382986) (lf 6051225685288554807304) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16846119099) (lf 84668570009626) (lf 16846119099) (lf 16846119099)) (lf 131954482937896)) (node (node (lf 131403384938639) (lf 1135039060915486792) (lf 131403384938639) (lf 131403384938639)) (node (lf 6376104027) (lf 5682263784414951669772) (lf 6376104027) (lf 6376104027)) (node (lf 3227925) (lf 1071960073998024764) (lf 3227925) (lf 3227925)) (lf 116557561364544)))) (node (node (node (node (lf 1204357) (lf 1035937878545055816) (lf 1204357) (lf 1204357)) (node (lf 1532083) (lf 1112467182413004808) (lf 1532083) (lf 1532083)) (node (lf 12913148743045081579550) (lf 693631317019148300) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162411) (lf 108857960038470) (lf 3162411) (lf 3162411))) (node (node (lf 1269899) (lf 98960341893144) (lf 1269899) (lf 1269899)) (node (lf 1126003273486450842) (lf 98415820914702) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16846282987) (lf 7231862345302922264590) (lf 16846282987) (lf 16846282987)) (lf 3318163)) (node (node (lf 10404224882845128286226) (lf 131952669949982) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 127007083520135) (lf 130849266335795) (lf 127007083520135) (lf 127007083520135)) (node (lf 2007157) (lf 846758100114833428) (lf 2007157) (lf 2007157)) (lf 9328656412)) (node (node (lf 6912548903) (lf 1035953270164340836) (lf 6912548903) (lf 6912548903)) (node (lf 184723389923400) (lf 846751502910849032) (lf 184723389923400) (lf 184723389923400)) (node (lf 70927023726687) (lf 8781532974780047196196) (lf 70927023726687) (lf 70927023726687)) (lf 16107536451))) (node (node (node (lf 1409359877) (lf 1117009268907638868) (lf 1409359877) (lf 1409359877)) (node (lf 134702322458773) (lf 1062947927477813256) (lf 134702322458773) (lf 134702322458773)) (node (lf 107598678076771388835266596) (lf 846753704350023692) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408183) (lf 130849266450512) (lf 3408183) (lf 3408183))) (node (node (lf 1171597) (lf 1116985074618007580) (lf 1171597) (lf 1171597)) (node (lf 11658900736126696718364) (lf 135799618895892) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 139104127590605) (lf 7305793436785970806798) (lf 139104127590605) (lf 139104127590605)) (lf 3506547)) (node (node (lf 51129237020685) (lf 8412499016312405999656) (lf 51129237020685) (lf 51129237020685)) (node (lf 4899512329) (lf 630578719991365640) (lf 4899512329) (lf 4899512329)) (node (lf 16443547861) (lf 1062930883168305172) (lf 16443547861) (lf 16443547861)) (lf 95666840125470)) (node (node (lf 92919941079177) (lf 1080973873811882036) (lf 92919941079177) (lf 92919941079177)) (node (lf 12544308434414017740820) (lf 8781541966586139164680) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3187075) (lf 90168544165924) (lf 3187075) (lf 3187075)) (lf 1135014320159031342))) (node (node (node (lf 11074183301) (lf 1135032463510175844) (lf 11074183301) (lf 11074183301)) (node (lf 1564851) (lf 882803942651101196) (lf 1564851) (lf 1564851)) (node (lf 7449927751) (lf 1062926485121794060) (lf 7449927751) (lf 7449927751)) (lf 3195205)) (node (node (lf 1220629) (lf 837768490630152220) (lf 1220629) (lf 1220629)) (node (lf 17114325179) (lf 891811143516471332) (lf 17114325179) (lf 17114325179)) (node (lf 140203907735783) (lf 1071934784022380558) (lf 140203907735783) (lf 140203907735783)) (lf 3277185)) (node (node (lf 1351717) (lf 8486529186987256873000) (lf 1351717) (lf 1351717)) (node (lf 1794253) (lf 639585922467348488) (lf 1794253) (lf 1794253)) (node (lf 136905708437688) (lf 846761397710192666) (lf 136905708437688) (lf 136905708437688)) (lf 837761898996252712)) (node (node (lf 103365704188044) (lf 139654083887168) (lf 103365704188044) (lf 103365704188044)) (node (lf 1761493) (lf 5460875833932270125068) (lf 1761493) (lf 1761493)) (node (lf 3195149) (lf 891816088902877244) (lf 3195149) (lf 3195149)) (lf 102263910039610))) (node (node (node (lf 13355901063) (lf 1135043458626453624) (lf 13355901063) (lf 13355901063)) (node (lf 3825541145) (lf 1112519959240359948) (lf 3825541145) (lf 3825541145)) (node (lf 8121000009) (lf 7231790287708884205582) (lf 8121000009) (lf 8121000009)) (lf 3244369)) (node (node (lf 954862087049461892) (lf 1035937872303685660) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 55531042054213) (lf 107764152664132) (lf 55531042054213) (lf 55531042054213)) (node (lf 1007667) (lf 693635711844433940) (lf 1007667) (lf 1007667)) (lf 16107266072)) (node (node (lf 95119098552453) (lf 131953878990906) (lf 95119098552453) (lf 95119098552453)) (node (lf 129756131000460) (lf 693629115579973640) (lf 129756131000460) (lf 129756131000460)) (node (lf 70926889607261) (lf 84670985928730) (lf 70926889607261) (lf 70926889607261)) (lf 1135014319756378152)) (node (node (lf 130853629116558) (lf 1144046260975550548) (lf 130853629116558) (lf 130853629116558)) (node (lf 6376087579) (lf 7305577262904345001996) (lf 6376087579) (lf 6376087579)) (node (lf 3424537) (lf 8707755023276515573828) (lf 3424537) (lf 3424537)) (lf 125353654517824))))) (node (node (node (node (node (lf 286725) (lf 136348770959424) (lf 286725) (lf 286725)) (node (lf 167130062766120) (lf 1117024664419237990) (lf 167130062766120) (lf 167130062766120)) (node (lf 137453652033690) (lf 8781316788803793485836) (lf 137453652033690) (lf 137453652033690)) (node (lf 3277083) (lf 1062957271447371844) (lf 3277083) (lf 3277083))) (node (node (lf 9740061028098481635332) (lf 11542954008) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 136351858458792) (lf 806229005224329230) (lf 136351858458792) (lf 136351858458792)) (node (lf 1621351947657871400) (lf 8781316789903305113614) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3490133)) (node (node (lf 14429642899) (lf 1135023662652096540) (lf 14429642899) (lf 14429642899)) (node (lf 125908377215173) (lf 135802974240838) (lf 125908377215173) (lf 125908377215173)) (node (lf 2007251) (lf 7231862348601457147924) (lf 2007251) (lf 2007251)) (lf 138551552344088)) (node (node (lf 125906229502117) (lf 126455380754496) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436465167) (lf 7231862342004387381256) (lf 5436465167) (lf 5436465167)) (node (lf 114852675792889672658419804) (lf 1062934183045595162) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 107214464712756))) (node (node (node (lf 1335431) (lf 1117002671837872200) (lf 1335431) (lf 1335431)) (node (lf 33538661720085) (lf 806229004821676040) (lf 33538661720085) (lf 33538661720085)) (node (lf 15504007331) (lf 738667311011233804) (lf 15504007331) (lf 15504007331)) (node (lf 3326251) (lf 1071965570348056646) (lf 3326251) (lf 3326251))) (node (node (lf 147336437276676) (lf 131954817695768) (lf 147336437276676) (lf 147336437276676)) (node (lf 68723839311931) (lf 806229005626982420) (lf 68723839311931) (lf 68723839311931)) (node (lf 1639378441399517284) (lf 8707601871202370748430) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3195245)) (node (node (lf 102264984453258) (lf 810742502201393192) (lf 102264984453258) (lf 102264984453258)) (node (lf 8486466154191170060422) (lf 129754385449052) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389566549) (lf 882786896999645204) (lf 8389566549) (lf 8389566549)) (lf 125353654517788)) (node (node (lf 15503515811) (lf 139654084264062) (lf 15503515811) (lf 15503515811)) (node (lf 5839167571) (lf 7305793433487435923464) (lf 5839167571) (lf 5839167571)) (node (lf 1148555360443678910) (lf 8707755005684329529380) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 139651064365182))) (node (node (node (lf 4630618117) (lf 1035945575126450262) (lf 4630618117) (lf 4630618117)) (node (lf 9002857884217955877012) (lf 1112467182681440268) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134706081079461) (lf 8707745985290935238668) (lf 134706081079461) (lf 134706081079461)) (node (lf 3506491) (lf 129749620605020) (lf 3506491) (lf 3506491))) (node (node (lf 1543675923) (lf 109962706092060) (lf 1543675923) (lf 1543675923)) (node (lf 1135011022429913260) (lf 738675004706947098) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9298240007368016167084) (lf 8781532962685419290638) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3449251)) (node (node (lf 52228882915343) (lf 1080962877890134056) (lf 52228882915343) (lf 52228882915343)) (node (lf 13490512009) (lf 630578723212591112) (lf 13490512009) (lf 13490512009)) (node (lf 1040503) (lf 81372451143700) (lf 1040503) (lf 1040503)) (lf 117657073008670)) (node (node (lf 101166412513416) (lf 1080973874214535226) (lf 101166412513416) (lf 101166412513416)) (node (lf 14295802005) (lf 1071931485487497224) (lf 14295802005) (lf 14295802005)) (node (lf 3318163) (lf 7305793462074738245692) (lf 3318163) (lf 3318163)) (lf 954870335466537012))) (node (node (node (lf 1543577607) (lf 1117019164512288870) (lf 1543577607) (lf 1543577607)) (node (lf 2023615) (lf 76971183071244) (lf 2023615) (lf 2023615)) (node (lf 1108016365720846534) (lf 1071933684510851084) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3162439)) (node (node (lf 29139004497941) (lf 1135006070465789980) (lf 29139004497941) (lf 29139004497941)) (node (lf 8657575997) (lf 1062947929356861476) (lf 8657575997) (lf 8657575997)) (node (lf 9372026984762366017742) (lf 78073916260366) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 107214463729688)) (node (node (lf 10773348927599102173218) (lf 1117024660258488360) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1925327) (lf 7305577260705321746440) (lf 1925327) (lf 1925327)) (node (lf 17114833147) (lf 7305793443383040573466) (lf 17114833147) (lf 17114833147)) (lf 900827139132686376)) (node (node (lf 385063) (lf 8486529204579442917448) (lf 385063) (lf 385063)) (node (lf 16711868617) (lf 7305550241306580729868) (lf 16711868617) (lf 16711868617)) (node (lf 3162383) (lf 103362683600956) (lf 3162383) (lf 3162383)) (lf 131953878720570)))) (node (node (node (node (lf 548871) (lf 139647305891904) (lf 548871) (lf 548871)) (node (lf 20401618984) (lf 1144050660901109880) (lf 20401618984) (lf 20401618984)) (node (lf 1567303803656110108) (lf 7231817308207136849932) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3359007) (lf 1062957271447470148) (lf 3359007) (lf 3359007))) (node (node (lf 9740205152083657170948) (lf 138546786828312) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 105016045559963) (lf 891790796242968590) (lf 105016045559963) (lf 105016045559963)) (node (lf 893035) (lf 693632413309550606) (lf 893035) (lf 893035)) (lf 3195229)) (node (node (lf 1261038683667218452) (lf 1117018059967332380) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 8412670170696942895236) (lf 1112519963132674118) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056419) (lf 8707601874500905631764) (lf 2056419) (lf 2056419)) (lf 92363473354780)) (node (node (lf 8412526040113757855906) (lf 139649520484416) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7449862223) (lf 738665111987978248) (lf 7449862223) (lf 7449862223)) (node (lf 139105000128748) (lf 8781496945983028166692) (lf 139105000128748) (lf 139105000128748)) (lf 13087637568))) (node (node (node (lf 1597579) (lf 1144024264971190339) (lf 1597579) (lf 1597579)) (node (lf 93091568007182266614972436) (lf 882803942382665736) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6778806309) (lf 7231970430594467725324) (lf 6778806309) (lf 6778806309)) (node (lf 3260721) (lf 108860241854534) (lf 3260721) (lf 3260721))) (node (node (lf 1216014782356905990) (lf 16106373148) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 35738221977629) (lf 1112496870032703508) (lf 35738221977629) (lf 35738221977629)) (node (lf 139104127639725) (lf 7305757407988951777294) (lf 139104127639725) (lf 139104127639725)) (lf 3342701)) (node (node (lf 15944730714125) (lf 1026915284315570216) (lf 15944730714125) (lf 15944730714125)) (node (lf 4899528773) (lf 5239505895649074839560) (lf 4899528773) (lf 4899528773)) (node (lf 16980582645) (lf 891794096254402580) (lf 16980582645) (lf 16980582645)) (lf 16107724828)) (node (node (lf 1384489) (lf 131953072799790) (lf 1384489) (lf 1384489)) (node (lf 14430134419) (lf 8707745983091911983112) (lf 14430134419) (lf 14430134419)) (node (lf 70927023841345) (lf 90166262366244) (lf 70927023841345) (lf 70927023841345)) (lf 954858787842981934))) (node (node (node (lf 9463472261) (lf 1035953267949748324) (lf 9463472261) (lf 9463472261)) (node (lf 516119) (lf 1112470481216372748) (lf 516119) (lf 516119)) (node (lf 1099008066820260004) (lf 891789698207891468) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3326269)) (node (node (lf 10134659219) (lf 16107536412) (lf 10134659219) (lf 10134659219)) (node (lf 4362592315) (lf 84667764465690) (lf 4362592315) (lf 4362592315)) (node (lf 9298240007367613317292) (lf 891790797853736974) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3391869)) (node (node (lf 10551816850382935736334) (lf 8412616109902717845544) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 876623) (lf 7231763262812585050120) (lf 876623) (lf 876623)) (node (lf 2089207) (lf 7305649328194964455450) (lf 2089207) (lf 2089207)) (lf 136348770959390)) (node (node (lf 163834346455074) (lf 1144024264971190336) (lf 163834346455074) (lf 163834346455074)) (node (lf 1761367) (lf 1071931485487595528) (lf 1761367) (lf 1761367)) (node (lf 3383707) (lf 8707746011679214305340) (lf 3383707) (lf 3383707)) (lf 131953476067380))) (node (node (node (lf 9597689991) (lf 136355549110392) (lf 9597689991) (lf 9597689991)) (node (lf 4362543157) (lf 98415686680588) (lf 4362543157) (lf 4362543157)) (node (lf 9076870067985174806694) (lf 76974404648972) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162443)) (node (node (lf 46732801187861) (lf 1135009369000722460) (lf 46732801187861) (lf 46732801187861)) (node (lf 565315) (lf 135802303152188) (lf 565315) (lf 565315)) (node (lf 9372026984762097385646) (lf 8781713106670514438158) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 109960491499544)) (node (node (lf 95119098552483) (lf 837768498280611892) (lf 95119098552483) (lf 95119098552483)) (node (lf 1925339) (lf 8707529810309797806088) (lf 1925339) (lf 1925339)) (node (lf 17114816747) (lf 8707745992987516633114) (lf 17114816747) (lf 17114816747)) (lf 1035935127954047016)) (node (node (lf 7449468943) (lf 1080990367828721736) (lf 7449468943) (lf 7449468943)) (node (lf 2040009) (lf 8707502790911056789516) (lf 2040009) (lf 2040009)) (node (lf 3293455) (lf 103362683699260) (lf 3293455) (lf 3293455)) (lf 1135009370007896122)))) (node (node (node (node (lf 9518817198302440767492) (lf 1026930675532202056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 417827) (lf 1112466082901360648) (lf 417827) (lf 417827)) (node (lf 1567320846287667228) (lf 693631314737446924) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 3227941) (lf 107760730226756) (lf 3227941) (lf 3227941))) (node (node (lf 900812293645844612) (lf 16107536408) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 855787295844221082) (lf 78071500005390) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15906726115) (lf 8781343811501069385742) (lf 15906726115) (lf 15906726115)) (lf 3162463)) (node (node (lf 1269787) (lf 138554572242972) (lf 1269787) (lf 1269787)) (node (lf 98530627489893313900199942) (lf 12013256784) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859763) (lf 7305757411287486660628) (lf 1859763) (lf 1859763)) (lf 98965375057948)) (node (node (lf 8412526040113757855876) (lf 1144024268058640456) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13893165199) (lf 7231970428395444469768) (lf 13893165199) (lf 13893165199)) (node (lf 1139548161054703804) (lf 882795693092667428) (lf 1139548161054703804) (lf 1139548161054703804)) (lf 125357413204068))) (node (node (node (lf 7158066364012550996100) (lf 131955623551060) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915996881045) (lf 135798813491208) (lf 103915996881045) (lf 103915996881045)) (node (lf 7852564517) (lf 846753702068322316) (lf 7852564517) (lf 7852564517)) (node (lf 3506485) (lf 130849266434128) (lf 3506485) (lf 3506485))) (node (node (lf 11745222791) (lf 1026913080728420380) (lf 11745222791) (lf 11745222791)) (node (lf 11658630518499585720348) (lf 81371847065620) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 139104396091597) (lf 8707709957593427836942) (lf 139104396091597) (lf 139104396091597)) (lf 3309935)) (node (node (lf 51129237069837) (lf 6641611585233067819048) (lf 51129237069837) (lf 51129237069837)) (node (lf 4899528713) (lf 6936606350433440595976) (lf 4899528713) (lf 4899528713)) (node (lf 16980549861) (lf 891794098670321684) (lf 16980549861) (lf 16980549861)) (lf 138551552344092)) (node (node (lf 31338833158153) (lf 7379535397975390371892) (lf 31338833158153) (lf 31338833158153)) (node (lf 51132995625029) (lf 891787499184635912) (lf 51132995625029) (lf 51132995625029)) (node (lf 1729453183866994752) (lf 90166262464548) (lf 1729453183866994752) (lf 1729453183866994752)) (lf 1116988374428614702))) (node (node (node (lf 10000375941) (lf 1117018061242564708) (lf 10000375941) (lf 10000375941)) (node (lf 1515687) (lf 738667312688955404) (lf 1515687) (lf 1515687)) (node (lf 1099008066820014244) (lf 891789700623810572) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3522881)) (node (node (lf 14161207443) (lf 963865983540641820) (lf 14161207443) (lf 14161207443)) (node (lf 8523341883) (lf 84670985691162) (lf 8523341883) (lf 8523341883)) (node (lf 13503584176538449985582) (lf 78071500242958) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3383707)) (node (node (lf 15235063971) (lf 9298059825442386935848) (lf 15235063971) (lf 15235063971)) (node (lf 1486246157188972610) (lf 639585920185647112) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 8658034745) (lf 738675009874329626) (lf 8658034745) (lf 8658034745)) (lf 94569275416616)) (node (node (lf 130304812884133) (lf 131956831207488) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430134471) (lf 74775381393416) (lf 14430134471) (lf 14430134471)) (node (lf 3293449) (lf 891816086621175868) (lf 3293449) (lf 3293449)) (lf 1135006071473012788))) (node (node (node (lf 10134610055) (lf 139654083993726) (lf 10134610055) (lf 10134610055)) (node (lf 4362543145) (lf 1112518859728715788) (lf 4362543145) (lf 4362543145)) (node (lf 8121016393) (lf 5682263785514463297550) (lf 8121016393) (lf 8121016393)) (lf 3342667)) (node (node (lf 116558232961156) (lf 136347495432220) (lf 116558232961156) (lf 116558232961156)) (node (lf 1728707) (lf 1071960073394044988) (lf 1728707) (lf 1728707)) (node (lf 1974510) (lf 6936669407425293664276) (lf 1974510) (lf 1974510)) (lf 125357412614168)) (node (node (lf 125905692565667) (lf 1135006073687605300) (lf 125905692565667) (lf 125905692565667)) (node (lf 15906480325) (lf 6936669400828223897608) (lf 15906480325) (lf 15906480325)) (node (lf 9372081034554964132026) (lf 84668704227354) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 1116985075893731368)) (node (node (lf 131404458745999) (lf 1144046260170244168) (lf 131404458745999) (lf 131404458745999)) (node (lf 6241869907) (lf 6051198665889813790732) (lf 6241869907) (lf 6241869907)) (node (lf 3277077) (lf 891820483728162884) (lf 3277077) (lf 3277077)) (lf 116561319460928)))) (node (node (node (node (lf 1335429) (lf 131954818244680) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 666607515064238088) (lf 1466531) (lf 1466531)) (node (lf 12913288357382577569822) (lf 7231862344203410636812) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3195179) (lf 1062958370958999622) (lf 3195179) (lf 3195179))) (node (node (lf 1155085) (lf 900818886352863256) (lf 1155085) (lf 1155085)) (node (lf 1126004372998078618) (lf 1062927584633184270) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1941613) (lf 7305649321597894688782) (lf 1941613) (lf 1941613)) (lf 3514795)) (node (node (lf 10404368998033204142098) (lf 11543248926) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 127008023109831) (lf 130853897093200) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389599349) (lf 8707709960891962720276) (lf 8389599349) (lf 8389599349)) (lf 13086752796)) (node (node (lf 6912598055) (lf 131956697563236) (lf 6912598055) (lf 6912598055)) (node (lf 184723389923400) (lf 846751503045066760) (lf 184723389923400) (lf 184723389923400)) (node (lf 70927023595583) (lf 882795695508586532) (lf 70927023595583) (lf 70927023595583)) (lf 136350985707640))) (node (node (node (lf 2483101701) (lf 1135023663659057236) (lf 2483101701) (lf 2483101701)) (node (lf 6936804533563976614036) (lf 1112518859460280328) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 130307497681093) (lf 7305793435686459179020) (lf 130307497681093) (lf 130307497681093)) (node (lf 3424567) (lf 8590704720) (lf 3424567) (lf 3424567))) (node (node (lf 1171593) (lf 95669054717980) (lf 1171593) (lf 1171593)) (node (lf 139100906021045) (lf 98416223567892) (lf 139100906021045) (lf 139100906021045)) (node (lf 139104127590573) (lf 882783597659455502) (lf 139104127590573) (lf 139104127590573)) (lf 3539315)) (node (node (lf 51131384569877) (lf 9150368779262130241576) (lf 51131384569877) (lf 51131384569877)) (node (lf 5436416009) (lf 630578720796672008) (lf 5436416009) (lf 5436416009)) (node (lf 16443547829) (lf 1071938082557263892) (lf 16443547829) (lf 16443547829)) (lf 98965375057950)) (node (node (lf 101716168319113) (lf 9298059832039456702516) (lf 101716168319113) (lf 101716168319113)) (node (lf 14295916741) (lf 891787501600555016) (lf 14295916741) (lf 14295916741)) (node (lf 3195139) (lf 1071946878650400804) (lf 3195139) (lf 3195139)) (lf 878304193998700596))) (node (node (node (lf 13221666949) (lf 1144039659006836836) (lf 13221666949) (lf 13221666949)) (node (lf 1466535) (lf 882782500765073420) (lf 1466535) (lf 1466535)) (node (lf 6912794663) (lf 1071933684510752780) (lf 6912794663) (lf 6912794663)) (lf 3227973)) (node (node (lf 29138736029715) (lf 98960341893148) (lf 29138736029715) (lf 29138736029715)) (node (lf 17114325167) (lf 90165322604580) (lf 17114325167) (lf 17114325167)) (node (lf 132507192058031) (lf 78073916162062) (lf 132507192058031) (lf 132507192058031)) (lf 3309953)) (node (node (lf 55528088969251) (lf 1080989266169593896) (lf 55528088969251) (lf 55528088969251)) (node (lf 1925325) (lf 5682263782215928414216) (lf 1925325) (lf 1925325)) (node (lf 2056315) (lf 846761398515499034) (lf 2056315) (lf 2056315)) (lf 92368305389608)) (node (node (lf 129753983254668) (lf 1080980472223924296) (lf 129753983254668) (lf 129753983254668)) (node (lf 14430150857) (lf 5682236762817187397644) (lf 14430150857) (lf 14430150857)) (node (lf 3244301) (lf 103360267681852) (lf 3244301) (lf 3244301)) (lf 107214866481210))) (node (node (node (lf 13356032135) (lf 1144050654123114616) (lf 13356032135) (lf 13356032135)) (node (lf 8120639513) (lf 98415686975500) (lf 8120639513) (lf 8120639513)) (node (lf 8120999977) (lf 7305577264003856629774) (lf 8120999977) (lf 8120999977)) (lf 3260753)) (node (node (lf 116560313360516) (lf 131954817695772) (lf 116560313360516) (lf 116560313360516)) (node (lf 11953940565910847266882) (lf 135802840121412) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 111830139851395718072385586) (lf 693635712649740308) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 16107724824)) (node (node (lf 125905692598437) (lf 1135009372222488634) (lf 125905692598437) (lf 125905692598437)) (node (lf 1695823) (lf 693629115714191368) (lf 1695823) (lf 1695823)) (node (lf 70926889492573) (lf 84668704325658) (lf 70926889492573) (lf 70926889492573)) (lf 1144006673658003496)) (node (node (lf 130854635823246) (lf 1080990369707769956) (lf 130854635823246) (lf 130854635823246)) (node (lf 6107586587) (lf 666609716033650700) (lf 6107586587) (lf 6107586587)) (node (lf 3490073) (lf 8781541999571487998020) (lf 3490073) (lf 3490073)) (lf 125357412614208))))) (node (node (node (node (node (lf 548869) (lf 136352529055808) (lf 548869) (lf 548869)) (node (lf 20401471528) (lf 1135039062928752742) (lf 20401471528) (lf 20401471528)) (node (lf 68725718605853) (lf 666609719254876172) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293467) (lf 1071964470836330564) (lf 3293467) (lf 3293467))) (node (node (lf 9740205143286557491204) (lf 4295196696) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1531963) (lf 806234502782550030) (lf 1531963) (lf 1531963)) (node (lf 1621361843262521384) (lf 6051225688587089690638) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3359063)) (node (node (lf 14429642887) (lf 131955757334556) (lf 14429642887) (lf 14429642887)) (node (lf 8412670172896167502018) (lf 108863664406598) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2007219) (lf 7305649324896429572116) (lf 2007219) (lf 2007219)) (lf 139651063988248)) (node (node (lf 125905692565637) (lf 16107536448) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989319) (lf 7305649318299359805448) (lf 6375989319) (lf 6375989319)) (node (lf 114852675792889672658419772) (lf 7231970443788607258660) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 107214867365946))) (node (node (node (lf 1597575) (lf 1135017066589290568) (lf 1597575) (lf 1597575)) (node (lf 93089501971846011145191444) (lf 1112473779482869768) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15772442787) (lf 8707601870102859120652) (lf 15772442787) (lf 15772442787)) (node (lf 3178801) (lf 108860241838150) (lf 3178801) (lf 3178801))) (node (node (lf 11610988677) (lf 1144024264971190296) (lf 11610988677) (lf 11610988677)) (node (lf 33539064504349) (lf 1112473780288176148) (lf 33539064504349) (lf 33539064504349)) (node (lf 200119438647396) (lf 8781388847497343172622) (lf 200119438647396) (lf 200119438647396)) (lf 3244397)) (node (node (lf 119857170497674) (lf 94569274802216) (lf 119857170497674) (lf 119857170497674)) (node (lf 8486466157489704943750) (lf 130849266434099) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389566517) (lf 8707745989688981749780) (lf 8389566517) (lf 8389566517)) (lf 125357412614172)) (node (node (lf 15503581351) (lf 1135043457082949752) (lf 15503581351) (lf 15503581351)) (node (lf 14698586323) (lf 882780299124572168) (lf 14698586323) (lf 14698586323)) (node (lf 140204511772862) (lf 8781541981979301953572) (lf 140204511772862) (lf 140204511772862)) (lf 837765197531136046))) (node (node (node (lf 2483200005) (lf 131955758227542) (lf 2483200005) (lf 2483200005)) (node (lf 466967) (lf 666609714087493644) (lf 466967) (lf 466967)) (node (lf 130307497435301) (lf 8781532961585907662860) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178813) (lf 130849266450524) (lf 3178813) (lf 3178813))) (node (node (lf 1812111379) (lf 116559775957020) (lf 1812111379) (lf 1812111379)) (node (lf 138551150198964) (lf 846761396367941658) (lf 138551150198964) (lf 138551150198964)) (node (lf 8855504637150434525356) (lf 882783600880680974) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3506553)) (node (node (lf 52231030431771) (lf 1080966176425066536) (lf 52231030431771) (lf 52231030431771)) (node (lf 13490495625) (lf 5460875831733246869512) (lf 13490495625) (lf 13490495625)) (node (lf 974951) (lf 1071938082557378580) (lf 974951) (lf 974951)) (lf 125353654517790)) (node (node (lf 101166412497032) (lf 9298059835337991585850) (lf 101166412497032) (lf 101166412497032)) (node (lf 16443416725) (lf 74775381278728) (lf 16443416725) (lf 16443416725)) (node (lf 3416479) (lf 882808886426894396) (lf 3416479) (lf 3416479)) (lf 1026927929504596020))) (node (node (node (lf 2617319431) (lf 1135033559263707238) (lf 2617319431) (lf 2617319431)) (node (lf 1368215) (lf 98415686582284) (lf 1368215) (lf 1368215)) (node (lf 1108016365720846502) (lf 76974404632588) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3227975)) (node (node (lf 46731190542357) (lf 102258876825628) (lf 46731190542357) (lf 46731190542357)) (node (lf 8657575993) (lf 1071946879254511652) (lf 8657575993) (lf 8657575993)) (node (lf 9372026984762366017710) (lf 1062927584633536526) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 102263909990424)) (node (node (lf 10773348921001831055364) (lf 1135039058768003112) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1695883) (lf 666607517010395144) (lf 1695883) (lf 1695883)) (node (lf 16980599019) (lf 882790194729222170) (lf 16980599019) (lf 16980599019)) (lf 1026913083346157608)) (node (node (lf 516143) (lf 1080989268317077576) (lf 516143) (lf 516143)) (node (lf 1745097) (lf 639588118269378572) (lf 1745097) (lf 1745097)) (node (lf 3211535) (lf 103360401997884) (lf 3211535) (lf 3211535)) (lf 131954483085370)))) (node (node (node (node (lf 286739) (lf 139651063988288) (lf 286739) (lf 286739)) (node (lf 1466419) (lf 1144052859924365436) (lf 1466419) (lf 1466419)) (node (lf 12839492372788973043740) (lf 7305604284502109274124) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3408159) (lf 107760730210372) (lf 3408159) (lf 3408159))) (node (node (lf 11342520455) (lf 131952669949976) (lf 11342520455) (lf 11342520455)) (node (lf 138001528627387) (lf 891811142040076302) (lf 138001528627387) (lf 138001528627387)) (node (lf 909419) (lf 693632414114856974) (lf 909419) (lf 909419)) (lf 3277149)) (node (node (lf 10330428896601853558792) (lf 131956831207452) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8412670172895966150788) (lf 6174670899) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2056403) (lf 8781388850795878055956) (lf 2056403) (lf 2056403)) (lf 13087637532)) (node (node (lf 8412490009117514285188) (lf 131954818515016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6375989263) (lf 8707601867903835865096) (lf 6375989263) (lf 6375989263)) (node (lf 1139548161054703804) (lf 846766898489557028) (lf 1139548161054703804) (lf 1139548161054703804)) (lf 109962706640968))) (node (node (node (lf 1335443) (lf 1144024269602144328) (lf 1335443) (lf 1335443)) (node (lf 103916265447589) (lf 891811141637423112) (lf 103916265447589) (lf 103916265447589)) (node (lf 7852630117) (lf 7305757406889440149516) (lf 7852630117) (lf 7852630117)) (node (lf 3309873) (lf 1062958372301406278) (lf 3309873) (lf 3309873))) (node (node (lf 1216014783430647814) (lf 94569274605596) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 68723839311925) (lf 891811142442729492) (lf 68723839311925) (lf 68723839311925)) (node (lf 139104396091621) (lf 846754800640425998) (lf 139104396091621) (lf 139104396091621)) (lf 3211631)) (node (node (lf 33537051025429) (lf 1035922483570327592) (lf 33537051025429) (lf 33537051025429)) (node (lf 40136939708425) (lf 5460866824533992112136) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712114405) (lf 891794096388620308) (lf 16712114405) (lf 16712114405)) (lf 136348770959388)) (node (node (lf 22542605918217) (lf 1080973873409228846) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698569875) (lf 8781532959386884407304) (lf 14698569875) (lf 14698569875)) (node (lf 70927023808577) (lf 1062939679261327396) (lf 70927023808577) (lf 70927023808577)) (lf 1026916381881040942))) (node (node (node (lf 10000343173) (lf 1035953271707844708) (lf 10000343173) (lf 10000343173)) (node (lf 93696104730989123072213014) (lf 806229005090111500) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1062975421309026468) (lf 891789698342109196) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3350935)) (node (node (lf 10403094675) (lf 136350985551900) (lf 10403094675) (lf 10403094675)) (node (lf 4362592303) (lf 98416626106394) (lf 4362592303) (lf 4362592303)) (node (lf 1957999) (lf 8707754993589701623822) (lf 1957999) (lf 1957999)) (lf 3416479)) (node (node (lf 10551960982613777367054) (lf 8486403086197690269736) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 745539) (lf 7305550239107557474312) (lf 745539) (lf 745539)) (node (lf 2023655) (lf 738675006653104154) (lf 2023655) (lf 2023655)) (lf 136352529055774)) (node (node (lf 163834346553390) (lf 131955623100480) (lf 163834346553390) (lf 163834346553390)) (node (lf 52232641372183) (lf 74775381377032) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 882808889648119868) (lf 3178761) (lf 3178761)) (lf 131954483036212))) (node (node (node (lf 10134560903) (lf 136355549569144) (lf 10134560903) (lf 10134560903)) (node (lf 3825639465) (lf 98415686696972) (lf 3825639465) (lf 3825639465)) (node (lf 8121016421) (lf 8781713105571002810380) (lf 8121016421) (lf 8121016421)) (lf 3195211)) (node (node (lf 83418980840616371454885892) (lf 109955995140124) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 581699) (lf 103360267518003) (lf 581699) (lf 581699)) (node (lf 9372022478413690945710) (lf 1062927585975828494) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 109964249595928)) (node (node (lf 99517145063587) (lf 98967589748788) (lf 99517145063587) (lf 99517145063587)) (node (lf 1794187) (lf 8781316786604770230280) (lf 1794187) (lf 1794187)) (node (lf 17114816731) (lf 891797393983979546) (lf 17114816731) (lf 17114816731)) (lf 131952670761000)) (node (node (lf 3154436111) (lf 9150620998433449492552) (lf 3154436111) (lf 3154436111)) (node (lf 136353804878024) (lf 8781289767206029213708) (lf 136353804878024) (lf 136353804878024)) (node (lf 3326223) (lf 103362683715644) (lf 3326223) (lf 3326223)) (lf 109960491499584)))) (node (node (node (node (lf 1106053) (lf 1026930679290298440) (lf 1106053) (lf 1106053)) (node (lf 417811) (lf 639585917299965960) (lf 417811) (lf 417811)) (node (lf 69825364418591) (lf 8707556834106585333772) (lf 69825364418591) (lf 69825364418591)) (node (lf 3309861) (lf 1062957272789778500) (lf 3309861) (lf 3309861))) (node (node (lf 1155211) (lf 136350985551896) (lf 1155211) (lf 1155211)) (node (lf 1126004373065261234) (lf 98415820898318) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16846266603) (lf 693632416530776078) (lf 16846266603) (lf 16846266603)) (lf 3211615)) (node (node (lf 32437673631771) (lf 139654083887132) (lf 32437673631771) (lf 32437673631771)) (node (lf 98531217785703672605851654) (lf 16576659536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1728691) (lf 846758099175309332) (lf 1728691) (lf 1728691)) (lf 107214463729692)) (node (node (lf 1368103) (lf 1117009267364134996) (lf 1368103) (lf 1368103)) (node (lf 16040714383) (lf 7305757404690416893960) (lf 16040714383) (lf 16040714383)) (node (lf 139104597409980) (lf 882795693226885156) (lf 139104597409980) (lf 139104597409980)) (lf 126456924831846))) (node (node (node (lf 1089541) (lf 131955624009812) (lf 1089541) (lf 1089541)) (node (lf 134702859460773) (lf 74772965122056) (lf 134702859460773) (lf 134702859460773)) (node (lf 6778560549) (lf 8707709956493916209164) (lf 6778560549) (lf 6778560549)) (node (lf 3522869) (lf 8590688336) (lf 3522869) (lf 3522869))) (node (node (lf 927837190347636870) (lf 1035920280117379100) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11658900736126696767516) (lf 81370034888724) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 139104396091565) (lf 8781496933888400261134) (lf 139104396091565) (lf 139104396091565)) (lf 3342703)) (node (node (lf 51131384569883) (lf 6862972514117985091624) (lf 51131384569883) (lf 51131384569883)) (node (lf 5436416069) (lf 7231754255613330292744) (lf 5436416069) (lf 5436416069)) (node (lf 16980549845) (lf 81370035126292) (lf 16980549845) (lf 16980549845)) (lf 139651063988252)) (node (node (lf 2751766537) (lf 954862082686713908) (lf 2751766537) (lf 2751766537)) (node (lf 51132995510293) (lf 891787499318853640) (lf 51132995510293) (lf 51132995510293)) (node (lf 1729453183732744256) (lf 1062939679261425700) (lf 1729453183732744256) (lf 1729453183732744256)) (lf 1116999921649516590))) (node (node (node (lf 11074117765) (lf 1117018065000661092) (lf 11074117765) (lf 11074117765)) (node (lf 1515671) (lf 846753699786547212) (lf 1515671) (lf 1515671)) (node (lf 1892455) (lf 76971988615180) (lf 1892455) (lf 1892455)) (lf 3547567)) (node (node (lf 14161240211) (lf 1035923578652311580) (lf 14161240211) (lf 14161240211)) (node (lf 4228243487) (lf 846766893926080548) (lf 4228243487) (lf 4228243487)) (node (lf 13503584176538181550126) (lf 78071634460686) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3178881)) (node (node (lf 15235080355) (lf 9371846801737359360040) (lf 15235080355) (lf 15235080355)) (node (lf 1695949) (lf 8707502788712033533960) (lf 1695949) (lf 1695949)) (node (lf 13872528070710259515448) (lf 7231970438291049119770) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 107213927809064)) (node (node (lf 130303739076749) (lf 136355548954688) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430036119) (lf 8781713103371979554824) (lf 14430036119) (lf 14430036119)) (node (lf 3326217) (lf 8707755018878469062716) (lf 3326217) (lf 3326217)) (lf 1135014320561684532))) (node (node (node (lf 11208351879) (lf 139654084452478) (lf 11208351879) (lf 11208351879)) (node (lf 4362543129) (lf 1071933684510515212) (lf 4362543129) (lf 4362543129)) (node (lf 8121016361) (lf 6051198666989325418510) (lf 8121016361) (lf 8121016361)) (lf 3178833)) (node (node (lf 116560313360530) (lf 138546787123228) (lf 116560313360530) (lf 116560313360530)) (node (lf 1859779) (lf 891820490371940420) (lf 1859779) (lf 1859779)) (node (lf 1974508) (lf 7231817312605183361044) (lf 1974508) (lf 1974508)) (lf 126453166161944)) (node (node (lf 125906229436579) (lf 1144013272942362676) (lf 125906229436579) (lf 125906229436579)) (node (lf 13758931085) (lf 7231817306008113594376) (lf 13758931085) (lf 13758931085)) (node (lf 2072701) (lf 1062934181703188506) (lf 2072701) (lf 2072701)) (lf 1116999921246863400)) (node (node (lf 104465350049934) (lf 9372081006510169096264) (lf 104465350049934) (lf 104465350049934)) (node (lf 8255152219) (lf 6936642381429482881036) (lf 8255152219) (lf 8255152219)) (node (lf 3375385) (lf 891820484533469252) (lf 3375385) (lf 3375385)) (lf 117657073008704)))) (node (node (node (node (lf 1597573) (lf 131954817695811) (lf 1597573) (lf 1597573)) (node (lf 1466515) (lf 806225706286743560) (lf 1466515) (lf 1466515)) (node (lf 6913040483) (lf 7305649320498383061004) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 1071965570347958342) (lf 3244331) (lf 3244331))) (node (node (lf 147336437276676) (lf 1116991671687872536) (lf 147336437276676) (lf 147336437276676)) (node (lf 1548349) (lf 1062947927880466446) (lf 1548349) (lf 1548349)) (node (lf 68726792478821) (lf 738668409583337486) (lf 68726792478821) (lf 68726792478821)) (lf 3539301)) (node (node (lf 10404369013426366930962) (lf 139649520484382) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8486466157489772093634) (lf 135805658841168) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8121131093) (lf 846758102396534804) (lf 8121131093) (lf 8121131093)) (lf 109964249595932)) (node (node (lf 11342766243) (lf 1117018063457157220) (lf 11342766243) (lf 11342766243)) (node (lf 184723389923400) (lf 8707709954294892953608) (lf 184723389923400) (lf 184723389923400)) (node (lf 115457101795695841518534718) (lf 891802891542118436) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 136350985551939))) (node (node (node (lf 4630585349) (lf 1135023667417153620) (lf 4630585349) (lf 4630585349)) (node (lf 9002857885867424759972) (lf 1071931485487259656) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 130307497681061) (lf 882782498147827724) (lf 130307497681061) (lf 130307497681061)) (node (lf 3506487) (lf 1071986461069115472) (lf 3506487) (lf 3506487))) (node (node (lf 1155209) (lf 98967589650460) (lf 1155209) (lf 1155209)) (node (lf 139100906021037) (lf 135799618912276) (lf 139100906021037) (lf 139100906021037)) (node (lf 130307497500845) (lf 882783598464761870) (lf 130307497500845) (lf 130307497500845)) (lf 3252619)) (node (node (lf 51131384569869) (lf 9297942731852075089960) (lf 51131384569869) (lf 51131384569869)) (node (lf 12101424440460528091144) (lf 630578720930889736) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16443416757) (lf 81372451045396) (lf 16443416757) (lf 16443416757)) (lf 102263909990430)) (node (node (lf 828755251310133384) (lf 9371846808334429126708) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14295916693) (lf 74772965359624) (lf 14295916693) (lf 14295916693)) (node (lf 3227907) (lf 90168544182308) (lf 3227907) (lf 3227907)) (lf 98965375156276))) (node (node (node (lf 13221798021) (lf 1144039662764933220) (lf 13221798021) (lf 13221798021)) (node (lf 1466519) (lf 1112496869495832588) (lf 1466519) (lf 1466519)) (node (lf 131407143526599) (lf 76974404534284) (lf 131407143526599) (lf 131407143526599)) (lf 3260741)) (node (node (lf 46730922074131) (lf 900818886352863260) (lf 46730922074131) (lf 46730922074131)) (node (lf 139650796044462) (lf 98417297195044) (lf 139650796044462) (lf 139650796044462)) (node (lf 140203907735759) (lf 78071634558990) (lf 140203907735759) (lf 140203907735759)) (lf 16107266115)) (node (node (lf 55528894308389) (lf 9150611973642008690728) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679499) (lf 6051198663690790535176) (lf 1679499) (lf 1679499)) (node (lf 8389615723) (lf 846761398649716762) (lf 8389615723) (lf 8389615723)) (lf 107213658521640)) (node (node (lf 129754989961356) (lf 9371900862525073948744) (lf 129754989961356) (lf 129754989961356)) (node (lf 16711868629) (lf 6051171644292049518604) (lf 16711868629) (lf 16711868629)) (node (lf 3260685) (lf 103360401899580) (lf 3260685) (lf 3260685)) (lf 900822189384204346))) (node (node (node (lf 7305658333200028598407) (lf 1144050657881211000) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416622761) (lf 666610813599121422) (lf 12416622761) (lf 12416622761)) (node (lf 6778593321) (lf 666610815545278478) (lf 6778593321) (lf 6778593321)) (lf 3293521)) (node (node (lf 2080579607) (lf 1117002666804314140) (lf 2080579607) (lf 2080579607)) (node (lf 11953868501719538221060) (lf 107764152778820) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2023669) (lf 693635712783958036) (lf 2023669) (lf 2023669)) (lf 136348770959384)) (node (node (lf 125906229469349) (lf 109962706092096) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436465223) (lf 8707556831907562078216) (lf 5436465223) (lf 5436465223)) (node (lf 70926889492541) (lf 1062934181703286810) (lf 70926889492541) (lf 70926889492541)) (lf 1144021519011135528)) (node (node (lf 1071961176664227982) (lf 9150621013826612281444) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8255135771) (lf 666609716838957068) (lf 8255135771) (lf 8255135771)) (node (lf 3522841) (lf 891820486949388356) (lf 3522841) (lf 3522841)) (lf 126456924258368))))))
set_option maxRecDepth 524288 in
private def p28846 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ee0d184688ac70dbc40085bb07d221b42d788750df620043a486370fca0b3429b85650b220a7c2c6854d07d221b413e837106be1cac08b86df0b4e158c12980e50f9a1d0416086328dbf14dc2b2858d0b2215341b8835f005200641df80f304320b0428c84c708461e72319c17f098d16ee395809b0fee16ec3f28eaf057e1e622ddc8350c66200416682a30df609dc2b181170e91158e10986df0136026467f8cfb18ea33f41c083f3074219dc2dd87490cda05241aa810d0ac617262fe828b0b9219123fbc029003203d2319c0e70df5171e2e386330dd11e762b2854d06e20d9c3ce47f39d921ba23edc54b1d7d1f26014801901e507fe16e84e1034207fa3dfc50f0b211ed62a582831d7d1e762d386870f070b74274477d8a6a1ed23bac26104a607123b7c09719e91dae25b879c8ecf152c141855a8ebb152c2ad47418a72090a394c13d182518de16d8ee48b97172c31b46e9842208aa343c54d0aca168a20bc6870e510dbe3ba836f082e1ba4394c8810b622032374c775082e1a1e2d785ab1011105e1b78775082e16bc43a877d08fa21742e6c4af09ed164e04080c0882f0dbc3ba8543101a1ba43ae827d1002164c3f9872901063bb43f785f707c217343a087f70e8a1a1c20b8e5c8e53346428f827d0a6a12bc2cb858d053e15ac3ed82131dd6044c2fc85c70c6608ac3df82c10f111b8e2a78ed08b270f9c24087ee86df1dd4773836f0aca1dbc2c985350b1a12f43cc459388fa21421b7c5650a9a169c2d1825b05b6136c3718eef005200641b785390a6a03e42c9876b08de1d9a2c9c02b0a72006429a81910f921ca42c9809703ba0b0a394c5350a7212dc3c1872901ca33ca1b7ceef06e20dbc04c8097005a00ac01480210032163425784290a320ec41f08ee89ddf026404b802100320f9c774c09501811ca623b87288dc71b8c23b86f69dcf1dd4773887190e216c44004ee78eea3ba47734eed81061fbc1f383e10fe61fdc080810d1dd7039c38d4ee98eea13dc27a84b309b63ba43bc847710cd3ba62d88d190eb93b9e3c485b10f453b9604d821b0ae20a723a2c10101fe1d12771c0ff0ea13b8632986c50d853ab604c8eac8f9311dc3e44cf38136025c6858cf3026a2fd276fc5350b213b0e0888eb99d761b1a122c21904893ab627081fa9a3311f43fd4cf5896e077a3e8c4b303211ed6257858e8d833b3c36047758f6a3b0c3e88774909314d4257844b0a1a16323e8c7d104de084439786ff01ca33d414f88490bf2171c31982270456056c0af851b0a4e1e7442a8879097a3ab42c6484982260434041810110460f844244cf58e5e1f4404d8cf505660a9c75c4cf58e5e1f4404d80970052006437f80f301ca2fdc43eccf5026a34623dacec30f6a1cba402c5390b211ed63da8029003203d4761880510461ed441c87751dbe0f8437f884904f6039c080810d0bee1734343887c9dbf3b7c76187b510721dd437f80e703722da276fcec3100a208c3da88390eea026c04b80810dfe09ec07381130bee1734343887d19fa2ffc0d9813310da342c3ce8d1903aa13da43ec40910f20f8429c88490e9a15240808e5d082e21f42b2859105821e72402cec30eea1ed440248638846112a402c32900320d7c016830908fe215429e847910c6108c22881850f3917ee2fd81108f6b3b0c3ba83db07ce208c1b38021005a0c8423c88630a9e20144368ec504021ed276ec54b0a5e3b4412a855a9db7152c29982810ab53b66075810c9daf1b3c2fc4ed58bee0432769cecf0bf13b4621184689d9f1b3c3194ecd8ae2169a765c5cd0c72093a764c6330b8e17e408647759d861dd2763c10d1cef093c73b85f69d87008400c83ed012a3b0a762c1a709ba11aa761c0991d83025c06045fb8bf61b143294ebf8a5a156a75ec51104d53aee2e485fc9d7321e475787e89d6f086c2a685710a311e0e3c9815f0f0508fe10c823e848708641214eb590f221f42d688049d6712342514eb18daa1a1a0fecb3b166e0cac59c41fb83f609840fe45f58d6617d211ec2190479165e2cb85010b253abe10d856b0535165629a85951d5b1434226429584360a5222ac54f034a1094233444f889e140c22a4a0d93ae282c2d68a0c8d43198424285c58b8a1a82353c6a70cbb1afc32e4e5580b23952191c2f30645071e0d1846a8387070c12a81c69d57069c21184669d53010c753c0a1040e3a962ed86cb0c513a8e19a8e809d431b2430d4e9f8372081a74ec2ed086200fc18045c1814217742e0865d06013a6e21884a09d33104474bc5df1d2b1acc3474e9385da10e402583009d2306dc0b34e8f807a06dc04446238b8a188a746c49306e53a2e33086178d36185a30ec6cb0c393a260f680ae9d0f39ac3084e85815e399e733861c9cc7010c73180a09d07012c0d8832f1d0301a40444e7f891e07ac0e64e7d809606cc21b81669cf71b3c35c46658d92199273cc48d094139de36a86389ceb186c36485d89ce701ac0574e71815e39be1a681cc9cdb1764735c6c90bc9180636486009cd3180c733c6cb0bcd3996355869b0bc1398e0b385dd0c2b1afc30a4e618866128272fc247049a0ba272ec3a507a1396e2a781a304d539661cb80b69caf05c40c080349cab0ddc1854e53940a11cc4b24e5188e227c2727c1a308cd39360b6817b0069227e1368277113d) (ReplayFast.packedGroup 6 0x176e36585da9dff05f40e14efd8afa276277dc5db0d96174477a4ef985e2017c1854ef79b9215f46e74ef580723b9263acef5026e04f463a4ef5990204bc647468f8d1e1acc32f4ef385ca3baa778cef118c204dc60a4ef1826604fc6be4eef8ade169a776c58309453bae01c81b901423ba6752820c904f165c0ef89a290470d341a5858310450a6610d8298811b0234413837f070e377a413c08d07160e1c1bf8cd701763ba2352c6a50d96209a774c0bd011a0dfc1c38bc1011a0dfc1c38e3118b238e42c1880c9dcf00e405185db0d96174477248239046128a772c1b91d451ae635c84fc9dc7047c00781d09daf0a245bc4ed1804a063a766c04508621702764c40d1d7f1a3433c4eb5817632b2404c6a50d9619e2046c8091ba20e046ea408b811a00040454ead841a174e2e986bf0c55183674d84310c193a7e3518e9a9c5f010401d8b388be703bc35f85f29a33031c08f4871834207e214bc21b052d20264048e2f10e220241c280bb1a31397e1b9849b8936126428c48719012397c438479d867a1e7272fc57f0b02388a717ce1d0b06386268ccccf0b06332a67ac2f100a60d1c1854cf3832208cc13548819056387c1c68e1a90570e0c1c08e2a8d073b5c3414809901220ac43a487980620dca43accc9071e386a438c34d18aa38bc3c78e2690cf15ac14b485585ee1462426c1e9041120f6110816a90733a84351482b817620aa41ac62b040d20ae40480bd1c3a312c4068bb2904f18a474f46498d6619222f1c64f0bc5186e30d86c90c4d1a36365868c90130e141c08ccd1012375c05e8b97101a02ec6174809869a02f44048bb9176a1e3c05d8b389013202405d8e2f101a3152411c6a91d2a1042404c80910330e141c08ccc901302ec404481585ca06e41064809869a20241c2881517ca32b43c78cca902b0d344048815017a2ce45cb878f176920564048381189e203601c87e890130e146678dd705ca02ec04c8dd706fa314440486cb0c52082410681e3035a02dc00b802500da2ee401c81b1014236942f0869b0c96203409f8e22901b0aec11081df0315202605e85db0d4a0d342518bb918a2200601c80a08fef0e8c3f7c20d0fdb18bc33f47e9869a1d423f2c25d0a2a119a350c6a1060117f609685fc8fc700e404446058d6618123efc05301291f56039834306451f360fb84ee8f7306cc75447518ea202823d1c3c501e91e760dc80888f1f160c09f84a31cca028a3bcc6ab0d211dae1ac835f0eb7087c10e80348eb3027c3a8ce6509451d360d881628e9306e44a8474180721d023a2c03903c61d060dc8ea68c5f1a6c3174563808a158a39fce6509411aae34d86aa8e7b0ddc054473980be0c3226cc4df09b20dca397c54d05b63b322d3c54d0b4d1cae15f856b0b1d1c46029834706191c2e14181c48e0708c40794417882e3ad237fc87110d91bee0a88e628bcb179436485ce8ceb19d41aa46f78c8219e2376c0450dcf028436fc39d0dab178c32786808da702842ee80890da31afc2e946c78bce1b0e36586a48517084c08b828a8cb7084c14546558daa1b4a329c3fb028a0472328c55b01411906365865a8c6f1994351460d8d4e0c022fec0c7013e04742e4c6010bb1158e04f82ff0ab7178c327866283df1a543648676822304441b78ead0ab618dc0f785630f4e1d6410982a50ac209d417486510daa19041458711022e1cea2b1c2010eb61ce42b181170e15158e04d809903d2325a2adc77904021ee2115c6550cae1b420ffc0970132053604980c0822305342a682830ab614bc298851b1db618dc04c81ff03de0dc41af8097018213d427b80810126136c26581110d860a942b141118c6e194c13b86c30426172430681110ac217f43ea883d0d3a03ac31a822a8d871f7c3f084710fc5194e37686f708e21bca306c2130c6e09dc2e481110bee17f436a869d0c8218d4306828a8c7303ac374460d8426025c16381db02b608a439e81170e2917261f18744829b18dc04c81ff03de025c0a687e910f2084c152856101821bfc04082770e9a1cbc07f81170b9204422e6c6d50c81158e04b829f05421f543d1817903b507be16682cf0f4d05360a682790c6e025c04c80c10102024c0f786c30d8e1b1434e86530bfa158c3738703059a0a9417445638c6e044472f8ee301fe0a9439f41ef8a86155c28e84f5104e136c23a8866829b09e42a1809903fe18dc04b85b10fda1ee410982cd01821c0c3a8873301023b8c08b81110bee1b5431c860d049e07bc0a6402186de0d7c04c8097005a00642b187b50b9a008406080930612208c3f788490b5e2054415868709b611bc40c40218b9a00641af802d06520c241b785630f6a2124010883910aa0bec00c835f005a0ca418488390e5e1fdc36f80e70dfd1b7e04d80971a4a2fe4319c13519ed00862e6801906be00b419483090ac6008442486de804317342b1836f0b5e1bec194836700421a1c26d83230c651b7e23d87fa8c6700641af802d06520c2437d86df109218ca37dc01906be00b41948309109211ec42e46df8a9a136c0e345cd86de158c3da853707ce17343f788230b5e20ac2b2858d096e1e3a2e6c36f0ac60f9c1ed8367004200b419085cd06be006418586df0f6a1dac27b46df8a6e18cc2a781a308d21434289859107961f2413f8235038118ce23a847b1099)) (q (ReplayFast.packedGroup 6 0x3a446e3833b0da53a463528faf1ba201e41ca8321173206e401c83751df236240e188010bc2177430b86d11d223edc185830700ba0f7c68b813b116a11ec45d4e918d4a3be46c48375007222cc3f1813b0016345c748805d06151a5e31f86969f8f0bc41ba83729f8b123c31f4fc380ba1e8a77cc3751df13eae017818e9df3111c77c4f1d83623eac73d40fd9e3a090207bc0fd003603da7e0c1b11e03200478087e29f633ee42f34de39f620ca461886d397321b4c65780791f263d346f14fbf83c6393a7dec65105fd1b4e5cc803900c606e43694fbb8ba23ee62ed80a09f6f05447484fb5880214627d8cfb118613ece16c86569f6337447d7cb991f5b3eac77a4e839d063eae78088008ac704ec1db85629f53176c4004fa7865a3e6a7d2c4d30d5e1ac430e86671cfe3e8e00583168d9b17842ec86231cd61b327d0c3750686111c7624f9f808605440528f9d9cea39fa7cdc43706013e661db82fe9f2f1b242f385db01453dde7bb80ae9f2b017c223830e85b70b6c2b885a49f2707ac3a04f918846119a7c7c0ab01813cee1c48f3a9f1b0d5c1b284c69f17078c1034e9188563a427c4c3c5061d3e1e2ee80a49e5f0e447974f2583720cec0448f2505fd3e161fc80c3023d3e0e24b84951f030ef41e185189ed70fe408f4f578bc6027a084c3d702113cae21b833b0601378602983c51ed52bae29b85908d4b37845758c311e560d3405f80bb173232bc7ab834d1bc201641bb806303d23e04185842b0d4a12827c0c3290372081c314862b0c3a1b440e6800501111a9e02486a69eff10ac7bec3411ca9170e35585c29ef7031c098811c9ef339ac0564f779cce07327bac57d094d3dce24f84129ee305440e64f2b95d630c47958f5c9edf03840b14f2b95d630c46ee8de1017e2e640318f631ca20fc41fc82871e553db629d844c9ed70d1c1844f6980e600d27b3c57d09453d960318f6383d23d842f380ae9ec3187424681e90c7e004c0e64f5f891a18fa742cf25060139460f48e851ca13d7605d8cae9eb718ec3514f599eb20732353c4a10d4e3d0274fc63b1d3d3d6631286749eaf3c646e34f55826a028a7a9c1f103993d462ec80a29e9f01e47a6c7451c9d3d2e1f986749e930e5403c8f3f83c602da6adc15300692bb61e0851895d737745758aed1e7e20045cc8f471a2e013c05080a3008a010c09a8dc71b12356c178809b019e3ce409280f506b615cc20083c90a320554220803501220c2a7a3c13b008202927a2c05d061d3cfe6f085e10d563cfc7594f438882112428c4f41876e0c0a79fcddd1bc215f46f24f3d8d8618fc20384a29a330fe468c4f3b88b60c5a79cc0cf024d3cde01c809e9e6b123431d4f3380c602b2798c39306413cbe0318e889e5b018c057496b83d625aa795c1291ab53ca61ca8f2780f202da78ac0cf01e93c460508001015d3c3e0558e5d813a0302728c48d110307a40e748678ae20b6c14b482b83da39ca36ec1450ca6002405646db805e03ca059c00b01651b3e24681e90d9b02bc00581cc8d9739ac364c1e91ce51b1673586bf80c61af60f480ae8d430bb435045c1808a17022fec0410bf91aee1bf8f148d730dfc78846b386fe3c3a17fc2ed05fd0c0e176830285fb0bb417e430185da0c021e8c54907a1167e2a48e5c8aaf150c2ab43d38a920f4a2a2c5450b3d0c5e17783168d3b11bc72842278422089a114c211045108b6108822c862b0bbc18a46578436219a327c88106fe20aa2ffc6570bfd17c636285f08c9b193c32646258c9e189230cc64f0c31182632786088bdf193c2f7463f8d9618fa00ac6cb0029184e36586128d0b1a74342460b8d3a182a34dc6cf0d71032e36780ca8d2b1b3c36646738d361b72325c69b0c9519c635986da8b7f1afc2df46678d7e199a31dc6c90c7516e636485b88cdf1b2434a44fd8d7a13f2336c6bb09f90d5633883548c7f19bc1aa463d8ce60d5231dc66d06a9093e31f824e8be318f412745bd8c76093a065c5f1019500562de80148b87170c00a45bf8b7e00522dcc5b900293c66176833b086200fc78c4e73871639ca762c05306151c4617887108e7b025c39e45bb8a9e16ea39cc2f10e713aae2a78ec49d3b153c75541c78a9e071a094c09b0251049604d81248257026c0954e5986763a72193c2f3064d0c7e179831e9c9f026472c40b7813202da2d1c54d0b45227e13c889e853b086c14e429b84360a6a2d2c54d0b49049e04d812687630bd41d840a9812e02a2184c2f1061116a62a685a881b3087c06c424184320902234c54f08d111b62a7846c88cb153c23247e58a9e393a233c54f08cd11ae2a7846a864b0bcc192432185e60c82214c2f708510c1e1788306861f0bc4187430d85e20c32185c2f10615056610e815887b315441ec450b8a161f9272ac2f11ca91a6635986989e4b19042e84f2387260dca766c2ed1d993c8619d8dc68d6b1a6c35a4f1f8b36135278ec05b031d01be037807104d53c6e21584a69e330c0435384a09e2f0cac0228f139e260e7a78ac0391e29175e32785d69e2b3c3c789c6790bb6027a788c331073d3c3e199839e9e1b160c2084e7b80d21f8a0cac24f09fa39ec31d418d832a00740c6488191020e1c1c48e3a9e17188c30346038d96180a784c05703213c1e01780f89e0b0efc1e385189e0706e40454f018ba2) (ReplayFast.packedGroup 6 0x32922f8c4370866330a2a1c54304fa03fc2f8496d92da3de445f82a111853de64b682a3054e25ba4bcc0631ef202224b6c8c112da0ab44bc497da1da262c4ba82a112f943b68768979055225ba876c2a5055e25b2875d0af060143a602280a0a1cf0e1405750e5866e0cf451650e3a0e22862865c03f007a2b62864d0c921962e9a869c1b312b941ce54f8a9314322a2c8699072a1c30e041cf50df8cee0e7a86ec67707411b763008e6b071e1b7286dc1b3044a05aa86cc431066e0c0286bc62f0366081a369c0450da543560828034a1a72a4c19b8a8aa1a3117c19350cf80a20302866c4331299432e19d83351be9432619b8331067a2e924e3c2b3054e271a863c385073d42be37b839ea15742bc85550c5837206cc5c7490f88ee243a7dec0451f79430e1bf839ea1830db41b190bf8a9e153427250bd807a42ee0318088a1730cf40319070a16f016c0794f25807e3c922e0c2ed0b8142d619c9072a16710c42198ad8a16339a43294e73953e39cc585501b80b603dc07a8219203542be857896508fe2802857c48108f62572856c06f012942ae4a889e708fa27c2854c48b070618ea853c3a309420ca4215830ca14b04ec7a390a39d2e1032850c3d71cb5427e1f983810c7d0f7e1ef8320a123176c7359091013d42762cd841ca13701ac18a4d19871a123c78f40ef9a3203bc15484129ef70fe47bd50998d1e104a326c64d0d25425e347840ca12b1b541d050938bc217b40509091800202b2847c48d03a142360348314a1171bdc17f5089826a421e022809ea10b0d1404a5083845a3b4c08744cd9db6062a262c4c506ba1332840c4dd034e119a83fc1a10381159e2b3856906e541f6228844d1ebb01741a08f5ca0f7005c0128192a0f307ac0e7507787e618f283ac32b07394116021843320893ae62b2858c93df149413b82af0c7127a628f810d1d72155a4f2c2d105d1254e07f8ed8929f27944a9894f08de25324f2c9e908fa11dc4f249e993de11cc4f44ee18b6209e42ab8ee105d141ce72c8f190cba0d3433d839ea0e30e141cf8681015d41be24984c8a0db15942d3506b87e61042813c14507f6409c056506980860282833c34d094141961c1839ea0c71a04739466988b619a23d1c0cf0f454186034905f1e7519a624285c50cd1417e82386b2a0bb18ec35184a2a0b70db42634497892e1254576c3c915d94166826839c9ef33de42e741198c3a176c246863f0146028408c800503a1415e74a840a8b7f16fc2ee50559ef219da340c5ef0d01414e31d8676a0a3123421984a1203e186630c86aca09f00f465786b9209b175c34040cb802a032c2de504b891a01a41bf86b90cf219dc33d86c30cca1b44250903ba0760c5a731c1b71cc541267c184c6a08f199c33d50458942399673280a0a08700e435c90418daa028281fc3f90c7d40f602080a0a07711cc75150399cd6189a81bc1e91cd63a84744903580163ffa72fc2f31cbd40ce0a89031809610dc73e8e8b06011836176860ca05f008c04a502d830a03da815c38b1ca140a624984eaa04f17bc33a502586c63ce2811c0591e294086309901f82a2059a80ec1bd0376393480dc0cd04d540660b390178016022280ac48d1e31404e1e280f8a02310ac72a500f86ee3782806ce8b02cd3f161c48fc4a017175c0444f5b891a3d6c2505009809610e4181500780d60e2c05650058c823962801c3d706413fc61e28ff09cbf0e4c72f500183d2072a7ffc48d03993a261c88e889ffb3e6436586589ff707b473985e90cce3cea7fcc0c71fef054400a4f9980923e627fac403080210f422185189fe7173c3328f3a9fe30d041844fef834a10940ac4fed891612827f5c38d0c753a6e2468e9a9fd307cc0fa826a9fcf176433285e10c463cec7f2c00b1cfd3f8e39c87df02fe03da7f0c17700693f7e0db808a9fbb123c0e64fdb80ea01dc13543ff80be0d6c20184011e860c3a1fec3fd07fe0ee4336c6850cd93f661ba8de09fab01747aec3751e430f141844e6d804a0642618c2f31861377602780949ba301f41354d89815a39b404f4caf836e3a8a5ccc063010d1b4e7e6809e8d4b1b4c7ae8ddd06521b4c05f8b991e421a943698d171b1202fc5cc81b1195e3954215815102ce18447358ea11ba137763698f5d0d4a1b4c68b8d89017e2e640d88caf00c602242e885cf0c3a39ac6e8c6a50da602fc5cc80631a2e36246e3c1e902a239c206ec15102c603742df4d1786f2075c02b80a8995f1a943698379006e00f405481d71b1130c62498f228ab7156c7a045fd828a17f2369c6d3017a30c47ea8dc71ba2345c6ee8caf1b113d4e1c781450161377e04d80cf01e605bc01a4ddd808a10dc0d98fcf014217842ee86170cba20f41814dd198623f546e380451bba04ec1db809f0bbe3a546ef83f3081932be6578c311faa371c7a986d300a207a47d88dd100e602540d680451d4d3f5e079853f01e93f5661886a51ea63be46c483750da63f4e762842b1fa306cc37d4f539ea602f43694f538da60d147a94fcf808a10dc0508fcd8ab60c027e5c497092a14627a9ccaf18623d4c6e38dd11f6301140f48fb11ce53f2607980f50a7e08fa7dbc3f108253ebe29e82449ea70d1c3694e91891e05447a9483d87660bec41e80f69bc7123c40085e30ce91b4e0608de3173230c46ee8faf1ba2))) (q (q (ReplayFast.packedGroup 6 0x373e3118dce8be704ec2f985dc96370174790473d80b21cf253bc3431d891d3610a82110e9928fe6e786230bc22c6c0008a3f014229da51fcb1b00c602fc51f4b1b9b9e188c2f686bd070a2c6a6e7c213042a40026c7c37f0666428a6adc28d0249347e1f990a4890b12146f24c3b80d63fea5d1c1ed1d51121624285db0cf2446c6f744859ce230ec24283291ab62e8c19883371bb6373c0398ded1e8e347c1e290691fc6363a6b1c073012932e622d86a0890b356c5d18d63090a127e33c90c6890b37b46ad8ba3090a02f48638cb8890b356c5d185db0cee39ac2428df3093e358e05e8cb8893f0e0c7388c3b03da3c42242c5db1ce230ec6ad8ba31ac6373c33b90691b1e39ac33f85c522f2376c039839306863e8427b80bd0fbe0c8c6f88597103e32e40d6845713e60e1424280a3093e3cf28bccd5b174602f43648cb89ac7356c5d185db1ce230ec7a38d1f009e1904844910b1ac60ecc78a46cb8d9619da7f2cfe51d111b3e33b8e6b0cf218743675035a06a1af26add1791876356c8bc80bb1875463e7af86789cc7054421b8e6290ab0bd442a47e1867606e43f08e58913b03b444e518d83ae132a8c5c00d0111460e01e9182a31307ac80f82070c2a18aa8bcc03922f202828c3cfbb1de9461617783f3070e18ea8c1c1b720a13e2602e8f88a30339ac35e517f8cee39ac797517d881a19f61c08e950cf945e62ed867922f145ee1f890a4a2f31a946f79177870245027cac3751f2945760298343061140360db900b867a00f47f94e718176356e6ad8cb89b8f40341804d5b817e2e8c352833d1bca21746f88d17017e363c5d18c978362018c01e89e58b9e022242ec1e9070a0e7c8388679001618747ff48599f320432428c0550151173e2e78e6b0ba218746e347fb83d239c23f0d00b0cc51ebe1f98fea8f270cc479d476f866a3cea276c1b3203d139e276836509cd1d1e1bc80a88e4b033c09246f385e601f46ad45938e5e0b22088c59300422164088885d0b5a1fea088c59300421fec08888508b27164c3d781e90de5164e3c98593053e45743f087fb053e0a9442c876f10a11bce39280990136325c04b8bf1026a33922c9c0970132164c3a386f30ff617ee07f82770bf627928bac5e1014145ce080810c8b0f173431842e98a4e1ba2115c2790a3a0a942b082e90456161a8b8c539047d170e24681510b861282783c5211e0d457604d915ca2df158432d516d85ba16a28b5c2d909d545a63558eb28e77051439d41cf9d4218040e781cb06a6003c08f5137872244da770c51d1dc1459e16e906ca2cb09fc29e817f0485458e1408240a2c307542654649814a0ae432485dea2bf05440b1515d85b20a52058c1e90d7a02c400581170395456600680aea29312343ac51298a5e1d9a785c3f9051244a47859078a277381489d9149175a0e1405e8cc2a27738147069159227631128adc1e920c544ee1d0911f0cf2349c2ed90690146366409a813f227516d617285810b6945668a480bf1759455e028822f037a062a831d0630d71455609f80a2a2a7054473f4607870a018c0dc8606a293452462288010bb619e47029151a23638428a7cebb0219453603c8034a2873cbc0f69142a2971af486fce6b21bd43c61c790f0a29302ec661914900c638141c286bca29302ec6618e6b0cee38141c29140a28f07a48a2c6bd228740e4103513f80ae44fa8a0c33d073d44fe0e980a8856f0b9415b5079891e41e23f1c06906661f8c35945c783d2081a294c5290b8d447603c867f223a1ad41a984d0a26f44dc057513d87f244a275fcebf082144ee6e68d6d227308d406790b6a0a7414c1cd4ed1802e3b4289bc5ed0d6a135289ac02508aa0c8a657c03d195d44ce26986b78c4a1ada898c073064544be2118464a25b0cf47f9c38500c60e7c3f1d04d0111181e19e839f209a1f8a1a8c069066a3fcc75142b78b020ada008c34f00220d4489482890c0e44ae31181d0a2530a2409b811ea24f034c093423d84fe08f2892c2350315448e0dd815303153a5e74b80a2a0b3123c82c5121888a10fc28c511fa12a3d1a88ec3950cfe19dc35a866f08320f3405b832703c6115c26b511b87020e8288cc3830702384a82dc35b20b5445e029830ca22b0e0c8578f98a2270e5c03c845f064540ee01f86790cee19ec32086650da240ec180511187060e8243cc09b08060a4443c463d866e42bc86c4355891a0a241aa863d0c0a188c08f800f211d443e24683a110121282886c03f06720bfa885c04505fd428e03483169eaf0bfc347840a9d3b3a741834ed988221a4e7ab8692848f428c051411384e23b62085c113048e042a783c2730aad374601c8f0680f701ec6e8510986ee0c2236ac6d52185099e13381c4a0b3166c2684f2380b20c3a783c063070a03e682c8086803b00bc00e80f8936f016c478cf070325226e1c0910287730e941dc467d8cfa0e72443c8f1110e039c07289b6910f226c44348a185e63c8a44dc89b01da2282883c079072a0c82882c67f109b18bc426487990f204aa881c3390739440600b8e6c8d831b0411650ff870a43d2795c04b1e5543f602d80f921f700bc0c8509b8716426a87cc5db21ef19e487ac337073d23c644388dd01d623c2879c00b02c543c60a28f32a1df02ec67750ed827202927bcc5370b1917c62f88c9b0862) (ReplayFast.packedGroup 6 0x29d605d8a74a0f30a2483c51c7801e3d6253aca75017a2cec53a901518b5471624584d28ef31de425351c39f321a3c8e149e981fe27a28e1c3f9076e04c420651c1846603da8dfc809073529d605d8a74a37b06cc4a6518f8b06129a7eec1eb091e05447ac4a75866e29d242cc63f0d5d1a2634485ff10b129d68c7901518c629d403c8fdd18a129d653a9033184d29d61768c6921c219e433b8641221a3e641d98c0314ea083c6374a7581ee08cc53a8e4f03ea07cc80d518f817a2d041768b3d167e0e041f9918f21c146ee1fc91b9a31e0e7a8dbc2ed1ebd46d640484a6a36706dc80f5017851a09aa53fc235144629fa6e3c03f1d2610e40d886631b8e175c80b51b1846a03da74fc2ed091a3a7a8d7c3f91ebd46b61f98f5ea357118c19351a98ba2190479543fd95722adc1fe8cfca34f05542144fdd86fe3f72336c3a50cda0ee284bc6790c822bba81dc0ff21053fae02b81d31fd5409621582fca00b07ac1044feb846a23c22dcc02f0325037e06f85b89fc30dfc31e4fdd80d23eca7dad0050cf13ece81d86b295332a643304fab87e63d6a7d3c6610d56129a7cdc6a3000a3a847ff4f21843208740c84e9b891a461273ac0490c79373e21884a6964f01241db91a2961f0e7c578c7ed040d2bbe0258f9a95c3086410e85070a2a112c0c84add809e033407a46f78d721bdc7d345bd837a06ec13541e583ca079c2de4ad7885639e24d7c1eb135d2b56563839e95a312347b84acd8d6a28aa1aac3f9026e0d52563c8091d3528ae2478a2a958707d479445c9872a1722554c337065a2c1254cc6ab1cf1285e19b8a16952b11cc1034a918d563a6a546c32d16051296246901f0c321292541c6ab1ee929fe0e98dda946f1b0c3144a2b83d6134a50ec32d06762eca50bc32d18952846144908e8e9b026403680510eb51a560c48fe08ca3006c7d54649843208740c9460f808a04d434983f9026a10422f9c35b06da13222e4c54f0aa201e419345c1876e425c7cc45bf808a04cc1448f21014916161c1837f177513ee21b81511b8d13e62a78326860705447ee424b86ae39d210bc0692075085619d8bc0841f0fcc2478fea83a30fe41f98d748237373c08d8a91008a02842ed867903a20d3487a411b8236011405085e10c96084c10a85c90496083c56382b715a9085602282ed042a085c05085d90b7201842f08623042639fc0e58fbf164d046e08d81d50e9a092e02282ed042a085c05085d90b7201842f086230426072c56181e3204a02da08dcdcf02362a546e7811b1522373c08d80450b9217cc5418a7f153202841c085db0cf24384881832b142e067c546420f841e172409f8ac6841f2bbc0998ad082d3033c02d823501f5046e08d842b049605a456e8445087e2c3c508820f0b9217cc5668ab105733ce415ac4031f69092e19b811b08561702124c42b066e17020a7c6510605047e19b83a282372b8408d86a5161e19242e485f30aee2b34558919b1e71046e570811b0b92047c56386490b022b5208fc5f305da047c554813f0c9216fc2bb806122f202dc05e81e30e82287208fc0451e72033c1ad836d017a132c2bb864915e228ac88d83390cf2468c2ed83b320d203d402d8ad68237373c125821709f6092427c8213042212740228aef014217842ec864b0c0228dc56881330236047c15c82b507f60b940a785850d2a183a51bc04505da085410b8aef014217642dc80610bc2192c10982111f662adc09c82b90aee45e405e80b70e8a28da7d9c04505da085410b80a10bb216e40308f3906c60d6c1b68725016e3ecc26551a58bb646628d1c2ff23431bdc1d14ae195c22b0a8cfc34b07412b0e10b8213042a011417680a103a217842ec848f0c4616e456181cb233b01847df4ae1a33a1d3402d8235158b064c511c02f216d1d3657085c9158a41a42f086170e9a02f45114ae195c241a42f086170e9a02f451b519d842e084c10a804505da3ce41b190e90bc2176431185b900c202dc0f181ca83a3084c10a804503a1466e1ad836d0995466633c911a8c93084c1088045027e19228cbce9520d5465684a809ea3270f5428c5191845e06328bcc35706ca132a11fc53d047d45d6280850d08a144ae14e82c295872c9c2f98ac29e3f0e3478f5125865a0c02504c45b0b362822891c53508a1442618086f721c143b611a818c9b8f012c6e350db808e436a841c2712105409e1c79026a1a31a1c2c94f11870a3c42115c5b1045541661c69058a0ef01cc84245fd87f617f24f4c27d13d1254e1388952a0c30cf4830502b80d640aa800c38120ed1d3601e874c8023004c0084ffb809243b27d3c04b1f4d158e17685629e8301247a04ff180a2448a7f1c39321a13dae02e8ff09e4701648844aa386ee3c8a51fca3f154539d61b284c882d301140b440fd81fa06320e8c0a11cea074279ec6f706013c862f0848f2255373e0228dcf22e905a605085e10c2e05a2738c33706021bdc8324df3866e41926eec3f30835067e03983451bba0bcc027809b019e00d40cf8dde9bdf41048704ddf809e033c04a80f304fe377c0e045c9826a42242e48dee9be3013c78a4def842e084c7b545bf842e085402285bf210d1e0e3c184e49bdb108c3f24de5868a37722f9c045042e08447a383b70be5376e02d91248ab701142ad8f4682d30854108804302d1)) (q (ReplayFast.packedGroup 6 0x1d843d881e9015606fc592840d147602fc5398f470bb239ac7398f6901362b4c2fe8b28881b1ec4592876103d20e1405581bf04ba097c0408063007602bc2f385db0d1a184c7a38a7324a20ddc03f834106120c2c1d9842b081a04f40548af303a646cc572440d8436087c206812515a510361fc840c949f06fc80947b1837e1d843d88a4f157b018c1c286bd1cd619dc8a04a4f8156293c92880c0949f07a43ef8a29070a018435e90d70bd91f7e12e8251038a2af23d8c761037e1f7c58583750156097412d81f703d2418c56d8a771ed21e0425987b0945f11a427447df868e0dd4762815b04ba09440e08a2f0366293c19880bf0fbe2982527c951096624a2517c0430142178430b804306ea3b14276c42b09d91f7e03987de8ec306fc5178a9f06ea293c50c80bf14862c2c543804320d206cc3b085e10652185c91d8ec496173be40498abc8ec30974128815b008606cc0e091c9151e3da41a18760949f097412f8081149e290c928925300fe2a1c93181b1007a17443098f7f203d293e0408e5c945f06fc178821d043e026491c803500c201e45858a4f145e0cf47fc4a2f945e0cc48e48043008228a47d18a1ea4ab06cc5144ff99e0206b455e904324ad2af610e8219088e0642527ca4f043a48e412e8251043202ec529844724a9293e1ba82f1043a087c04c803500f2018491c80bb14262984199803d03620bbc04485d10c26407c527842b1f122922527cabd1ff2293a585c1bf05e2087410f8099006a01e458592391476410c05d8a72a4c728640308a40837f06fc0298059018149860318a41867a3a3a0dfc1bf00a6017c5148059142641a42f0862302a239fc520805900a6284c02f8a29002e393c0f187b8957b086c10f8124837f06fc02c805d149200dc05085db0cf201748bb8abc837f01640df805f24c229e400b8fbf00b2017c52981b102a2498c75081cd069a4996103862f0cfe4502931c627040d49865298b0782a206c430dce7f03d6186c10341bf806e02842ed8679067a06fc821839f12870e0458341bf86820cf4128805304ba017c0df80370142177436882190372022c4a180e5116548e604c92389e2319e433b85db1cd63c4292fc1d5058940e681c8202a493017c0ea924889f706c427d50e383d2438a568ce6715a1497601d925b83721f8a92cc6c31cf1495e51781b115b549560e28190a4a701640eb9248a49b025c9265251812e0bc402c875aa49f0f1479150918cf2424433b524d809a3da2925c6772221492610e8219088e064a923c5dd0cba0cdc57750138432087c8094f1380823c4a7b4c21d043e0bcc7b4523980da48e2473c8f70552239a922c1d90e8d16fe02280a50b7e176400786012279490e0678291025549062ed867922811dbe198876e8e7f1cfc051523f838e44bc22a818e9f47111c79dc3751f1139ee11a805b1cf606b4909476f8622287419a8ba68d6301a43b7463780d2122c19a84331e7618dc25042458a720912333c48b0712134c35786b10c3a199c7d18ffea47b00147ff523b8856407a91cc2f100a61d6a91bc1332267010c0524303891e44cc1815235921622e40af88e0a4671e140af8794a463010c0208d049fdb20247f6522f866e0cb46cf521f866e0cb470e512385ee0d641b584c92246131a65cc4371971267e1c1838118d5266e4cd892d08ee267a6aec12d1ab9350e6a1813b243d1efe28287be90fb21f4099813f19f93af62848ebca45b0abc468522ba12a0282914c55b1565489e11a82c291e308d4478522593e227b423b895091e3016c4785223a44604cc09f8d7ea447358409a8de891e30c0417f842b076623c283ac37f20e948860178126a43f04e46f44d439a3a04fc6a1521d826a1b7216bc2892439066615788de815b09ec0318f2d015a066416b521d86960d34771521b82a219e430981628d27011409f8693243316048354ec7870633a2679c48f19e50b5e07f82d71d8d485e06780f2a42b08d4909c6db1bb548468d08300a3d304d46bb4d559aaa04d46dd4de580e63792679c04523d101d602d8f21004a01d4679520fa41e38841978bc6a41f0cac19c8bbc951b0cdc546520d827e04cc6b9520b880a0dca904cedb130e481e4d285af134148161c191ce8d171a2c8354e6587021bb26e7ce651b9d465e8cb85dea4070e3c31d520186762f1a8ffce9508250c960398324a3fb143c2c651fb91e616c448951f98a9a139a8fbc3f308153e9e11a8fa6a3eb086410d82c2a3e704e409f8d44a3e30d4c2054fa79446376a749c4391f4e3a4a8f7c61d039947b61c286e69ccb011473251eb850e04928f4c39103e21b3636680a0a3cf0ad40955035814217842ec86231cd640d2845d08b073d47965b783b71799478e14481cea3b706843855125808a10c4892504187b603da53aca75152229d482080bd23b6475c5e140df827615f43ac408781be021a8edd1db017a410453a91e317850d460dc8350a3c738748f0c045230d477e21b8fd0a3bb0bdc0aa8034a3b729d4548c04501422a442f051d988fa242a820c337208147161c191c4a083410453a4e4b8706392a820c0452081475e7a48740a08341041d151d5870238a28e9c3cb07dd47462ee865d15dd392e1c08e4aa39f011431e4fe1808a3f828e6c0452391472e1bf90f9808a43e405051c9a082430a118c23101ed) (ReplayFast.packedGroup 6 0x44726e6c33d2095372e2b68372973f2e7c3524d618676158a6a1c5db20d1347603181b1228d32d63648e871e0532ce0318f24986f0ddc7b54b9f9a3a2e7c61b8cb5196634745cf9177173930de6a180bb186d350e68e8b9f1bd22e746a18d611b162b4a6a1cd1d173e2e746e58dcd1a863cdc6c5c5db0cf245da68ecde9173a0e046c580bf186e375c6b0819f223e34726ebcdcb1b9a2e7405f8c37017a32d481c8381028a424488d4d8b9b1641548034d8b9bae2e7c82a8c371b16497468e4d8b973e372c6e683771bae0f147c4873d01ee061492d803d1b15415682a8dd720bf0cc436ac6d5014541566e58dcd2073488c6a1cd431bcf01743d14dcb9bce372c5cf503580aa3c52803c0bf186d379e05f8a75186e0cdc02291ed196937561c2806320aa440a6e5c6a514ea32d46afd0ff1967018c1c291810ced091e12385e10bb60ecc3558679214d30d600080050ff52e7681a8dcb173a0d1c5ce86a5207232cc61a85db0cf240d46e586b91baa01cc2f0862f00a6025468dc1ad0b8d30d66f390351b96401c61a8b9d1e8e346c1e280a3026a37c46af5039817a2e7281acb9d206a02f465950358d4a401c2fe8c34a0630cdc3524acd959a19fa809c38520230cdc84b90f4a00f02fc5ce4ffb86f23782347c3010d1e1042557c15508be2aba7bfc1d70e793c0e3b081b10652404480f4b9d973a1a9419e86a5173a3dfc7814ff9836242f27bfcf7f017630d27d9cad71f113dfe3528b9d1ef700e405085db0cf23cf619e83a29e130d0477c4f038f5a32ca07cc37f066603e2771c51308993a660eb84c6882b0edc20a4e7f8f0607da739c4e50f063bba737c3e3220d39b61ed91069cd307ac3dc4e6583da1ee21b2c365098527ee19d8f02842f0cbc10b463d870a18f4000907093f327e44e785ad13f5363e5928b291399302e1db90a497ef04ec74c8f46973304ec7a3857d232d2ca65078a0c964b28345928a0f8b5e283a592c5ab13b1283e2d88a0e9617261c4d185ad13492c062198c1c95ff07a481c86bc95ef05147bd8e69200d2bce0318089015a2e62574c40324852b962158aa2810f00ec0434ae383d240d256dca7501812b662458eec95a704d479b4425834a10942344acb8dd205043058634845b09c4075822c9593016c11a8192958330cc5fb813118152abe24a842887bf0fac1ef4aab80d20dfc19c8fb2953f01447368094820b0eb408280d88c1318243128ee294b7010c8f64a4fa0be363a39dc48d0f1d04662ed80a1000e046224fc079072a0c8a206c603023906fe0df849f081a293c52d8ad90e764392542c45714551cee12e825b017a014454581f703d20cc457b8f6901362bfc39d8ac894b7296c87280bd1516294e0f487b8949f02fc872440d893e10340df8a4f14b6294c05f8a2c94a702043d88ad921961d8405d8a8a8ec306c43b047b184ba09440e287b0949f127c0df8a53149e40f2539c3850d7d294e5558a7314a529e610f80f294e7086410f90b694db0e0c530d0650cf21b9c30e8a59800a39fa529cad900860284527c5db0cf2438457f4a3b809e03ca4f2cf3d22051f8e12e825103891d8603189e4893f127c20681bf0ec209741288219043e07143f18a3b149e2964529805501e5294e5098a53201a290a52cc337008a47b47e78a86949f087410c805b032128ee3f1825d04a2071428a850708a21ec406047e384ba09440e28337043a086c10c80bb0fc6016c0c581910d8a075425984bd069226ec4e289f3055229648e68ae88fc70cdc3d58a531cca2b8a3d5c33723422bba3b0c49f081a097412881c50ec21ec419b87ab017640cc5148a8703723fca3d8c21d0432015c0eb818a8ec30cdc3d587e30ec229e45099061037229847f987b114851f8e3f18761866e28ec3b08a499e52030251dc33703c61d0450f856314711f8e3d58337142606e43f18ff314c2290c03c8e4f03c6081c314862b0c5e1874368867f01120e7c0058e6e92870ce48bf90648f63097412d81f91e511eb61c2806322951eae01f8049143d1d8602286e72392250a362c099043a087c179914c893f06fc05f849f006e014405e87610f5602fc52985150a0e097412883370d8a0d1422881c1086e46f2362c6c514a51d865438a430a2f491c834449f881a02fc24f851704ba09440e08761017a2a1c7e78a428a2f02fc28b8045066e1eb404d8f69239202f454747ad866e011410e821901421b9c8e485e10bb2177431186010cba0c04215819303aa1ec4179874d15121eb454247b195d22b2c3d6c13305ad145e05e8a42893f086410f80f3037e103405f825d04a2127c28b85fd14a605440e0876120611eae05085db0cf243fa3b0c3291ac62a3228bc385017e141c10e8517043207540c983cb08561eac19b87608f570974055825b03ee29243d58a6d03d23da41db87ac8ec30114875449f817e0cdc3b087ab008a127c8e48aae8f57456c530449f83d21eac7fd85db093d1eae8318ae88ec30cdc12e80ab04b607dc0f48f69068a1eaa362c6f71f9e2982206c40d14761b1405f8a728d8b06fc5808a75153e17f61c281e91e2243d2206c5fd037e2c0453a840d153e17641c286c48bfb06fc580803f0672087410c8a75153e0e1403181e9015e179c2f486410da20c0485d842b035a06c47848ae4881b200453941bf8f6206fc5278ac0837f)))) (q (q (q (ReplayFast.packedGroup 6 0x19d2363ca67249a2c0a362c3f31db1169610d821f025514567338f2e8a2300e41a842058916128435186ad1cd6178c7448001014107e60f68391228901fe03f81f90a160814288825d04a2024c0e24205840a01fc58e81f9035a2a4c0f68391228a081c000806300d618a45198b030bb649340508a668a2301fc10281f9035a097412885111566071458e81eb040e18a42ed903d0172299a288c205093e026403f8b1d03f21f8c91c806d009e2bec3ad8b03151a116c40d44f386723fca226c2e5041107e60fc807f040a06e451987d109e1081603f820484bf086410f8a3a840b06fc24e84f083f301fc288825d04b61694279849d037e2c7459081f903d608144918adf03aa097c352420580fe097412d81eb22a607e449189411d4212dc313893f0b5a081203fc07f093a06fc3d38a290f622b7c8e691d1089a10ac21380bb0c2a468441a444d80fe12740df87a714521ec456f91cd04a2141c3ae825d038a474405d803d04ba096c54991a103ee113203fc07f163111363b0893b08f624f212fc2e51271029e73c86c70d7901fe51487a704a209740e2807f00ae46f4570842b24a201840538a33017639e450c86a303d246ca053d25100c206e4053833d066a2c0c03c8f211525029e05d80a724b21742053c219043e022401d80f31e422a0203fc25104ba071428a8507239a11344a680a724a2097412f80bb068201fa053c25104ba07148e685070a2a11344a68329012e0d2485982f3125a029c3ad86c500c241cc3f090e314651f8686587e11fe62bea4a6ce55216625348728a3306762bea514c0bf0f4f3d345148a430f4e2a4c5378381153529be5378a8f00e606fc8e78a8b00a61dac53b842b1cf21ab42f1903d1bc22a02537c219043e472c1bf833115161b9c029804101e62a023d3cf4d1452290c0f48a6f0f4e2c0c035838b0d9245142f387d10bb6187458c8a87a47a02823d3cf4d1452290c537825d04b607dc3d34a6f83d206fc1c2848d15c6001400081cd1cce439a3d3c07303d2086c3dc8adf00a23da43b5809b0f021e9c56782890d4a075458c9187085610c453b8afa9487299c52181bf070a1b3c88d8a6e94533d345148a6714262af45214a299e9a28a40df91d123421d02514cf4d145246843a08a3294533d34128825d038a2a1c50c8a29230d2a1e19e88010072181c2f086e7150e1aac8335223867a46a28c3ce790d461ab47358ea10bc630d40504f2183d239e451b8206945310ac219843114523c845164a87885610cc2188a8715163c8602f8f209e9b13dc24e81bf14ce02f48e880391e9a01e48c38b029e9b12740df8f4d14cd3dc6314861d1ee11f4624e81bf043a08640d681b315be01443e8818a901339e440486b8a41711d442b51d1837e28ca8e6c1b924a946f602b8f20a36739ac873441b870a45120f7c381074207bc20d51ab870a2b8a8d4c0390dcd46860f48a92a2ff20241d04ad183d22b44364414f808a053a891cc0d21ff31040988bf8a0eb014483a50c9943a432284dc339242141d60dd8152a0e30e048084d459a8a04d40988c069a8b319c0968d4486e30d7c1b884ca921b0d641b584ca92130dd418748b787520f2a145c2d305151c9e3938111006922d645a9071121922d648488b508de22da484c47708fa242247dc3751e8922ee47d88ba9ca716ec4fe4d5d88d2253a4fec69d13f92b061bc84c2940b055428c4a0180163d624ffc6a5027a04dc67d49ed96f62cf40998b9a92f73bc45ce487d80fa0e4c8d5415382a6063a394c72912f621f409d8d5c92f71ca4560496593460aac4bd496392c63bdc5cf49638b0215fc70648ff91fe489423a848112c1243e489890f117123ee47d8475090222da47dc8b308ee23ea4afc2f1095e112a488c3210dc523fe9128a0508f2259245dc8ff117611e4488469d8d3a41d44f6495b9ca621ba394c95b0e522fcc09b8bfe8e5304bc394495b827221f24a7c94f12b611c423f847b12c5256e4ad847508f2257a4adc95b090227fa4fec9e713fa11d4500507588f62812465c8cf08de232a838c91108e622ea729c47d0ee51e4e8918e5314011a2619886b9208e426a256c3f318150f462568596865f06dc87f427b80d60cc4838879281f30dfc01f832f00d241d407c86790cee19ec32086650da20bfc8468089076a040413d868907a145c630b85d5195d3f3601f8fcd100145361c286cf0741452e30e8f5f03d6004c7ff500782f2401a2b6c56d0b453a36176820e82d702641cb8e8c82cb05ac0028164a28306cc0dc8b8aa267144c2868404884f00f48d9415980660564289850d084e482a891d12312ba11bc4b0512388fa11dc4fe511d87e60e3c7b250ff828a25e286bc0630fc300fc3f04cb5807a32d285ec6090d5942a680f86198c3239e2853c37522b9425e854924aa1233c0c33c5071a08e431a831c13b1e253fb67f691109113222444ec0e71139222644480eb11bd41568e89132a09707d4727485186f207644285039a35242ea4bac97513160acc4b7497585620ab44ba500784fe45c2592c21904fe09aa507c5af12c928365928a0d141e276a740c03d03623a026b1c0530686358a592c59916491f7e02f87de9f8b0bc48914a1d866e2872115c2cd04553c0e1778fc4955f10fc557422d8a5608b26f4c04524612c660df8b18907b012c41e4dd7871a) (ReplayFast.packedGroup 6 0x2d9c0c084af0e91040e3bc818900b6014402b8037088e056c25785770856273444e8415067a426c4df89bb13ea24844e588a5020616bc4f8410387d20f8c4ee89e102061f824dfce15122234a220ac577137e0cdc180865f0cba3a5433d90e116d604ec20a489d939a016c0288057006e111c2bb889d167e2cbc59b83f3076e0cdc7ab489d939a062402d8057088e15dc19e89c918862fe41f990e10cf21a34205889d0821272619e89cd00ae00dc21583010cba19ec8329177139231aa4e6c05100ae00dc223842b139a31846208b3d13cb0e044f1c33713c927360288037088e10ac4e68bc91752277e1c0833721d5273624e81bf095e0604436805b0036111c19e89cd1a4a382c1c08f131fbe04e46e485892242100409349cd806e10ac84d495782760edc1f9895690db153c4364697803212a425d84af1142430434b49c9867a12740df805b006e10ac180865d0cf6438435989c90ab634bc55f86969393015c5388697189d26fe59b8b631756244609d86c48d2f006425484bb0d2e22842b491208b3f016c028803708562d9c19d83010cb2198c73585d70b3e3a3469e459f80b601445b38ab30ef2007c01b8019002e12a425d84af137e0dcc5be84e50b3e24424dfcab515620df41cb8af318fd255e84c8f40842b085470148a783d23312436c54b11fd20b65358a5f1ce229ea40ec2e5130d1a1602887f30d0a28b23f9c05b00a2015c3428a13143e156c51c47798ef2014400c8017088e12a425d86870fe63bbc825881c8d07014402b868316792076028805701811fce45083488f6f06fc5338afb14660cec7e647798aca15340c0843f097612bc2d3825b22421a1c34b906d04c2094c23487db11fd1cae13084690f051a5e00c801707260c841d58c308d0712f425781810d051a1612e808104a20714341c1b91261167e2a8856914b10446088881d08f621b22abc073035211a22a4c38f07e63d8a299cf231caa0ecc2158779082514760fc81ed00023a9a210c6c30d1a15f48f88f6687a7074c39e43bb8a5e112a1dcc7bb0b621eda126c51d1dc2155c1268ec285a303fc1688eca874b0e9408786830775084613880e50a4e0acc3f941138202044a0afc9cd0a6626fc453853113be03ac108852f13d614b44fb815f13de18c431a85cb1d621a141f188a70a4a20b44f18549074a04042cf83d3077210841c383f30d2e10720afcf3b02be0fa44ef415f9db626fc138852b0fc2044c2fc8ecf0c7227bc15089f7132a272429687b50e56255c25e815f13d53cee07f88a69e3b123478e4e7d82021f8272ec2c1200d08f60bc823c8dbf1b7c0514141a2de0504305864491af018c1c2914691ab235c18988d497ff2ffc5b48fad1a5933f667e812d1825050e0a0812d028535fe7ed80b68dcb03b407386e49a8702040e141a78a9e069c1354b7d89ca069c2754b7b86ea111c26349c5939627cc15289c496e730341a08c0e95c70dd41844a27884a11a417b8034944b15f47e949ab83d22b8c246800500023dda4c5c04b203d232e46588c889db262c4d54497a2fe3dd2124cb79025a2d745bd813f16ea35fc12481d516e6010c83481510bc2185c73e8b7709da3cea124c12d16ba2dec09f8b751afe3974512849704922dda512c49706ea01741e283090652111c5b98b7d21c2350c33c44978132289c512909522f2466c8658b771f8e125c47d50cb808a1eac19b8b73234642ce1d990b0a12b42548588b7320d2176c33c911b16f942c611a801d803a3dc284ac577076642545b990af846a288c7b85095a0d2177c2ed8e950cf2467c205507380864002502c5890b163e5422383c1140a3dc2800c38524553f4e3f4922a9aff2dec5bf8d7f091a3acc3a886ab000e40045be4d7f96f615f45c04d7d891a1d426b8c34508be44c26a8d09520d1224e1c0922a825b04b409d8fdf16f635cc6b88041112635a46be8d7f1df20dd47e98d50a0cf10ac37d4d7d817a46ac647489382763f7c0968b7b1ae60cdc04e80db0e5235c40208d7d07020e7c33c864115de442c86c8d5101ce35fc0ea88929ae301041a28d710652472282bc6af1e3d32e60d98cb8a04307a4754431f8aa2153c18f4fdf827604b46b9833d025a04ec02086e7070235f24d3c4a909760dca4c5c9a7131616ac4c449a78b5e16b44d349ab935626342d889a89ee307545644f4d8b12162c42a4f1d9ee2081a2fac539048103be06383f9076e3e6432c865f0c0217d474a80ee9da70cf47ef468f8992131c2bb842b0d1d148e21b901e89fb0b3c77044d78b363c7c26b835308ae10641e683248843148c2af842109f9183619b860c9d9b0fcc8294ae587e645f2570c3331e392a6e1c28339215d2a3e2b0828a951b240c47080eb11152a2e14782c2950342c48784a6f837244b2206d0f1028a0fec063840d0bcd29661d5912094871a348354a3b8372450a514c38b228d28664c78eff12a1254e03e846306452536810867892833b241cd430383d60c0a49fc3371d99199e22d81eb0ccd24f6367839e8d530fcc7ba857d20ae1aa249dc48d1dd924e619c84fa925b496433c483594b202823f1c5890a3109e613c851f12a63b4c31c42298a4e0abc11447e1845a3b4c08947d18a66458a121c5330502090a083c10721a9043e080810e8f6315b434384c88f4f0cf4832476187662b923adc48b0722)) (q (ReplayFast.packedGroup 6 0x107c17b82f3087611942dd84692102136c76e82550fb61d740af875f0ffa11fc1f687f082bf184423c815f04021eea0afc6110b5a217c1f6847f02bd11e63bd85ad0efd10ee20f8161087612dc3cb443b82c221a43ff8edb0f96149c13682af07d21be441986390c6a3aec08983e31089107e0b082f705e621842dd846904aa27744ad841f100505860b0843b100511c64f0886e88770584238843b0ee611e42e5c3ed104111c60b0841f08de21ba20fc41f10dd10ee14189dc883f127430882f105ea154c2d788e710a621dc25e854d0aca3f14890826f837e2bea114c54d0aca21520b0c9cd04de058448687b5045108b6403846f0ff905864e68611096e0584237885b0b621ff20b0c26f139a0584114c7a907490586116826f02c205e40ea84b7139a0bc4179822910b61f1c1578dc50d4a0fb41988816845309bc3b3851b045a05840bc84b702b6273424e8471083e10ec34f85cb0f521bd43e1826d045108b6137816102f2056c4e688070ffa107c24e87670a3614c421d869f0b961f043fa822d0dd51bd642d84711051058613781c3139a058404983a5874a482c40b43a588e227920b0c26f139a0a0c83f87670a62146c76d81c30102007c013836100621a2441881610f8e03d437a80b70749058623887c30dde0204178801f00620bcc07580f51a0a348469183a502c20dfc37380b917f120c6408847110611a2604981c2874b0bc4179827101d634846918c7b074a1a22137c9cd05e20bcc4fb84b7142611cc23b847910b6215c40b8edb07d61f1c418826f0a4e0d241f28081108627bc37a4a138ed211c4237876507da1dda4fbc9cd0f2a11cc3ab49cd8966115c4e684cd139127be07583a4939b44a422b89cc93d721ec43f85ad100d273625987a9139a1e423d4c2f105e6024c1a443b987721ea24dfc9bf0ef5133617b82f10066007c266852f08a12796237882493c311dc3b949dd86d60d643ed875d0a5e130a283c2510a0e1d724abc95710d127363d084750f2d27263d0879708ee1d5a4dfc75f0b621dda4abc8650b621ffa488c7f1104a16c441448ed90ee21bc2d7880291cf21cc43785b11005222643b85ad10e520b609a8d568fe716ec3af47cd866e37fa3c2c78d05421e123bcc54f04ca09a42a687cc8c230bcc3088779105a1fcc44480bb017e33746698aab16b5222617986110ef220b43f98c5f18aa2fc405e8aab168920b690780bf18be0cac62a47f38c220bc417987f3017e0d244738889038620b40d9876491cf13dc410482d9b6620b46d4488983ae1e423f9c77905e6317c8ad8c548ef31de44448f970fe60da401888e71a7e049c09648e78fe6239c3528b211646007c0188fd71c6e215409a8ae91af5239e3f9813f1c6d226e1b48031024d22263bc82f31c420e1487c8610905b2aac5c947798ef21fce308804505e61fcc05085db0cf243d41c08e2c8fe7472c30847798c220bcc7108cdd017a47845e3461185e238243088c490ef2331c05e8bb105e20bcc8218dfe8ef30bc4704861118920bcc6ff81e91e221ae2308c61105e238241798dff017602fc6638bb10666217468b8e168c230bcc1788dff1c1236743088c49017602fc6638bb10666325a308c2f11b3a0bcc6ff8e0915c241a45d885d9017a39ac3648cc6839f073c30840ef825e03ba34bcefb1e8d1a3e3688ee481df012407746858a6a112a341c71d0fba0aac4054633836e0cec81c459f82e6060c01a44a998222ff40988c56882b239c15082af11d90e7645f922d11850c6602d823503aa484a0c4c03f13c9060610f80d72241040e081832900b6014400f80370032111c25484bb097a12bc21586850302153c1a4831906e6159c1f891210802062418086630cba178c33d839d082a04b42cf81351a6e350444d8b688b3f33ec5ae889b19fd10560c48103065210ac01b80570602197433d8051095e12f425d84a9088e1a140c08349003e006418c837307e2016c2bb86831eae0edc1d18bfc873b040c1948037095212ec25e84af210e1a3c341418980ae014421584af097a12ec254844702061a140c08349003e006418c856706e6153c890840107e20c44194805b006e15dc1ce81891db2349476c86971e260e047054189888e015c02d810300a20d2418880190952007c25d842b095e12f4342818106320dcc2a78567224210041ce83e703122a345fc439d842a43fc5b94215825a18cc69241818206016c0288057006e005c00d844708560d241f383e1064e0df41b183930762060410a87290b124484416812d157604d455342158206111c1f383e100360ec4194805b00ae00dc215812b0ad6448441682150602196432e867b073a2c7c58b8e8d1625085657e813b1559060608183ed030212bc48741038b3e1054081805b00a2015c01b84470aee10ac10a87790d2e0cec4ab8bbe8ef32cec19d8c3e882b040c02b8037088e15dc20a8779187e315c62c83b707e63d5a3bcc05b00ae2ff22cfc10300b6111c6918d370b3e34e220ac10300b600dc2238577082a1a5e7008d231222380a20ac1030ef206240288181006e12a425e84af08560c043f986610cb21ad43328415137e222422b89c90d2e22741be8bbf214638624e4c457020638c471b90591c69222647f83e9111227724dfc05b1a6d1056215855b082922765be86e309c91056081805b00a2) (ReplayFast.packedGroup 6 0x1ff429883eb0ece1fc423f875e8287057c089880f0e5e058408987430fba158438e86830516190c37582d30426057c089880f0c22239c0a1854282c3044c403415f822618440af81610b56201a0b0c1131015057e08980fb07d2200c3fa819707da1ff417d87f0822703ec30881130b3216b4344888907da0fa40cb8829107e0bec42d41138226057c43d861102c224440cd8481137d066e43d861112220bdc17985bb08ea255a0b0c11302be21ec30888e711061db44ab84770f5226fa0afc11302be065c439415f822603ec42d83ed10520bec1f4883e82270674089815f01f60fa40cd816107da084416e84e10b5105860cd80fb02c2172a0cdc61105ee0bd417991290a5e3b740cb8889106e1dcc37e886107c63adc29282750a8e066c42387e70202084c16682a51d9618c431c8edb0f9d0846417885f05f621020cbc19705d10676089819d04210ba689484cc8423057c3d983e9106e0844429912904021dca108c0fb05f6172a0cec11302be03ec019801f004e00c41f6870f0e3e065c39382fb07d21c820cbc4b30775057e30885b10e61050e0a184db09c2255c0ce83b88287065c30882f705e611b44ab819d03360ee44df82dd10e1044e089801f0062050c76d80f28287050c06d82b10c2216c417b82f50d120f1c1ed8eb70e02212c3f58277020204342fb85cd151e1d3a0a1c01f006203d2089c6110b6203ec17582f30286044c47386891136057c41d84090a4a1db455b8d2d1572255c1968459122234dc1f0837f07fa212c829855f0cd9057e30885b102be0f6c3e9884b0e020404108416190a60bec41b411382863b6c1f480fb05e60fb4089832d066e34aa089c2b10f86204413682e907c61bbc31a88131d76044a0a1c1431db618442d8815f1076039c0b0415f85e20bd429f83ca828718440a183e9022d050e2d887d301ca058208bc6e50f8a039437840fb8c220bc40af841101f6050c08b857906d644ec1b488830afa34941f487c686d3057c308836b0c160bc489d84110af2045c1b480310b5a1f5c156870501ca344c1638287024e1f2a1b5c0fb0a5a15e4208815f06d60d6417883610b2e163443c821501761fcc6938d23229a31ea2bcc1170ef5050e07d8edb003e00c4079857902861f0440580fb0822057c30882f705e20bd44b182c71d6e14c43fa84090e6915e607d85078a5a141c11441438286045c00f803101e6057c178913b0c2215f420882b105e234943ff8ef68287104408b801f006203cc17887050fae03941568d130e5e0b1a08bcedb01f7057c30880fb09ee239a07dc41101f6050c08b858f0af219143f082190a7208a22bcc6110e12239a08bc03108220da407d812b02be1844178878d10161a0c89d85790afa045c3a1478d900e163c40b82290a6a1ff423e846f0de91916418877a8b1f163c305c7091005163e30886890b1e20c43bd87e08b1f1844344841101f6050e0a187bb05e20bd43ca85370ef60f2a0a1c15f0b2d03ee0af8611003e00c439781430d1215ac2c78f7901f61f843cb41438c221cbc0af8807101e16ac4058597057e1e3208bc7dd022e0a2c322860b02851a2634485b10b5e220a418c15f0c22165c16088310b5e1e32419c48d20b920c610c853904520b043d2481780fe200a3f0c61105e20bd42d787650822057c2cb87e10f8e1ffe208815f06d200c43f9872f02551fce1ac82f1042a44fc05f80bb0fe638340988d6c8fe70bc417987f31bee36545688cbe8fe70bc417981311aca322c5bb8d6707161b3c35947e182be165c208835905e20bcc6908d270fc2085489f80bb1a0a2b4463d47e182be165c1b4803102560a3415f906d0f491f2e17882f31a42085405d902b18f51d2e3a581170fcd1f1e42080ed0fb1163e29c856b057a163a3ddc2c10f411e5641d801f00621f4c07d80ed0f291e5e41d815f0b2e104400f80310b1a14e43e980fb01da1e5415f87a08f2b0bc41b4803102561fac67b81170e9d1cd60768d2487770bdc17883ba8e13057c27b44118e121cc42088edb0e2d1046384873102be0dac1ac82f1003e0bd41b0803104421b8407987950e6a165c29683cb0b1a1c8443c80eb1a4e349467b83f908221a468b486908f2b088438487310e3a057c30882f705e20bd42bb85ad12c61cdc163913b1d6e15f42988d2501d61c82384c71d02be18442d885af0e6a1cdc2cb8eb9053e14dc29c87090e421c5c13c86e081ff03fc3f0477f8f421d5c23e87948ef7007c01880f28edb0bdc179876c8ed3256c4294215842a448a3b2c53707951a7e35282891acd1a2643f85ad10f510ee0f588a6883f07a465f41618e0216c4375415f85ee0bcc0b0841f02be10ec25b87a10d3e1a2423e847b103616ec3b24689883e10ec25784b700fe058417b8033003e0bcc34f847d0ed215342b28f4d100a064c344876d89b61192344c6890ed91da630887690b5e1bd23b4c2f705e621ac2dd877e8deb0bdc17987f30ffd1a7e257861105ee0bcc427846509b6217c2d787fc8877057c20f81610c220bdc179843b0d3e119426d86f50ed211f442d85ab10bd1da64f586108df311fc24088568deb0bcc17b8161083e057c34f84650966136c27686108d3f255c308443b82be107c0b0861112ae0bdc179843b08c911e617b82f3109e16ec3b4443b85ee0bcc2dd84db0eee1dec2d5877e82bf))) (q (q (ReplayFast.packedGroup 6 0x2a845ab81b9149e423410682070116121c22e82cf05c6040417547079a2e02ec35c867906fe0bbc6618707235e1bf2383c37f0ac10ace384852105661c8480783771f1210ac05d86b90cf61b4433c86c31cf21c1a390c7210d7219e436180b9198617c473c42b38a421c241bc87231bc20de40e18f890856214402a80bb0e8e12cc25e86b90cf219fc33d86130c5e1b441598c99169206e445c820d0e4f0ac44b342b3995e06cc5a588b902ca0acc4b34723817e1c8605d871f9936413c5a6471d836e25e238cc44f21991c5e5cf913d19251c2605f870906fe456c5558a7516ae2b1c87a470fa382406a384d15b0176345c555903316911c1e5ab815f19490cae195833317511c162c191f11dd91c0664d86fd991644e465546f983aa43b237ac54d019e479c4338eb702d20e9c79c46f194ea3832377c48f207d1b063608e8e8dd746b461246e983ee139a372cca514ea3662248c4910c7d1b8600d902e84632b74118826a8d8341341d142bb844a160415d43fd89120ff2123c2470145167e0ea8a050995007e00f859e8d2b007c4d34107803e041a0b5c01f02d51a2600f86948d07007c3a6466d803e377a2b3c01f0acd191600f901c89b3007c26c4643803e395a1b9c01f06e518e600f8e4c806b007c01a4635827e0462318c677223518461a38ef8859b007c2658567059905060359146823318743618eb302323d7c7ff908f080e079c0a0460b809e48522e5c6790b7f176c30e88348b1f07ac2478fa488ef1ae433f86730cf21904195858105ca0b4c2db847d08ee0c0400080a88a6b176c29a4587855e22fa2bcc1e9001d158619882d08abf06b40b2454f8afe45fc253444d889a04863f683a0801f0a241fd81451ea6179c301861d001e04822a1c0470366462229fc3b700920cdc84545358cf21ae2297c33710b914ae33c86770c3a39ac7f245258dba19da290c37f21be1b2228fc431236a43d2008c48f03d63c2c1fc8011238d003e00781ca8a0f15cc14d44cd886639e21aac01106a911e6198866688e3012c65c446d8d5e28aa229c679081b18748a943fd8aee2b021dcc54f23f1021e01e86790cee19ec32086d106020bfc044815d010d04be097840c874b0ddc8248aa286c300f431943599caa0f9c55140f9891a0dfc19982ef1d9a03e217dc2e504190bde82690e085eb04fc78642f38b06128c41191be85e3141420242d387460b943f742d1873e19e4361893a859b063c0c681550a7e146214cc01f019e017401a428b891e07ac42c8f1e8347068c371427d828a0e3c09a8d8884db026c2018e5e847f447c1a590a4845b0ecc88b41a984fe05fc11f41a5803e06940d480348357007c7778dcb0b4d058613b82d11da9057e1998e8081530dfc05486b8828714bc1e19116822f42ac37188fe822706cc5c840fb80e206aa00fc01f01f5043e51b84a6803f007c08940a9a08e0c5a019ce8d0ced00c60d084e8805b03ac1b5402780d6152200fc61102860fb400f802d02be23b200fc143005a007c1f686110f4a16bc3d0401f804e050c00f8539005a00cc30883ed11da00c422987a9031d00c629c83fd0459009e0a18027006215ac1f387210e2e1c74370852b059a09b413e80eb0c6a3aec0548081021e0f8439140a985e20bcc1a4403182860f9c08b80270ad6157401683ed0c220a6401880a9100e1f043ee86eb0a3e0a9c145858704f902a6169889f015216bc3ec82790e0d02a63e987eb0a561ba42c3828a80631d3c3a185af0ea5009e44d8143003e00c401380a900fe03cc1f38161022e1d2c552416180fe1cb2054c14305e20bcc1a4802d074a184447682f7004e226c1ac801f006203cc0b084b701520b0c39441618062007c0a180f3012600b41d2861111da0bdc0138f79022e057c161877d02c10a66420883b0b5e1fd20b0c033003e064417d81611a05009e308802d04360e9447682f71136050c1ac801f02be02a401382d9053213dc7a6858b05ea1dec08b8aa7149a04d455d402784360e940138361016e0a7406082650126215429a877e874b152c296885485f71e143c342d3859a1c5c15187bc859b0ab41508718845306fc56f402d82861ea4283802d0eda27240afc4b709ed00b60a187a90a0e00b41148768805b007c016802700620bcc12e807f144e0b320a1c14305e628740af801f004e025414187db02bf0bec30888ed05a60bec0af853508a50bde39b87310b5e1c72169c14305ee0bcc37c83a505a611e42dd847b0eed0bee17d814307720bec43743b985ee0bcc24084750ee616ec43042fb80fe050c08983b904520bec240846c845314d4114446d8eda0b4a0a1c821028620a427b84b70f210bee41d882505f6215a116c807045a1ff423e86f488a70bdc4af44118a7214621fec2f705e212bc22943e594ea30fa1ddc0f50e510bd6178801f05ea00c407983ca877314dc114436b8a420ba21b4ca751c090bae73b821284cf095c13342e984e61b0478342d3874a11e440d847b10c9044e08981431015057e0a1815f11050b36238886084fb09c431c427586f24632109c27d22e508461c98d70833b0e4c4a941438aee050a06ec61501b9037e02080de80eb01dc03a419b86fe3c5a0cbc1330b7d058691987568287050c76d811302861f0440181970ffa03ec37581610fea0bec3f883e50ff210dc73e4161832e) (ReplayFast.packedGroup 6 0x51e0df80f924ba051c040831106920ccc0a080f906fe496c0dc86b91556293c00186790cfe19dc52f84570c061714332908d079a10741e7842b2242121c1df86f0879f297c1098f05079d10763018413181a44f461681d5046a1624165441388063ce21e7c05b1e2a0fbc6068edb227a26dc0ea8c2c828f2aac5fc411d83fa050407c8375088e3e2408e925d17b504760a08f9507860ef41ba84471f120ccc0a3849301f20dfc0b583f124ba292c5268a4724b606e435c8a4f000619e433f86770cf6115c22e86030c5e19943688213041a42340458519020215a4201816109962fcc08e81d50e5109ee5f480bd167907f607c827b03fa1da40a080f9017a2f8c19886b90cf219047cc8bdb079e0fde11a90b701ee00bc1d990251ee10f3e07c8be108ee2fc20fec27b0622050407c81fd167a2cdc50a86b90cf219047cc8b2f079e2cd40ea8235216e00bc068922705963dc42b59120879f03e423b8b4484f7051c0a080f906ea3be42238f9506520d1c1d983bd078a0f0c59e8b2d142a2cbc35c816b0cf219fc346861d0c5e09ec0548457042614642018b3f16620c560988ae484f70dd40b583f11df20d1c1cb80991f2a28541d984470926002c0308e4f03c609ec26384cb09ba159c1098f8084f7075410481cb166a0a8c1528412828f03e413d86b90cee39ac0a386c917dd051e07c827b18ca03e413d814714ea311c0a0805f028e03e413d8c6f06620dfc177874724ba30141e28f152376306213dc14704f60c5407c847917d90c5605e906101f211e45a0414781f2051c18a915b17dd0c560a39061062a0cc407c837f08b630ec5f18acd1be50c560a080f91df2111c3af832918762cb210bc01b21f5084e24a91a6828f051c830814101f22aac92e8c471f4630120fec3291df207f20a3c147017a03e459f4147817a0cc407c87571685050607c8141062a051c35c86791846309c1bf82ef0dd5051e18a80f90282308c07c83150282309407c83150282051c1fb81b91665051e0a0831501f230ac19890e10cf61b4433b866f0cca19fc2e283f314a229541bf83f71666085c851908d1d46022c60e845d079e00dc01d837517ea0f147c4842b090e155478a8213181217dc76581470b3a10720d2c1a5144d0fde0a0831501f202f48ad8bde862f223c04988a48283413c0a0430f87ee12420a0c0f9087a030421e80f9062a2cfc21e80f9062a1bdc59b8141072e1cb424981c30662438433b866506ea02641bf8b450efa0c5c22b830f09fa1dfe3c181ab09c913f60d9867f0b8a0cc421584870e5a18bc25984af041a081c16984fd12650c3e19890e1087a03e418a86f7166e050439681b306ea1dfc00b830b07ce0c3a3bfc3970cfe18bc79f82068efb06cc19890e10ef719fc31780610eed050618a80f9087a0cc40a090e10cf20fcc7818b42887b456c0a0872d062a0cc407c877b087a02f45f5443da1c219e43098053068e2b8c1d98ae5017a1d7c21e842b00a60d1c57183751bc212740df8a4517b63e0486d813117c22f74148c291080604a23bdc31501f21bdc3b647779f7e081a3b9c45b06051db605e8be282830c540a080f9167905063b681b302811dbe21589088edb0c5407c8769817a2fa23afc37519e91cb618a80f90e5a2d0418a80f9017a456c5f64315a0860c543b4875f06620dfc3b686e70dbe00dc020813516be1e8c124476d8ebe0cc41bf86b90dce1b7c33c8677000a000402081350c3a39ac05e87fb18ee379c64343158ebe1da45c5875f06620dfc1a386b90dce19dc00080410cca342c18a83c5079a0fbc76d80f68ed31ae433b8e6b0cf218743af833106fe472c3738b85000a000405e87fb19351d7e198804323911d5e59e90e107e64242056ce6b01591d4e53a8bec8e9f427c8cc46318f5e18c23a3c0bd16851cde5f58497817a2cfa210d11f1a1908b61d08679092e1084215822c8de3154c1f744cd82762daa089c1b902250ace42685ec82bf1bc467040f9817e0cc439b80f9056602ec42e8c81017e49745a940f9817e456c07c815f056602ec68b874681f313341bf874f0176217407c8e7524ba2d323a7c4cd0edd03e61598b4701f231ea266c0bf099a1cde0af82b30176345c8ad8746899b02fc0af83d305660dfc19880bb099a1cdc3a782d116951d3e198885c899b0cc41bf885d09991d361f98ebf2235059630b81648e3f0fcc29944cd85a231e20afc15f22b602fc05d84cd06fe404438f44cd817e13323a5cc9b1f3231da266c0bb19362aac5a4415f817e13340af805922b60acc05d8747248a413c5a38b4b0d7206cc023822524351d1e5ab925d190513368ad82b3017602fc63b925d1691057e8ad86b90cf61b4433c86c3056602ec05f815f24ba13345a44499893210a23a1c4b311711cde01d8dcc8e6b00ec364868f8d1e17a2398cd2524ba2ea2383c3f90c063d7c383472d8d7210cc49641c98392081a391c0471fed1c8605e8c828e0f44f45cf415f98ee057c5a345258a4a43820a0c37f0281148632c8f9885670cc405d8707056614843908ce106ee1ae433c86c31f651c861bb8de11efe32841bb8f8916a610ac0348a410e13174430984268e0f0acc290870905d702ec65f42b385661c24290870701760ddc6f08f7f06ee44fc7c4842b0d7219ec36886770cca19fc2e2862f01b60dfc4048b9f153a)) (q (ReplayFast.packedGroup 6 0x18443af842b017a12467e88c9e88fb127400e847708fa124224ccba71f9e2e22248c0031f5a038223ec477093a0074001847d09221a947d68bbf174e2f1c3498bc08923000c7d68bbf174e158c7de90b316cd11f61888349000610ac259884913263eb45df8ba70da610247de4477893a00740018477017a335465e8cdd0ac6011463f80a11f7a17842ee83b30c9619746f883f7191a1a9409a847985120ada23bc0bd197a3f3c64f4435800636cc172843488a345d42284159880a05641d7803488c307a4491445d81522bac7ca4451a26610142828450888301c408b40d181a2033c202442f8156030421780030c22308421ec1b300d628a2217c00318ae10bc3528003086a0b9462f443580d60e2c159c2b30d7910be0018c3f0622285c7fe8bfd00d60e2c8198c2107ee460432c43c99cfe13a200ec01d0792000c66c442d86663bba1e4c42f003a0f22178c56705e216421e4c003079210d47bf8c9f06f23fec2168b50886b000c65e832d1a2e40cc64f43c9800631fc05f8b5100d200ec0dc83c91dca01642ea862f248a1a9417d8cdc885f00740018be6818b026c7fa8372803b0074062440f85ca3ab2062c0030176316a00ec0c501760072158c94912aa0ac4459401d803a000c61080030622103c61f83751fb22cec216cf8900d20cd4747842b0e11103e50b9032803b02ec00e407582aa016c04c807523ba0644078870e86630e5c04c8567100a1644281852d07ea1dd42dd906d09c900767d1801d06610fd60c884250f250cc600186a5187e317c17280bd167606e401f820d0ba63b9200ec0bd046a0c440018c3f142e2cec03483311e4a10ac1d9801c818b02ec0624223837206cc5c442138ace16420f2c159006a038e1d780d881c32e9c8198b88819345c421340c589260e5c04c800317fa315c2178fc707e2084c61080bd167632bc2ea862f0ba2184c3468069008e06cc0018a6914ca0bbc0a884270e46058c2168435018a032411180e101c6081c0f28c5f0d3615ec2074213885e000c5338a6b17fa084c0ea86a50c222cec01d81b91dca175431782fb18bd084e04c8493072e3f1c7ca83a700be111c1ba821309960b342b382670eea0fd47c0442f80062ff461f80490622285c62b8f990cc6175c77280bd1675104e133877507eb05542148461164a064a1e4ccd5197a0cac63f433384c21b8c3c14331807e3a14772432b876e3c92109c6110172316a054c49303aa2dea001c00320860cc435c86cb0151065679c841306b60ffc1d38f431f1102a629a80a88233092409a89ec815302a4001843d207a04620a0c13504910466001837f05de10bc86140a98232000c05480a302822e7c09f8bca828305040018119032a02a4051903d1f462d8409f8b68815306fc0ca81190006050421e80a9147a40f45b68bcb026a092479c816906b611047c440a9837e065408c80030282111c1ba81d5014240f4000832b1f1206541ba81411f2a111c08c800306fe28845308b6f092605ac26585691f0202a422b82128657286c5ab830f168d066e1cb8e7302d5065608c800306fe06540cd8ba9065646a20cdc1950006066c1fa8119027e410c5ca419b8232000c0a0819b07920ccc09d813508ba410c23b445da0862d8a1e4d04317510cce08c800306fe0c4486486de83370f2408c80030282066c0ca845d066638345d4832b03aa00e47dd8e7a86670464001814106fe04d423b8333235111de89c8b7688bb04643988003208611720cdc1190006066c23b84790d762ea223cc141046a0464001837f062244e407b83b30d762ddc1fc90c9128111de0cd81190e62000c35d845d8232000c5b185351e8d066e0cd800288b308d485b411982320fd400181e701b60dfc17786b9085f001433c43cf868e0f147e1841d0e2205fc370411980060fd408c83cf03cd0466001837f085e116435c40058bb60284002861d0d863acc84782ab0231116600181e70cf2176c050800506fe0bbc05e8635190110f60518002885f010419886e6879f0dfc4d543c99fc2000a1dfc3bd0611079e8ad81e7077e000c1e483f5173e04fc1e743f5a0be000a1e4c1e7077e000c0a0833107920fd40fe8720883b0f1407b43f582760f3e05e8ce087931b5400143c18882055424c416995d22bb40b443bf8c220502187cf9507920f047e58375088e167a167c4f51f1909ee05e8caa83cf456c001814106fe0cc40ca80bd197e1ae433c85db1e8e31ec36f813f026a1bf20cad1cb0005051e4a5847d13ad047677c83e71f2903e601d868e8007456c0a080f906fe0bbc001849d023a0ccc0ca83bf14ea310452e86b924ba06e452786790cfe19dc33d8bf908ba18bc33286d1211a022c08081472272123481f8c0c832b047404080030622050407c805f032a1ae492e925b0cf22ffc002861d078a07f478a8c331422304a0cac33306fe1acc33b8665211a19ec368867f0c5e293c2a38679028203e4177925d0372116422e808b0202051c0fe8a47040e083440491b9061e079c13b842f07ea06520fec3c52361051e07c837f040e08341678277021a17dc765856114ad047607c827b000603e4177848d0e9e1cda001c14101f20dfc177811d18c62fb43a986b9017a311433c8b4100be497492d8c0300060f1478a8c1723621c1a08ec1bf03fa03e408e8147155631021dfcaab17c5) (ReplayFast.packedGroup 6 0x2f9c6108c5718be31645fe843703660e3c1f983b71e82198432c865f0b8a19bc74a8483083216ac205414f8922104c6c98cbd14a630fa070c5ed068a067424884130d4a14d415d80e11b5636cc3498dac81c310dc0708de50382053c13f83b301ed038621b80e08c8f33542ad8c7e81c341a42f0862f0c2e436c07042bb97ce308462b8c5f18b206cc15d8bfd033e304417d81370dba189a114c49d04a22c443638229038210dc6f292288a6b1a946c98c3f036641a406e8e088a2f10dc4ef4491893a06fc2f6839300e6104c32384910a6a0d14798819d063e19941188517066e158c325466599363304326d1a520d1158609d85608c973f3c63b45358c8e124424e81bf0bda0e4c0398413068a3cc40ce831f0c9608c66f281c104a60f6c11844918c8e104c29a864d0cca145c2488045014a1a3e2ed8679023d199620986470a6a19346458c9b195648dc2f0862f03660bec663464d8bfa19346e48d691c1604cc31a464da002010c6c38d4b1b2e04fc31a45358c8e17b432685fd033e14d428bc517194114d619b856318ee14d463c464d8c8e17b4209819f0c9632fc6558cc118f6331c1f9858117ed192e6f490008c8f17b41c9807308260d148988f3108ae0f3432586530c9a191c5ef464da026308c604864d1849194e5f18c41181a310c326c3f9028a07ba325c19f0c96191c6118bf5066e2c9a323c04b066e191a325cbe3183a0e140d9859f8b3e0e82323c43703661a8231ac3850dba43722f6c00f082617b46cf8c4b1c3237d47e781b3086e43a42ad814f0bc234ac30b883c8bdb003c20985ed0c6a011428b8c9d1b4248bc1c285632116431c68383b30cf2013c78a85db2112353231accbb20e636422f6cbe5187a404c60f441388260dd48ae83430bd301cc2eac3db1e6115ee1f98ec92235104e007857b1b3e104c625457b801e15ec6d08ccb14a631322bdc00f00a60dd440c85d5068e378457183b31aa215ea2eac00f17ca313c60f85d38366170688d859f8cfe167631785c68af7341c68f8da28ac30fcc2e045558cf21a348fb42b7826e0adc8f186468a8f0fcc09e89408a6b04fc82a44fd866a2cea24cca17187d124609f81351911035603780d5006911f62c084799d7e0e6a23bc1370ca510d60ea9190885f13042b38804881f16bc48b42bb827a0b942c0906b0c9a0aea1fbc04300823422182c1371821046674590da81f300f404240e19a1234fc0d982fa81bb3a9417d40a9819e3f22042c1b10d7a173c2f480dd0109007601e871c802b3b6c1f7400f8152000c007801d002a3dfc6d58cb5017e2efa064c059248902a600a842f001e0074035838b00061af42f486d11dea2efc308843d1b55003e06480a9003a0dd400a806b000603844288de1249e0f1435282230652408c00786c90bda17a431786d105f63a3c5e3400f9a9e07a40078dac81c303240548015017e10f4035838b00062e2468480f90d79032600a842f015200741ba8fad00d60e2c00186bd1f2e179c09d85db20d234246f08b888153345c00a801d01561844060401d802a0074217800301523ec470040a9802a007421780a91f62000c21e8d928153005400e842f000602a4352813f1f2d02a600a801d085e000c7d88f97027604d469191391acd007668b801500060c4405f90c9003a1a940018435192e038200ec00304460c44864834903860764494401581520ca40648ef9002a127400e8003066a0c141fb8bbe819302a418890c900060cb406440a9815204641828015093a007400183f71f5a2efa1fbc0031f5a2e2483485e10c2e2e24021822303860dd480f842b1f122d9c09d88b8860b005424e801d00060c4402983470ebe2b8c21583bd09220dd4249839702d648e485f889d0ade3fd420241198152127400e80031f5a11dc24c40a9802a127400e8493000604641ba8fa30c22111c05484c30d4a15dc1828d37177e04e4773430580061a947ca83b306ea04fc7d680a316a2177c0b58e951f6d046624e801d0006046466a8fad017a2efa08cc49d003a000c08c8cbd0006158c63f805b008a02847de85e10bba0ecc325865d1e2a0fdc64686a5026a0a2415b8cdc8233127400e8015013a000c18880bd06923eb45d38bc70ac63ef48748b67076617844c7805b1e2a192c0ea8b790d4a046423c4015802a127400e8003066a0cb42078305197a327c5a884138366419c3af4305866a0ca4249800301320e5c2098fc71faa0fc405e8223177e000c5b38f470bc2185c5c48043203e10ac1824413862202f4864440f802a0ca400183111df24324064c0bd1979005624e801d000611f427e840f002a3eb45a8401580060dd40b583f1072e088c17780c909663e2400a830580063eb45c48b670f72078c18283b321490c164848017016d03260018223038624a4001822303860dd40648f8900060bbc18280159b562efc69b8043195e054403485d1002a176c3098f6f1e6d0c160018fad16ce04ec45740c9800610ac2578305126624ac2098dab01922efa209c409115d103e24e801d00063e8c2078cd516a21a5c63f440f9f2a0ecc1ba807f000605ac1f88413059a07543528535177e38dc0dc840f1de914d600186a5027e3eb40518bc70bbe16048ff44139f5a28d2166c375072e026422384930996159c7ca83bd00be3e0420982cc89fb11f424e801d0006))))) (q (q (q (q (ReplayFast.packedGroup 6 0x384214816117162d245af8385248a016429f8b8482c310a403e8149029621440709245006e01640b09141194213cc6ca41618aaa058432e867b023d155619e8a6f0e9512462c584ca854715cc14b414b81c2052c03e842916922e2c5c68b83223619dc735867f0c5e19e430e838103d21af4104800b03960a8c152874c85773fd47be41619a0a326c01d8a6e829710a403e833d074619fc33b862f1cd629cc64c8815195101f6070814900fa052c0648161223619fc31780bb036641c42e38b4c82c31eac5d5415d8176332a0a5c14900fa03240a5803d0292038400790c9017617cc49c815d1975052e0a4807d019205240a581b3017617b401e83391fe641c466f414b829201f404b8379186200f405d8939036e29bc01e81d910a2330463d84911e7a002c33c867b0c261b44769814b0aee466c215816682970cf4660816101ce0ed203ec42900fa052c00780e1169e174c5db414b885201f40a480e1001e0aec0a543b58aaa438215dc2bb201a332a15dc3b505761cf22f9ca6f19990aee0e183b506f217cc25e84b303620aec39387428be700f47c48aa31caa0ecc19485f321c22b9433d81b7027a1b4485d8c7c8be7325c66643b5a192325c8198cba829732b40a58b9c810f032c04342bb867a1fda0f2c94711720a8c4a5407d80fa052407082bb03ca025c1bc8c31093a06fc899839306820c7c7918f810ae6159c1d98e551eba070c24983b50366055c1bc84c912ce251c1558742876b2e6c5ce8b7516c204c42bd42bb893a06fc0a481e50be60aea0f2c1b301c201f421481e5076a0b94106862f0cfe0e8488d838516a90ed65d8907117a90c6e433916b052d07965a590131729056603c849f07c20c9a03ec149076a17cc03e415789661cf203ec0e102920de40ab8429076a01647ae8493012e30c41c981c302b201f418d83c882b30e4c0ac856f068213945be8f311fde041c0f2431b863606dc19e895082b30e4c0ac415782ae05241da85f38e7a12cc7be43b5885224e40db83b48bdb0cf465f852380c61b021dac33d201a331c1698caa82af052424e81bf057603841da81570bda14f429d85228bdb052404b837918620e4c24990bf093a06fc0ab82b508461dfa0abc149093a06fc15d83b50726124c85f809706f230c40708ac10852055c15a85370a72148e81a81c3127206dc19e8959128a03b468982d31a5110a605d8148876b124c0a4809706f230c420183b5098e3b7c2f941578726117c214815707910ed60a4809706f230c407083b5097a148c29c81c32469148e2018590876b052424980e115823bfc0d988b882c332fc660833d0cfa41aa0a4c0e1018205240b08c2101c22e240078f4f1b3d05860a4800f02c238640a4816101c203040078c4b176600f405085dd0cba3cac6fa837502d6003c5d9803d0142177432e8f2b1bea0dd436885e10c2e06dc0a886fb02c610ac7c48d2b22f60ecc07583070652022a185c2b51861058607080c102c205242918c3f01c2088c0e1830b076a22e47ae84a8876b299c1da452381c217b21dac2bb061701e41da42bb86820dd41c98493217e026c0628fc709860c2c18380170a6e0c8c22f82b482c3052407081611676082e19d903282c30524070822305750526070800f029205845c58b871666148c5c28b8d0702447c105452381c205240b08b3308262e32105cf5d16bd05860a481610c96308a0b0c0e10182003c0a4864b183e038419e81c3037205842918c1c82c30524325800f183e0cf434b83f30372438433d86d1011619fc31786790c8203840e180790726294452a803f1f32022403280670d363ca40f184dd04160c9c0b083cd03dd1a6e5288a551236058410646978292192c61240ad870a00e419c85632206374433b80ad1fe5192e3258149001e368c32fc33d070246a232cc1c30e91192e07091d7018117b63dc853583c629220a4c0e1029203020e4c375098505260e481491e921ee20e4c0e103922cf429a8be90296318229ac0e103922cf40db833d0292070c3d5852318810c061e684188393072419e853521c219fc3178149060206dc03c87768b333e2c79445358602052407081c903861eac62181b7067a148e1a0847d80f20e4c24f895109ba02da0e4c0e1167e05241808079072603841c081c30366404459b81c9076b0d04889849f2102393a0e4d11b0cfe18bc33c861d0ee2427c05b81c903c605440e5430181c2030217bc13d243106d61fc813708f906be09b86dc829306bc0708149036a0cf40db87b9233a3c020dac00f20d2176c33c911b176d06be0078149189e03840078b39036212443bd8f3c829303840078149001e03840d781b50c0e33320dacd8b20d106be8398b4e82bb0bdc7fc414b80c612420a4cbe5201a2ce2065c1451ba9021e19c82ed007a018c8708dd50cf219ec043814902961904368910d060242ec1da81b5035e0574065449194820cf417b4413870243e2070c0bd01c108c62cc8230823304647a0440b868a3cc215bc345226108c60f19028809b013492240e1817e03820a7c14f197508a63528cbd0d3e38247008d6703d20ada0e0c38518ed05660ac8405075621f20a7cdc51aca15e46fc40e18bda01cc1a28f31079a0e4c8988457063e0674248800f01c2053c11482310382477c6d58dad095a342215dc04520d2178430b85228383) (ReplayFast.packedGroup 6 0x1f440f242b987461a9211ec0c1003e02641c98493114201f455790bf1586195c178821f825204942008569043e104410b402d820a00d200fc0fd005a1f4415c8393003e118411e80932262136c276832a8b0f23e447b85ab11e90cae242811901a72324467847b118900b6069801f00fa0ae403f839300e613e4195809322623cc426e84db07ae16f416f829b0a021d9c01642af890a0abc31c839c855f0abc399402d81fa3cc41ed81050e5201f401684170c7213b2016c15b090a00b415786390b0e230a157c715055e1c6a069c01f00fa0ae41c9832b012644c426e84db01a507fe0ff89c7136a0aac4de46358d4a2e742e4c20d07020482069c05101a6466c910819281a7026c03f839300e613e425c86391862048c069855585be16f2195c07300fa014484242b980fa131400f807300a20ae400f807d098a0144039849309861dac1ad835f01fa0f84195846180fa007c20ac05120ed0f861c9807309f2124c8938127042e16f42308128865718e404981051e610c1647988b904022362174c86722d60a5215cc1792109007e0608109003d038e071816a8457234446088cf0456230a084c079072602dc26e8158803f01f40608079013203f424984c3098a0d6c08487d1003e05e403c8393016e0ae4506886709c604a408283268573121408c81e4846703849008e088213124c261837506b6131403e80c100f2026407e8393093a02dc82581090c72476c1198295020a0cac193823b89c62832119c49309860dd41ad807d02b604a406b8867063628342808485079604640d3c02d11c2069c293888705d223d2016c8e5120a2464016888c834f0abc4704199920206644774109842e049c0778079041604240d3828507da39ba0ffc90111d20aa446f40ef837e09bc5198acf15661a940778b108297105446d88e5054a23720a4c6a5043623f207ec3050aaa01f4119823b0726052c25b84b5100a159c01580fd096a0e4c4028567005202642b5856500fa142403f823303fe0304898819d09ba0b7c0a4420b864e0f84191414b80fa0c1403f814b072601cc27c85551db608ec55782b90b920e4c03980db068a44c479884db07b618cc276820b110a231c45589e9119d18ce27684848be72e743528337195618d46ab45c980fa05e46f2414b818201f418285c900f20e4c05b8ac309ba07cc0a5870e8af707a4675857b19c9155603e805b0be6485c24987c9060a42dc01781930972228428386330aaa0e4c049913109ba136c16f46339bca17ca2aac07d0be6124c2f685548be70c14060839300f23ca426e9041064d0f1e1e380f689f3154427c45ed872617243bc45e588f6274a230c2930635052e03c814b093d0c1603e8461060a2b0c2ea8fa100e617940678edb1bca05e40498f31079a17b42e9897b07020e8433c86770c3a39ac4c783370ca617cc099813f1ad117ce65580b11aad17b647e891308f6242a2f2c07d08c2124c2ea807300b637940b78179006a0d7c26345d5860a118e56180c0860b01f42308393092642fc23183051bc9174e11486a4860b08cc10c807b060a16f2231c07d08c208cc10c80c102c30e4c24990bf00fa0584066826b1fd2118c274416181320582018c267006207122aac05b032206ec0de855514f209aa2aac0730609064602d81908a7f2834195c48504160caa0c8c6db0321118603e90b701ee008c1f385d488a3082c242442987ce0c82018ce5b0061082e214820b18cd10a609f81331b010cae20a88e311ba239411588da860b033408442bb98be38dc69f855b1c11096e12d8c57027a2ff212dc13f027234da114d20d060a315a10dc33d066e2e52105c1371835079645c91d91225073e02d8ac482c3016c379814984d601ec0844119a3e6301c09e8c66819303243698e151c1e34a41c0906281c30cf419b8bb0819331b46248b45007e442203ec07d001e03242148cc900fa038400780c91766018c6cf81b71c360e3c8a340c980fa052407081610232073c0648ba6839f038403e814910a22d9c5df8b89086e3d0433086170446262a08cc07d01c205845df8149012e0de461886a50386088c08c8b79026e1a942838ed71161046603e80e10446070c08c84290435046603e86a501c205842148b51177e2e245d38437044604645b3853f16f23b5c09b81e9039e262a08cc4370231058603e814902c221441058dab1a1210a464f924500c601640f2420b8292058403e8429248a01642aa814902c2491402c80170416076404b837918620e4c1948f310756114420285672335082e0a4816103b201f407082230386491400d80590852356c2aa83290676067465e81f708c103be19d80ee83cb0cac6c9416180fa05846d68429193e0e3c03180e10446451a0b0c149012e0de461881610a0e082c7be873d00fa1a940708223038612cc0f2420b82c210a403e820b0451058603e80e10446070c21481610437052403e86a50576086410d825b04ba46849288a93162a07dc030838f15fe24dc15089348577124c1c981490ef2025c1bc82bb1861058603e842902c21a940708223038614fc2e940af80c60e3c85d85e5015d174e01e85550676380465e8d2300c60e3c09e870d010915568198c97197914fe0a4809706f230c420180550e4a0a5c12980a882c300f466b86331c05052e1ee832680fb05240a5885100fa)) (q (ReplayFast.packedGroup 6 0x448410ec3ab074e0fba10cce21177a37fc0c48e2c8417298c57c8b0501922c220f7c0190926030404c8397066622740d584bf0032124c125889d0e5e003c03e84470692432421582c9138a061a0cdc2c512fa061a077c07d1a2e066c25984b100fa11142a58019088e432421f842b001e03040b582b501de141c0d08186833701f4249819b06f2075c264419b80323b7424981ef097e066c06041ef80fa3b6c00c8447219210ac00784930496227439781a103dd07ce3528c2f173a37140229031221107be162818683cb041c1ec41a19db625f20c3c6a5185e2e746e280c9808a442200fc7890eaa08043c04019803e01f40d081bd00a200640ea81870c9241d41c9807309f22abc0f2820b068a01ec79883db07aa032426e84db05be0a3c28c82370b1615020f2c01f00fa06840de801903aa3b6c3ed82ca834301f420a801e80f701cc27c834500f5061e03e801903aa0e4c00f807309f201441a28f31012a0f5c1ea91f502fe16f4545912081c706f411782848193124c85f84c50b161f8a018c393033a0c7c03d401f80fa00640ea80310926345c00f80e3098d007e03e801903aa00c408e8d17030e10ac00f81a10192489c22c857301a1007e03e8445003207540188d17003e061c5578393092607942c484af004242fc6188519075e030403c8ac30d1244aa0f2c07d003207540188d1701c641ba0e7cbab1e6e310a0d0c031092622840b58ec0830f01f400c81d5155e124c04d913f186217b42008403003e0ad48908490803f075410e825104ba007c0e28dda81df3b6c3ae82c504a615cc14e40e19a2e0302064c233019100c607083790062118c83640318726124c07084b5217e006425d85890b1603bc1bc835b00fa07545578b7d003e14641ea818704ce1dd4592907b06420f9c01883b0830f0d6c3288ed108520ec20b0cedb0ece0632070c0e106f2038a08cc77504ce071472d81a109dd0386249801900fa07541ad837906ea03bc262842b023208bc2c98393217e2df427582191db628340708d4505920aec16c826b224e08545c081891b05032606482151a8a33f460d855b1a01046600c811180fa075416540e1941a038203dc07b200609aa077c07d003208d40ea82cb003201f411a81d50976073a00cc0191a2e01f200cc0ef00e601f40288019022205fc8424111823203bc03e805100321114557816109620444394839300a2061c5578445096204442578073068a44c4798809509b604140b88035082e0aba0c3d12920ed058608c839301de01cc27c807d00a20064223842b001e124c1a28f31012a0f5c1ea817d02c216f489091290b4213ac16c896d090a283425d80210acd058624e81bf0d8e09bc9148b1082730e4c03984f900a202547988171020e16f208cc11901de01f400c817f1bc9046607780f707ce17a2088c39300e613e404d8f69022103be07180ee8193032415d40e18576038406440ef823201f400c84450726124c24e80c1013201e42ea801f01de0ba439481390fa20904344825701b20ebc34a822a8273175403e80190232030400f80ef0e52124c1c982e90132111c4b681e511fa04e425d82f10d2904e60608079072612141f68159047602da077c0990726124c85f8445155e0ad40948695224e049c43380ef003600bc09c87d1141a03f4466413983160a0c50680fd073a121208cc493072601f45578019088a42fc25f849d0856111c3db811105d212f40c3818502ea030404c807902d600d41d784050ade046406c82570eba14fa08cc0c109260e4c00c84bf02d601f40ba8099030e01e401a83af155e111485f849d0856111c3db8111080a15bc5be8ac3030a05f40b0870f07be0a12088c09b0615042612d86a481fb046424240ef863615c41498b7d1d79034e4e189b905522762018c01b0b71007e24e87df037e09bc5338a331566358458840198062007c25a8393096e01f400c80e300a203f40de85f5032600ac2b385910a362bac24988a107e201cc0498f31079a02043da81ad02b6034c077811905ca221c448896f20762472077c6a5090a2e741c081ef074219dc33784190c6a16bc4b9899701fe225a071c109018100c600c801f0062024c07180731e620f3403e805101fa06f42fa8393092606b4077872901363da41f083f10ad20c6c088811905ca270c15389b882231a945ce8381074219fc33b862f0cde081c118841881df01f402880fd037a17d40398fa101de416c32483e11d5e25b42f988fc81df01f479887b501fa03bc08281110c7103be3da807d09823cc41e683930926026c31c88a10ace048c1f88aeb043e1a945ce88f303de222c48988e104f2240a071c07301263cc41c9913100fa06f43418ac3214100c600f80190f6a03f41c9807d09261274060877504ce01e432b81390e52038c5bd80ef006209fc4b6848511e6244c2d7906d122d04e603e87750cae099c1c98493217e06b407e8f270252078c0f98569164a117409c8329047a087c08c82d304b5087e47988eb0542238209cc21f0572079412d8337067a2cdc09c8b62857308f44dd82ad139508f657882b8843f23f40f2823305ca23ca0f2c21b0d49038e04c84c101c618e200cc01f072601f40f284b7096a06344028567003200ac0c741e580fa10541c98493217e007c07e807d155e03045618657043e1ca411e84c1031a) (ReplayFast.packedGroup 6 0x7c08184af016a038443680d481c301f400c849d001e061c00f84af097603840ccc493072e05ac216889c822f098408b40b58fb63b7412a825320da02d20c3c1bf160505ce6178d59026a374a037c1bd00de19120a5c0511da20252078c7290295035608b82552159034e02881bd02e203542de40d181a21b4c6fa8df71a42206488f40d1989e312c5f28525181d01d66278be50af2303a00fc075017e01d405e801e806b38646fb80f11899007e01a801f00ea1d7c007801900fa075403b80d305ca066439780d10336136c0d0817302ee1c940c38ef10452285c6268c0f070206d20d0c14b02f222d20cdc9d911e60aac4e140d19db60fa41f680f703fe052c068833702110666007801900fa075403b80d305ca047c2c38177030e285c6258be5220a0e8a0c3c13f01e238620bbcc3d027e37da0b9c0d301a2042440c90f9189a04f45fd411f85ca154c0a481ad05f618b431786710cfe16dc2c08e19023e37da0a4cedb07da2a7a078c81921f103466fb8d21027a371201ac075017a00d2036cc4d17f604c46074035803e124c2658375098a01f403a8019001e01b439784db234e466c1b88051093a0344049808f01b23b6c0b7803503060b241f78129045603c439440d992fa497c069cdc50d4a30bc2fe8cac81a341d48cd8051093a06343288edb059235741f3812b077608aa036c00f00fa006400f849309960dd403680919c4e31546ff8e2d01de05241f98c0b215e34d2036c07500fa014400f907500da13b2038c035030622dc1f7406d801e006424984cb06ea45e403e8edb02c2064c2988425136e13bc0fb82d912fa497c6e28c2f1ba62e742568d14803f01f42238019001e01b400f81d5030a12cc21581f300ee1cbc17280d2803f01d405e800f00fa00642158447088a01b439781730a9a10fc03a81ef033605fc00f809100e241bc0bb84df06de06ac26c868904c6168415a83af01a20362038c07d001e0064223842b0e5e11140b9849d09620b240c389650455007e03e800f0032111c215806d0e5e01d4222817303de066c0bf843f00e241bc270801f03421362038c07d087e014404a80710aae06620f7c07d088a111c21f80510032003c19480ef034207bc0bf925f12fa07d20f7c09506de01c42ab819909b241ba0d0c54d0ade087428c419989260d5c25883c882e73b6c3ae81a103de07d40cd406d80fa111c00c800f00da05cc03a80bd001e006403e844702ee01b427641779c4231546ff85fd19a502d644e84e7072e07da036c3ed003201f403a800f00da02d422381738966283403b40b582e601f400c84470856003c05a817f0596061c4ba8198816b003c00c807d02e601d403680b509da052205ac07d00ea006403680b502ee003c21584471bb613b4117ce2718aa37fc2ad8d3482e701f400c807500da01440b984b302fa110404a4173801e006403e844700ea01b40b941f5a06237120c1c3ad03c905ce27680ee822322ec2e98337187a35940998dc481df1f3471040b580a2062c012809480db11140288edd1db644a43ae825504a60254012806d031612cc37440779c4231546ff84131c5901d600c807500fa04741a4407580fa01d4077811102e601dc0bc894f09b642aa03bc07d092609d40608397013200640c18077016a44043ba81ab0b4e12e42868a2e830701f40ea872f01820e5c00c8219001e07d20b9c1110a9a01f424980ef04ea03041cb8075098a136c2708173129e1dd413f8d7e82e70e5c83d80b6822301f424980ef04ea03041cb80991df201d400c8219001e044411782510476060c0b981491b1e12e40b5825707660fbc1d581e484af095c158825d1f7a06e459c425d83722e9212bcc2f1f7a3712128c27f023108ee262807d072e006411d422f822201f424980ef04ea03041cb80750032075411784c5023208ee7688231816e3aac4a7411180fa124c077827501823be400c8219001e044411d823103fe08f63528c2f173a104c6e241f5818202dc0ff81e303e908ee088807d01de3be403a8019233606343ba8267047625f4319423b852a0a5c79c850f0a020f648e94075803201f403a8349046f0fac7ca407580fa124c077827501823b6c03a823704763bba11bc07d046e124c13a80c1072e00640b584b9047a1404281872b0b4d08f603e8237092609d4060816b09723b6c397925f072e006410c800f0eba095412985a70a1a11a427481e3138a07d211bcedb02c2063428087750b4d05267108e2718aa38b4242813f07021b7a03ac49300fa03bc13a80c1072e094411b8edb03aa00641188075097205ac0a485050a0208f420242518506046211ec217024907d66178741172d052603e849301de09d40608397046e3b6c0ea8019046201d43b391010292469c75580b682931d9c03e849301de09d40608397046e3b6c0ea8019046201d425c816b1df2152c10c800f056a0fa487e81ff1ab2374c6e291c31a2901d603e849304ea03041cb8ef90a96006410c84c309ca2df4275835b08d21c2c0fa8075042e04ac39481ff029108c60ea8231097205ac2b9829704771dd4880904a846f3b6c0b0818d0ab20462118c397092613142728b7d03aa11a4286831a84330ca477c90c881df01f468b80ee83df08bc16240ef803201f406081ef096205ac007842b088e432410584b3043203bc1a484ed0ade))) (q (q (ReplayFast.packedGroup 6 0x1f6c0ea802522ad044683b8399003103ee08880fb064204148ee412b8ad60af42c8411f939627c42d789f4823308d491390b701ee485c14e83a904ca4482088d12702220af40944111a0f60b0c27c901681f7119c27c9193064d03c6489840f11e5036670f80d91c0d03be03b800318be33747d88e0881b331747d88cda8193000c62a8dff1c5a03bc064406d9a2e01b4095800f01b216a42b685a304c2094c280856f08d61d740788447039103c6060800f0732053c37f8373097e1e4c04989fc81b30304095800f01b228340a7844706ea3be42618093092a11943c940d980da030400781fb02560e6408c849d1db6051c0a780d901e2071c3b380930a6203ec08881e707c603dc12d88fd065a10ec46a4111823e03ee3528003047903c60a480c081b3051c76d854b001e12742158175097e12ac21f844502fa44bc0ac80fb0eba0dbc129837305460ad41f4870f01e101b609581190182050c26284470856003c24e815900da06a44be82db02a501b609581190182050c00784c5225e111421f8447093a05542d482db04a6036412086f500da079c2e9890e80db01b4194811082b305640f940d9893a25f406c815983ce1a920aac12b0182050c262844702a728340a7c00f093a01dc0f3814d9c86337462f8cf31c11050e26291291db60304028818b004b00941f680948257345c08c800f025607ec060814d082a06ec0de81790286003c0a78fa102b6024c89887e50a26140c28685a3141a121403d815301ee03f40d341538796067c14d82de829b04ac0a680c0829f05340a184150ece0d1428187e522610536028817d20ed052e2d485a304a614043ae4147846e3be20a1c35706c904ae007824b098a10fc06084150fca0ada08cc1d5098a04ac0ea8d170232030400784c5088a111c215849d0286094c3ae860b028e4344506414383aa345c08c80c1098a111c215800f093a16a40a18a0d0632051e11781e70575050e0ea84c5088a1d7414082ca8233345c0ea84c5023204ae0bf82ca82331054060411786c639ca00dc01b0305040e924830e81c30e540ac40d586fe2062069c09b053102d61a3814281230e3426b407d84ee093203ac3370c7900d6134803480db01c4036814e80e3206443a406d80da43a437685d91c3633246b785d30db901b603a8c2e806b09940fb83b8805705cc09f8137181d007e5ce8ae50d4900663c983f5084a063c0ea842e801f01f468b807d00563be47ca8375093a003c00c8187003e00d403681d515d615a40b5814c80db01f40158035016a0384308839700fa12740078019030e007c2498775059a41b412c8118805712740078019030e007c01a80b500fa124c01581d5096e13040bd806d017a0cc2036c077047a1ed406082e513a6275c23d8093139500ae24e800f0032061c00f803500fa00ac03b80bd0f6a08641a48775132225fc83685af132900ae24e800f0032061c00f80350f6a02d4060802b00ee08f41728989130611ec049897e805712740078019030e007c015807d006a05bc11a858b018201443da80b50122008402bc08f012601c2015c49d001e00640c3801f00fa00d406080510f6a02d40c9802f084a42bc015837d06c6049c465821500da43a409685db21ee34aa015c493001e01f400c849d030e007c01a8057096a030405a80510326055401585890b161ed43bc83730a320e9c1d580d280af00d405a849d001e00640c3801f00fa124c7c684c706be030402881bb00ae035429c85910a1a159423484e481ab01f401a816f001e006424e8187003e03040dd80510f6a124c2c58235079216ec28981e50796034e04983ee80af3e342498193084a0f2201ac07d023a003c03e8019093a061c00f80b501a612dc0c68edb006a015c0a986511da2025c8ee80bf0692357201ac035016a034c03e8397093a003c00c8187003e12dc0c68edb1da202f41a48230806b01f405a849d001e00640c3801f01a612dc0c68edb018201440c78425006a01dc11e899b05ca26142398926806b01f400c849d001e061c00f80d3096e02d406080d500a2063c212818d1db619442bb86f9057a049401a88b5042a01b4307856319f10356194814a81a702d403e849301aa034c05a849d001e00640c3801f00fa124c1ba810301320e5c2b3845c82070354070c75f018103561bc8e9881a702d400c80d301aa02f41a490aa81ab034c05a801900fa003c06080d503aa01dc11e82e5028e274a06ac05109263e3426386511da20d7c83a81a50791034e05a849d001e00640c3801f00fa3b6c3ed852d031a085c880825504a610d4260906d00ee008406983970425034e00c807d03ee139c86781a4816b006405a807d02fe12740078187003e038405f80d3097a1114223842b0b2207cc2b5896c81a712740078019030e007c257807d01c202d42c4842b088e02fc06a80d3034605fc25e81030e5e0b0a081c17f09ce0b6416140d3895e124c83680d306ce227206acaf91552082a069c0d3224102d6249807d003212740078187003e12f425780b501c212ec0cc844701aa0ca406880bf00ee207411e40d1897a1114223843f085612740c38589017e038c18c820b01a20ad40c091271ab604ac13582bd1fe10346068806d042a04b402292111a5503562498019093a003c0c3801f095e02d408b849300fa006424e800f030e) (ReplayFast.packedGroup 6 0x30544cf8c4318d60fe4066c2ed091e0cdc829406f809602ec019800f00de021e022868f014101be7098e0b1ad6444409a86790bb602f40e74033810e00cc037804b0176315c61f83f305da0e341454087810e01ba042c1351acd01ee2df86ae80db0e5403c838d0b3619fc33b8dd70d6a19bc22b8f1f064e0d4c1804033810a01bc025800f00f615b4343916d017a3ca40368003222200cc5da406d9e520e3401f83390006440c875867708562b040368e8d189901ee042806f0b36012c06680bd0b3601ec05d80032222172c59c407b80f64442066c38d01020ce488189f500f60d22043c48f03d616fc82b408580de012c2cd80030176444433c807b0b7e30f203dcdd708ae0382037c06f00f6012c0078087001e02ec62e8ef30d4901ee037800f009601ec6d88e07010a021e05e8bc4810b003c05d8e6318b901ee037800f0096381c71a83f3001e38d40ea80bb18ba302c69e90d100b607540078b1d01a22c2a037c04b001e01ec1c0806f21f20e0405d8c3905ca1d1c05d9103000619fc629862f00f20e5479f820880f70e04025800f017601ec6a89071188d01ee007804b070201bc05d90f9185231943a38381007e0ce40c4908b08560edc8578c0480df02ec62383a10cf2176c40080bd175d01b619c86ec809701ec0258b15003236b40078e3b00da316405f8b07178101b603d804b001e38ec66b8cf31c05012e03d806d0096166c0f5800f00de1a9417289ad22da276a037c00f0199012e036807b001e2c7470380191b62003c66d838f00961a9417280bf178a018c0d88afe8097012c0078cdb071e0bb442880bf1a7a2f14031808480db01ec043859b071a01bc07d81eb091e01b48a940fb81c62a4c00c8c9e81c7038c6798c2081c700646798a6680df021c1c6859b00f612741378cbd003201bc6c9408780f6003c58e8cdb18ba00646d8800f1c0e41a42ec8e6b0bc2188c71a83f3181634f40a881e903963d4c14387251af101ee043807b093a06fc00c800f01c603ec0778ca281f7003c24e81bf003201ec04380e3017e0e0c1d086790cee18747358f2f22a62e32071ce131b7a33a41c283a10cf602fc3688bd306723fe2043c0870b3601ec24e81bf0032003c07180cd07020e8433c867f0c3a18bc07d82e5200903ee8a98c9881c7166c1c080cd01c60e8433f86770ce639ac797901101f616d405f8b8a81f702fc5c140e383da0e04226911b0cee02fc7358f2f172903361bc81d90f622692064c0332235021e03d849d037e00640078087198a41c46534087947e0e0406680e30192021c0f4844c810f37ac57a8087017e2e82064c381074219e4320868d05da214405f80c916de2f348f28f410e9e47dc21583fc81c70e0488d86771cd602fc35f8bae819b366c6dc82ed22361d3c33c867709121a3432080cd1b1a16040d7921923ee354c09e83b3206a343a066c37903b221442638d0f08563d02056c3810b960e8203dc49d037e0064007807b015a033407180ef88a64442071cc2519e6328a066cdbd18d641cc67440ad815a41c403d40ad893a06fc00c807b015a0bb40668ca101b3123c31840cd893a06fc00c807b015a0e040f683a10cfe1ad468c40ad801e41c405640c98672148a056ca3f070230a46dc8ca715ce02b4022911f1722000c8ca8d0f1b4e04d40cf8d5280f712740df8019001e44641d086790bb601ec62190691b2d01ee007849d037e006403d9119074219fc35a800f0876346203dcc47198a41cc6cd406f891e07c4748806d8d6e135202bc39102a2123c0f88f58804b252c50789688033345c00c80c100da009402b806f00f6003c0fd8fa3029e05340cf83451bca03240bc80f708a20ecc575857b0a1a26c43f2869c8193263c4ce847b134101ee06d815b088e12f40a78de5134205fc1b5897080af0144068402580da030400c805701fa1efc028815b0c22053c3b29077037a17d4012405780da030400c806f00ae07547c681d520ea01bc071858b001e07ec02886870c2203bc1a2807b226a064c09582de80af0144007842b088e0aec064907700ae05fc2b58589090a03f410f4057888a014483b834500ae37b41b3913080df01443da814720ee053a012c88b115a240c07f88e0803301b400786870182009402880d101f600840fd8019037a06ec049808f0cda3abc06682df00de3e3403d80d880df397403780f70a122baa066c08f001e1a1c010805101a23b7c3218509019a155200cc00f01f600840288de50732006425d85671dbd03ee2968591004215a4296800f0f6a37941cc814281a307542c48119215d0096060800f00da1a1c0128611004207ec02880d10f7e03ec08881bd0126023c2fa814907a213040b686390eca0fbc2a88105020e07944fe85bd063a0b7c09183728293003c0c9845513f9044600780fb0042014408840fb801e1a1c76f856b0ad204a439480f081a30304007806d004a008402881d50b16162407180d10376024c0478057059e416c07d80d9838e27f202bc09303761844028843f1f2205c402b83250aa2464a068c1d50182003c012805120ee48fc3c980c100a207540079077247e184403680d1065223fa068c05103aa003c91f868701a2000c06c8c3b1412335a012c06d0a5a0304028800f0f6a41dc0108399004a16442b481438ace1a542608160804b0304028806d0f6a)) (q (ReplayFast.packedGroup 6 0x1c433a407d800a01a407f8c3f1c022e9c6fa8149100101a603e817b022201a400283450303113c218833713cd01f60c0817b14ea044403e8be9039b014483b81ad08623c8203ec11102f601a407f911b0cfe171431786790d8601440408381068a41dc0d6820d08620cdc28f918f114a01f4243418182f624fc034417b80d203fc002817b1882446c33b81cd03022f8a0e6cc41223619e41c0861d07e63d7c0e5c0131e923ffa0bdc11100d203fc0028381032a02f44d58cbe82232b6c03480ff000a0444620911b0cf20fcc1c0817a822303fc0348005070206549118ba880d301a400280ff022229d454881c988620bb462b83f317ce0e3c7ad41c787e643a42ef8e950bb20bb40d79203025606ee09d855b076e3dca0d7c4310c8d044661f80bd022232f2034c00500d203020d3ce01177e435c66a406994ea30fc8eb8ba6800b069c05f81bb035e001403480bb00062ee455e8cce837706bc00280ff00d20e040018c510006488c5dc41af834e02fc0d741b58e7a40b455141af834e00140348341249e2f646a481b9067a00ec7f990ee834f01a400280ff18e2069c72441a98b3a17820d3c3810742354488f86790bb645545cf8dc103fa35220d2c4211b6d048e001848d229a1d3c6654035a2ba29dc1a180350245066e8a68b4e800b01a407f819b00090686003874e83370e041d086790d862b5c1ac419988662d220cbd18f0ec21c120cac38107e6446c0c7d22b0cf2061e0038f5e8307000c6264167836610cc0b3400581fe01a40c18005030d062e1ab8320830f0e041d080bd0d9e2fc2002c381074248ac33c80070082176c00280a2820b0f14082418380d203fc0c1818703150636219901883172d1461581b10006315488d867f0c5e14d41034187830601a407f83810cbe35445c9418380d203fc0c1800318aa319c1f98341168a0e0419e881f2371060e03480ff0702197c5e783a1223e19e45b885db03fa4554242417b8c3a3d7c00985351ffd05d66d780bd087a3362034c0691c8105c605e8cd91f2e03ae09f813b026a2e7c69d91391aed01a60b8806907a603ac07f8175177e05ec35180bb16a206061f9848d0a920034901417b8d4a24ec5df417582e201a41e986a51c6e165c2c181b912ce268c0bc816d93822764156891480d303ac0348bc70182475c62f4161871e05620a9c38d229611b2034c0ff01d605c403481530d4a05d42c183f302c2312c01c813f229105867d686a502ea29ac533808d02c206541aa8c1082c33eb417781b902da2ff20a9c0ff01d605c40348bbf146628d4352808d02a606541aa8b7882a71a945df8583167604fc5b38041229101a60fe816102ea0fcc0dc817b18962ff41c384fd007601a41778153011105ee7d68e2082eb315c7d68e1882c32cec5d98bbf02c22d9a0b9c1e91e3905c60758223178e36cc01e905082df04fc74b82f4821f141477140eb817e03fc07583b3078a043a0b2c28d025101ae5f38c4b00d604e60b78c56823307743cc410f98be046471b40eb81fe059407583cf020b1c441a3805306120d5c3ea842320fa14f407b40eb868e014c184835700e60c841ea90770e221f546f681ad063e0d7c7b4842b06ba0d6c075864302723d0c08285a1052613ac2ba81e30aee043c10340eb8e2210ac0754165817a059407f416f8a922f9a0acc15918ad059662f8e2119ba0e1c4d540eb82de317c6d98e371a7e06cc1f9903d214a1784075816482df317c71b8d3f0276222a0b6c03b02a63a8a0b5c43321a505860a4903c82b326ac66a41539ebe17420a4ce9b0bb1050e17783871eb504ae0888c7e8233347c69f4111871e26aa083c1dd131d006e017801a81ff38f407f8111020e38440a48bd0820f044407f8e3d023202ec0a19015066e041a08cc0ff0182044453a8e14822303fc71e8003022238a45e881b9067a054c71e811101fe2f440018e2918d2181c8eb8ce6822303fc71e8003022202ec08c812b02ab06e419e81538682053650c8e5482572d5408383850652029e24681e91caa10ac73c80a70d46002c75081cc82332edc55e8ccc822331b471e80ff1ef62f5207fc0bf01fe38f40888c6902323842088c0ff1c7a02f4088893f029e330207fc0bf00a638f400180ff1c5231a405e8ce720ee06b40f48207083618a40008fb881ff014c0a680ff20ee06b424681e9040e04ac20d414f870a26aa0a6c0bd19d5052653a803f14de339a0a1ccc117560e1419e893c8257002c8f7862882473d0c039853b1e6209b403981050c86358a08cca75066e01148f68ce68223310c297810081ff0e1400180fe820f21745aa4101988629d45f540ff9356313a07ec48b03da0e44102851d08e6134a07dc5ef0eb503862468eb303d23e6c3a840d18202420a066c1b32151029617289d88123369c6a88c52810f0e0c87c406f807e278a036c67f0cee1ad4337809080973d2403640338066012c03780bb18b2021c05e8bc0810f003c7c98e3a80df012c0378033001e029404380bb001e31ac630899f019a0fc479c8c01222a0ce424b40878096003c0198087014b384c05d8c430b960342037c033009601bc7018d75014a02ec62c40a59c6202945ce800f032e38ea052ce3101763164022800f1c7602ec62c8135014a178431191531b5a075446640d1a2320e82037c0330096003c05d806f18c2) (ReplayFast.packedGroup 6 0x832057c57f0006165c0bb8914810b006417281e1130d013e49f8020806f00642cb8a75004200dc027808517d2000c0e68c4c810b17f40f3404f8afa0cdc21889f31eea0d14355808d0cfe0e6a014c13b0afa3d1c06f85df06a647fa010c0bf004200a41b48cd8805300840278029010a02f40d78cbc810b006404280bd197a3354646857d0c1d021605e8df1227232f466a8cd7076607cc64f404f87ca2f9a014c02100321a9405e8cd7197a1a4c66a4021804200a47028085009e38ca042cc5b008a38e40cf80ae8053006401480e9015602142be815982c238c2042c0ab010a01043a887e906a605645fb8e0082b30d4c81e85df1d2a06ec0ac417b80321a94172857f0b2e2762042cdcf1a4500a600c8021033e3794014816f04be0214074cc3f18b2315c17683f3071e03462be8832810b06b4055851d01a2028c87480851c0103460d6834500e617842ec862f02f6081c1c98f31042206740f184f907aa0f5c28c849b09d61cbc2d08565164a0b1a014c19f00321a942bf8028814b1a8c75940298b2e174c48a4021804202ac0d04021803200840558028809f316c7028e39095a34ea014c0290afa013c052813b187e072462c40a5911624540528903076e03a470186c5187d02963b2853723f9013e69c8bfd038e348a014cc5b1c0a38e490f85611a7500860528019009e05bc06d829f06f602ac04080290aee00842c6850d0aba159c2b2856b0d0a0e6426780d103ea079411a819101261d9c72941e58aee079407b83b303fe04d461f84991d2630820ffcd751ace353c0f9c4390d510796160920881a3222c48b88eb02160b542fb85cd0caa196c2a286dd0d1500a606d829f010207940ad8459046a00a400d80d103ea15f445489c1021609c42fc8ecf044d0346445891511c2241c29380d083cb113c0f981f50afa079450141f5a3d2316a0f2c43103ca04d461f41f3889e2454485857d1c0a10dc6d7404f82de013c57480cf0b1a356c38185a70eba2832052c0190d4a160400c8597014a1a9204ac1ed20d23aa42ec81ad1cd602540308e8883df053c66541e7927e32fa01bc431006d00b61909135005907966a784331405073e7328d9e834f0e441c48cc8834338cc70c8cd5071605620b7c239078d006605f801882070bb47ee4091874219e42ed8003161a3894048915502063762071c3851d8d01ae0f68391091e16fc36685e700d50066002800f0032014c1ba875f068e02f43088de108562b8c1d980e318e630ac2a18c0681c7003c071816f00ee36fc6888d1f1b7505be67890731b8504fe6648773193d01de1c18d508033001400c8c4918da317c53e833721c219e43208aef02de30aa00cc00500ee069c05e800f093a06fc00c81a11bd204fc1c18d51232a344409d8dba834f02f4071c00f1c862c8466e801903da1ee46d9407780ee0014007849d017a067c07181bf00320684022813f070635446aa9194834338543268d9c827f33c48098dc281c701dc6f281ad017a00140078e431c1233745d180e2826704fc6e481331ad104fe09f882c82f7336c6bc8e35243a38ea03bc17b000601da0bdc00516423824710800f1c860cb42388db302df02f400c416b80e6102a0a4d0e10cf21b0c1da83b31e362a8a091d1331cbd03fe1e281b48197432442e40b1807e13ca057cd77028a0e3c05090930bb2188c73580b10db9012621c8a99201100de22781e11339001600280371c2e00dc002804902be38cc0578d5f179502be1c280bf21f2318a035c0011d11012607f804914ea00dc0358adb015e33ba05cc0010d7902be5ec803f0672032c54d82ff1b0a3e641d990351a9101ae05f80ff00920e0401b806b015e01440408381068a41dc0d6833721ea0c5c33c85db18e2272c49091550bf502be00190f918a101ae01b80ff009241c46e0404981fe29d401b8cd9009202fc5e18069807e07a40dc833b015d012607f8a75006e33641c78c5b008a01247d880a103d238742f085d90c5e39ac7968bc300a2346c83b4049806e316c53a80ff19b236bc83485d90bba487432e8d771e562f0c6798fb11c7e38740398fcf086e0ca42ad819d0cda34ea01bc005006e01a4024806b017202fc5d490b905d502e605d841e80d701240348005006e03fc03580b90702446c33c86c312760fcc09181d30f363d7a091d11b0cf61b4433c83f30702086c5ca848d1ebe06e40d0918a8173446c33c83f30702453405c86c31ebe24ec3cd81d3195501ae0248005006e048c05f81c3089e01ac0dc895d017617c2091d14d00d101ae0b58b84809301a407f8a7500d614bc24682ed070210c43068f5b00920fc41fd8c811e72323a035c06901fe446c33c838107e646da034c037017601ac0028069174e380407f911d197901a6035800514ea069c53a806b00d240545a841119eb2002c2a440fb85da03ec797406980d203fa03ec83d201101a61c7806880d702fc01b406987e63a7a01bc06b00d2001407f807d006e000c61e40378702000c6fb83f32236447c6a8922b02de19e46908d91006e37142ed8235242e028c09a8d6480fb01ac07f806914ea0bb4091406b80d203fc03e8a7500d601f403490e90bba197408891251c31044603e80ff21d201a41768a750bb2178c246811080fb01f4034800501fe30fc6fa8387017a26ac65e407d95b601f2088c3f3230a)))) (q (q (q (ReplayFast.packedGroup 6 0x43cc7e0406781d6104c08d8339001e12745ce80df165645542b181b91dd6177478082e305c21b440338065049e453c4fd40eb867229b2074c38507022d52071d20516ad038600784f50065037e723800f1c89036e7468c4e81ab000c5dc40cda306326a05ec05906ee0e4c1a080911caa0c7c05e40c5807a00ec686408f868202440478e54817b3d0c224826c816b447c5b640afa23619dc04fce6b03e24564107409586ea3a72047c3750886023a048c341077d023e7e580c48087160c0214085835a3e9a03bd183193901ce1c98377012e0d0472a8f23063e043c29d81231ed901b664a800f19250146668800f199d013e9308cc280870cf40214047867a0b4201bc6810f4d00d62c1883280630e040714015802a008627b800f09e900661968470802b006400a802106ea29dc0078343214e014c83b8ded07b60c92010c0bd002a00643088021002a00dc0078003017e00d2010c0150032184401040298006314c7128091047e34ca010c015001e006401b80bf00060dd4029875f1bc210ac0108029183e150c5fd4029800600a40188da08043000c0108c52806f00dc00a80190c22011c05e81a7027d011e00780bd19b500de00a80190c22005400c80bf015600dc0d3804718961dcc6104047806e3f640e7882b0bce176c1fb9069013e36ac09d8d08806f003c62e8a531b61006600a8033003100d65f28c9d00ee3342018c3850006447c8398d068053296c1948094804341cc6d34015803200dc0108029002a2c6405f8047068602f40368c6317da014463483a10cf219dc346866f009e02fc63480bd17da014c83b81bd068601cc7988031079a0f546ee8145182e026c0cf8c0305ee2e7c0b2835b006901b605e806d19c2339c1c0911f079e320a036c05320ee06b41c2859e808f014c83b81ad017a041402380510b3e2fb2027c06d18dd011e0238ca50c9a339a023c38520e6069201bc037002a00a401080bf18b638cc0758047017a3364029907703fa06b469d81a91e8d00de00a8daf004200a405f8c5b017a38cc83485d90cde178430b862f19b20d0c0398053003241dc71c81ad006e0fcc1c7820d174634ec5fb8e3f0b5a0c047984029817e013c0148015004202f40018c51199e388c1c283a1223e19e469885db03fa45545cf404f817e00a400a80bd0006314466790731b4900a600a8e1d017e0054719802902e2316a023c0151c6600645cf85970b022452014c175002b02fc01080bd0052005402980190006011c2be8085016a013c3b39076810b15f400180bd009e02144d085b1130d0216029907700e605f4042404f83de060a023c0290042005400c8827008e014c0279077011e0214224817d02fe16342b582c2810b0d1c029830d1d8a0f6c0c5404f80060d1c05e80d5045a0e843678cca808f02f4023834713e6282c23d8a03134605f46b1804e805300841a380bd003200540bd81fd010a00a462b80e119a900a60148be718b20e3c1f98139001a20ca014c029025634e2042c0bd003215f40ac8cd4809f11d423d8481140e280c0d18966808f276405a87670eba259c12a8253040207dc4d94015817e0052021c2f310460d4c23c4015802a006401080bd068e010c0278bdf008e308a027c04300420d1c05e80150032013c6b181ad00a208b463083a10cf219fc33b86c30c5e19bc10684331fda31940b58e61094e0f341a985ad083101461c2838117d5013e00c804300420d1c05e80150306000c116838517c9010e0108347017a005400c8043009e04140288db51a160104449405180520704116404f8006368464e8047870a08b2021c0bd0086289444980471ac606b48108cde808f000c05e81ee805300a47a383b30bc2445c355842b1ee900560108347020e00640108347017a005462b8cd51b5641a42f0862f0d6a171407e8e3501c206846b18393226206b422b820d086616c42414037868e014c1e2841d0e2203d4110842b0abe1b8200ac02100320be4040857d002a0c4419f804701b600dc06f835317ed00de01b8c20802b006401081190029011e33585ff0102042c0ee8894802b15f400a80371a12308406f83f702760d4c76c4037806e011c00dc433019900561a38053078a03d407b801b002900de5fe906908662a0c2f04021817e00dc010804f00a202140018dfb20ee384405e81ad0702167c6614085806e008453a8003010a2fb46288385068a31a419b90f50cf2190463189211f320514601819f182d021601b8a75004201142fe8ce7066e37ba027c0370042013c6228d990c9a3842027c037004229d40278c2720262fb2027c045004200dc53a85fd0dca145c6734037806e013c010914d0ed901b60f6806c806f00840278037053e0214057815b017a33041c088930742010433c8c7b0bb61c047aa81e6815f02f43324085829e0082027c04f006e0a7c0108085068a06040289077039a040419b843121c222944f38679225205fc32089f1137624844e5827905f902160278a750042285c001885d17c900de01b8021003202146168003187a310c1c0854f07422c0433f80510c5e41dc0d682fa810b00dc074827b01d2008401b801905ca021402880af20ee02f40d685c9198103a60108003006e0e140748dc520020e8402086791a26176c0cf8133014503a60108385006e0064172808500a202bc83b81ad0242) (ReplayFast.packedGroup 6 0x114025802900622e1c01880290366003c0278bba808b003c0148031177600245d28585167201140328b86808b00a40188b39001e39a45dd4029800600c40228029067a02ec3d680508053000c014803118a247549114045800600c401480450f4e19dc7358f2f0176333a022c383000601b46284029801e00240018031037e00a40228dfd161a019c025c1d70095019e0018031001e01140148da7201a02ec02840458052345c022404b888e13d41d240458052000c01880bb160e00dc64e4029801e00c4022804b1f2a0ecc3278029001e00c4327804500963be41948f950766111c1ba8003037e3e8c0328c4d14c6313c5fd8f83076a151c2bb9161185d019677c832914c1012e00780030062012c7158da70c9a314a025c0310006012c58380ad1b4500de01b8f2e80972c1c60f4045806200240018c3d008a36440078dfd070608648d44045801e000c5838dfc806300240258031008a2d5c5d681bf179601940338bd1223619dc0358bd70682493c05e8b6d16fe04c436e406b809600c40228bcb17a2446c33b8b57070a027a033c031008a012c5ab8bd1223619fc31790c50b8d019601880451796012c5ab8385001228f45d681bf168201945c7806717ae2f4405a911b0cf219dc2ed921d22aa2dfc5cf816908be0f02033c031008a2d04025806b16ad019601880451682012c8398b568063019c68b806700960114018800f00ca2d6408985c117a5019602c924506823d7472a842b00ea01ec032911b171901ee8a9852b0c3e446c30a8b9d21b62daa03ac0ef169100c6025800f008a00c40048b4d175e2ea40578baa80cf012c02280671e1200240078b4d166e01ac5d74067808a012c007806716b22d0c8398b9080cf003c033806f874244441c28b58809f054430d404b817601e4022804b1682013c5e58bd1070200245d6911b016a19e42ed91551eaa2e7c5bf82351446034a027c045009607740e190c5004224c2025c00f009e003c0048b37175e01ec0374045809601140438075012a2af41a08f230766493c0df8ce119060cf405880bd19260c5467340b183f613c44d78cec812b012c03a8087008a06e41a0924f1caa031421588d703723294673833d129a4382043c04b1e12012c03a8341067a39540e181b902ae254203ac0c1008b02ec0258079008a01d41ca8341093e0674043870b0042001419e811f09c602da043c04b010e0112045c0210009021e1a0833d037211f2022c0751c960e8433c8fa9008901d6025800f009f01e41ca8341093e441c1ed8095016d012e004804b009e01d468b8cc3070a1afc735867722a101d605d804f8012013c62288010bb619e48a8406f8706022c530404f8012003c0278c472232488a027c33d03d606e4578906480970024025806f1b32330c03185cf009d01be004800f00de326c51d8d9a80df002458381b1001e402c662404b8176002489d8009001e44640258c1d1b3601b619e8a60809749048348b07188d011663484f118de012c0024009866e01b442e8009008a2f2c037833700da00240228bd1223619dc735838520e22e3c05c8009008a01b45e8911b0cf219047cc8b6d00aa180c1c290eb211610ac1d980f51fd640d40618b9f08ee2dfa036c337001229d402280e915aa2d5a022c03f14de42d4004804505f201b40af406f80122b6a036ca75067201b467390e10cf2176c320910d1f320ecc64190351e2a2fb402d9069194901b653a833905f201b4673818921c219e48e185db0c0619046418ad3221a2fb41d9805501ea030c2f891b10e2d011603a800914ea01145aa806f05da2d4c245874e80eb01d4037c009008a0bb45e580d917a101160228009067200fc1c1908b20ca19e44a1806f06723ed4832406f94ea0be40af83b305da0edc64190350dde324a022c009008a29d40378b41165a01d60f6807480df33cc0048a7501c5011619c90650cf219044a18a7501d639645f6400980de003c004808716b2011468b9013172101be04380450012345c19b806e81170ca4542849e810f02ec022406f87060e7c033c679081a01962958b48808b0cdc007806500122d0c0228def17a501960048087167a032459f400980ca02ec04580650012000c19c800f19a2345c64b8da680cb000c0048067189a0ce40078c5320ca036c33b4009801e0024037808b01fa019c19c800f00ca214468b8101153602c47cc81b11a1d040619c84fb194d01be004800f011601bc07ecd5f19c501be19c800f00de03f41c28d172066329a07ec06f007e0ce4007839f211619e433b83b30c0639ac08086bf01f9040602a8f1501ea030c35f800f093a32dc89e806c81fb32dc64283b7027a2b94674406f80ce019601f800f14de2fba004c0090116019c00780bb18ca267c007803f053e0ce41cf806f211619e433f867b08560edc309862f0da2301403290af185100260458067020202ec0078c39133e003c01f8339073e422c33c867b07660edc30186d1180a03f4614805b1e2a306489e80090f390406033800f01763192045c33907064194037867f0c5e1ad4080406583623a3c045820d0016019413b810d02c614a42fc410183d62a5451540fd8362037e7a48b0e80cf03ac24e80670826037a033c0eb00ce0ce42b1803f001e3f344008fbd085617842ed83b30c2e19e48708d47216203dc6de82210362)) (q (ReplayFast.packedGroup 6 0x1a60078068831f06e419a818e80d301a4080819f03430e3c0ca40698342067c0348132833712340cd8880834b123475986a31d4247ac44041a1a1ae067e00a80df00f6042c0a4848d08621a9a08bc45f022d06560318194833b160c0bd4085807e074c47886630bae021485d419b90723aca0ccc57f0b06046a0cbc5490209062e24681e9031506560dc914683230054086418f83d2081c31486270c56187473586d1186a42ea0c6cf351ea1062e1c783fb1402409a0c3c121030e021a0c4c09f15a202c20c3cad100d5060e21984268303033c09382a30e4905fe00a810a82fb454c037417b886600f40db84a4822f0db408b41778712163a0bacf2f00d90026099832f017100060d98009000207e2004c1b303da0022084c5790171029681b80a48007000c08441718006088a0b7c00303a105ae00184a882d3000c4ff4167800628ca0b2c0031c7d05860018a3482bf000c352415d8006299a0adc00318b905660018c5a82af000c58a415580062cea0a7c003182105360018c5e8293000c5e1413f800636ba09cc0031c3904ce0018e388257000c69d41238006315a090c0031c65047e0018b108237000c71b4119800638c2089c00318b1043e0018e3c821b000c5e0410b80062e9a083c0031be904160018e008203000c70140ff8006382207ec003197903be0018d2281d7000c69c40e9800634f2071c0031a6d037e0018b6681b7000c5fe40d98006381a06ac0031c75034e0018bc4819b000c71a40cb8006390a064c00319f503160018c8c8173000c6bb40b5800635e2058c0031a9d02be0018ace815b000c6ba40a7800635ca051c00316f1027e0018d6e812f000c695409580062eca048c0031b3d02260018c4a810f000c70c407b80062efa03bc003178d01d60018d9280df000c6d6406d80062e22035c0031b55019e0018d0880cb000c6104051800636c2027c003187d012e0018c7e808f000c66d40458006335a021c003193d01060018cd4806f000c549402b80063322014c00316a1007e0018be68017000c66c400983f2081c00586290c26059a003c1b3009d000e00a80030012007c01480070006002400f8ba900522eac05d8195166d001e8a68b4c8007000c1c0834d0056007c0148bc90f1e2e748228b8d00be07f42668003069a0d2c01582470051000e001801f000e2ed400380290056000c00f8d51223e1cec5c38b6503fa2e5a003c02b003e48ac1d08007008200dc6f38b690056007c01489ab032a2d5201bc02b0cf2176c051801f04923d5401b4007805200ac1d086790bb6187400383971e4e078c5434007803e001c1c1838117a5001e003802b000600a400f83a1008619e433f83530bb61b0c31786b50942128c0518407179a01140f18f291769001e0158029003e01bc33c86770bb61b0c73580a101460004003804b212e2d641c2804680970d4c2518407179a3a245a940478052007c03786790bb6061c05040458052081c23991c4808700a4015818f074100ae015801f00062ce400180bb003e066c014403189e20012015c01f005600c4596914d005100c600f80e9005200c41a080a68063007c074802916a600c45a583d30332443a01bc01f005245345a9402b803e02ec59e80bb003e2cfc014911b0cf219fc361862f1cf200ac23f8598805700a488d86790c3a0fcc1c081cb2371007e0048003003e00ac01b8c3d24460e046fc40379ef600ac00f8009006e2af45f14037803e00ac004833d0372310c1c080de80573dec19e8029000600dc00f8c4f07020e7c33d86d1008a307c62683f300562fec717879d001a46e2015cc4d03fa379c617802b008500de00f80c1067a06e4014849d0682441c24f83d7006e444c0ce8f292102138c00289510e16047a01bc4f10a1600144a887751cb616a4141811e803f00dc0048003003e011c05d8cba808f00a400f80cb006f2af400f803707a6000c0ae8029093a007c0468003008e3ad201bc01f000600a405d8076803f2af400f80bb001232fc01b8cab005200240238381198100de02580bb003e002419e81b9006e00a424e81d3074619e433d86c30c3a1b440288c7b007602240058eb3211e15dc14382c880a30e4c8d8845902de008c0178ac90896218c7f183dd0645012e05d801f00120334014401f80520cf442e8037072602ec025806506ee016404b802906823dac0488e551e460c7c215853b003e2a5c65880bd1cbe123473c8c8f18ea0fc402886ac803f0d0472a842b06ee3dac01b80bb0096019419e81b90052007c2c1918f029a052435186ab00fe1804750867f017a0e7c6488c7505ad007e1a08f2307660ddc7b58a8918f202f46448131003d019619e834100421962025c33d017600a41e9885d03860cf40dc8029091a460c65083410ec61d3c65140458cf61b4433c8613037200f40c640378012000c03280bb008a32ec01b8dfc808b019405d804b000600a403383d30f4e19e433b86c31cd60112033c0650176012c0018cd114de00ec07f8d328097000c014804b09161e9c33c86770d8639ac7978e611939019600480bb00ca019c1c1843b03724992033c0650176002455e8cc480cb00a424e84f102a9014614486088097000c668900d1b4d01167978ccb15b232b2018c029074219e434686c3032d00a6018802901aa000c0188029001e06fc0048ba51462) (ReplayFast.packedGroup 6 0x502006c001021a0fcc01480d3001a01e41ca83411eba0c8c0a4845702a5003608680d3071a0fcc04a82ef00d20524245806b0062166c2be800c80d70e347d54069812a034c1e28fa311f6070c0b8912f08b62584259892e80af034c026c13b012a3e7c7a3806d04323f9a004c001017600a2000c00900020462004c0570012127400a803100ae002400080cd00f6122c026406380fa249202bc05700120004066801522a6145403d405780ae018c000812080c7345c0d74057800201aa01ac33b0069003631d863f0dae1abc006404d8b36028201ace8d0a4100760af81fd00c90036268846f0b6500060d7800d009a00040af400d806a003400a801d00c6015c68b885100aa02a4129818080af00741c881491bce123c7978069227500d601a8057003a018e09981911a2e3cbc733817c80af00d400e839102de3d940c84035803a0e441f980570bce00d4031914b0171018e0048035003a015c2f58699072205140428030806b007401a805783da3cbc7a98015014500d600e800d10a2057c2f3861d20f2345c74880b0801b005401a800d029228ec00e400d803a0054037800d00c601fc68b805700d901f61228faf099501be00e8e890bce005468b806f147601b2037c61d1d22007201ac03502be013600e8ad9206e1a8a01ac001003a0e4400a806f03b2345c026873d01d603bc01a848f0c4a069a037c01d072205242478f2f026617bc58381a7027e0f4c89d404d803a0e440ec8d170e7a01341a783f3032201bc03180f8809b005400e8391009a179c0ba8e89001a3f72026c01d0c3a05f401ac01d0722123c8a9817500d201d2000c0350002007201ac015006a01b403181ba806b00540e983d3003a00d4026807d223a042a01ac01d03da00240558035080e029203ec2ed003a122c0f683910222013608680fb020100d60fd88bc805f074c0fd84f112d50076004809b02b600bc02880d5071e00d40b2801d10a2076402680e90e7a034c06c806305da03e200ec00901aa0e3c0178051003a02d404d815b017e034c01e81b100fa015406780f302a21afc110816280fb002401780510136056c0af80bf01a6018c06a838f015603a409e81fb03d21c4c07c4035801200d406a402f801203540178009006b447403e402f8012026c0ad8d1702c9007600e83f90012026c0ad80d51a2e01f41c78f6502c90076004809b02b6014405780d5071e051401a802f06ee493c6f08329003a034a01ac009015e03540a2838f00a203040b2800900fa371c79981b10069030600480af01aa002404d815b10a215e40af40af801203a4063813101aa026c0ad80bf1502034a056c1d7060601b2050c06303da44da04dc0151e1d025e0fe815e810b0fcc84e402f805e036203fc3f3021901f600a80d280e704ec09a80c880e32c1c0354007800e0192033c0bb02a901267cf806c804f06c401e86d10c2a4062009c039071a0fcc6f180a100263e72004c027001e012405c802f0266019c0048159002a0524031803904fa0482004c3c502660e3c927900f036a0ca40a4813f007a0022033c00f009204ac013800f009202e40638133002a052403e812080930054007802f035e0ddc02483c51e8a06d439e8eff02e2019c0af859509ee06644b34067805e0ddc0248015078a06d40b8873d1e8a3bfc07b800f012e0b0427b80050afa259a024c015010a00bc013800f012e026c033807f00e6012403880c30262031c57b8a810129019e0e18171000a22e42be813100cd026e0178027001e02bc0398188812f00bc013800f023e01cc0c34085805e005401383d302be02140b480970b0605bc299834100920d5204bc0ad0342028a042c0a701c60464097807a804f02ac013809d00ef0054060406180f6043406f8b9900ed009e017800f004e01840998b1902b204e41c780bf017a052468e813e80c3009c04b802f002a01841a08049032a0252030c02f002a1cf479183bd078603d40178377010a0e4c18f809b24a2055c08f80610a91026e04d8e5f056a008408b40858122021404a40f59caa0ddc007913f030a00840af8597033205b204bc0150226048c88e8154804f00bc6f3800f004e056409580bf0e6a0522013c0970716009c061c195032102ce2198064812f048c05f818f00f502160dc817280cf019c0bd80de80fb04c45404071812e2b4403340698bde069a024c0ab071601c201ac5e70c26190403e402f801e06bc017913b020205fc0318196805f0694017815f001e00d40848132806b057c17680150092160c01a8069015a0a240cd4069871e018c0b78f628093067c08c402f80d20054007802f029206a4007814906760212017c069034a0bb402a8015005e01241d980f50186062c0b782ed0166018c01f81bb0872170a059c10d01460e3c0a280b2831704640c580a6805f01a402a81d3046a29fc22c81ad005e064c2158f20834b01a400a800f206a0ecc0d28cb3029106960d982ed02be005403480cf006a06dc2c181a4836f018c08c838f0566394415281a4806b043403d838f07e600d20d9c06900aa485c1109035076600540079139009204cc0a4813f071e06c401f81510d7e058e7438162809306cc0db8063009206ee2a4806e836f012403641b3809201aa0d7c0151f1d06a61b0813e834f0bb47a540b3891a07a47b08f590bce02ca0cfc579014d))) (q (q (ReplayFast.packedGroup 6 0x1aa025c0091395011e00680568013001400489d9008e15f401f83e7139e228c07388f2808f3bac0254029800a06b40af801505ca003400188f70b02048c7748f3680470984129805080170a0c3b380510a0209842d3400185220002002c02100160034002800300920a4450680018e5e168c2d3812500460002005c063000b00a4002800f02950016014805f008e1384022800b001a0054034805b000a209a034c0150e8a011e010805f008e008c00680290e5e0494024830480bf052c014c021001a0fb41f4802900b300cc00e402993f22c2c006801500be07740ed802900d2102402c405f801a047402f81df000a0c22034c8a913e6020c4b3406589fe14242c64027804e166c01e40618226166c0ad4029801e03340ea807080270564089869120d5001602e801306ea0014008835b00c200a402489150b5a16c448b89130e5e0fb416482c700b205e41214029800a169409381290522035c3978a0d16160fb41f4854b00520772030c05d00260dd4002835b00c22334024812905221cbc033920680c3004c1ba835b057e04a4024800500c241b48b3826104a60144182406181e20fb43da805880bb0d6c4c3805d057e23cc094804880bb004c1ba800513b23bac02dc1230afa0562009c37b001e00cc065811b0026053202acf3703720372029c15b06a20222028c081038900260498008809b014c0044015802a0022001c01100050126008806080830114274403f802204aa01ec01101d5009e00880e880370044071401981b60046008801b001a006400a8009003a379c01380870272027c8c18135009a025c0484027803600dc020801500121d040f1806a803b01b401e401b802201b400681590246013c6f3814f002a00248c18069003900460068019002a002400883751eba3e8c6f38089010e024404f8039004e04d47c34011802a00240068057007e0cec008903300c90046006803f0226048c007815b071a006c02d91b11e2a057c008814e807f0054004800f004200cc015c11b0196004e009810e8037005400683b300420124019814d04663ef200cc01b00320154006804e803300641778311001a3e8c6f381fd0056057c02a804b02b2160c01f403d807a013a025c00d024500fe04688328037005400482f900da00fc00780150012008401983510195006600a80090622006c1a490c9038605c400c80750096003c01780d90a22013a025c7190061006600a800900da003c01780511d0600640ad403d80da012a018c06d2275006e006805500ca0054004800d007a01741e2803102b6003c00d4031866a18dc0ac876f0061015600a8fad0011002e00580548003412c000406d94ea0002035c0b70001011e7278000808b0e5c0004041872a000201bc079000100c60dc86690d6100b645788c501062212015c16f02320fec05340299e861ce200fc00107ce39b2006c0bb0001002e04c8001806201dc00a800d001e007c0058029202a00041e9806a803f057c00f8037002a0034007800b033a00a200fc15f00da011400a800d001e002c246813d005200ec0208583005a3acc02687590d46011c00f9185202a00ac05e800080db057c00a800d001e002c24680410b0600a475986a30d5a46142f18f19005620040008c37003d010e50686ff03550036006804300123e4c00f400d801a010a014c015005101ae8c1803680d304dc026405180ca144402840678a5a1632031c02123f62452030c16b025a01cc071402796363e24194842b004d0136144804c80ab0b740d5402f817600340078042801b00bc005800d1a2e00da006c031002a00a4017800b007a06c400681d902be07ac8a9861f0c423a8430a86050c4e457c1108225008a0154101921701e60ab41508f85008d0036018873d00020034020402f8062133c0318037093a00bc030815f15b21a8c0338137008e379c0008e8d0081019e0af8ad90d46133c0fd81eb0e26083c0204061802a0184000901500510186018801500c600dc1e9815f008a00a42c1813d00c200ac1a0871f0081018e2198619002a060c0144061866a199a02cc88b11fa020c45c401b8036056202bc04b009d0136246893b07f242f2025c0150216000402581e31f5a3ca4083404b802a1d04085404981c203fa000c00101f9011e00080c4808b000402540438002011a020c001008900de000804280630004020402d800200da015c001005500a60008028803f000400f400b8002002a004c02d001200040148a75021500b6086800900f60004014806707e6003c069838d02160bb424786750c4a3a342ec8834801b0e341f9810280130004014809900f6003406f80310292003c06980490146002403c839506823be4036804d02aa0164016404d82623e7a004c0310292003c069800d01be01ec004804d02a901260188149001a01ec000810d001e034c1c680df02c200a40b3804900b2491402b809508b602b4030832902ed01860af837501be05840b38f231df23e0c03681c302e20894031405780b20dd41ca808e8093003c06981550276015c1a08ef90091015e007805680630004014806700c2003603d83c5021a0fcc006800f029200c40aa837715463dac2158143012900c6006800f02920f1402e810d07e600c4034830d068202541778387031901a6018800d001e0524215848d001e1cfc0a440319bce) (ReplayFast.packedGroup 4 0x465c7a3400b801200bc010811d00b100260048015053e0014007800d03ba002c08a829100021634033851b0a6e14e40088017801a005c48f898d135226644bb82791131005e002857700360b9c2d7879f132e005c4b9401b800a15dc3c5896f13122604139801781da2b2c01f8019007a0fcc40680d08023234c46785af1185002e004800f001a0774002800b0aca1cbc2c685390585002e0048015001a012400781dd000a230c46985af119e1ed41f6802c801300540048011004206e44b48027004a223c45c8edb01ca2512004c687000b00240148005004200540198d4300460dd4223814703aa45e40214009802e002404e8029000a0054000800b0092018a00bc0210012027400e8005141a44a41f683e90e7200466a18014801300441f68008802301b40028021001244a43b3800d0a62016c0ac804f0e7202cc501400980420024594800d0052016c48a800100910026010801107d2007c1ed80170096002400289d913ae274400d8139062627540d185e4803706b42be801b010e0c4c4ea81a31caa016c774903c802f01b40188efd020900460368047009600240148f2300220c34183805d009900460088029000a44a48b28a0d002e0b6c1634017a252275c00b84e308ea275200bc045002e0c241ae8041034600dc0354017802e)) (q (ReplayFast.packedGroup 2 0x6002809d0002057c00180550029001600280010b2e15dc007815f005e048c001811300c216d452186d8800300142bb829f0012002c0328015001a0074008815d02460064009804902620a4400080670b1a146c29b853907fe005c15f8128802300540028577007235f400580050aee048401f81330276) (q (ReplayFast.packedGroup 1 0x6400780150076014c0ad811302460d0401a804e800b00bc027800f02b6048c089803500310006000808a8007000c000800f0115000e000802b0029) (ReplayFast.packedGroup 0 0x60004017800f002a056c00480051df2001a004c001005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28846 : (runProg 6 (evenMask 217) (s28846,get4 s28846 0) p28846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3959 := (m.poolC true [55] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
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
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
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
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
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
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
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
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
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
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h24 h38 h52 h56 h72 h80 h85 h108 h112
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u79 := (R u112 (R u80 (R u72 Z812 72) 80) 112)
  have u78 := (R u112 (R u80 (R u72 Z818 72) 80) 112)
  have u76 := (R u112 (R u80 (R u72 Z821 72) 80) 112)
  have u96 := (R u112 (R u80 (R u72 Z823 72) 80) 112)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u108 (R u80 Z2468 80) 108) 112)
  have u110 := (R u112 (R u108 (R u80 Z2474 80) 108) 112)
  have u104 := (R u112 (R u108 (R u80 Z2479 80) 108) 112)
  have u128 := (R u112 (R u108 (R u80 Z2480 80) 108) 112)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s28846 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4538 u56 56) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1206 24),(R Z5857 u56 56),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u101 Z2320 101),(R Z6912 u111 111),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3441,(R (R Z7742 u104 104) u110 110),Z3441,Z3441⟩⟩,⟨⟨Z141,Z4730,Z141,Z141⟩,⟨(R u91 Z1424 91),Z6102,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u52 Z2667 52),(R Z7047 u110 110),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3696⟩,⟨⟨(R u27 Z522 27),(R Z5155 u78 78),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1735 u38 38),Z6558,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2931 121),(R Z7187 u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4112 u76 76)⟩,⟨⟨Z925,(R (R Z5455 u22 22) u96 96),Z925,Z925⟩,⟨(R u37 Z1960 37),(R Z6778 u128 128),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z3174,(R (R Z7387 u110 110) u128 128),Z3174,Z3174⟩,(R Z4314 u22 22)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4576 u56 56),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1307,Z5964,Z1307,Z1307⟩,⟨(R u57 Z2493 57),(R Z6951 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3522,(R (R Z7775 u104 104) u128 128),Z3522,Z3522⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R Z5003 u76 76) u96 96),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1501,Z6159,Z1501,Z1501⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z7089 u110 110),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3799⟩,⟨⟨(R Z644 u5 5),(R (R Z5273 u56 56) u79 79),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1813,(R (R Z6626 u104 104) u128 128),Z1813,Z1813⟩,⟨(R u57 Z2950 57),Z7248,(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4156 u78 78)⟩,⟨⟨(R u91 Z967 91),(R (R Z5503 u22 22) u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),Z6837,(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56)⟩,⟨Z3252,(R Z7533 u110 110),Z3252,Z3252⟩,(R Z4360 u22 22)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4620,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1356,Z6022,Z1356,Z1356⟩,⟨Z2577,(R Z6995 u110 110),Z2577,Z2577⟩,⟨Z3589,(R (R Z7816 u104 104) u128 128),Z3589,Z3589⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z5090 u22 22) u78 78),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1544,Z6222,Z1544,Z1544⟩,⟨Z2799,(R Z7132 u111 111),Z2799,Z2799⟩,Z3859⟩,⟨⟨(R Z694 u16 16),Z5339,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u108 Z1846 108),Z6728,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2998,(R (R Z7278 u110 110) u111 111),Z2998,Z2998⟩,(R (R Z4210 u79 79) u96 96)⟩,⟨⟨(R (R Z1037 u88 88) u116 116),(R Z5648 u56 56),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨Z2152,(R (R Z6858 u104 104) u111 111),Z2152,Z2152⟩,⟨Z3322,(R Z7565 u128 128),Z3322,Z3322⟩,(R Z4428 u96 96)⟩⟩,⟨⟨⟨Z88,(R Z4696 u56 56),Z88,Z88⟩,⟨(R u91 Z1387 91),Z6066,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2633,(R (R Z7022 u110 110) u111 111),Z2633,Z2633⟩,Z3639⟩,⟨⟨Z465,(R (R Z5123 u56 56) u78 78),Z465,Z465⟩,⟨(R u24 Z1608 24),(R Z6377 u110 110),(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨Z2841,(R Z7160 u110 110),Z2841,Z2841⟩,(R (R Z4052 u76 76) u78 78)⟩,⟨⟨Z903,(R Z5408 u56 56),Z903,Z903⟩,⟨(R u101 Z1894 101),Z6753,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z3112 57),Z7350,(R u57 Z3112 57),(R u57 Z3112 57)⟩,Z4274⟩,⟨⟨(R Z1147 u88 88),(R Z5764 u56 56),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u112 (R u108 Z2254 108) 112),Z6890,(R u112 (R u108 Z2254 108) 112),(R u112 (R u108 Z2254 108) 112)⟩,⟨Z3378,(R Z7709 u104 104),Z3378,Z3378⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4546 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R Z5865 u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨Z2348,Z6918,Z2348,Z2348⟩,⟨Z3449,(R (R Z7747 u104 104) u128 128),Z3449,Z3449⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z4911 u76 76) u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u21 Z1455 21),Z6126,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2700,Z7057,Z2700,Z2700⟩,Z3724⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z5178 u78 78),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1760,(R Z6584 u111 111),Z1760,Z1760⟩,⟨(R u121 Z2935 121),(R Z7207 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4124 u78 78) u79 79)⟩,⟨⟨Z929,(R (R Z5461 u22 22) u96 96),Z929,Z929⟩,⟨(R u37 Z1970 37),(R Z6798 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z3193,(R Z7514 u104 104),Z3193,Z3193⟩,(R (R Z4326 u22 22) u96 96)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4584,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1329,Z5974,Z1329,Z1329⟩,⟨Z2537,Z6957,Z2537,Z2537⟩,⟨Z3546,(R Z7788 u111 111),Z3546,Z3546⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z5052 u56 56) u76 76),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1507,Z6189,Z1507,Z1507⟩,⟨Z2784,(R Z7094 u128 128),Z2784,Z2784⟩,Z3814⟩,⟨⟨(R (R Z668 u78 78) u79 79),(R Z5317 u22 22),(R (R Z668 u78 78) u79 79),(R (R Z668 u78 78) u79 79)⟩,⟨Z1818,(R Z6678 u111 111),Z1818,Z1818⟩,⟨(R u57 Z2955 57),(R Z7256 u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4170 u78 78)⟩,⟨⟨(R u91 Z982 91),(R Z5507 u22 22),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u121 Z2100 121),(R Z6842 u110 110),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z3262 u111 111) u128 128),(R Z7538 u128 128),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩,(R Z4380 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4638,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z1367 27),Z6034,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2587,(R Z7000 u128 128),Z2587,Z2587⟩,⟨Z3602,(R (R Z7841 u110 110) u128 128),Z3602,Z3602⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5096 u22 22) u78 78),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6254,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2803,(R Z7137 u104 104),Z2803,Z2803⟩,Z3866⟩,⟨⟨Z742,(R Z5363 u96 96),Z742,Z742⟩,⟨(R (R Z1867 u104 104) u116 116),Z6734,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7291 u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,(R (R Z4238 u56 56) u79 79)⟩,⟨⟨(R u21 Z1057 21),Z5671,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z2163,(R (R Z6869 u110 110) u111 111),Z2163,Z2163⟩,⟨Z3337,(R Z7691 u110 110),Z3337,Z3337⟩,Z4450⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4704,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1391 91),(R Z6071 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2644 u116 116),(R Z7028 u111 111),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3649⟩,⟨⟨Z474,(R Z5128 u78 78),Z474,Z474⟩,⟨(R Z1629 u16 16),Z6498,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2855,(R Z7165 u111 111),Z2855,Z2855⟩,(R (R Z4078 u76 76) u96 96)⟩,⟨⟨(R Z908 u22 22),(R Z5414 u56 56),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u101 Z1898 101),(R Z6758 u110 110),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z3137 121),(R Z7356 u110 110),(R u121 Z3137 121),(R u121 Z3137 121)⟩,Z4292⟩,⟨⟨(R u24 (R u21 Z1151 21) 24),Z5776,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u112 (R u108 Z2261 108) 112),(R Z6895 u110 110),(R u112 (R u108 Z2261 108) 112),(R u112 (R u108 Z2261 108) 112)⟩,⟨Z3385,(R Z7720 u110 110),Z3385,Z3385⟩,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4556,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5922 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2353 u38 38) u48 48),(R Z6924 u104 104),(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨Z3488,(R Z7760 u111 111),Z3488,Z3488⟩⟩,⟨⟨(R u72 Z174 72),(R (R (R Z4955 u22 22) u76 76) u96 96),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1483,(R Z6137 u104 104),Z1483,Z1483⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7063 u111 111),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3747⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z5184 u78 78),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1765,(R (R Z6606 u104 104) u110 110),Z1765,Z1765⟩,⟨(R u121 Z2941 121),(R Z7214 u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4134 u78 78)⟩,⟨⟨Z933,(R Z5470 u22 22),Z933,Z933⟩,⟨(R u37 Z1974 37),Z6804,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z3207 u110 110) u128 128),Z7522,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩,(R Z4332 u22 22)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4600,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1345,Z5996,Z1345,Z1345⟩,⟨(R u52 Z2553 52),(R Z6984 u104 104),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3563,(R (R (R Z7803 u104 104) u110 110) u111 111),Z3563,Z3563⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z5076 u78 78),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1516,(R Z6201 u104 104),Z1516,Z1516⟩,⟨Z2791,(R Z7122 u110 110),Z2791,Z2791⟩,Z3821⟩,⟨⟨Z678,(R (R Z5323 u22 22) u56 56),Z678,Z678⟩,⟨(R u52 Z1824 52),Z6715,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u121 Z2975 121),Z7262,(R u121 Z2975 121),(R u121 Z2975 121)⟩,(R Z4180 u78 78)⟩,⟨⟨(R u24 Z1001 24),(R Z5573 u56 56),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2112,(R Z6847 u128 128),Z2112,Z2112⟩,⟨Z3277,(R Z7544 u104 104),Z3277,Z3277⟩,(R Z4406 u56 56)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4678 u56 56),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1378 91),Z6045,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2591 u116 116),Z7006,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3614⟩,⟨⟨(R u65 Z441 65),(R (R Z5100 u22 22) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1559 27),(R Z6269 u110 110),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2827 u56 56),Z7143,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3879⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z5378 u56 56),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 Z1883 37),(R Z6740 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7314 u110 110),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,(R Z4246 u79 79)⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R Z5728 u56 56) u96 96),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R Z2193 u44 44),(R Z6875 u111 111),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3352,(R Z7697 u104 104),Z3352,Z3352⟩,Z4458⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4714 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z1397 27),(R Z6084 u111 111),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u52 Z2650 52),(R Z7035 u128 128),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3666⟩,⟨⟨Z495,(R (R Z5139 u78 78) u96 96),Z495,Z495⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6513 u111 111),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z7172 u128 128),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,(R Z4088 u76 76)⟩,⟨⟨Z913,(R (R Z5439 u22 22) u56 56),Z913,Z913⟩,⟨(R u101 Z1903 101),(R Z6763 u128 128),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z3144 121),(R Z7364 u110 110),(R u121 Z3144 121),(R u121 Z3144 121)⟩,(R Z4299 u56 56)⟩,⟨⟨(R u21 Z1164 21),(R Z5783 u56 56),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2276,(R Z6900 u128 128),Z2276,Z2276⟩,⟨Z3403,(R Z7731 u128 128),Z3403,Z3403⟩,(R Z4516 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4570,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5958,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2403 u48 48),Z6930,(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3496,(R (R Z7770 u104 104) u110 110),Z3496,Z3496⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4965 u22 22) u76 76),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1496,(R Z6149 u111 111),Z1496,Z1496⟩,⟨(R u101 Z2738 101),Z7084,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3754⟩,⟨⟨Z628,(R Z5190 u78 78),Z628,Z628⟩,⟨Z1797,(R Z6618 u104 104),Z1797,Z1797⟩,⟨(R u121 Z2945 121),(R Z7242 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4144 u78 78)⟩,⟨⟨(R u27 Z941 27),(R Z5480 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z2009 u104 104) u111 111),(R Z6831 u104 104),(R (R Z2009 u104 104) u111 111),(R (R Z2009 u104 104) u111 111)⟩,⟨Z3211,Z7528,Z3211,Z3211⟩,(R (R Z4354 u22 22) u56 56)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4610,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1352,(R Z6006 u110 110),Z1352,Z1352⟩,⟨Z2560,Z6990,Z2560,Z2560⟩,⟨Z3572,(R (R Z7809 u104 104) u111 111),Z3572,Z3572⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z5084 u56 56) u78 78),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1525 u22 22),(R Z6211 u110 110),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2795,(R Z7127 u128 128),Z2795,Z2795⟩,Z3835⟩,⟨⟨Z688,(R Z5329 u96 96),Z688,Z688⟩,⟨Z1831,Z6722,Z1831,Z1831⟩,⟨(R u121 Z2979 121),(R (R Z7267 u104 104) u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4190 u79 79)⟩,⟨⟨(R u52 (R u24 Z1008 24) 52),(R (R Z5604 u56 56) u96 96),(R u52 (R u24 Z1008 24) 52),(R u52 (R u24 Z1008 24) 52)⟩,⟨(R Z2140 u44 44),Z6853,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z3317,(R Z7555 u110 110),Z3317,Z3317⟩,Z4414⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4686,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z1382 91),Z6058,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u52 Z2597 52),(R (R Z7011 u104 104) u111 111),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3632⟩,⟨⟨Z455,(R (R Z5111 u56 56) u78 78),Z455,Z455⟩,⟨(R u91 Z1590 91),Z6362,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2834,(R Z7149 u104 104),Z2834,Z2834⟩,Z3888⟩,⟨⟨(R Z878 u85 85),(R Z5386 u56 56),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1890 101),Z6746,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u108 Z3094 108),Z7344,(R u108 Z3094 108),(R u108 Z3094 108)⟩,Z4258⟩,⟨⟨Z1141,(R (R Z5748 u56 56) u96 96),Z1141,Z1141⟩,⟨(R Z2222 u111 111),(R Z6882 u128 128),(R Z2222 u111 111),(R Z2222 u111 111)⟩,⟨Z3372,Z7703,Z3372,Z3372⟩,Z4468⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4722,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z1401 27),Z6094,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u52 Z2657 52),Z7042,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3690⟩,⟨⟨(R Z509 u76 76),(R (R Z5147 u78 78) u96 96),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1712,Z6536,Z1712,Z1712⟩,⟨(R u57 Z2918 57),Z7179,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4104 u76 76)⟩,⟨⟨Z920,(R (R Z5443 u22 22) u96 96),Z920,Z920⟩,⟨(R u101 Z1941 101),(R Z6771 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z3160,(R Z7375 u104 104),Z3160,Z3160⟩,Z4306⟩,⟨⟨(R (R Z1196 u85 85) u88 88),(R Z5812 u56 56),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u37 Z2285 37),Z6907,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3433,(R Z7736 u111 111),Z3433,Z3433⟩,(R Z4524 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4540 u56 56) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),(R Z5858 u56 56),(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R u101 Z2322 101),Z6914,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3443,(R (R Z7743 u104 104) u111 111),Z3443,Z3443⟩⟩,⟨⟨Z161,Z4732,Z161,Z161⟩,⟨(R u91 Z1429 91),Z6105,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R u52 Z2669 52) u56 56),Z7050,(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩,Z3708⟩,⟨⟨(R u27 Z531 27),(R (R Z5161 u56 56) u78 78),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1737 u38 38),(R Z6570 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2932 121),Z7204,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4114 u76 76)⟩,⟨⟨Z926,(R (R Z5458 u22 22) u96 96),Z926,Z926⟩,⟨(R u37 Z1961 37),Z6795,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z3178,(R (R Z7391 u111 111) u128 128),Z3178,Z3178⟩,(R Z4318 u22 22)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4578,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1321,Z5965,Z1321,Z1321⟩,⟨(R u121 Z2516 121),(R Z6953 u110 110),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3524,(R Z7784 u110 110),Z3524,Z3524⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R Z5008 u56 56) u76 76) u96 96),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1503,Z6161,Z1503,Z1503⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z7090 u111 111),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3810⟩,⟨⟨Z663,(R Z5313 u22 22),Z663,Z663⟩,⟨Z1814,(R (R Z6628 u104 104) u128 128),Z1814,Z1814⟩,⟨(R u57 Z2951 57),(R Z7249 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4160 u78 78)⟩,⟨⟨(R u91 Z971 91),(R (R Z5504 u22 22) u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R (R Z2037 u8 8) u38 38) u48 48) u56 56),(R Z6838 u128 128),(R (R (R (R Z2037 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2037 u8 8) u38 38) u48 48) u56 56)⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z7534 u111 111),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩,(R Z4362 u22 22)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4628,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1357,Z6030,Z1357,Z1357⟩,⟨Z2584,(R Z6996 u111 111),Z2584,Z2584⟩,⟨Z3593,(R (R Z7817 u104 104) u128 128),Z3593,Z3593⟩⟩,⟨⟨Z406,(R (R (R Z5091 u22 22) u78 78) u96 96),Z406,Z406⟩,⟨(R (R Z1547 u78 78) u96 96),Z6225,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2800,Z7134,Z2800,Z2800⟩,Z3860⟩,⟨⟨(R Z695 u16 16),Z5342,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1848,Z6729,Z1848,Z1848⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7280 u110 110),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,(R (R Z4212 u79 79) u96 96)⟩,⟨⟨(R (R Z1038 u88 88) u116 116),(R (R Z5659 u56 56) u96 96),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u108 Z2157 108),(R Z6860 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z3325,(R Z7566 u128 128),Z3325,Z3325⟩,Z4432⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4698,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1388 91),Z6068,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2639,(R Z7024 u110 110),Z2639,Z2639⟩,Z3641⟩,⟨⟨Z469,(R Z5124 u78 78),Z469,Z469⟩,⟨(R u24 Z1617 24),(R Z6382 u111 111),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2850,(R Z7161 u110 110),Z2850,Z2850⟩,(R Z4058 u76 76)⟩,⟨⟨(R Z904 u22 22),Z5409,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u101 Z1895 101),Z6754,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z3123 57),(R Z7352 u128 128),(R u57 Z3123 57),(R u57 Z3123 57)⟩,Z4275⟩,⟨⟨Z1148,Z5767,Z1148,Z1148⟩,⟨(R u112 (R u108 Z2255 108) 112),Z6891,(R u112 (R u108 Z2255 108) 112),(R u112 (R u108 Z2255 108) 112)⟩,⟨Z3380,(R Z7710 u104 104),Z3380,Z3380⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4548 u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R Z5869 u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R (R Z2350 u38 38) u48 48),Z6921,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨Z3456,(R (R Z7754 u110 110) u111 111),Z3456,Z3456⟩⟩,⟨⟨(R Z166 u8 8),(R (R (R Z4917 u56 56) u76 76) u78 78),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1470,Z6130,Z1470,Z1470⟩,⟨(R u37 Z2703 37),Z7058,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3742⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z5179 u56 56) u78 78),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1761,Z6590,Z1761,Z1761⟩,⟨(R u121 Z2938 121),(R Z7209 u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4126 u78 78)⟩,⟨⟨Z930,(R (R Z5462 u22 22) u96 96),Z930,Z930⟩,⟨(R u37 Z1971 37),(R Z6800 u110 110),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z3202,Z7519,Z3202,Z3202⟩,(R (R Z4327 u22 22) u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4586,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1330,Z5985,Z1330,Z1330⟩,⟨Z2541,(R Z6958 u128 128),Z2541,Z2541⟩,⟨Z3547,(R Z7789 u111 111),Z3547,Z3547⟩⟩,⟨⟨Z300,(R (R (R Z5058 u22 22) u78 78) u79 79),Z300,Z300⟩,⟨Z1510,Z6194,Z1510,Z1510⟩,⟨Z2786,Z7118,Z2786,Z2786⟩,Z3816⟩,⟨⟨(R Z670 u79 79),(R Z5318 u22 22),(R Z670 u79 79),(R Z670 u79 79)⟩,⟨Z1819,(R Z6683 u111 111),Z1819,Z1819⟩,⟨(R u57 Z2956 57),(R Z7257 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R (R Z4174 u56 56) u78 78)⟩,⟨⟨Z985,(R Z5508 u22 22),Z985,Z985⟩,⟨(R u121 Z2102 121),(R Z6843 u111 111),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z3265,(R (R Z7540 u104 104) u110 110),Z3265,Z3265⟩,Z4382⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4640,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z1369 27),Z6035,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2588 u116 116),(R Z7001 u104 104),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3603,(R Z7846 u111 111),Z3603,Z3603⟩⟩,⟨⟨Z429,(R (R Z5097 u22 22) u78 78),Z429,Z429⟩,⟨(R (R Z1552 u78 78) u96 96),Z6258,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2804,(R Z7139 u110 110),Z2804,Z2804⟩,Z3868⟩,⟨⟨Z744,(R (R Z5369 u56 56) u96 96),Z744,Z744⟩,⟨(R u37 Z1879 37),Z6737,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7310,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,(R (R Z4240 u56 56) u79 79)⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R Z5713 u56 56) u96 96),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R Z2168 u110 110),(R Z6871 u110 110),(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨Z3339,(R Z7692 u111 111),Z3339,Z3339⟩,Z4452⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4708,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1393 91),(R Z6072 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2645 u116 116),(R Z7029 u111 111),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3660⟩,⟨⟨Z475,(R (R Z5134 u56 56) u78 78),Z475,Z475⟩,⟨Z1659,(R Z6502 u104 104),Z1659,Z1659⟩,⟨Z2856,(R (R Z7166 u111 111) u128 128),Z2856,Z2856⟩,(R (R Z4080 u76 76) u96 96)⟩,⟨⟨(R Z909 u22 22),(R (R Z5427 u22 22) u56 56),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u101 Z1899 101),(R Z6759 u111 111),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z3138 121),(R Z7357 u111 111),(R u121 Z3138 121),(R u121 Z3138 121)⟩,Z4294⟩,⟨⟨(R u24 (R u21 Z1152 21) 24),Z5778,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u108 Z2263 108),(R Z6896 u111 111),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3386,(R Z7721 u110 110),Z3386,Z3386⟩,Z4504⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4560,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5954,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2354 u38 38),(R Z6926 u110 110),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3489,(R Z7761 u111 111),Z3489,Z3489⟩⟩,⟨⟨(R u72 Z186 72),(R (R Z4956 u22 22) u76 76),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1489,(R Z6138 u104 104),Z1489,Z1489⟩,⟨(R u101 Z2729 101),Z7065,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3749⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z5187 u56 56) u78 78),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1773,(R (R Z6608 u104 104) u110 110),Z1773,Z1773⟩,⟨(R u121 Z2942 121),Z7238,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4135 u78 78)⟩,⟨⟨Z934,(R Z5471 u22 22),Z934,Z934⟩,⟨(R u101 Z1996 101),(R Z6805 u128 128),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z3208 u110 110) u128 128),(R Z7523 u104 104),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩,(R Z4346 u22 22)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4604,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1347,(R Z5998 u104 104),Z1347,Z1347⟩,⟨(R u52 Z2554 52),(R Z6986 u110 110),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3564,(R (R Z7805 u104 104) u110 110),Z3564,Z3564⟩⟩,⟨⟨(R Z326 u5 5),(R Z5078 u78 78),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1519,(R Z6202 u104 104),Z1519,Z1519⟩,⟨Z2792,(R Z7123 u111 111),Z2792,Z2792⟩,Z3823⟩,⟨⟨Z679,(R Z5325 u22 22),Z679,Z679⟩,⟨Z1825,Z6717,Z1825,Z1825⟩,⟨(R u121 Z2976 121),Z7263,(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R Z4182 u78 78)⟩,⟨⟨(R u52 (R u24 Z1002 24) 52),(R Z5582 u56 56),(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,⟨Z2117,(R Z6848 u104 104),Z2117,Z2117⟩,⟨(R (R Z3285 u48 48) u56 56),(R (R Z7545 u104 104) u128 128),(R (R Z3285 u48 48) u56 56),(R (R Z3285 u48 48) u56 56)⟩,(R Z4408 u56 56)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4680 u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z1379 91),Z6046,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2592,Z7007,Z2592,Z2592⟩,Z3616⟩,⟨⟨(R u65 Z443 65),(R (R Z5101 u22 22) u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1565 27),Z6282,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2829 u56 56),(R Z7144 u128 128),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3880⟩,⟨⟨(R u65 Z859 65),Z5379,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1885 37),(R Z6742 u110 110),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z3052,Z7318,Z3052,Z3052⟩,(R Z4252 u79 79)⟩,⟨⟨Z1138,(R (R Z5739 u56 56) u96 96),Z1138,Z1138⟩,⟨(R Z2194 u44 44),(R Z6876 u111 111),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3353,(R Z7699 u110 110),Z3353,Z3353⟩,Z4460⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4716 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z1398 27),Z6090,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u52 Z2651 52),(R Z7036 u128 128),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3668⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R (R Z5144 u56 56) u78 78) u96 96),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6522,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u128 128),Z7174,(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128)⟩,(R Z4098 u76 76)⟩,⟨⟨Z914,(R Z5440 u22 22),Z914,Z914⟩,⟨(R u101 Z1904 101),Z6765,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z3150 121),(R (R Z7371 u104 104) u110 110),(R u121 Z3150 121),(R u121 Z3150 121)⟩,(R Z4300 u56 56)⟩,⟨⟨Z1193,(R Z5784 u56 56),Z1193,Z1193⟩,⟨(R u37 Z2278 37),Z6901,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3415,(R Z7732 u128 128),Z3415,Z3415⟩,(R Z4518 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4572,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5960,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2404 u48 48),(R Z6931 u128 128),(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3517,(R (R Z7771 u104 104) u111 111),Z3517,Z3517⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4980 u76 76) u96 96),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1498 u85 85),(R Z6150 u111 111),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2740 101),Z7085,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3756⟩,⟨⟨(R Z639 u5 5),(R (R Z5204 u56 56) u79 79),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1801,(R Z6621 u104 104),Z1801,Z1801⟩,⟨Z2946,(R Z7243 u111 111),Z2946,Z2946⟩,(R (R Z4146 u78 78) u96 96)⟩,⟨⟨(R u27 Z945 27),(R Z5494 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R Z2032 u38 38) u48 48) u56 56),(R Z6833 u110 110),(R (R (R Z2032 u38 38) u48 48) u56 56),(R (R (R Z2032 u38 38) u48 48) u56 56)⟩,⟨Z3219,Z7529,Z3219,Z3219⟩,(R (R Z4355 u22 22) u56 56)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4612,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1353,Z6018,Z1353,Z1353⟩,⟨Z2566,(R Z6991 u128 128),Z2566,Z2566⟩,⟨Z3574,(R (R Z7810 u104 104) u111 111),Z3574,Z3574⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5085 u78 78),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1526 u22 22),(R Z6212 u110 110),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2796,Z7128,Z2796,Z2796⟩,Z3840⟩,⟨⟨Z689,Z5334,Z689,Z689⟩,⟨(R u52 Z1834 52),(R Z6723 u104 104),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u121 Z2980 121),(R Z7269 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R Z4198 u79 79)⟩,⟨⟨Z1018,(R Z5613 u56 56),Z1018,Z1018⟩,⟨(R Z2141 u44 44),Z6854,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z3318,(R (R Z7556 u110 110) u128 128),Z3318,Z3318⟩,Z4416⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4688,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1383 91),Z6062,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u52 Z2600 52),(R Z7013 u104 104),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3633⟩,⟨⟨Z459,(R Z5115 u78 78),Z459,Z459⟩,⟨(R u91 Z1592 91),Z6366,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2837,(R Z7150 u104 104),Z2837,Z2837⟩,Z3890⟩,⟨⟨Z883,Z5403,Z883,Z883⟩,⟨(R u101 Z1891 101),(R Z6747 u128 128),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z3100 u116 116) u128 128),(R Z7345 u104 104),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩,Z4266⟩,⟨⟨(R (R Z1142 u85 85) u88 88),(R (R Z5749 u56 56) u96 96),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u112 (R u108 Z2250 108) 112),Z6884,(R u112 (R u108 Z2250 108) 112),(R u112 (R u108 Z2250 108) 112)⟩,⟨Z3373,(R Z7704 u128 128),Z3373,Z3373⟩,(R Z4470 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4724,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1402 27),Z6096,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u52 Z2661 52),Z7043,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3691⟩,⟨⟨(R Z510 u78 78),(R Z5152 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1726,(R Z6538 u104 104),Z1726,Z1726⟩,⟨(R u57 Z2925 57),(R Z7180 u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩,(R (R Z4106 u56 56) u76 76)⟩,⟨⟨Z921,(R (R Z5450 u22 22) u56 56),Z921,Z921⟩,⟨(R (R Z1957 u104 104) u110 110),(R Z6773 u110 110),(R (R Z1957 u104 104) u110 110),(R (R Z1957 u104 104) u110 110)⟩,⟨Z3161,(R (R Z7376 u104 104) u128 128),Z3161,Z3161⟩,Z4308⟩,⟨⟨(R (R Z1197 u85 85) u88 88),(R Z5813 u56 56),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u37 Z2291 37),Z6908,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3434,Z7738,Z3434,Z3434⟩,(R Z4530 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4542 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u24 (R Z1223 u22 22) 24) u56 56),(R Z5863 u56 56),(R (R u24 (R Z1223 u22 22) 24) u56 56),(R (R u24 (R Z1223 u22 22) 24) u56 56)⟩,⟨(R (R Z2325 u110 110) u111 111),Z6915,(R (R Z2325 u110 110) u111 111),(R (R Z2325 u110 110) u111 111)⟩,⟨Z3446,(R Z7745 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R Z162 u8 8),(R (R (R Z4906 u22 22) u76 76) u78 78),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1446 u76 76) u96 96),Z6106,(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩,⟨(R (R u52 Z2670 52) u56 56),Z7051,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3713⟩,⟨⟨(R u91 Z554 91),(R Z5163 u78 78),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1752,(R Z6572 u104 104),Z1752,Z1752⟩,⟨(R u121 Z2933 121),Z7205,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4116 u76 76)⟩,⟨⟨Z927,(R (R Z5459 u22 22) u96 96),Z927,Z927⟩,⟨(R u37 Z1962 37),Z6796,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z3179,(R Z7396 u128 128),Z3179,Z3179⟩,(R Z4320 u22 22)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4580,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1324,Z5966,Z1324,Z1324⟩,⟨(R u121 Z2529 121),(R Z6954 u111 111),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3525,(R Z7785 u110 110),Z3525,Z3525⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R (R Z5017 u56 56) u76 76),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1504,Z6170,Z1504,Z1504⟩,⟨(R (R Z2778 u22 22) u38 38),Z7092,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3811⟩,⟨⟨(R (R Z665 u78 78) u79 79),(R Z5314 u22 22),(R (R Z665 u78 78) u79 79),(R (R Z665 u78 78) u79 79)⟩,⟨Z1815,(R Z6662 u110 110),Z1815,Z1815⟩,⟨(R u57 Z2952 57),(R Z7251 u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4166 u78 78)⟩,⟨⟨(R u91 Z977 91),(R (R Z5505 u22 22) u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u57 Z2067 57),Z6839,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z3259 u128 128),Z7536,(R Z3259 u128 128),(R Z3259 u128 128)⟩,(R Z4368 u22 22)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4632,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1358,Z6032,Z1358,Z1358⟩,⟨Z2585,Z6998,Z2585,Z2585⟩,⟨Z3595,(R (R Z7834 u110 110) u111 111),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5092 u22 22) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1548 u96 96),Z6237,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2801,Z7135,Z2801,Z2801⟩,Z3861⟩,⟨⟨Z739,(R Z5348 u56 56),Z739,Z739⟩,⟨(R u108 Z1853 108),(R Z6730 u128 128),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7282 u110 110) u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,(R Z4222 u79 79)⟩,⟨⟨(R (R Z1040 u88 88) u116 116),(R Z5668 u56 56),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u108 Z2158 108),(R Z6861 u104 104),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z3326,Z7688,Z3326,Z3326⟩,Z4436⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4700,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z1389 91),(R Z6069 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2641 u116 116),(R Z7025 u110 110),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3642⟩,⟨⟨Z471,(R Z5125 u78 78),Z471,Z471⟩,⟨(R u24 Z1621 24),Z6390,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2853,(R (R Z7162 u110 110) u128 128),Z2853,Z2853⟩,(R Z4072 u76 76)⟩,⟨⟨(R Z905 u22 22),(R Z5412 u56 56),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u101 Z1896 101),Z6755,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z3132 121),Z7353,(R u121 Z3132 121),(R u121 Z3132 121)⟩,Z4276⟩,⟨⟨(R u24 (R u21 Z1149 21) 24),Z5774,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u108 Z2257 108),Z6892,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3382,(R (R Z7711 u104 104) u128 128),Z3382,Z3382⟩,(R Z4498 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4550 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R Z5870 u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨(R (R Z2351 u38 38) u48 48),Z6922,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨Z3460,(R Z7756 u110 110),Z3460,Z3460⟩⟩,⟨⟨(R Z167 u8 8),(R (R Z4919 u76 76) u78 78),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1476,Z6133,Z1476,Z1476⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7060 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3743⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z5180 u78 78),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1762,Z6596,Z1762,Z1762⟩,⟨(R u121 Z2939 121),Z7212,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4127 u78 78)⟩,⟨⟨Z931,(R (R Z5463 u22 22) u96 96),Z931,Z931⟩,⟨(R u37 Z1972 37),(R Z6801 u111 111),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z3205 u110 110) u128 128),Z7520,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩,(R (R Z4328 u22 22) u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4587,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1331,Z5990,Z1331,Z1331⟩,⟨(R u52 Z2545 52),Z6982,(R u52 Z2545 52),(R u52 Z2545 52)⟩,⟨Z3548,(R (R Z7790 u111 111) u128 128),Z3548,Z3548⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R (R Z5069 u56 56) u78 78) u79 79),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1512,Z6196,Z1512,Z1512⟩,⟨Z2788,Z7119,Z2788,Z2788⟩,Z3817⟩,⟨⟨Z676,(R Z5321 u22 22),Z676,Z676⟩,⟨(R u52 Z1821 52),Z6713,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u121 Z2973 121),(R Z7259 u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R (R Z4176 u56 56) u78 78)⟩,⟨⟨Z989,(R (R Z5538 u56 56) u96 96),Z989,Z989⟩,⟨(R u121 Z2106 121),Z6845,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3268,(R (R Z7541 u104 104) u111 111),Z3268,Z3268⟩,Z4386⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4674,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z1372 27),Z6036,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2589 u116 116),(R Z7003 u110 110),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3604⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5098 u22 22) u56 56) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1554 27),(R Z6261 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2805,(R Z7140 u111 111),Z2805,Z2805⟩,Z3874⟩,⟨⟨(R Z745 u16 16),Z5376,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u37 Z1880 37),Z6738,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7311,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,(R Z4242 u79 79)⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z5716 u96 96),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨Z2170,(R Z6872 u110 110),Z2170,Z2170⟩,⟨Z3341,Z7694,Z3341,Z3341⟩,(R Z4454 u56 56)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4710 u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z1395 27),(R Z6078 u110 110),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2646,(R (R Z7030 u111 111) u128 128),Z2646,Z2646⟩,Z3661⟩,⟨⟨Z478,(R Z5136 u78 78),Z478,Z478⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6504 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2857,Z7170,Z2857,Z2857⟩,(R Z4082 u76 76)⟩,⟨⟨Z910,(R Z5431 u22 22),Z910,Z910⟩,⟨(R u101 Z1901 101),Z6761,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z3142 121),Z7359,(R u121 Z3142 121),(R u121 Z3142 121)⟩,Z4296⟩,⟨⟨(R u24 Z1158 24),(R Z5779 u56 56),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u112 (R u108 Z2266 108) 112),Z6898,(R u112 (R u108 Z2266 108) 112),(R u112 (R u108 Z2266 108) 112)⟩,⟨Z3388,(R (R Z7722 u110 110) u128 128),Z3388,Z3388⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4566,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5956,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2355 u38 38) u48 48),(R Z6927 u111 111),(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨Z3491,(R (R Z7762 u111 111) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R Z191 u76 76),(R (R (R Z4962 u22 22) u56 56) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1494 u85 85),(R Z6145 u110 110),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2732 101),Z7066,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3750⟩,⟨⟨Z618,(R (R Z5188 u56 56) u78 78),Z618,Z618⟩,⟨Z1787,(R (R Z6610 u104 104) u111 111),Z1787,Z1787⟩,⟨(R u121 Z2943 121),Z7239,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4138 u78 78)⟩,⟨⟨Z935,(R Z5472 u22 22),Z935,Z935⟩,⟨(R u101 Z1997 101),Z6829,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z3209 u110 110),(R Z7525 u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩,(R Z4348 u22 22)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4606 u56 56),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1350,(R Z6000 u104 104),Z1350,Z1350⟩,⟨(R u52 Z2556 52),(R Z6987 u111 111),(R u52 Z2556 52),(R u52 Z2556 52)⟩,⟨Z3569,(R (R Z7806 u104 104) u110 110),Z3569,Z3569⟩⟩,⟨⟨(R u72 Z332 72),(R Z5082 u78 78),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1521 u22 22),(R Z6203 u104 104),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2793,Z7125,Z2793,Z2793⟩,Z3824⟩,⟨⟨Z680,Z5327,Z680,Z680⟩,⟨(R u52 Z1828 52),Z6720,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u121 Z2977 121),(R Z7264 u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4184 u78 78)⟩,⟨⟨Z1003,Z5588,Z1003,Z1003⟩,⟨Z2122,(R Z6850 u110 110),Z2122,Z2122⟩,⟨(R (R Z3288 u48 48) u56 56),(R (R Z7552 u110 110) u111 111),(R (R Z3288 u48 48) u56 56),(R (R Z3288 u48 48) u56 56)⟩,Z4410⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4682,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z1380 91),Z6047,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2593 u116 116),(R Z7008 u128 128),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3619⟩,⟨⟨(R u65 Z447 65),(R Z5107 u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1566 27),(R Z6289 u128 128),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2830 u56 56),(R (R Z7146 u104 104) u110 110),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3881⟩,⟨⟨(R u65 Z866 65),Z5380,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6743 u111 111),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u52 Z3070 52),(R Z7319 u128 128),(R u52 Z3070 52),(R u52 Z3070 52)⟩,(R Z4254 u22 22)⟩,⟨⟨Z1139,(R (R Z5743 u56 56) u96 96),Z1139,Z1139⟩,⟨(R u108 Z2198 108),(R (R Z6877 u111 111) u128 128),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3357,(R Z7700 u111 111),Z3357,Z3357⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4718 u56 56),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z1399 27),Z6092,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u52 Z2655 52),Z7037,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3670⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z5145 u78 78) u96 96),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6527,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R (R (R Z2910 u88 88) u104 104) u116 116) u128 128),Z7177,(R (R (R (R Z2910 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2910 u88 88) u104 104) u116 116) u128 128)⟩,(R Z4100 u76 76)⟩,⟨⟨Z916,(R Z5441 u22 22),Z916,Z916⟩,⟨(R u101 Z1937 101),Z6768,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z3155,(R (R Z7372 u104 104) u111 111),Z3155,Z3155⟩,Z4302⟩,⟨⟨Z1194,(R Z5785 u56 56),Z1194,Z1194⟩,⟨(R u37 Z2281 37),Z6903,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3417,(R Z7733 u104 104),Z3417,Z3417⟩,(R Z4520 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4574 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5961,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2406 u48 48),Z6949,(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3519,(R Z7773 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z247,(R Z4981 u76 76),Z247,Z247⟩,⟨(R Z1499 u85 85),Z6157,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2753,Z7086,Z2753,Z2753⟩,Z3763⟩,⟨⟨(R Z640 u5 5),(R (R (R Z5211 u22 22) u79 79) u96 96),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1808,(R Z6622 u104 104),Z1808,Z1808⟩,⟨(R u57 Z2947 57),Z7245,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4148 u78 78) u96 96)⟩,⟨⟨(R u27 Z954 27),(R (R Z5495 u22 22) u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u48 48),(R Z6834 u111 111),(R (R (R Z2033 u8 8) u38 38) u48 48),(R (R (R Z2033 u8 8) u38 38) u48 48)⟩,⟨Z3221,(R Z7530 u128 128),Z3221,Z3221⟩,(R Z4358 u22 22)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4614,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1354,Z6020,Z1354,Z1354⟩,⟨Z2573,Z6992,Z2573,Z2573⟩,⟨Z3575,(R (R (R Z7811 u104 104) u111 111) u128 128),Z3575,Z3575⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5088 u22 22) u78 78),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1533,(R Z6214 u111 111),Z1533,Z1533⟩,⟨Z2797,(R Z7129 u104 104),Z2797,Z2797⟩,Z3841⟩,⟨⟨Z690,Z5337,Z690,Z690⟩,⟨(R u52 Z1837 52),(R Z6725 u110 110),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u121 Z2981 121),(R Z7270 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4202 u79 79)⟩,⟨⟨Z1029,Z5615,Z1029,Z1029⟩,⟨(R u108 Z2145 108),(R Z6855 u128 128),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z3319,(R Z7559 u111 111),Z3319,Z3319⟩,Z4424⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4690,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z1384 91),Z6063,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u52 Z2604 52),(R Z7014 u104 104),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3635⟩,⟨⟨Z462,(R (R Z5116 u78 78) u96 96),Z462,Z462⟩,⟨(R u91 Z1597 91),(R Z6369 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2839,(R (R Z7151 u104 104) u128 128),Z2839,Z2839⟩,Z3891⟩,⟨⟨Z887,(R Z5404 u56 56),Z887,Z887⟩,⟨(R u101 Z1892 101),Z6748,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z3105,(R Z7347 u110 110),Z3105,Z3105⟩,(R Z4270 u96 96)⟩,⟨⟨(R (R Z1144 u85 85) u88 88),(R Z5757 u56 56),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u108 Z2251 108),Z6885,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3375,(R (R Z7706 u104 104) u110 110),Z3375,Z3375⟩,(R Z4472 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4726,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1404 27),(R Z6098 u128 128),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u52 Z2662 52),Z7044,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3692⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z5153 u56 56) u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R Z1733 u38 38),(R Z6548 u110 110),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u57 Z2929 57),(R Z7182 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4108 u56 56) u76 76)⟩,⟨⟨Z922,(R Z5452 u22 22),Z922,Z922⟩,⟨Z1958,(R Z6774 u111 111),Z1958,Z1958⟩,⟨Z3172,(R (R Z7383 u110 110) u111 111),Z3172,Z3172⟩,Z4310⟩,⟨⟨(R (R Z1198 u85 85) u88 88),(R Z5853 u56 56),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u37 Z2294 37),(R Z6909 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3437,Z7739,Z3437,Z3437⟩,(R Z4532 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4544 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R Z5864 u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨Z2339,(R Z6916 u128 128),Z2339,Z2339⟩,⟨Z3447,(R Z7746 u104 104),Z3447,Z3447⟩⟩,⟨⟨(R Z163 u8 8),(R (R (R Z4910 u76 76) u78 78) u96 96),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1447,Z6114,Z1447,Z1447⟩,⟨(R (R u52 Z2673 52) u56 56),Z7054,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3716⟩,⟨⟨(R u91 Z558 91),(R (R Z5168 u56 56) u78 78),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1759,(R Z6582 u111 111),Z1759,Z1759⟩,⟨(R u121 Z2934 121),Z7206,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4120 u76 76)⟩,⟨⟨Z928,(R (R (R Z5460 u22 22) u56 56) u96 96),Z928,Z928⟩,⟨(R u37 Z1969 37),Z6797,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z3180,Z7512,Z3180,Z3180⟩,(R Z4324 u22 22)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4582,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1328,Z5968,Z1328,Z1328⟩,⟨(R u121 Z2532 121),Z6956,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3545,(R (R Z7786 u110 110) u128 128),Z3545,Z3545⟩⟩,⟨⟨(R u72 Z285 72),(R Z5020 u76 76),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1506,Z6172,Z1506,Z1506⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z7093,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3813⟩,⟨⟨(R (R Z666 u78 78) u79 79),(R (R Z5316 u22 22) u96 96),(R (R Z666 u78 78) u79 79),(R (R Z666 u78 78) u79 79)⟩,⟨Z1817,(R Z6665 u110 110),Z1817,Z1817⟩,⟨(R u57 Z2953 57),Z7254,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4168 u78 78)⟩,⟨⟨(R u91 Z980 91),(R Z5506 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2096 121),(R Z6840 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z3260 u111 111) u128 128),Z7537,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩,Z4374⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4636 u56 56),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u27 Z1365 27),Z6033,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2586,Z6999,Z2586,Z2586⟩,⟨Z3598,(R (R Z7835 u110 110) u111 111),Z3598,Z3598⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z5093 u22 22) u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6249,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2802,(R Z7136 u128 128),Z2802,Z2802⟩,Z3863⟩,⟨⟨Z740,(R Z5359 u56 56),Z740,Z740⟩,⟨(R u108 Z1859 108),Z6731,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7285 u111 111),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,(R Z4230 u79 79)⟩,⟨⟨(R (R Z1041 u88 88) u116 116),Z5670,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u108 Z2159 108),(R (R Z6862 u104 104) u128 128),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z3331,(R Z7689 u104 104),Z3331,Z3331⟩,Z4448⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4702,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z1390 91),(R Z6070 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2642 u116 116),(R (R Z7026 u110 110) u128 128),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3645⟩,⟨⟨Z472,(R (R Z5127 u78 78) u96 96),Z472,Z472⟩,⟨(R u24 Z1624 24),Z6395,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2854,(R Z7164 u111 111),Z2854,Z2854⟩,(R Z4074 u76 76)⟩,⟨⟨(R Z906 u22 22),(R Z5413 u56 56),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u101 Z1897 101),(R Z6756 u104 104),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z3136 121),(R Z7354 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩,Z4290⟩,⟨⟨(R u24 (R u21 Z1150 21) 24),(R Z5775 u56 56),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u112 (R u108 Z2260 108) 112),(R Z6893 u104 104),(R u112 (R u108 Z2260 108) 112),(R u112 (R u108 Z2260 108) 112)⟩,⟨Z3384,(R (R Z7718 u110 110) u111 111),Z3384,Z3384⟩,(R Z4500 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4552 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1254,(R Z5871 u56 56),Z1254,Z1254⟩,⟨(R Z2352 u48 48),Z6923,(R Z2352 u48 48),(R Z2352 u48 48)⟩,⟨Z3462,(R (R Z7758 u110 110) u128 128),Z3462,Z3462⟩⟩,⟨⟨(R u72 Z173 72),(R (R Z4948 u56 56) u76 76),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1477,Z6134,Z1477,Z1477⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7062 u110 110),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3746⟩,⟨⟨(R Z589 u44 44),(R (R Z5183 u56 56) u78 78),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1763,(R (R Z6605 u104 104) u110 110),Z1763,Z1763⟩,⟨(R u121 Z2940 121),Z7213,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R Z4132 u22 22) u78 78)⟩,⟨⟨Z932,(R (R Z5469 u22 22) u56 56),Z932,Z932⟩,⟨(R u37 Z1973 37),Z6803,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z3206 u128 128),(R Z7521 u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩,(R Z4330 u22 22)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4588,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1344,Z5994,Z1344,Z1344⟩,⟨(R u52 Z2552 52),Z6983,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3550,(R Z7795 u128 128),Z3550,Z3550⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z5073 u22 22) u78 78),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1513,Z6198,Z1513,Z1513⟩,⟨Z2790,(R Z7120 u104 104),Z2790,Z2790⟩,Z3820⟩,⟨⟨Z677,(R Z5322 u22 22),Z677,Z677⟩,⟨Z1822,Z6714,Z1822,Z1822⟩,⟨(R u121 Z2974 121),(R Z7260 u111 111),(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R Z4178 u78 78)⟩,⟨⟨Z992,(R Z5547 u56 56),Z992,Z992⟩,⟨(R u121 Z2109 121),Z6846,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z3271,(R Z7543 u104 104),Z3271,Z3271⟩,Z4398⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4676,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u27 Z1377 27),Z6038,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2590 u116 116),(R Z7004 u111 111),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3613⟩,⟨⟨(R u65 Z437 65),(R (R Z5099 u22 22) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1558 27),(R Z6262 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2806,Z7142,Z2806,Z2806⟩,Z3875⟩,⟨⟨(R Z749 u16 16),Z5377,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u37 Z1882 37),Z6739,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7312 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,(R Z4244 u79 79)⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z5721 u56 56) u96 96),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨Z2188,(R (R Z6873 u110 110) u128 128),Z2188,Z2188⟩,⟨Z3351,(R Z7696 u128 128),Z3351,Z3351⟩,(R Z4456 u56 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4712 u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z1396 27),(R Z6082 u111 111),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u52 Z2649 52),Z7034,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3663⟩,⟨⟨Z484,(R (R Z5138 u78 78) u96 96),Z484,Z484⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6509 u110 110),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2858,(R Z7171 u128 128),Z2858,Z2858⟩,(R Z4084 u76 76)⟩,⟨⟨Z911,(R (R Z5432 u22 22) u96 96),Z911,Z911⟩,⟨(R u101 Z1902 101),Z6762,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z3143 121),(R Z7362 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩,(R Z4298 u56 56)⟩,⟨⟨(R u21 Z1160 21),Z5780,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u108 (R Z2273 u76 76) 108),Z6899,(R u108 (R Z2273 u76 76) 108),(R u108 (R Z2273 u76 76) 108)⟩,⟨Z3390,(R (R Z7726 u111 111) u128 128),Z3390,Z3390⟩,(R Z4514 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4568,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5957,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2401,Z6929,Z2401,Z2401⟩,⟨Z3495,(R Z7767 u128 128),Z3495,Z3495⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4963 u22 22) u76 76),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1495 u85 85),(R Z6146 u110 110),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2734 101),(R Z7067 u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3752⟩,⟨⟨Z621,(R (R Z5189 u56 56) u78 78),Z621,Z621⟩,⟨Z1788,(R (R Z6612 u104 104) u111 111),Z1788,Z1788⟩,⟨(R u121 Z2944 121),(R Z7240 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4140 u78 78)⟩,⟨⟨Z936,(R Z5478 u22 22),Z936,Z936⟩,⟨(R u101 Z2000 101),Z6830,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R (R Z3210 u110 110) u128 128),(R Z7526 u111 111),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩,(R Z4352 u22 22)⟩⟩,⟨⟨⟨Z35,(R Z4608 u56 56),Z35,Z35⟩,⟨Z1351,(R Z6005 u110 110),Z1351,Z1351⟩,⟨(R u52 Z2557 52),Z6989,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3570,(R (R (R Z7807 u104 104) u110 110) u128 128),Z3570,Z3570⟩⟩,⟨⟨(R Z352 u79 79),(R Z5083 u78 78),(R Z352 u79 79),(R Z352 u79 79)⟩,⟨(R Z1524 u22 22),(R Z6209 u110 110),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2794,Z7126,Z2794,Z2794⟩,Z3825⟩,⟨⟨Z681,Z5328,Z681,Z681⟩,⟨(R u52 Z1830 52),Z6721,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u121 Z2978 121),(R (R Z7266 u104 104) u110 110),(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R Z4188 u78 78)⟩,⟨⟨(R u52 Z1005 52),(R Z5599 u96 96),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z2135,(R Z6851 u111 111),Z2135,Z2135⟩,⟨(R (R Z3290 u48 48) u56 56),(R Z7554 u110 110),(R (R Z3290 u48 48) u56 56),(R (R Z3290 u48 48) u56 56)⟩,Z4412⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4684,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1381 91),Z6057,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2594,(R (R Z7010 u104 104) u110 110),Z2594,Z2594⟩,Z3620⟩,⟨⟨(R u65 Z450 65),(R Z5110 u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1570 27),Z6357,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2831 u56 56),(R (R Z7147 u104 104) u111 111),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3887⟩,⟨⟨(R u65 Z872 65),Z5381,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 Z1889 101),Z6745,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z3075 u44 44),Z7343,(R Z3075 u44 44),(R Z3075 u44 44)⟩,(R Z4256 u22 22)⟩,⟨⟨Z1140,(R (R Z5747 u56 56) u96 96),Z1140,Z1140⟩,⟨(R u108 Z2205 108),Z6881,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3359,Z7702,Z3359,Z3359⟩,Z4464⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4720 u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z1400 27),Z6093,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u52 Z2656 52),Z7039,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3689⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z5146 u78 78) u96 96),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6534,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R (R (R Z2911 u88 88) u104 104) u116 116) u128 128),Z7178,(R (R (R (R Z2911 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2911 u88 88) u104 104) u116 116) u128 128)⟩,(R Z4102 u76 76)⟩,⟨⟨Z918,(R Z5442 u22 22),Z918,Z918⟩,⟨(R u101 Z1938 101),Z6769,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z3158,(R Z7374 u104 104),Z3158,Z3158⟩,Z4304⟩,⟨⟨(R (R Z1195 u85 85) u88 88),Z5788,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u37 Z2284 37),Z6906,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3432,(R Z7735 u110 110),Z3432,Z3432⟩,(R Z4522 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4575 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5962,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u57 Z2490 57),Z6950,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3521,(R Z7774 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4988 u76 76),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1500,Z6158,Z1500,Z1500⟩,⟨Z2758,(R Z7087 u104 104),Z2758,Z2758⟩,Z3783⟩,⟨⟨(R Z643 u5 5),(R (R Z5221 u22 22) u79 79),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1812,(R Z6624 u104 104),Z1812,Z1812⟩,⟨(R u57 Z2949 57),(R Z7247 u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z4152 u78 78)⟩,⟨⟨(R u91 Z964 91),(R Z5496 u22 22),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6836,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z3237,(R Z7531 u104 104),Z3237,Z3237⟩,(R Z4359 u22 22)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4616,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1355,Z6021,Z1355,Z1355⟩,⟨Z2574,(R Z6993 u104 104),Z2574,Z2574⟩,⟨Z3578,(R Z7815 u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5089 u22 22) u78 78),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1535,(R Z6216 u111 111),Z1535,Z1535⟩,⟨Z2798,(R Z7131 u110 110),Z2798,Z2798⟩,Z3854⟩,⟨⟨Z691,Z5338,Z691,Z691⟩,⟨(R Z1840 u44 44),(R Z6726 u111 111),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u121 Z2982 121),(R (R Z7271 u104 104) u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩,(R Z4206 u79 79)⟩,⟨⟨(R Z1036 u88 88),Z5616,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u108 Z2147 108),(R (R Z6857 u104 104) u110 110),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z3321,(R (R Z7560 u111 111) u128 128),Z3321,Z3321⟩,(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4692,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1385 91),Z6064,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2632,(R (R Z7015 u104 104) u128 128),Z2632,Z2632⟩,Z3637⟩,⟨⟨Z463,(R Z5117 u78 78),Z463,Z463⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z6370 u104 104),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2840,(R (R Z7158 u110 110) u111 111),Z2840,Z2840⟩,(R Z3959 u56 56)⟩,⟨⟨Z898,Z5405,Z898,Z898⟩,⟨(R u101 Z1893 101),Z6750,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u57 Z3110 57),(R Z7348 u111 111),(R u57 Z3110 57),(R u57 Z3110 57)⟩,(R Z4272 u96 96)⟩,⟨⟨(R (R Z1145 u85 85) u88 88),Z5760,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u108 Z2252 108),Z6887,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3376,(R (R Z7707 u104 104) u111 111),Z3376,Z3376⟩,Z4474⟩⟩,⟨⟨⟨Z139,Z4728,Z139,Z139⟩,⟨(R u91 Z1422 91),Z6101,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u52 Z2663 52),(R Z7045 u104 104),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3694⟩,⟨⟨(R u27 Z518 27),(R Z5154 u78 78),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1734 u38 38),(R Z6550 u111 111),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2930 121),(R Z7183 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4110 u76 76)⟩,⟨⟨Z924,(R (R Z5454 u22 22) u96 96),Z924,Z924⟩,⟨(R u37 Z1959 37),Z6776,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z3173,(R Z7385 u110 110),Z3173,Z3173⟩,Z4312⟩,⟨⟨(R Z1200 u85 85),Z5854,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z2296 37),(R Z6911 u110 110),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3439,(R Z7740 u128 128),Z3439,Z3439⟩,(R Z4536 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28846 ok28846)

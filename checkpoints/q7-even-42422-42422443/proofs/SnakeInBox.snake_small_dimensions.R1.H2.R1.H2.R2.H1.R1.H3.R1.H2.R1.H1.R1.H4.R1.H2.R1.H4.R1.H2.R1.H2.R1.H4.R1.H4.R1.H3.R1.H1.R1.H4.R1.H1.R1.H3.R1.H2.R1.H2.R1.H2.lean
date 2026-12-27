import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s11503 : Store4 := (node (node (node (node (node (lf 155655) (lf 69825364418591) (lf 120955809267754) (lf 155655)) (node (lf 6241361947) (lf 141304224653501) (lf 990888685380272154) (lf 6241361947)) (node (lf 105564995961004) (lf 3195211) (lf 8117450201319434911804) (lf 105564995961004)) (node (lf 745539) (lf 13959061546) (lf 745539) (lf 745539))) (node (node (lf 581639) (lf 130307766132901) (lf 114362363789380) (lf 581639)) (node (lf 52228882915351) (lf 3227907) (lf 1071971070859132954) (lf 52228882915351)) (node (lf 33539064422427) (lf 3211631) (lf 1044949475913433156) (lf 33539064422427)) (node (lf 15906513101) (lf 13960249412) (lf 15906513101) (lf 15906513101))) (node (node (lf 5570256915) (lf 1941613) (lf 1153042460416409692) (lf 5570256915)) (node (lf 8412490009117514285188) (lf 3490073) (lf 999913477492162596) (lf 8412490009117514285188)) (node (lf 680003) (lf 7379472334386467536924) (lf 1071971073811923014) (lf 680003)) (node (lf 14295802005) (lf 140752253354076) (lf 14295802005) (lf 14295802005))) (node (node (lf 32437539397651) (lf 110621361578709332567638062) (lf 9445579723841686962196) (lf 32437539397651)) (node (lf 4094009387) (lf 3391797) (lf 120960238452778) (lf 4094009387)) (node (lf 13423403202) (lf 8456634464) (lf 1071986467645800556) (lf 13423403202)) (node (lf 53332555816989) (lf 96767359172634) (lf 53332555816989) (lf 53332555816989)))) (node (node (node (lf 548899) (lf 1826974) (lf 108863463473222) (lf 548899)) (node (lf 51131384569877) (lf 139104060407996) (lf 9445579727140221845530) (lf 51131384569877)) (node (lf 483379) (lf 3375445) (lf 8560280145480326545468) (lf 483379)) (node (lf 1794253) (lf 15972810794) (lf 1794253) (lf 1794253))) (node (node (lf 1188989886728962054) (lf 61029942616135) (lf 1062957273729302596) (lf 1188989886728962054)) (node (lf 122056462254222) (lf 3383707) (lf 8707863086577828479002) (lf 122056462254222)) (node (lf 1540283) (lf 3391859) (lf 8191345268403510935620) (lf 1540283)) (node (lf 6375989319) (lf 13960265798) (lf 6375989319) (lf 6375989319))) (node (node (lf 10182981046451145187346) (lf 110016824881924623630630988) (lf 1153051256509431916) (lf 10182981046451145187346)) (node (lf 7046766629) (lf 3277083) (lf 8781695104366632828964) (lf 7046766629)) (node (lf 1613893) (lf 85768350122012) (lf 999920077514719324) (lf 1613893)) (node (lf 1736856) (lf 130857453863016) (lf 1736856) (lf 1736856))) (node (node (lf 10404369013426366930962) (lf 62129856946281) (lf 999913476418420756) (lf 10404369013426366930962)) (node (lf 7315234853) (lf 3178821) (lf 130855843250218) (lf 7315234853)) (node (lf 57729259987013) (lf 1704078) (lf 8781695135152958406748) (lf 57729259987013)) (node (lf 105181121531399715726917660) (lf 1153006176532693018) (lf 105181121531399715726917660) (lf 105181121531399715726917660)))) (node (node (node (lf 1335429) (lf 59930162520133) (lf 127555161145448) (lf 1335429)) (node (lf 14832345243) (lf 70927023808609) (lf 8707745992987516633114) (lf 14832345243)) (node (lf 93091568025198314593337364) (lf 3293533) (lf 8707863105269526151228) (lf 93091568025198314593337364)) (node (lf 6241755205) (lf 1704112) (lf 6241755205) (lf 6241755205))) (node (node (lf 630829) (lf 15638003880) (lf 120960238862428) (lf 630829)) (node (lf 12886196376) (lf 3195149) (lf 114360215486500) (lf 12886196376)) (node (lf 7084401006900703232156) (lf 3219847) (lf 9445723865418042146884) (lf 7084401006900703232156)) (node (lf 14027423944) (lf 14765654108) (lf 14027423944) (lf 14027423944))) (node (node (lf 7822122132367603810436) (lf 110016824868412175078228012) (lf 114359141744660) (lf 7822122132367603810436)) (node (lf 10994520702001000833058) (lf 3227941) (lf 891816085010481194) (lf 10994520702001000833058)) (node (lf 11953940565911115702338) (lf 864785693971841068) (lf 1153042464845594716) (lf 11953940565911115702338)) (node (lf 6241869851) (lf 140753461313646) (lf 6241869851) (lf 6241869851))) (node (node (lf 8043618172539944263818) (lf 13651140117477859147826) (lf 8707854076080038838292) (lf 8043618172539944263818)) (node (lf 130304812916909) (lf 3293509) (lf 999902483181191228) (lf 130304812916909)) (node (lf 14027399367) (lf 11812421658) (lf 14027399367) (lf 14027399367)) (node (lf 1135028616763637916) (lf 990882087505199140) (lf 1135028616763637916) (lf 1135028616763637916)))) (node (node (node (lf 11074183301) (lf 57731139018789) (lf 990895281644732476) (lf 11074183301)) (node (lf 14832345237) (lf 2105596) (lf 990906277566316570) (lf 14832345237)) (node (lf 11437260579666500304918) (lf 3178861) (lf 8117459212916736180292) (lf 11437260579666500304918)) (node (lf 761933) (lf 17181311104) (lf 761933) (lf 761933))) (node (node (lf 95668115988618) (lf 7315742763) (lf 130855843512430) (lf 95668115988618)) (node (lf 1351717) (lf 3326221) (lf 114361021792292) (lf 1351717)) (node (lf 17248559293) (lf 711654508803112988) (lf 990906280519106630) (lf 17248559293)) (node (lf 51132995510293) (lf 130855843250227) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 2080579607) (lf 62129856929895) (lf 999895884232376340) (lf 2080579607)) (node (lf 1417261) (lf 3195179) (lf 114362497417258) (lf 1417261)) (node (lf 8412670170696942895236) (lf 1026926275673751616) (lf 1153043564357222494) (lf 8412670170696942895236)) (node (lf 14967087323) (lf 882786900355088404) (lf 14967087323) (lf 14967087323))) (node (node (lf 1946378261) (lf 70926889492541) (lf 114359544397850) (lf 1946378261)) (node (lf 131403519221903) (lf 3227975) (lf 1044943977013116998) (lf 131403519221903)) (node (lf 1044949476249747652) (lf 13959987236) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 69825498701911) (lf 11812323370) (lf 69825498701911) (lf 69825498701911))))) (node (node (node (node (lf 286727) (lf 105785658228184424664121374) (lf 127552879132714) (lf 286727)) (node (lf 51131384569883) (lf 141304224522429) (lf 1062946279418331162) (lf 51131384569883)) (node (lf 105564995961000) (lf 3244363) (lf 8191237177614407335996) (lf 105564995961000)) (node (lf 876611) (lf 1703978) (lf 876611) (lf 876611))) (node (node (lf 13355835527) (lf 128108474179749) (lf 990899679691243588) (lf 13355835527)) (node (lf 10671579279) (lf 3318163) (lf 1153035864151949338) (lf 10671579279)) (node (lf 67624059232283) (lf 3285391) (lf 1062963874422947908) (lf 67624059232283)) (node (lf 14832738501) (lf 127556503011396) (lf 14832738501) (lf 14832738501))) (node (node (lf 10403094675) (lf 59930565189677) (lf 1062977064938602600) (lf 10403094675)) (node (lf 8412526040113556504708) (lf 3162395) (lf 1062963872275464228) (lf 8412526040113556504708)) (node (lf 811075) (lf 774704905331245084) (lf 1153035867104739398) (lf 811075)) (node (lf 121510330671253) (lf 127558247841886) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 32437673615379) (lf 1958122) (lf 936856484565254164) (lf 32437673615379)) (node (lf 7315234859) (lf 3408183) (lf 122059750096938) (lf 7315234859)) (node (lf 109964519030918) (lf 138546787582064) (lf 1153052360450244718) (lf 109964519030918)) (node (lf 51133398294557) (lf 882790198889971738) (lf 51133398294557) (lf 51133398294557)))) (node (node (node (lf 1161964990027153414) (lf 70925010329693) (lf 13960085646) (lf 1161964990027153414)) (node (lf 6241624093) (lf 1153060608667254972) (lf 936856484967907354) (lf 6241624093)) (node (lf 417827) (lf 3178845) (lf 8707854098070271393852) (lf 417827)) (node (lf 1925325) (lf 17180917802) (lf 1925325) (lf 1925325))) (node (node (lf 1171595) (lf 108807456308923179341512744) (lf 1071964472984059972) (lf 1171595)) (node (lf 12953297049) (lf 3178761) (lf 8707908122574102265882) (lf 12953297049)) (node (lf 68723570860085) (lf 3506547) (lf 8560280149878373056580) (lf 68723570860085)) (node (lf 7449731143) (lf 127556637229126) (lf 7449731143) (lf 7449731143))) (node (node (lf 10182981059645553156114) (lf 110016824881924623630630956) (lf 792718206744870932) (lf 10182981059645553156114)) (node (lf 128104984289445) (lf 3293467) (lf 103365904662570) (lf 128104984289445)) (node (lf 97926681115943860034904130) (lf 85770363387932) (lf 1044956073788506204) (lf 97926681115943860034904130)) (node (lf 14228717720) (lf 140753058660456) (lf 14228717720) (lf 14228717720))) (node (node (lf 120409073901723) (lf 70926084202605) (lf 1044949472692207636) (lf 120409073901723)) (node (lf 7315365933) (lf 3195205) (lf 140751448047658) (lf 7315365933)) (node (lf 4899528773) (lf 15838855276) (lf 8781713149551467921500) (lf 4899528773)) (node (lf 105181121517887267174711324) (lf 96768030261284) (lf 105181121517887267174711324) (lf 105181121517887267174711324)))) (node (node (node (lf 1204359) (lf 59930430971973) (lf 129754184401004) (lf 1204359)) (node (lf 121506572230805) (lf 70927023808577) (lf 936857584479551514) (lf 121506572230805)) (node (lf 103915996881045) (lf 3211615) (lf 9445777904215524180028) (lf 103915996881045)) (node (lf 7315497029) (lf 14765391964) (lf 7315497029) (lf 7315497029))) (node (node (lf 147339658756124) (lf 128108407095464) (lf 122059750490206) (lf 147339658756124)) (node (lf 12886179992) (lf 3244301) (lf 999889283538305060) (lf 12886179992)) (node (lf 9298023808193998979228) (lf 3416479) (lf 9445732872617296904260) (lf 9298023808193998979228)) (node (lf 1712332) (lf 14899871838) (lf 1712332) (lf 1712332))) (node (node (lf 7822230220957885309074) (lf 110016824881924623227781164) (lf 891809493175287828) (lf 7822230220957885309074)) (node (lf 10994736874783114616866) (lf 3309861) (lf 1071960072789655594) (lf 10994736874783114616866)) (node (lf 8412670172896167502018) (lf 900814491930394668) (lf 1044957173300133982) (lf 8412670172896167502018)) (node (lf 6376087635) (lf 738671712278970388) (lf 6376087635) (lf 6376087635))) (node (node (lf 8043618171440365453450) (lf 7852564533) (lf 936838892781600794) (lf 8043618171440365453450)) (node (lf 130304812884133) (lf 3342661) (lf 114362364067908) (lf 130304812884133)) (node (lf 14027399365) (lf 13959905306) (lf 14027399365) (lf 14027399365)) (node (lf 1135028616360984732) (lf 1044925283033743396) (lf 1135028616360984732) (lf 1135028616360984732)))) (node (node (node (lf 13221666949) (lf 64328745918533) (lf 1044938477173276732) (lf 13221666949)) (node (lf 14832607389) (lf 17249042624) (lf 999913476821073946) (lf 14832607389)) (node (lf 4362543157) (lf 3244397) (lf 8707755023276515573828) (lf 4362543157)) (node (lf 893005) (lf 13960183868) (lf 893005) (lf 893005))) (node (node (lf 1204243) (lf 8255299691) (lf 140751448162432) (lf 1204243)) (node (lf 10773132750418941878306) (lf 3227925) (lf 936856485638996004) (lf 10773132750418941878306)) (node (lf 17248559281) (lf 711654509474201628) (lf 999913479773864006) (lf 17248559281)) (node (lf 12544308438262509879316) (lf 15973613678) (lf 12544308438262509879316) (lf 12544308438262509879316))) (node (node (lf 1253401) (lf 62129856897071) (lf 1044931880506163220) (lf 1253401)) (node (lf 33538124898341) (lf 3244331) (lf 990900775847247914) (lf 33538124898341)) (node (lf 8412670172895966150788) (lf 109959619412040) (lf 1062977069367787624) (lf 8412670172895966150788)) (node (lf 14832853147) (lf 114359142563860) (lf 14832853147) (lf 14832853147))) (node (node (lf 33537051025429) (lf 70926889361469) (lf 1062934181702877210) (lf 33537051025429)) (node (lf 106114751783081) (lf 3293511) (lf 1062958375522631750) (lf 106114751783081)) (node (lf 630851) (lf 127554355527716) (lf 630851) (lf 630851)) (node (lf 53332690001951) (lf 103363622961194) (lf 53332690001951) (lf 53332690001951))))) (node (node (node (node (lf 286739) (lf 1827034) (lf 140747018862634) (lf 286739)) (node (lf 4093878293) (lf 139104127525053) (lf 7231970438291049119770) (lf 4093878293)) (node (lf 105564995944616) (lf 3293515) (lf 9445615774628938547260) (lf 105564995944616)) (node (lf 876635) (lf 15570108458) (lf 876635) (lf 876635))) (node (node (lf 2751668231) (lf 130307497435301) (lf 999906878946000964) (lf 2751668231)) (node (lf 14966579355) (lf 3326211) (lf 8560280126788628873242) (lf 14966579355)) (node (lf 34638576050203) (lf 3309935) (lf 1071971073677705284) (lf 34638576050203)) (node (lf 15906480325) (lf 129755526299716) (lf 15906480325) (lf 15906480325))) (node (node (lf 1220629) (lf 68726792478765) (lf 1153049057486176360) (lf 1220629)) (node (lf 8412526040113757855876) (lf 3195163) (lf 1071971071530221604) (lf 8412526040113757855876)) (node (lf 1614019) (lf 9297933718055750565916) (lf 8707854103567829532742) (lf 1614019)) (node (lf 120960574849172) (lf 129757271130206) (lf 120960574849172) (lf 120960574849172))) (node (node (lf 10404368998033204142098) (lf 16040935598) (lf 936857584076898324) (lf 10404368998033204142098)) (node (lf 4094009381) (lf 3309885) (lf 127557308317738) (lf 4094009381)) (node (lf 13356253318) (lf 138546921832560) (lf 8560289170271767347292) (lf 13356253318)) (node (lf 105181121531399715726983244) (lf 114359545217050) (lf 105181121531399715726983244) (lf 105181121531399715726983244)))) (node (node (node (lf 1106053) (lf 1876069) (lf 120958091378780) (lf 1106053)) (node (lf 10537361557) (lf 70927023726687) (lf 8117450182627737239578) (lf 10537361557)) (node (lf 417811) (lf 3195229) (lf 9445723861019995635772) (lf 417811)) (node (lf 1925339) (lf 12617908284) (lf 1925339) (lf 1925339))) (node (node (lf 1269899) (lf 15638233288) (lf 1153029266276876356) (lf 1269899)) (node (lf 10604478616) (lf 3227913) (lf 8781713113267584204826) (lf 10604478616)) (node (lf 95509714830349899919622172) (lf 3252619) (lf 8707854102468317904964) (lf 95509714830349899919622172)) (node (lf 7449862223) (lf 129755660517446) (lf 7449862223) (lf 7449862223))) (node (node (lf 117110136316053) (lf 110016382146554406048989228) (lf 936833394820726804) (lf 117110136316053)) (node (lf 32438613270563) (lf 3326235) (lf 13960085546) (lf 32438613270563)) (node (lf 11953868503918762827842) (lf 85770363469852) (lf 1062970472298020956) (lf 11953868503918762827842)) (node (lf 1794139) (lf 130857722298476) (lf 1794139) (lf 1794139))) (node (node (lf 6862900449933387776138) (lf 70926084202601) (lf 1062963871201722388) (lf 6862900449933387776138)) (node (lf 103915728511141) (lf 3227973) (lf 1062977062656868394) (lf 103915728511141)) (node (lf 7047028807) (lf 107762072190996) (lf 9445795937305731367006) (lf 7047028807)) (node (lf 995415378645057692) (lf 846766899429081124) (lf 995415378645057692) (lf 995415378645057692)))) (node (node (node (lf 1335431) (lf 59930430971941) (lf 130853696028782) (lf 1335431)) (node (lf 121508719730843) (lf 70926889394241) (lf 8560181047596826542106) (lf 121508719730843)) (node (lf 12617949348) (lf 3318163) (lf 9445795918614033694780) (lf 12617949348)) (node (lf 630853) (lf 14899609694) (lf 630853) (lf 630853))) (node (node (lf 86871016292486) (lf 1925227) (lf 127557308629096) (lf 86871016292486)) (node (lf 1335331) (lf 3260685) (lf 1044925280483098660) (lf 1335331)) (node (lf 12953559217) (lf 864785690951942188) (lf 8707908145663846449220) (lf 12953559217)) (node (lf 1712328) (lf 15570960488) (lf 1712328) (lf 1712328))) (node (node (lf 7822230220957683957892) (lf 1135037413930401964) (lf 114361021661204) (lf 7822230220957683957892)) (node (lf 10994736881380318609451) (lf 3326245) (lf 1153024867290284074) (lf 10994736881380318609451)) (node (lf 7822338331541218279556) (lf 94566053969964) (lf 1062971571809648734) (lf 7822338331541218279556)) (node (lf 8255168603) (lf 81373390258196) (lf 8255168603) (lf 8255168603))) (node (node (lf 8043618172539877081226) (lf 2072701) (lf 96767358353434) (lf 8043618172539877081226)) (node (lf 1433647) (lf 3162439) (lf 114362498285638) (lf 1433647)) (node (lf 15638012101) (lf 127553684439066) (lf 15638012101) (lf 15638012101)) (node (lf 1826911) (lf 1062939681543258148) (lf 1826911) (lf 1826911)))) (node (node (node (lf 13221798021) (lf 59930162274341) (lf 1153024868230365244) (lf 13221798021)) (node (lf 121508719730837) (lf 2105536) (lf 1044949473094860826) (lf 121508719730837)) (node (lf 3825639449) (lf 3309933) (lf 990906280384888900) (lf 3825639449)) (node (lf 14027432133) (lf 127555966140476) (lf 14027432133) (lf 14027432133))) (node (node (lf 1812111379) (lf 7449960491) (lf 1044956069359321180) (lf 1812111379)) (node (lf 10773348923201055662114) (lf 3277077) (lf 936857585150640164) (lf 10773348923201055662114)) (node (lf 565315) (lf 711654511487467548) (lf 1044949476047650886) (lf 565315)) (node (lf 14832804037) (lf 17181573248) (lf 14832804037) (lf 14832804037))) (node (node (lf 1261038683667218452) (lf 110621361578709332567834702) (lf 1062946279015677972) (lf 1261038683667218452)) (node (lf 3020251173) (lf 3309867) (lf 999907975236206634) (lf 3020251173)) (node (lf 98530627489893313900199942) (lf 125351842578528) (lf 1071984268622545000) (lf 98530627489893313900199942)) (node (lf 14967070875) (lf 1044916486940721172) (lf 14967070875) (lf 14967070875))) (node (node (lf 51129237069845) (lf 68726792364093) (lf 891809493577941018) (lf 51129237069845)) (node (lf 106114751766697) (lf 3342663) (lf 120960239140956) (lf 106114751766697)) (node (lf 745549) (lf 13153894442) (lf 745549) (lf 745549)) (node (lf 69825498701855) (lf 107761669537834) (lf 69825498701855) (lf 69825498701855))))) (node (node (node (node (lf 548883) (lf 14967062686) (lf 107763951845444) (lf 548883)) (node (lf 6241361941) (lf 140754468831452) (lf 8707709964190497603610) (lf 6241361941)) (node (lf 434227) (lf 3342667) (lf 1153035866433650748) (lf 434227)) (node (lf 12175328519692063703106) (lf 15838576682) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 335897) (lf 1062977070777794724) (lf 1044942875219787844) (lf 335897)) (node (lf 14966579343) (lf 3514795) (lf 8707854079378573721626) (lf 14966579343)) (node (lf 67623924883483) (lf 3359091) (lf 1153035866970521668) (lf 67623924883483)) (node (lf 15906611405) (lf 130855037943876) (lf 15906611405) (lf 15906611405))) (node (node (lf 10182836931263069331474) (lf 68727060930661) (lf 1071986463216615532) (lf 10182836931263069331474)) (node (lf 1384489) (lf 3244315) (lf 1153035864823037988) (lf 1384489)) (node (lf 1630403) (lf 900805695837372444) (lf 8707863110767084290118) (lf 1630403)) (node (lf 1736904) (lf 129757942218856) (lf 1736904) (lf 1736904))) (node (node (lf 10404369013426501156891) (lf 1958062) (lf 990906277163663380) (lf 10404369013426501156891)) (node (lf 59927477723173) (lf 3350935) (lf 129756331606058) (lf 59927477723173)) (node (lf 1646665) (lf 1163306) (lf 8707908158857985982556) (lf 1646665)) (node (lf 105180088500219139439820828) (lf 1044919785475604506) (lf 105180088500219139439820828) (lf 105180088500219139439820828)))) (node (node (node (lf 1204357) (lf 57731139264549) (lf 122057603006558) (lf 1204357)) (node (lf 12684861595) (lf 2105473) (lf 8560172040397571784730) (lf 12684861595)) (node (lf 33538661720085) (lf 3277149) (lf 8560289152679581302844) (lf 33538661720085)) (node (lf 1679437) (lf 13154779204) (lf 1679437) (lf 1679437))) (node (node (lf 368669) (lf 15638233256) (lf 114362498007110) (lf 368669)) (node (lf 12886196380) (lf 3178765) (lf 891802890870800420) (lf 12886196380)) (node (lf 139101174472885) (lf 3187075) (lf 8781641078763290329156) (lf 139101174472885)) (node (lf 14027423944) (lf 140750776959046) (lf 14027423944) (lf 14027423944))) (node (node (lf 6641530511650192507012) (lf 110016824881924623630434348) (lf 96766955700244) (lf 6641530511650192507012)) (node (lf 58827831877675) (lf 3195173) (lf 127555160834090) (lf 58827831877675)) (node (lf 11953940561512800755778) (lf 1026906484464451612) (lf 1071977671552778332) (lf 11953940561512800755778)) (node (lf 6376104027) (lf 140753327095916) (lf 6376104027) (lf 6376104027))) (node (node (lf 8043492070650799079562) (lf 70926084186217) (lf 1071971070456479764) (lf 8043492070650799079562)) (node (lf 130304007577765) (lf 3260741) (lf 1071984262045827114) (lf 130304007577765)) (node (lf 7047028805) (lf 13959856148) (lf 7047028805) (lf 7047028805)) (node (lf 1135028616763703452) (lf 882795696448110628) (lf 1135028616763703452) (lf 1135028616763703452)))) (node (node (node (lf 1335443) (lf 64328477483045) (lf 882808890587643964) (lf 1335443)) (node (lf 12684861589) (lf 70926084087873) (lf 8707755000186771390490) (lf 12684861589)) (node (lf 12148048020) (lf 3309929) (lf 936857587298123844) (lf 12148048020)) (node (lf 7315628109) (lf 15839133804) (lf 7315628109) (lf 7315628109))) (node (node (lf 95667109314694) (lf 7449976939) (lf 129756331884652) (lf 95667109314694)) (node (lf 2885984291) (lf 3293453) (lf 1071946878649974820) (lf 2885984291)) (node (lf 141300197728433) (lf 9297861658262689251352) (lf 8781713136357328388164) (lf 141300197728433)) (node (lf 1744981) (lf 15839395948) (lf 1744981) (lf 1744981))) (node (node (lf 7822230220957885309060) (lf 9298226494919463764140) (lf 990888684977618964) (lf 7822230220957885309060)) (node (lf 10994736881380184383522) (lf 3162411) (lf 114362363183146) (lf 10994736881380184383522)) (node (lf 8412634141899923931268) (lf 94566456623148) (lf 1071978771064406110) (lf 8412634141899923931268)) (node (lf 6376087579) (lf 96766956519444) (lf 6376087579) (lf 6376087579))) (node (node (lf 1286173) (lf 70926889492573) (lf 891797393312661530) (lf 1286173)) (node (lf 61026049810471) (lf 3211591) (lf 990900781484572742) (lf 61026049810471)) (node (lf 15638077641) (lf 11006197796) (lf 15638077641) (lf 15638077641)) (node (lf 53332690034775) (lf 1153011674090831908) (lf 53332690034775) (lf 53332690034775)))) (node (node (node (lf 1105927) (lf 130307766132933) (lf 891820487888912452) (lf 1105927)) (node (lf 1302559) (lf 17249042624) (lf 1062963871604375578) (lf 1302559)) (node (lf 1531963) (lf 3342701) (lf 999913479639646276) (lf 1531963)) (node (lf 14832771277) (lf 108864805060676) (lf 14832771277) (lf 14832771277))) (node (node (lf 1812127763) (lf 16040960235) (lf 1062970467868835932) (lf 1812127763)) (node (lf 8412526040113757855906) (lf 3408153) (lf 990906278237405220) (lf 8412526040113757855906)) (node (lf 581699) (lf 9297915703657241051164) (lf 1062963874557165638) (lf 581699)) (node (lf 14832803989) (lf 129757136912476) (lf 14832803989) (lf 14832803989))) (node (node (lf 1253525) (lf 110620845065368920025317422) (lf 7231970434992514236436) (lf 1253525)) (node (lf 59926403964965) (lf 3326251) (lf 1062958370958917674) (lf 59926403964965)) (node (lf 98531217785703672605851654) (lf 138546787516512) (lf 1153049061915361384) (lf 98531217785703672605851654)) (node (lf 1810525) (lf 1153002877997809684) (lf 1810525) (lf 1810525))) (node (node (lf 4093878299) (lf 141304224653533) (lf 114361021710362) (lf 4093878299)) (node (lf 97318457409704) (lf 3162443) (lf 122059750768734) (lf 97318457409704)) (node (lf 876621) (lf 13288128554) (lf 876621) (lf 876621)) (node (lf 52232909938719) (lf 13959807018) (lf 52232909938719) (lf 52232909938719))))))
set_option maxRecDepth 524288 in
private def p11503 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x27212ac16f02d614f2039c1db00e5063607080e50961051e0ca8081028e06262bd8032828f074404081e8826704d409941298312063412a40238046051a038c0a303b6024409480708587065403f8121091200ca122c5a3058609122e2c135027601b2088c5a3022204ba069c0b701a516a60eb82a482c705bc0b3816b02c614f2093c1cf047a049a2c8c0210995145604880a30b5200b2286c0a7007108861108507819608ba11fc23f04c514160d6859087eb05a40a7401182260042187c0eb061d068e0d681a282a306140a8433180120fd2097c199066104660c98119029d0456097811489ab08f406b4461847a1182265c1690249122615b823d09951186084810b01c2035a20ec0dd0b310c8e0cf81ae84bf08a412f42eb85d60c82168c2d105b507760bb857280db141c036858d0a1901b6283841d068614540da81dd0a0a01b423082b305da058419144618a0e0d0c28a85c109a90d0e0d081b280db01dc040808709121184051806c848f091c1a1425783d208d412b459582da16520eec5c3073501be0ee806e82b306940ac45c3833a05cc0d8459b839e049a225c16d0249041e139810681ab020422540d185ae15c406a80d1030a0014034410381ea040a067c28104a9033606680cf0b35170607185bf833600ca02cc171036900fe01f805900c900560728032801b003400a45bd8356057a155c2ab0051162609a858887eb0604003818307ea04842ddc2cb09970b7406b43f58242020c03441a3847a068a187c27d046e0cba0f2c09f063d054e0ba81bd02a5057e010815e829b053418781e487df028c18041af82e206ba129c0a70601092e176814a83470a3412e41638046058a0a9c1a302a5027604e800e843308641f783f304260fd210cc24b04320874221424b88520854213411781c6132a026c04d022d05fe125817f04a515be0ca8520868b05bc0b68516848f091c1a241f3831a098a027c019009d07be0f7818903e50cbe0cd856f0065081e09a810082570774052820680970cbc025812b03d516e613e81ea848b074412241e7829a0c3c0f3415d804205722c7c023006d08960e7858e803b00741124595827e16522dbc22b05460bea0f6c1ed03e6073413a82a50632093a2dac13b04fe0a7a2d9c08103a2079a037c08d014a01ba2d8c0dd016e00cc15082b28b5f029c015431f81ea00e216ac2d5063d1656092823705f1089611285948b5b02dc05e45ab83a20bfa12bc27504ad055e0d5815685c70c7417145a9802600aa2d3c23905490be617c81868b3f064c0a6432b83ae049e0d682a48127167c01940738126010c03940d3847a034a092c1ab065501460498050817f049409380be8b4b06fc007459f8222053a0abc23d05fd015e0d5859e80a706941128156801f015c00780528b07028c2c1432780f20c9a2c3c01b0b0d168e0c881b90299056600e822502b1167e10c81690b3d168617a82e88b3f053c11482e905ea057a155c2f50555091601e807d00c9090e0b5815e82a306e40cb8245048607ac18781508b3b02dc069459b80160c1a024c0b100b601222ccc0d30b2f0b7c183458b810200ca2c1c08d00dd15f6157803280db010c094806c8aeb07440334331810e00ca0a8c1b902a10cbe0e8832d807a01a2195c22902bd01be021806e862b03e401b430583ae0b82181c0f9007107fe0ff82a480a3010c0284301804600aa0a6c13d0299054609e8150829704f40a5414f827a053a0afc13f02bd057609f815c85cf02342c5400b85ce002a16fc2e705bd0b5617382d4859b0b9c16642ff86620bfa167c331059d0b9618a82e485430cb415042f9865a0be2152c32f054909c61958270830f0c0c0c342ff8602061a171c305030d0a9617f818680170a9400542a18542002a0b2c13d02de084c0c982e2828b05142c1402d805a15d2038c02d00e101b6016806c80e700b40394075805a01d20b0c16f0af9051e0a3816482b7051c0b0406f805a01ba0a9c14502a505660a2815a806b05140ac402b805600d22c2c1450b090b8603c803d05c200ca2c5c02b0b150c9618a83248b2b068c0a281bd02b5164614682608653038c1fd42e3829e04662bf824c818b09f40f440bf823209c419482e28023031400880be8a2716440d481ab0aad0b1619882c482ab05140ce815485630cc41584157828a00740ab432382ee144a187c30f06460bba2c5c0a30b15164e0bb81b4818309e413e8440802b005406042bb865a0aea161c2c3065e0ba201cc02b007116462a081ad0a75163e10581e88b1b067c0d942b985ce0ae2186c3310619162e02185748b13026c05942c986460b222c3c05f03820142188c31d062115be2b7824e8b0b006c0d181c302a90c7618a831c8b0700740ac433380be02ca183c307030d0ab619682ac864f00f403242eb86620baa170c0650ae20aba088c2b905ce0bca083c10702210aa6154832704e10b0619982e0854f0a9c16044cb81d6132a2c0c05f013202ca15ec323057915d60ed806e862f061c019857505fd0a8e15183168aff0c6c176c32d05d9058e0a38162806f00ac01b42d7865e0b5a2bec13d0326084c0a7457b856a15e6191830e85bb0a8c16e42d3862a0b4a16cc33105b10ca6199832885eb0cbc17a457785ae15d619782ae8ae706840d84571865e0b0a2b7c31d062a0ada168c32d05a1) (ReplayFast.packedGroup 6 0x4600883c8801b007c060802701fe004411b826b0912084c006858f0072028c01580ed006e09e418785d9092a12940d5802c806f1224109839c8057009c060801f001a1434244821304d600440ad83c2801b1224109820d04d6009c07f8011051e09040ca813d048e029c00680ed0b1a00dc1458279061e0d941468564801b09ac00681110055003600680fb06a20d5c1498354822303d4051826b046e0eac1e183750a0a075c2e58320806f1224109850f0a1206b40f1401f8022038c00f826b04de13ba00fc0e30712091c07580e3004e03fc0ca813d046e0444109814f03da0bc4174827504ee0c9417a812d006e143401c801f0146049423b832b09b904b607a8505025a164426e412d8b5e007c09284d109b6076404d82948223038c0088384818303fc0088111018209ac137858d025a15a413b8193047213ba060c111002209040a48227032a0304096814f02320bc411c831d02fe09e427784d3026a0862060c0c1091104460b2811104d608220b2c0e301d206540b28213029e0ba410482f50b2212ba0b2c0e900220dea088c0e301d2004401382530b1e082425984b501ea08dc28282eb02c103fe00880ff04de0ed207fc01104c60ed412781648023164c008407380460ea2008c011004e008c0b583a8802300441318073019603fc076839b070609e411c8193041a08ba07fc0cb004e03fc07c83ba8023098c03980cb004e09ac244820d014e06ec088830f03c606b4008839a837701cc13184890422086c1358237032a04f4133828d035a0d5c076839b04f2172414b831906360b5c0ea82a505da074c2cf81bb06120aa4230838084cf009c05383b284c7038c1c1424f84720e0a039c02700e6092607c826680e701cc1dd420981d2038c25b4073828e01cc24440a7814e0822123c023004d078e13b8195027a08dc1358297065e0c6418d82a505da078c2cf4011802211a20f6c195029e15fc124418b84c6062c0d9415b851a0d5a0a3c0e301d212c2098c167036902d609a8332804f009c0b381b5016904b610e8213099103f613b8296816b009c05a816b085d02d6013816702b501ce10e837880d7171c15b405580be06fc0e5402f8af207aa013c06b032a0154109814f05e20c7401780270aea16341f6826f07be0444220406b80aa00bc0ca8213029e0bc418e8575087609bc1f64055805e009c0ed83dd022210f42c681db086900be0718575080a06540178213029e0bc418e80e3004e09bc1ea83ff069e065413b8087049d00be07181db080500b60cf81ec804f0d9c2ba8195005e009c109814f05e20bcc18e82b9006601dc02a806d080a01fc045823907d211040c9804300e600b4035843b04ea0a5202ac26f049a05fc11c827907f5009e017836703b615d4222841b04f2100c11c80b5004e01540c9402783b60d9c2ba8445005e106c20180b5066603f421a8445083609e4120858d087a0a2c045805f067e009c19b40b5847209e40ca807701320234019832f087a0f9c15b8121028e0b94096405583b60d9c2ba802f0836090421a858d087a0a2c0458246805f0d9c01781db0aea065409a80ed012e044c099813104ea047c02a84030426053c178831d02fe09bc2024055803208e40c9820d0186005c05a805501ae06dc2e782da849308dc1358248852b067c0f8421984de05fc1ac829506b9040e042846a81830874109837a805f076c12081490aea065410c814f05e20c7416982dd018204d4081802f07da0f4c21d83df022217421e9c241029208641378400805f03040818195048205240ed8219029e0bc418e82270aea03a401783f307ee0f4c03b809b04de0fc413b824f82a20922060c195048205240ed8219029e0bcc15c82f1063a15d412780330182106421d806d011617462c68440883306540a782f3057200cc13784350836022c2c6843c818305fc20c843b00da1634060441984f209dc1cd858d0831040e0ca82410292076c10c814f05e20b74169831d044e15d409a8097005e0fb4200826f07ee040c202440187e6040c20143ed849a05fc11c83ff080a09dc1a7c58d080100be07483f307ee09bc017834e849f03a407583ec83db065409e826b046e093c197831b00ee0bb42e881ec81a313ac06884a28207037c08185ac8b9309e4042832e852f09ac2e4412d852e04b2244c26b0911176e0428032802303b400845d984f201fc19745d7826a175a2bac57506cf038c1b3457583b615d40b381b502de10d22bac1db027606542ba8213029e0bcc15c803300ee17640c9823907fe163405984010222017c1ea45d984ea04ec14f4575827610d4201858d087a04441ee85d90ae2017c05980b100ee025c046809f08360f9c09085748bb30654157803300ee0cca2ebc0ed02090c3e045830e83b7164c1b440d1824201fc068857c8207031c081409583b602540f84265831609922eac079065615f21fac19504260fd22dcc1b9039e16e20f7c1bf03dd174e04385a984ee0cba11dc1a90b51075611d81d50549137e04d81ee86230c440bf427d824e137a128c2cd00d107a602f80970226003a041c27d010607a20c9c193029e15fc12845d1836e167a2cdc2370b35173e176859e8b9b08dc0d582a48b9708dc0d582fe813b06fc04e45c9846e093a0a5c20d0295171e18e817e81bf08e406f859c891308dc08c409d8226)) (q (ReplayFast.packedGroup 6 0x1d609e81ad005a038429c802102b6152c11084bf018e126405180b5039a160c10280330b620adc01d82dd00e902d6051831f01fd02460c4836900f6060c00a800f051a07c4042c17903de0d6a00ac51701b6135c0ad8520801f0da403d83a1001e008c05a839b027a0a340ca8015099a13d40d6823d01c2034c04880a305ce1154042803306960cf40ff82ae81a7038411e847f043a075c0774015832a0e6c03d826d035a0da403880d309ca136423c822102d6075c03f84b103b20abc00a40d386d201c41cd807b04da0a3406f8221073603840ca8103018e124c0b580d30066052e08a814a81a70adc15782dd05ea034c2de410381c208f425e847303ae0484077c07f044d037e070824102f207bc1a980ef018e127404882e702060d1a05ac1290721003e007839b03060e8403d8369051e02d40d181e6816b04f41cd81a7032a06b411080df016a14e427084bf02d6008405b80c70932057c0e68583040a00cc15b82af05ba0bd4069824282bf08f42cc810904b6057a007c18903060e8403d81d303e2133427e818909ea06c417481cf02120bdc09e81ad0436008412181c304b6115407f805f001e12e20f8c3b103e603d41108383039e04f40d680ff06f1074e13683b4834f09b42a5802d09c9060e011836881b7088425d84d7035a14740e780230a2e04fc06d810f805a0e6a06dc4d703e6062407a80fe80f708fc1dd4001821e036c0eb8183024201ec19682cb00020b1a094c1a7050a026c078812903e102be07280ae832f039405a40c5832e03120d5c1ab03a501b60cc806c8107065c04141d3827e074a086c1990219014e0b3805303dd081e27e820b09fd0306060839a840b022c042846680030b4c15d800083cf0e6427e80b509fd070e04381658416073c0b241a381c213320b2c1b903cd0556142821081270654049411f80f2047a0a5c07900fe1132089c1790681030e02f81c30391013e0ba8164802f022c043808102aa068c22f400f8226025c027800f002e06dc0a580c281070744041415f85ee057a0f9c0f1040d076609f82a505ea0762036c08b00d9060e03d803d016e048415082c7065904660f98204801300240c181190179089e0348200818b022c062422580f200ca10ec47f0242133210dc4f502d613ca044c0890435033e07880ce840304fc10041e3832e078a0f3c19103cd00b60cc802c8437065c2dc40c781c2031a10cc13f0b95072e0408484809701ec0c8804a829b06440a64027804e109a0c3c24b030d03be1bd80ef0ab5070602f81c1039508460de84de80f308442c6807881db0a340d6822901da058a03cc07906e5084603c8087090201e404384990422170c246421180f2021c24c800d0686129a079c13905020a7a061c0f30185012e01e81d10372168c17482ef0ae20af42bc804a8413065c13b831103c5051611181750289015e0ca8056840308f40d5830682b709b40ad41fd81460c0a0e5c1750395044608884c483df0d140f741f98822164c20541ef84aa14820f6c1ed03de0d24100834c83df07f40fd834a83db0cec19c81f90679078e13b822483b309640af41b1827a0644093410d8116024a085c10b021a002a03ec19d0361011e03e804683ab01a41834157827e08ea084c13f02ad02fe08480be83a708f417c816282b7058c114815b05f506ee09f85cc834701bc24241558736068c278401b803605520d1c3430a2200342e185028327022c00a415582e607040aa41158b0202640c9811503dd030e00c8113018501a616682df00d1064e04c805f0b49000e14284de8003000c0004137826e0a22016c0e1005906260cc81950a3900d600d81c102ea00d2076c0ed05f5059606582230465054e111815281a7096c06941638042112a08fc03d0b6101d607d811f00e9056e19281a2829f036c09080fa828f00840d5859481fb065c07e413182c216842c8412d845209a40b680c9042a16dc2de412582da008406482ab0249046616a824c82230374274410580fe0052080c1990a9503fe11e80b7083903ee05b84d481f3075c03d8121016e08f406d85bb065903b6192825c812b0a0c04a40df831a0e6a06bc0d700fe022c25340d7890e020428540d1812e0cca04ec00d06d5012602f809c808f168c17782bd0372091401e809f0091009e0ed8027004b0d0c21a400181760004012804680d301a400280d6818f02dc16140b5832a02be045818900d9023e04b8135016501b613d8224804f00342218593004d00e604b80b4804f003421b401f819216b2006c027001a163c00f8167015e06d412a400d803e059c0da800d004e058c00f400d806e164c01c80cb004e03d400f800d032a13ac07185d700da03440b580a30602150a01cc0f5003e059c01c80c7036a051c0478379043a037c16885ac811f059c0da83828073007c0b38230803f009c1248037003e00341e8401f803e003401c808f015f164c01b80ae8183022c03f8498815f00341de408f806e0f2a01cc237042609a408c403782760a72016c127011615f2015c08f015d007e00f80e30711007e00680d901d6007c2e28100803f08dc071819501ea007c1238385042609a40a782f1064a0dfc0d5825e803f03ac07180e901b200342e2810501960dda006c0ff0262009c07f800d002303e413281b2801b007c0068011042609bc08c82390711) (ReplayFast.packedGroup 6 0xec41d983bb027e00b2028c515003100ae0d584e6802300442c68050804f00342954011836a05dc0b98171004e00ac008812b0b1a01ac00685190a5614a4076852e80d70034298402783be005c02880110b26170c015834300b20a1c0138069801a0e8a013c1df004e09bc13b836306be0a441b240518686010e14e8137053100ae1a1802b0b260f1a008c011003100ae2c68343077e005c0c58343070e0f341e281cf036a05c40cc834303560eb2013c1c5075e0f2c1c583d101de0f02012c19b0149006e070839a8033076c00c801b004a110a00dc0190822006403783690036003421340198056010c11f80270826006403e8027005609dc109826f01060e34028808b00d601a2041c26f042600ac13b806f002e103c0e7820b02de05840a682f1036e0c740f4809102fd00660138019073101f6013806f06d2006c2034027847e0064037836900360274214842d04de009c03783690056006c0458039082d009e03783690036006421684290056039c1fe401980de0da400d80270032020c2144019804e006411f809d0825009e120807d013a01bc1b4807d003600ac01380390302073c0628416812303a41f5407d80560da403781b3036a06c42088167042606f4086406f802e01bc048842500fa00ac00c841f035204fc0e783d90332021c11f81a30851024604a807d005600641b48593047e02741eb809d010e06e40e78191082210242098169042602440d48151015902562078083013901f602c8368805701bc015842301060274206406f86d205cc03e8368803300641b4402b8b1a0da2013c017084900661a1859300de010c053802b0b860464013809d0852066c00b802b013a107c21280c10032058c07681d707b20bdc21683e30562025404c84168233104420984090262101a037c04300dd029e191806f887e06742064043808601bc00b80a7084a170c21940e781c60722053c00d002e103a021c02b00de029c0e7819901ce010c2e18593084e0164060404388420464043808b01020f6c1cd804307c904662e083fe81cf0da42e182af035a073c0cc80590319029e0cc813d0b360ba40b0800d03f101be037808386860da2037c413013a10a42e18436805710e40158343088d00ae20a802b001a10aa015c5c30871005e0538083039606840158017039a101c0ee841102de01bc1eb85a305d20bd411f81af02321052037c083047e029c00b81cb033e05c420481cd00de0f840e8808303ba10440cc80e70829067e0418573039504660b184088107029c00b8083081201640e54083802e029c015840702d6005c0538413039a072c015840702560f840dd8081082602440cf402b8b86072a00bc1cb0b86029c0e58343013a073401581f5082e005c041812b07c5020e0e58343014e10a40e68181010500ae05381cb0686170c04e81a7039a029c0e585c3026a00ac1a18593013a0f8c0e88427085206640a381190855067600681b3033a108a0e6c0a7039a10c41a180a7039a10fc0e98423001a10320e9c0a7039a170c21841cd8b1a072e0538368839308e42d4415d80f2057423341c78332066c2a641c58ab20e641a185c30ada003429941bf868615620dec13901a106ee07183f8836306742034181806e06020d1c0a507f906061a18181036606740d1809d041604642124181868606042e1809d034f016420f41818686068c1a185c3013a10a4215818101c60ff20d1c4490b860034216419f8b261042073c1ab07f103060a3841e811f017c047839b0182039c01b85630a86065e11b813f062d060611b827704d6066407e832f063207840dd40eb8aaa00341c840e181c203aa089c1ef0225001e003818100c9064e16482b50b7d063611b81bb054a04f420f418781e60e6a077c19901dd06162ae80c90989060e0ba817b837a071a0afc1770a6903b611b826901d903ae1cd80eb09cd031604580c4810701a42bd808282bb021c040844c818b0314034414f8a7e0804273414b833216ca099c26f041103162bd80c4821b045c086838c812b067c04a412f8956058c24b40df8ace058c2a240b5833202d2004c17b001102b609e8186815306640c9409b89ce003426b40998336037a034c0eb0b7d01460758328809b04840344019813206fc02f8115003202b402880a88007026c0788285026616240268002825309fc14c4103861a074412b85aa81df073c0d540db81b6041206fc0eb0bb5036e2bb814e81ab075c0d540d380f2035205ac08103a208f4070812106620752021c04300e102be11e831f0b3902962d382af0b81024e0e281c8805f021c13b812f0ba60ad40c2802e8057029401540918426024a046c1d103750216042850100fe1232042c08b039501ee011839e80eb02340564071812e161a036c199015d005610f81750459003e1d9839106d201ec146800f002a04a41cd80710046021411081ad074206540c6806d09b211e4258816b020a0abc17a811502ba0d8422881fb060901b61b4801502520e6c03d828d001e01c40118085044206341d08195035a08f408180c70926052c0b58195027a00cc15782f5054a0d840fb815c802b060c00a84fd040e003c03d8369099a073c279819109ea06b4146823d02120c4c190820303ca098200ac36900f6060c00a818901220e6c03a84e109b201b40cb830b09620bd4110816309c9))) (q (q (ReplayFast.packedGroup 6 0x4429b84910b1a01640da852d0a36009c04a4003831e06ca000c001047e006c00c838300020c0c04f8315002608fc00b801106e60ecc1db81d7001a038c00182e107420e6c038836e800701fc090819300cd000600c80230022005400384a10a8204fc01080010a9e0664001809d08dd000e001839b012e00240788011000e1284000854f010206642a08021027e005405c800f09d204442d88113007601c2001c011000e1284000854f01020664007855d0a8205b4010813f002e155c0eb8015017206141dc80e5015201b405182b7055e0acc2b1846f05a615c4156813b00be00a4058809f000900060038541027e004425080170aae002400a80b9022a000c000400780220dcc00780150012007405c8011000e01dc03c808100fe0e6c09a800b024a016c059400b88ca045429c4007802a003c004801d0172005c289800b0a76001c0cc81950a72145c08a815508ca0e6c07c84d8800f005c29d81d70192136406e80b7047a036c019839b056e0abc09a80f105a60b742b882a5003e02ec2ce80fb000e050c0a08335042e03dc050811b017d002e00a800f0012007406480b9002e144c09f802100ae05b40b1822905ee0bec15882a300160414019839b01ba0ac401980d9002e014426b81d7034a055417f84e1046a033c275826d041608ac10681028017008409f800f002a002400e816305fa042c17b82d9059e0b14092817d006200141c180b701f6018c0054005807e0324193806500ce001402080bb017a09cc08e820f00ba0afc15382c1020e048c138401d8172005c008849d0aa614f409f8021003a04042b7811502aa11ac1cd80f909c90076008849d003a11ac04c84e4803b02e400e80170aa604542a5802b055e01ac019402b824e139200ec011093a01e4040846b022a152a004c0150172003c00b851300220074004855b093a154c29e819b046e03a40eb813f0432065c2ea82f7010211ac08a806e8013007400a80b9002e144c00880090a7e049402d802b038e04542c48083073500ae008849f002e00ac2aa4009819200440cd812d04d208dc07482150a76124c126800903ae0b8a00ec0150172003c00b8513002212842ab85410ac215740eb813f033603a410a80a308de04542a780810266023a00ac0170a26004400a801d0942155c2a0856103ae04fc00684e9004a149403c808108de030c2a7401d803a0054007802c8057075c015402d803201cc1da801700220dcc1d983b703ae051a00ec0150037066c1db4015802a06640ca801b098a153c00e8524803700541bc8199001e005c00d85490a72138401b810102b6154200dc195002e007409485170a3e15bc26b815b0a4d005600b801507060ecc00c83bb00e6008409f800f002e144c008823d005a00740948179003601540ad846b093a01e401e85d503ae03341288200805b08f40078053002e144c00880370036056c24e854b02ae02d4105830b0736052c0db815903d214840e1846a8037004425180d50abd005600780170022131423984c1097a0dec0eb81ab0961003e00b80490036088400a800f006e131a00dc049006a00bc008849f0ac214fc26181d7027e032c2eb84e70736006c11e807f005a01342a6814f02a606542914049806a012400a83b6800313a423780010735012601a80170092158400780370ac50126024813f006a00bc00b8011009e127c0078479094616d4079810f0931013e0248021027e02e401a802f002e144c0eb804f0736018406d80f9018e062408a846280c3026c00b800f006e13aa027c017009e026c079800f09d5013e06e80b7009e148c0ca814f05720b7c005803300c203ea027c01701e6003c0f9852701ea065407f4049806a005c008853f0926150426c80150a2e003c06381870a8500d60068035027e145c0c18035027e150402484bd01d20044249819b0a72020401982b7063a03f401b8542809300340278516806b003401780170a26004401a80490916013c2394049801a066c12081d7014a149425d82370136038c01285d5010201fc231851d00920e6a052c17502f607040eb801102ba009402784b0806b00340cd802f002203a401a84930a82145c11b85d502ea0cac2328585055e162c29c403581d200340cd802f002200d411282af014608dc2ea859b0916060c24c40a380220084250809d813213a201ac00d005e00d429281c108dd00d607480b9001a066c0088237006a118c245811502ae147404ac2af0b1500d611b8011006a070422640358336055c1578183006602041d8402f802e155c29d813f0042025427180170aaa066c075851f0aae038c01b81c504d602742608223028a054c01a81b70a9200bc234409d8336005c008849b01b60e6c09a809901a211a204cc011023d025600b80110936088427184c1002a147c00780c7030e06fa048c0df0ad502361e683ad078e0f3c1c3815b0789009e17a801102c6057c247808d004d022e12480188107158424f84e70aaa130c07c846c80fb028c00c406f8a96058c29c4011803207f400b801080d70374272405189820374271401180220ecc0088051006e006403983bd076a0eec0ad838280a30064008801701460fbc124851300a201ac1c1807307620ecc1dd8379047a0374057813f0332073c2cb406b8032004406585d7073601441108249002e141c111809b00e6) (ReplayFast.packedGroup 4 0x4e4023802b001e06a400640358032168c17785790112012c0074001808a0002006c5a7001900ce0438017003e00640b2802d032206e42d182ef0af2073c0f5827503be011403e80190292024c14d80ab03d9006600c85c30035000600080d28063000408b402f80020e32016c001073100ae000847c8053000422e4027800213ea011c00106e100860008396803f00041ca401d80020e4a00dc00107210066000838e802b000422b40138002116a008c00108b1003e0008482801b000423a400b8002133a004c001089d001e00084f6800b0004229400389f20006001800d00020d0c0458593002e163402c80430119000e00180010b860014071837c800b00042e183430749000e00085c30022000c0068005000e163404240078022001403c8003001a00042e1803906d9001600180010b86164c0348003001a000404585c3074e0064001819b00660abc17a800d0002170c0b1807a800700041a180030116164c00b80110b1a016400284ad0952125c09784a705ee073c084847a800b00042c683430022001403c80d7010200e423840058002164c002834300b2163409e80030116005c01982af05720bd404881d10012001c13e8546801300041a1808b0799001e01080010b260d0c00184cb040213b2002c0010686170c001808b0b26)) (q (ReplayFast.packedGroup 2 0x84005801c804301f403a400b8042002c04080228017073c0d48019003604f4012800f07ea164c005400f85de0bcc2bc82b903c616fc01681bd00610006000801d001b163400d400180360064000816b02de000e2c980028003005c00f801b0032168c17480330002064409e81cf02ca00b41a18035005e) (q (ReplayFast.packedGroup 1 0x6a40068015039e164c00983430052058417485a70011000e00b801f00360d0c00680190036017c010800b0056001c0138081001e0584001400b80be) (ReplayFast.packedGroup 0 0x2016400d40018002006c00c813d032a000c00280170022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11503 : (runProg 5 (evenMask 217) (s11503,get4 s11503 0) p11503).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h4 h6 h8 h68 h70 h80 h85 h103 h108 h112 h120 h123
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u6 (R u4 (R u1 Z36 1) 4) 6)
  have u72 := (R u8 Z353 8)
  have u7 := (R u8 (R u6 (R u4 Z354 4) 6) 8)
  have u16 := (R u8 (R u6 (R u4 Z364 4) 6) 8)
  have u24 := (R u8 (R u6 (R u4 Z365 4) 6) 8)
  have u40 := (R u8 (R u6 (R u4 Z366 4) 6) 8)
  have u27 := Z1360
  have u91 := Z1361
  have u92 := (R u123 (R u91 Z1382 91) 123)
  have u95 := (R u123 (R u91 Z1389 91) 123)
  have u75 := (R u123 (R u91 Z1392 91) 123)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s11503 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z2401,(R (R Z7101 u7 7) u85 85),(R u1 Z9 1)⟩,⟨(R u6 Z680 6),Z3199,(R Z7337 u24 24),(R u6 Z680 6)⟩,⟨(R (R Z1251 u72 72) u120 120),Z3663,Z7691,(R (R Z1251 u72 72) u120 120)⟩,⟨(R u37 Z1882 37),(R (R Z6417 u40 40) u85 85),(R u37 Z1882 37),(R u37 Z1882 37)⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),Z2580,(R (R Z7129 u7 7) u40 40),(R u4 (R u1 Z92 1) 4)⟩,⟨Z737,Z3321,(R Z7375 u40 40),Z737⟩,⟨Z1455,Z3820,(R Z7744 u40 40),Z1455⟩,⟨(R u101 Z1934 101),(R u123 (R Z6540 u40 40) 123),(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R u1 Z424 1),Z2753,(R Z7162 u7 7),(R u1 Z424 1)⟩,⟨Z932,Z3437,(R Z7541 u40 40),Z932⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5092,(R Z7774 u40 40),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u108 Z2158 108),(R u123 Z6672 123),(R u108 Z2158 108),(R u108 Z2158 108)⟩⟩,⟨⟨Z624,Z2830,Z7247,Z624⟩,⟨(R u6 Z1103 6),Z3564,(R (R Z7606 u40 40) u85 85),(R u6 Z1103 6)⟩,⟨(R (R (R Z1812 u103 103) u107 107) u115 115),(R (R (R Z5849 u112 112) u120 120) u127 127),(R Z7815 u40 40),(R (R (R Z1812 u103 103) u107 107) u115 115)⟩,⟨Z2333,(R (R Z7056 u7 7) u24 24),Z2333,Z2333⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z2433 u103 103) u107 107) u112 112) u127 127),(R (R Z7109 u7 7) u24 24),(R u1 Z17 1)⟩,⟨Z690,(R (R Z3209 u122 122) u125 125),Z7352,Z690⟩,⟨(R u57 (R u27 Z1267 27) 57),Z3707,Z7719,(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z1891 101),(R u123 (R Z6444 u85 85) 123),(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u4 (R Z165 u2 2) 4),Z2600,(R Z7134 u7 7),(R u4 (R Z165 u2 2) 4)⟩,⟨(R (R Z776 u75 75) u95 95),Z3341,Z7389,(R (R Z776 u75 75) u95 95)⟩,⟨(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125),Z3835,Z7754,(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125)⟩,⟨(R u37 Z1969 37),(R u123 (R Z6572 u40 40) 123),(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨(R Z481 u2 2),Z2774,(R Z7171 u7 7),(R Z481 u2 2)⟩,⟨(R u4 Z1005 4),Z3446,Z7562,(R u4 Z1005 4)⟩,⟨Z1712,(R (R Z5165 u107 107) u112 112),(R Z7803 u40 40),Z1712⟩,⟨(R (R (R u108 (R Z2272 u107 107) 108) u112 112) u124 124),(R u123 Z6696 123),(R (R (R u108 (R Z2272 u107 107) 108) u112 112) u124 124),(R (R (R u108 (R Z2272 u107 107) 108) u112 112) u124 124)⟩⟩,⟨⟨(R Z643 u5 5),Z2860,(R Z7267 u40 40),(R Z643 u5 5)⟩,⟨(R u6 Z1114 6),Z3632,(R (R Z7610 u40 40) u85 85),(R u6 Z1114 6)⟩,⟨Z1821,(R u123 (R (R Z6140 u7 7) u40 40) 123),Z7838,Z1821⟩,⟨Z2353,(R Z7067 u7 7),Z2353,Z2353⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z2547,(R (R Z7114 u7 7) u24 24),(R u65 Z22 65)⟩,⟨(R u80 Z701 80),Z3270,Z7359,(R u80 Z701 80)⟩,⟨Z1330,Z3747,Z7724,Z1330⟩,⟨(R u37 Z1910 37),(R u123 (R (R Z6464 u24 24) u40 40) 123),(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R u8 (R u6 Z263 6) 8),(R (R (R Z2698 u115 115) u120 120) u124 124),(R (R Z7146 u7 7) u40 40),(R u8 (R u6 Z263 6) 8)⟩,⟨(R (R u80 (R Z828 u72 72) 80) u112 112),Z3373,(R (R Z7493 u40 40) u85 85),(R (R u80 (R Z828 u72 72) 80) u112 112)⟩,⟨Z1547,Z3868,Z7758,Z1547⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),(R u123 (R Z6608 u40 40) 123),(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩⟩,⟨⟨Z507,Z2778,(R (R Z7219 u40 40) u85 85),Z507⟩,⟨(R Z1063 u5 5),Z3491,(R Z7579 u85 85),(R Z1063 u5 5)⟩,⟨(R Z1737 u2 2),(R Z5460 u120 120),(R Z7807 u40 40),(R Z1737 u2 2)⟩,⟨(R u37 Z2285 37),(R u123 Z6712 123),(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩,⟨⟨Z668,(R (R u57 Z2929 57) u59 59),Z7280,Z668⟩,⟨Z1136,Z3639,(R Z7638 u24 24),Z1136⟩,⟨(R u108 Z1849 108),(R u123 (R Z6248 u24 24) 123),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2379 u112 112),(R Z7089 u7 7),(R Z2379 u112 112),(R Z2379 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2557,(R Z7122 u7 7),(R u65 Z69 65)⟩,⟨(R u80 Z710 80),(R (R (R (R Z3311 u112 112) u120 120) u124 124) u127 127),(R Z7371 u40 40),(R u80 Z710 80)⟩,⟨(R (R u27 Z1377 27) u59 59),Z3810,Z7735,(R (R u27 Z1377 27) u59 59)⟩,⟨(R u37 (R u6 Z1914 6) 37),(R u123 (R Z6492 u24 24) 123),(R u37 (R u6 Z1914 6) 37),(R u37 (R u6 Z1914 6) 37)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R u37 Z2710 37),(R (R Z7150 u7 7) u40 40),(R (R Z350 u72 72) u103 103)⟩,⟨Z883,Z3380,(R (R Z7504 u24 24) u40 40),Z883⟩,⟨(R u80 Z1648 80),(R Z5065 u107 107),(R Z7770 u40 40),(R u80 Z1648 80)⟩,⟨Z2135,(R Z6621 u40 40),Z2135,Z2135⟩⟩,⟨⟨(R u27 Z518 27),Z2807,(R Z7233 u24 24),(R u27 Z518 27)⟩,⟨Z1095,Z3519,(R (R Z7597 u40 40) u85 85),Z1095⟩,⟨Z1762,(R Z5739 u120 120),(R Z7811 u40 40),Z1762⟩,⟨(R u101 Z2304 101),(R Z7043 u7 7),(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩,⟨⟨(R u6 Z676 6),Z3173,(R (R Z7324 u40 40) u85 85),(R u6 Z676 6)⟩,⟨Z1184,Z3645,(R Z7656 u24 24),Z1184⟩,⟨(R Z1867 u68 68),(R u123 (R Z6372 u40 40) 123),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2388,(R (R (R Z7095 u7 7) u24 24) u85 85),Z2388,Z2388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2406,(R (R Z7103 u7 7) u85 85),(R u1 Z10 1)⟩,⟨Z681,Z3200,(R Z7340 u24 24),Z681⟩,⟨(R (R Z1252 u72 72) u120 120),Z3665,Z7692,(R (R Z1252 u72 72) u120 120)⟩,⟨(R u37 Z1883 37),(R u123 (R (R Z6420 u40 40) u85 85) 123),(R u37 Z1883 37),(R u37 Z1883 37)⟩⟩,⟨⟨(R u65 Z127 65),Z2583,(R Z7131 u7 7),(R u65 Z127 65)⟩,⟨(R u80 Z752 80),Z3326,(R Z7376 u40 40),(R u80 Z752 80)⟩,⟨Z1457,Z3823,(R Z7745 u40 40),Z1457⟩,⟨(R u101 Z1936 101),(R u123 Z6556 123),(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R u65 Z437 65),Z2760,(R Z7167 u7 7),(R u65 Z437 65)⟩,⟨Z934,Z3441,(R Z7543 u40 40),Z934⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5098 u120 120),(R Z7775 u40 40),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2161,(R u123 Z6676 123),Z2161,Z2161⟩⟩,⟨⟨Z630,(R (R (R (R Z2853 u103 103) u115 115) u120 120) u127 127),(R Z7249 u40 40),Z630⟩,⟨(R u6 Z1105 6),Z3574,(R (R Z7607 u40 40) u85 85),(R u6 Z1105 6)⟩,⟨(R (R Z1814 u103 103) u115 115),(R (R Z5869 u120 120) u124 124),(R Z7817 u40 40),(R (R Z1814 u103 103) u115 115)⟩,⟨Z2336,(R Z7058 u7 7),Z2336,Z2336⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z2438,(R (R (R Z7110 u7 7) u24 24) u40 40),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u6 Z691 6),(R Z3210 u122 122),(R Z7354 u40 40),(R u6 Z691 6)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z3742,Z7720,(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z1892 101),(R u123 (R Z6448 u85 85) 123),(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z2670,(R Z7135 u7 7),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u80 Z815 80),Z3351,Z7392,(R u80 Z815 80)⟩,⟨Z1507,Z3840,Z7755,Z1507⟩,⟨(R u37 Z1970 37),(R u123 Z6588 123),(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨(R Z484 u2 2),Z2775,(R Z7176 u24 24),(R Z484 u2 2)⟩,⟨Z1028,Z3447,(R (R Z7567 u24 24) u85 85),Z1028⟩,⟨Z1733,(R (R Z5171 u107 107) u127 127),(R Z7804 u40 40),Z1733⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),(R u123 Z6700 123),(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩⟩,⟨⟨Z660,Z2861,(R Z7268 u40 40),Z660⟩,⟨(R u6 Z1115 6),Z3633,(R (R Z7611 u40 40) u85 85),(R u6 Z1115 6)⟩,⟨(R u4 Z1822 4),(R u123 (R Z6160 u7 7) 123),Z7840,(R u4 Z1822 4)⟩,⟨Z2354,(R (R Z7083 u7 7) u24 24),Z2354,Z2354⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2553,(R (R Z7115 u7 7) u24 24),(R u65 Z25 65)⟩,⟨Z704,Z3271,(R Z7362 u40 40),Z704⟩,⟨Z1350,Z3752,Z7729,Z1350⟩,⟨(R u37 Z1911 37),(R u123 (R Z6472 u24 24) 123),(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨(R u6 (R (R Z272 u2 2) u5 5) 6),(R (R Z2699 u120 120) u124 124),(R (R Z7147 u7 7) u40 40),(R u6 (R (R Z272 u2 2) u5 5) 6)⟩,⟨(R (R u80 (R Z829 u72 72) 80) u112 112),Z3375,(R Z7496 u85 85),(R (R u80 (R Z829 u72 72) 80) u112 112)⟩,⟨Z1552,Z3875,Z7762,Z1552⟩,⟨(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120),(R u123 (R Z6612 u40 40) 123),(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120)⟩⟩,⟨⟨Z508,Z2779,(R Z7229 u24 24),Z508⟩,⟨(R Z1065 u5 5),Z3495,(R Z7586 u85 85),(R Z1065 u5 5)⟩,⟨Z1759,(R Z5472 u127 127),(R Z7808 u40 40),Z1759⟩,⟨(R u37 Z2287 37),(R Z7039 u7 7),(R u37 Z2287 37),(R u37 Z2287 37)⟩⟩,⟨⟨Z669,(R u57 Z2955 57),(R Z7312 u40 40),Z669⟩,⟨Z1139,Z3641,(R (R Z7644 u24 24) u40 40),Z1139⟩,⟨(R u108 Z1855 108),(R u123 (R Z6264 u40 40) 123),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2381 u112 112),(R Z7091 u7 7),(R Z2381 u112 112),(R Z2381 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2558,(R Z7124 u7 7),(R u65 Z70 65)⟩,⟨(R u80 Z713 80),(R (R (R Z3313 u112 112) u124 124) u127 127),(R Z7372 u40 40),(R u80 Z713 80)⟩,⟨(R u27 Z1395 27),Z3813,Z7738,(R u27 Z1395 27)⟩,⟨(R u37 (R u6 Z1915 6) 37),(R u123 (R Z6504 u40 40) 123),(R u37 (R u6 Z1915 6) 37),(R u37 (R u6 Z1915 6) 37)⟩⟩,⟨⟨Z406,(R u37 Z2714 37),(R (R Z7151 u7 7) u40 40),Z406⟩,⟨(R Z904 u2 2),Z3415,(R Z7523 u40 40),(R Z904 u2 2)⟩,⟨(R u80 Z1652 80),(R Z5066 u112 112),(R Z7771 u40 40),(R u80 Z1652 80)⟩,⟨(R Z2140 u44 44),(R u123 (R Z6624 u40 40) 123),(R Z2140 u44 44),(R Z2140 u44 44)⟩⟩,⟨⟨Z565,Z2813,(R Z7234 u24 24),Z565⟩,⟨Z1100,Z3521,(R Z7599 u85 85),Z1100⟩,⟨Z1763,(R (R Z5785 u120 120) u127 127),(R Z7812 u40 40),Z1763⟩,⟨(R u101 Z2311 101),(R (R Z7045 u7 7) u40 40),(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨Z677,Z3174,(R Z7329 u85 85),Z677⟩,⟨Z1232,Z3649,(R Z7657 u24 24),Z1232⟩,⟨(R u37 Z1874 37),(R u123 Z6388 123),(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2389,(R (R Z7096 u7 7) u85 85),Z2389,Z2389⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z2429 u103 103) u107 107) u112 112) u127 127),(R (R Z7106 u7 7) u85 85),(R u1 Z15 1)⟩,⟨(R u6 Z688 6),Z3204,Z7343,(R u6 Z688 6)⟩,⟨(R (R Z1253 u72 72) u120 120),Z3668,Z7696,(R (R Z1253 u72 72) u120 120)⟩,⟨(R u37 Z1885 37),(R u123 (R Z6436 u85 85) 123),(R u37 Z1885 37),(R u37 Z1885 37)⟩⟩,⟨⟨(R u4 Z149 4),Z2586,(R Z7132 u7 7),(R u4 Z149 4)⟩,⟨(R u80 Z754 80),Z3327,Z7384,(R u80 Z754 80)⟩,⟨Z1461,Z3824,(R Z7746 u40 40),Z1461⟩,⟨(R u101 Z1937 101),(R u123 Z6560 123),(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z459,Z2762,(R Z7169 u7 7),Z459⟩,⟨Z935,Z3443,(R Z7544 u40 40),Z935⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5100,Z7784,(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2168 u105 105) u122 122),(R u123 Z6680 123),(R (R Z2168 u105 105) u122 122),(R (R Z2168 u105 105) u122 122)⟩⟩,⟨⟨(R Z640 u5 5),(R (R (R Z2855 u103 103) u115 115) u120 120),(R Z7257 u40 40),(R Z640 u5 5)⟩,⟨(R u6 Z1112 6),Z3603,(R (R Z7608 u40 40) u85 85),(R u6 Z1112 6)⟩,⟨(R (R (R Z1817 u103 103) u107 107) u115 115),(R (R Z5871 u120 120) u127 127),Z7833,(R (R (R Z1817 u103 103) u107 107) u115 115)⟩,⟨Z2350,(R (R Z7060 u7 7) u40 40),Z2350,Z2350⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z2541,(R (R Z7112 u7 7) u24 24),(R u65 Z19 65)⟩,⟨(R u80 Z698 80),Z3219,Z7356,(R u80 Z698 80)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z3743,Z7722,(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z1901 101),(R u123 (R Z6452 u24 24) 123),(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R (R Z2694 u115 115) u120 120) u124 124),(R Z7136 u7 7),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R u80 (R Z825 u72 72) 80) u112 112),Z3353,Z7395,(R (R u80 (R Z825 u72 72) 80) u112 112)⟩,⟨Z1524,Z3854,Z7756,Z1524⟩,⟨(R u37 Z1972 37),(R u123 Z6592 123),(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨Z501,Z2776,(R Z7180 u40 40),Z501⟩,⟨Z1047,Z3449,(R (R (R Z7570 u24 24) u40 40) u85 85),Z1047⟩,⟨(R Z1734 u2 2),(R (R Z5177 u112 112) u127 127),(R Z7805 u40 40),(R Z1734 u2 2)⟩,⟨Z2276,(R u123 Z6704 123),Z2276,Z2276⟩⟩,⟨⟨Z665,Z2864,(R Z7269 u40 40),Z665⟩,⟨Z1132,Z3635,(R Z7627 u85 85),Z1132⟩,⟨(R u4 Z1828 4),(R u123 Z6196 123),Z7847,(R u4 Z1828 4)⟩,⟨(R Z2377 u112 112),(R Z7084 u7 7),(R Z2377 u112 112),(R Z2377 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2554,(R (R Z7116 u7 7) u24 24),(R u65 Z26 65)⟩,⟨Z707,Z3280,Z7366,Z707⟩,⟨(R (R (R Z1355 u89 89) u92 92) u122 122),Z3756,Z7731,(R (R (R Z1355 u89 89) u92 92) u122 122)⟩,⟨(R u37 (R u6 Z1912 6) 37),(R u123 (R Z6476 u24 24) 123),(R u37 (R u6 Z1912 6) 37),(R u37 (R u6 Z1912 6) 37)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z2700,(R (R Z7148 u7 7) u40 40),(R (R Z348 u72 72) u103 103)⟩,⟨Z830,Z3376,(R Z7497 u85 85),Z830⟩,⟨(R u80 Z1646 80),Z4327,Z7763,(R u80 Z1646 80)⟩,⟨(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120),(R u123 (R Z6616 u40 40) 123),(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120)⟩⟩,⟨⟨Z510,(R Z2803 u120 120),(R (R Z7230 u24 24) u40 40),Z510⟩,⟨(R Z1066 u5 5),Z3496,(R Z7587 u85 85),(R Z1066 u5 5)⟩,⟨Z1760,(R (R Z5503 u120 120) u124 124),(R Z7809 u40 40),Z1760⟩,⟨(R u37 Z2290 37),(R (R Z7040 u7 7) u85 85),(R u37 Z2290 37),(R u37 Z2290 37)⟩⟩,⟨⟨Z670,Z3158,(R (R Z7320 u24 24) u85 85),Z670⟩,⟨Z1148,Z3642,(R (R Z7652 u24 24) u40 40),Z1148⟩,⟨(R u108 Z1858 108),(R u123 Z6280 123),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2382,(R Z7092 u7 7),Z2382,Z2382⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2560,(R Z7127 u7 7),(R u65 Z71 65)⟩,⟨Z716,(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R Z7373 u40 40),Z716⟩,⟨(R u27 Z1397 27),Z3816,(R Z7742 u40 40),(R u27 Z1397 27)⟩,⟨(R u101 Z1932 101),(R u123 Z6520 123),(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨(R u1 Z411 1),(R u37 Z2716 37),(R Z7159 u7 7),(R u1 Z411 1)⟩,⟨(R Z906 u2 2),Z3417,(R Z7531 u40 40),(R Z906 u2 2)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5072 u127 127),(R Z7772 u40 40),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u108 Z2154 108),(R u123 (R Z6628 u40 40) 123),(R u108 Z2154 108),(R u108 Z2154 108)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z2827,(R Z7235 u24 24),(R (R Z588 u16 16) u44 44)⟩,⟨(R u6 Z1101 6),Z3524,(R Z7600 u85 85),(R u6 Z1101 6)⟩,⟨Z1787,(R (R Z5839 u112 112) u120 120),(R Z7813 u40 40),Z1787⟩,⟨(R u101 Z2317 101),(R Z7049 u7 7),(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩,⟨⟨Z678,Z3178,(R Z7334 u24 24),Z678⟩,⟨Z1238,Z3651,(R (R Z7661 u24 24) u40 40),Z1238⟩,⟨(R u37 Z1875 37),(R u123 (R Z6412 u85 85) 123),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2392,(R (R Z7097 u7 7) u85 85),Z2392,Z2392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z2430 u103 103) u107 107) u112 112),(R (R Z7108 u7 7) u24 24),(R u1 Z16 1)⟩,⟨(R u6 Z689 6),(R (R Z3205 u122 122) u125 125),Z7350,(R u6 Z689 6)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z3670,(R Z7711 u40 40),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R u123 (R Z6440 u85 85) 123),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),(R Z2590 u113 113),(R Z7133 u7 7),(R u8 (R u4 Z158 4) 8)⟩,⟨(R u80 Z759 80),Z3337,Z7385,(R u80 Z759 80)⟩,⟨Z1467,Z3833,(R Z7747 u40 40),Z1467⟩,⟨(R u101 Z1939 101),(R u123 Z6564 123),(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R Z480 u2 2),Z2764,(R Z7170 u7 7),(R Z480 u2 2)⟩,⟨Z989,Z3445,(R Z7545 u40 40),Z989⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5156 u127 127),Z7788,(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R (R u108 (R Z2270 u107 107) 108) u112 112) u124 124),(R u123 Z6692 123),(R (R (R u108 (R Z2270 u107 107) 108) u112 112) u124 124),(R (R (R u108 (R Z2270 u107 107) 108) u112 112) u124 124)⟩⟩,⟨⟨(R Z642 u5 5),(R (R (R (R Z2857 u103 103) u115 115) u120 120) u127 127),(R Z7266 u40 40),(R Z642 u5 5)⟩,⟨Z1113,Z3613,(R (R Z7609 u40 40) u85 85),Z1113⟩,⟨Z1818,(R u123 (R (R Z6120 u7 7) u85 85) 123),Z7837,Z1818⟩,⟨Z2351,(R Z7064 u7 7),Z2351,Z2351⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z2545,(R (R Z7113 u7 7) u24 24),(R u65 Z21 65)⟩,⟨(R u80 Z700 80),Z3264,Z7358,(R u80 Z700 80)⟩,⟨Z1324,Z3746,Z7723,Z1324⟩,⟨Z1905,(R u123 (R Z6456 u24 24) 123),Z1905,Z1905⟩⟩,⟨⟨(R u8 (R u6 Z261 6) 8),(R (R (R Z2695 u115 115) u120 120) u124 124),(R (R Z7137 u7 7) u40 40),(R u8 (R u6 Z261 6) 8)⟩,⟨(R (R u80 (R Z827 u72 72) 80) u112 112),Z3372,(R Z7492 u85 85),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨Z1539,Z3866,Z7757,Z1539⟩,⟨(R (R (R Z2059 u72 72) u103 103) u112 112),(R u123 Z6600 123),(R (R (R Z2059 u72 72) u103 103) u112 112),(R (R (R Z2059 u72 72) u103 103) u112 112)⟩⟩,⟨⟨Z506,Z2777,(R (R Z7215 u24 24) u85 85),Z506⟩,⟨Z1051,Z3489,(R (R Z7574 u24 24) u85 85),Z1051⟩,⟨(R Z1735 u2 2),(R Z5179 u120 120),(R Z7806 u40 40),(R Z1735 u2 2)⟩,⟨(R u37 Z2278 37),(R u123 Z6708 123),(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩,⟨⟨Z666,Z2870,(R Z7270 u40 40),Z666⟩,⟨Z1134,Z3637,(R Z7628 u85 85),Z1134⟩,⟨(R u4 Z1834 4),(R u123 (R Z6204 u40 40) 123),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2378 u112 112),(R Z7085 u7 7),(R Z2378 u112 112),(R Z2378 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2556,(R Z7118 u7 7),(R u65 Z31 65)⟩,⟨(R u80 Z709 80),Z3284,Z7367,(R u80 Z709 80)⟩,⟨(R (R (R Z1357 u89 89) u92 92) u122 122),Z3799,(R Z7733 u40 40),(R (R (R Z1357 u89 89) u92 92) u122 122)⟩,⟨(R u37 Z1913 37),(R u123 (R Z6484 u24 24) 123),(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R u37 Z2703 37),(R (R Z7149 u7 7) u40 40),(R (R Z349 u72 72) u103 103)⟩,⟨(R u1 Z836 1),Z3378,(R Z7499 u85 85),(R u1 Z836 1)⟩,⟨Z1647,Z4919,Z7766,Z1647⟩,⟨Z2117,(R u123 (R Z6620 u40 40) 123),Z2117,Z2117⟩⟩,⟨⟨Z511,Z2804,(R Z7232 u24 24),Z511⟩,⟨(R Z1067 u5 5),Z3517,(R (R Z7589 u40 40) u85 85),(R Z1067 u5 5)⟩,⟨Z1761,(R (R Z5505 u120 120) u127 127),(R Z7810 u40 40),Z1761⟩,⟨(R u37 Z2291 37),(R (R Z7041 u7 7) u24 24),(R u37 Z2291 37),(R u37 Z2291 37)⟩⟩,⟨⟨Z671,Z3172,(R Z7323 u85 85),Z671⟩,⟨Z1161,Z3644,(R Z7654 u24 24),Z1161⟩,⟨(R u108 Z1861 108),(R u123 (R Z6352 u85 85) 123),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2383,(R Z7094 u7 7),Z2383,Z2383⟩⟩⟩,⟨⟨⟨Z88,Z2579,(R Z7128 u7 7),Z88⟩,⟨Z724,(R (R (R Z3316 u112 112) u120 120) u124 124),(R Z7374 u40 40),Z724⟩,⟨Z1447,Z3817,(R Z7743 u40 40),Z1447⟩,⟨(R u101 Z1933 101),(R u123 Z6536 123),(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R u1 Z417 1),(R u101 Z2729 101),(R Z7160 u7 7),(R u1 Z417 1)⟩,⟨Z931,Z3433,(R Z7540 u40 40),Z931⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5086,(R Z7773 u40 40),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u108 Z2156 108),(R u123 Z6664 123),(R u108 Z2156 108),(R u108 Z2156 108)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z2829,Z7238,(R u108 (R u80 Z604 80) 108)⟩,⟨Z1102,Z3525,(R Z7602 u85 85),Z1102⟩,⟨Z1788,(R (R Z5848 u112 112) u120 120),(R Z7814 u40 40),Z1788⟩,⟨Z2329,(R Z7052 u7 7),Z2329,Z2329⟩⟩,⟨⟨(R u6 Z679 6),Z3198,(R (R Z7335 u24 24) u40 40),(R u6 Z679 6)⟩,⟨(R (R Z1250 u72 72) u120 120),Z3661,(R (R Z7662 u24 24) u40 40),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u37 Z1876 37),(R u123 (R Z6416 u85 85) 123),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2395,(R (R (R Z7099 u7 7) u40 40) u85 85),Z2395,Z2395⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11503 ok11503)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s30505 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135039057157390448) (lf 57349) (lf 57349)) (node (lf 129205167038635) (lf 8855337970971087274030) (lf 129205167038635) (lf 129205167038635)) (node (lf 66526963769429) (lf 891787497707880456) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846250171) (lf 122052099571738) (lf 16846250171) (lf 16846250171))) (node (node (lf 1204243) (lf 9298239960631389061144) (lf 1204243) (lf 1204243)) (node (lf 106114751766697) (lf 9372026976508780085344) (lf 106114751766697) (lf 106114751766697)) (node (lf 70925010329689) (lf 8707863076682223829000) (lf 70925010329689) (lf 70925010329689)) (node (lf 9482770506747171700960) (lf 8707863089876363362336) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 1270046982769172498) (lf 7895981169550786134046) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1126004372998078634) (lf 1112518860265586708) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7583899689) (lf 999907975236206606) (lf 7583899689) (lf 7583899689)) (node (lf 3244337) (lf 8781641064469639168042) (lf 3244337) (lf 3244337))) (node (node (lf 2885984291) (lf 8265006128515753967656) (lf 2885984291) (lf 2885984291)) (node (lf 127007083520135) (lf 98418102566960) (lf 127007083520135) (lf 127007083520135)) (node (lf 62129722499121) (lf 8117459186528457113620) (lf 62129722499121) (lf 62129722499121)) (node (lf 783709907710230552) (lf 1153051255569743952) (lf 783709907710230552) (lf 783709907710230552)))) (node (node (node (lf 1543577607) (lf 9150296712871999160344) (lf 1543577607) (lf 1543577607)) (node (lf 7315234853) (lf 8855401024664405458996) (lf 7315234853) (lf 7315234853)) (node (lf 68725987057749) (lf 8781370829800298774536) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606975708) (lf 1153051255569743898) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 117108257235091) (lf 7084306414808068325404) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466515) (lf 1112477078017802248) (lf 1466515) (lf 1466515)) (node (lf 123710025212065) (lf 87963077918734) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211529) (lf 8191147092427720228900) (lf 3211529) (lf 3211529))) (node (node (lf 14832345237) (lf 8855301933377975222302) (lf 14832345237) (lf 14832345237)) (node (lf 8389042205) (lf 1112479278651703328) (lf 8389042205) (lf 8389042205)) (node (lf 1941613) (lf 1071977664975962126) (lf 1941613) (lf 1941613)) (node (lf 3211591) (lf 1062946276331094064) (lf 3211591) (lf 3211591))) (node (node (lf 95119098552483) (lf 9150548923247225389096) (lf 95119098552483) (lf 95119098552483)) (node (lf 5436416009) (lf 7986675792) (lf 5436416009) (lf 5436416009)) (node (lf 2007251) (lf 8707854076080038838292) (lf 2007251) (lf 2007251)) (node (lf 864783497096069160) (lf 9445795937305731367006) (lf 864783497096069160) (lf 864783497096069160)))) (node (node (node (lf 79791760605869319544422404) (lf 8264952076524132401176) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61026184060943) (lf 9298239979323086733370) (lf 61026184060943) (lf 61026184060943)) (node (lf 1008927827197329564) (lf 8117333079141820743688) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9445881521099733975230) (lf 8707628902695739670560) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14429659287) (lf 7379535384781250838556) (lf 14429659287) (lf 14429659287)) (node (lf 2023609) (lf 12012699662) (lf 2023609) (lf 2023609)) (node (lf 15906676963) (lf 990879885126008846) (lf 15906676963) (lf 15906676963)) (node (lf 3408153) (lf 990882084149723172) (lf 3408153) (lf 3408153))) (node (node (lf 999903581619609750) (lf 7379472340983537303592) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12819226783) (lf 1112519960582537248) (lf 12819226783) (lf 12819226783)) (node (lf 1648379043718676526) (lf 6051252713483388846100) (lf 1648379043718676526) (lf 1648379043718676526)) (node (lf 3211615) (lf 9445795912016963928112) (lf 3211615) (lf 3211615))) (node (node (lf 15503532199) (lf 6862972516317008347180) (lf 15503532199) (lf 15503532199)) (node (lf 14698586323) (lf 1112519964609069148) (lf 14698586323) (lf 14698586323)) (node (lf 16712114389) (lf 1153009474127265818) (lf 16712114389) (lf 16712114389)) (lf 1135002773273673774))) (node (node (node (lf 900812294652559497) (lf 7896161310237346398232) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1071961176664260774) (lf 8855473093253559795784) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 140202833862815) (lf 8707754990291166740488) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889525345) (lf 9445624766435030515744) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 84122774184073) (lf 8855464061865049227292) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526453) (lf 129754385448974) (lf 12953526453) (lf 12953526453)) (node (lf 7584145509) (lf 93463857414158) (lf 7584145509) (lf 7584145509)) (node (lf 3326241) (lf 891806190077001770) (lf 3326241) (lf 3326241))) (node (node (lf 123705863954589) (lf 7379508369780556333096) (lf 123705863954589) (lf 123705863954589)) (node (lf 1153027620231119008) (lf 1153019921904435236) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9372026984762365821102) (lf 8781388850795878055956) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3211631) (lf 9445723866517553774662) (lf 3211631) (lf 3211631))) (node (node (lf 6789194545579406164104) (lf 8265006130714777223212) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 52232775721031) (lf 5903624711100845686792) (lf 52232775721031) (lf 52232775721031)) (node (lf 8658034777) (lf 891809487940616218) (lf 8658034777) (lf 8658034777)) (lf 1135012668878323776)))) (node (node (node (node (lf 286727) (lf 6641530511643681980440) (lf 286727) (lf 286727)) (node (lf 1053944578930204834) (lf 9150666020136072118318) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 66526963769369) (lf 999873890375385096) (lf 66526963769369) (lf 66526963769369)) (node (lf 8389615709) (lf 120952453791770) (lf 8389615709) (lf 8389615709))) (node (node (lf 945853788350218387) (lf 6420178592157042720796) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 132503030833297) (lf 9150621013826612281444) (lf 132503030833297) (lf 132503030833297)) (node (lf 70925010329633) (lf 9445795890026731372552) (lf 70925010329633) (lf 70925010329633)) (node (lf 9482770504547611443392) (lf 6494019616045590200356) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 51129505521691) (lf 9371720695450234617886) (lf 51129505521691) (lf 51129505521691)) (node (lf 8389140539) (lf 98417699536922) (lf 8389140539) (lf 8389140539)) (node (lf 13282196221107966115880) (lf 120952453726222) (lf 13282196221107966115880) (lf 13282196221107966115880)) (node (lf 3391797) (lf 8781713122063677227050) (lf 3391797) (lf 3391797))) (node (node (lf 11476983971) (lf 8265042157312772997160) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177416278150) (lf 1112511165563125808) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 70926083956785) (lf 9445624759837960749076) (lf 70926083956785) (lf 70926083956785)) (node (lf 1008889889079164952) (lf 1071977664975962200) (lf 1008889889079164952) (lf 1008889889079164952)))) (node (node (node (lf 2617368583) (lf 8855193843688383250456) (lf 2617368583) (lf 2617368583)) (node (lf 11611234469) (lf 9150620987438333214772) (lf 11611234469) (lf 11611234469)) (node (lf 68725718556701) (lf 7305649318299359805448) (lf 68725718556701) (lf 68725718556701)) (node (lf 2089087) (lf 738678305187987488) (lf 2089087) (lf 2089087))) (node (node (lf 99516339658901) (lf 8412471988117571960860) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568007182266614972436) (lf 806241099449761800) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 123709958095008) (lf 108856348983310) (lf 123709958095008) (lf 123709958095008)) (node (lf 3326217) (lf 891802891542118436) (lf 3326217) (lf 3326217))) (node (node (lf 34636831121435) (lf 8855337962174994251806) (lf 34636831121435) (lf 34636831121435)) (node (lf 4362592315) (lf 1112497970349654048) (lf 4362592315) (lf 4362592315)) (node (lf 130307900350637) (lf 1153051255569743886) (lf 130307900350637) (lf 130307900350637)) (node (lf 3342663) (lf 999895880608448560) (lf 3342663) (lf 3342663))) (node (node (lf 99517413531813) (lf 9371954888128416448552) (lf 99517413531813) (lf 99517413531813)) (node (lf 1794255) (lf 122057803939920) (lf 1794255) (lf 1794255)) (node (lf 2023603) (lf 8781713109969049321492) (lf 2023603) (lf 2023603)) (lf 1035920282936459304))) (node (node (node (lf 110510650499207) (lf 7084387477402337886232) (lf 110510650499207) (lf 110510650499207)) (node (lf 91276186993368266130636814) (lf 8855446067257749012544) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1826911) (lf 7305703361494888349704) (lf 1826911) (lf 1826911)) (node (lf 70927023841401) (lf 792721501253402656) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 14429708439) (lf 9297996768450533867548) (lf 14429708439) (lf 14429708439)) (node (lf 1564839) (lf 135800692178958) (lf 1564839) (lf 1564839)) (node (lf 134706081079461) (lf 1153009474127265806) (lf 134706081079461) (lf 134706081079461)) (node (lf 3244315) (lf 8707854084876131860516) (lf 3244315) (lf 3244315))) (node (node (lf 1318945) (lf 8855211866882985787432) (lf 1318945) (lf 1318945)) (node (lf 4362543153) (lf 891811143516471332) (lf 4362543153) (lf 4362543153)) (node (lf 132507192058063) (lf 720657310145576980) (lf 132507192058063) (lf 132507192058063)) (node (lf 3342687) (lf 999907975236288582) (lf 3342687) (lf 3342687))) (node (node (lf 1384489) (lf 8855220876281263800364) (lf 1384489) (lf 1384489)) (node (lf 14698569875) (lf 74768535633928) (lf 14698569875) (lf 14698569875)) (node (lf 16980549813) (lf 90165322481690) (lf 16980549813) (lf 16980549813)) (lf 1026919680751468596))) (node (node (node (lf 1409168) (lf 9371900836136794882072) (lf 1409168) (lf 1409168)) (node (lf 62126769446959) (lf 9150548947436481200212) (lf 62126769446959) (lf 62126769446959)) (node (lf 9371954918371161194702) (lf 999873890375827464) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926621089857) (lf 1062937480238071840) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 101715631349897) (lf 9150666010240467468316) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526441) (lf 135805658841102) (lf 12953526441) (lf 12953526441)) (node (lf 7584145481) (lf 1062942977795899406) (lf 7584145481) (lf 7584145481)) (node (lf 3260709) (lf 8781541985277836836906) (lf 3260709) (lf 3260709))) (node (node (lf 106113677893785) (lf 8855247895680004816936) (lf 106113677893785) (lf 106113677893785)) (node (lf 15369674953) (lf 93466474971178) (lf 15369674953) (lf 15369674953)) (node (lf 7584211053) (lf 8117333085738890510356) (lf 7584211053) (lf 7584211053)) (node (lf 3342703) (lf 122052099637328) (lf 3342703) (lf 3342703))) (node (node (lf 828759099802173576) (lf 8486403088396713525292) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1108007568553951430) (lf 7305577260705321746440) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315284664) (lf 999895880608120858) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1117002668415320136)))) (node (node (node (node (lf 1335431) (lf 6346391613663047041048) (lf 1335431) (lf 1335431)) (node (lf 3288703019) (lf 9297996781644673400884) (lf 3288703019) (lf 3288703019)) (node (lf 103972048137830297449857048) (lf 6051252706886319079432) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 141304224768237) (lf 999920069864292378) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 46732801155093) (lf 7822131141761518780444) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607889) (lf 9298276037806919712880) (lf 132504104607889) (lf 132504104607889)) (node (lf 70925010313297) (lf 792714901499052046) (lf 70925010313297) (lf 70925010313297)) (node (lf 3219847) (lf 8117333094534983532580) (lf 3219847) (lf 3219847))) (node (node (lf 2214830101) (lf 7379508364282998194206) (lf 2214830101) (lf 2214830101)) (node (lf 8389091373) (lf 12013207578) (lf 8389091373) (lf 8389091373)) (node (lf 15906726115) (lf 140746078945294) (lf 15906726115) (lf 15906726115)) (node (lf 3440955) (lf 8117459201921619902512) (lf 3440955) (lf 3440955))) (node (node (lf 1351717) (lf 9298059825442386935848) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 1153019922709741616) (lf 48933703852103) (lf 48933703852103)) (node (lf 141303419347121) (lf 1062930883168305172) (lf 141303419347121) (lf 141303419347121)) (node (lf 783713206245113886) (lf 1071986461069115480) (lf 783713206245113886) (lf 783713206245113886)))) (node (node (node (lf 13355786375) (lf 7084324427007554584600) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577765) (lf 8265042167208377647162) (lf 130304007577765) (lf 130304007577765)) (node (lf 139103053766869) (lf 8191093033839028895752) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304358985967) (lf 8707601881097975398432) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 954848893111279762) (lf 9297915703657241051164) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1098979476296319124) (lf 135798813491208) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15772459235) (lf 129749620047886) (lf 15772459235) (lf 15772459235)) (node (lf 3260687) (lf 8707755005684329529380) (lf 3260687) (lf 3260687))) (node (node (lf 52229017165839) (lf 9298167906335885885470) (lf 52229017165839) (lf 52229017165839)) (node (lf 4228243487) (lf 135800424169504) (lf 4228243487) (lf 4228243487)) (node (lf 139104127590573) (lf 792714901499101204) (lf 139104127590573) (lf 139104127590573)) (node (lf 3260753) (lf 8191345257408394657840) (lf 3260753) (lf 3260753))) (node (node (lf 810742502202319010) (lf 8855473075661373751336) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 761937) (lf 130853897093200) (lf 761937) (lf 761937)) (node (lf 1859795) (lf 792721498568917018) (lf 1859795) (lf 1859795)) (lf 864785696119324716))) (node (node (node (lf 92919001391241) (lf 8486340027006813945880) (lf 92919001391241) (lf 92919001391241)) (node (lf 131404458762415) (lf 9150666030031676768320) (lf 131404458762415) (lf 131404458762415)) (node (lf 69825364418591) (lf 8191147077034557440008) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023808609) (lf 8781442900588476366880) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 48929945346057) (lf 8265042150715703230492) (lf 48929945346057) (lf 48929945346057)) (node (lf 2023591) (lf 135801497583630) (lf 2023591) (lf 2023591)) (node (lf 1892455) (lf 90165322481678) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 7305703380186586021930) (lf 3375389) (lf 3375389))) (node (node (lf 35736342732825) (lf 7379481348182792060968) (lf 35736342732825) (lf 35736342732825)) (node (lf 70922862469153) (lf 98417297260580) (lf 70922862469153) (lf 70922862469153)) (node (lf 132507191861423) (lf 8781370836397368541204) (lf 132507191861423) (lf 132507191861423)) (node (lf 3309929) (lf 990900775847395398) (lf 3309929) (lf 3309929))) (node (node (lf 3288670245) (lf 8264952087519248678956) (lf 3288670245) (lf 3288670245)) (node (lf 14832804051) (lf 792708304429236232) (lf 14832804051) (lf 14832804051)) (node (lf 991351) (lf 1071946878649925658) (lf 991351) (lf 991351)) (lf 1144013271063314484))) (node (node (node (lf 148437156880390) (lf 9298122867041077215256) (lf 148437156880390) (lf 148437156880390)) (node (lf 11216124826914795126824) (lf 8855446079352376918102) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9371954918370892693662) (lf 990866690986934280) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304359002361) (lf 999887084515426336) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 828746454143238280) (lf 8264898036627138740254) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622825) (lf 1112477078823108628) (lf 16711622825) (lf 16711622825)) (node (lf 6912811049) (lf 990888681219162126) (lf 6912811049) (lf 6912811049)) (node (lf 3195179) (lf 1062942977796210730) (lf 3195179) (lf 3195179))) (node (node (lf 123708011454621) (lf 8264979106917989695528) (lf 123708011454621) (lf 123708011454621)) (node (lf 1867988) (lf 1112518861741981738) (lf 1867988) (lf 1867988)) (node (lf 7584210993) (lf 792714904183635988) (lf 7584210993) (lf 7584210993)) (node (lf 3187075) (lf 999920069864292432) (lf 3187075) (lf 3187075))) (node (node (lf 32438747504683) (lf 8855446056262632734764) (lf 32438747504683) (lf 32438747504683)) (node (lf 9076798001593970114710) (lf 8191020976244990836744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523849851) (lf 108857020432410) (lf 8523849851) (lf 8523849851)) (lf 1080987065535823968)))) (node (node (node (node (lf 2483101701) (lf 7822131139562495524888) (lf 2483101701) (lf 2483101701)) (node (lf 7315234859) (lf 9371810779537410097204) (lf 7315234859) (lf 7315234859)) (node (lf 14967070931) (lf 720650713075810312) (lf 14967070931) (lf 14967070931)) (node (lf 141304224719069) (lf 1062971565098647578) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 83418980840614172431630340) (lf 9297870667660967264284) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 483379) (lf 806225706286743560) (lf 483379) (lf 483379)) (node (lf 53332287299617) (lf 990873288056143886) (lf 53332287299617) (lf 53332287299617)) (node (lf 3318163) (lf 7305703376888051138596) (lf 3318163) (lf 3318163))) (node (node (lf 10478164982626875818004) (lf 9297969747952281223198) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8389140533) (lf 129754385448986) (lf 8389140533) (lf 8389140533)) (node (lf 16846282987) (lf 130849266401294) (lf 16846282987) (lf 16846282987)) (node (lf 3277117) (lf 9445624775231123537968) (lf 3277117) (lf 3277117))) (node (node (lf 88255274378863047984037892) (lf 9150539916047970631720) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964745) (lf 108863664357446) (lf 48933166964745) (lf 48933166964745)) (node (lf 140753663525040) (lf 1062930883168370708) (lf 140753663525040) (lf 140753663525040)) (node (lf 1080950781652107294) (lf 9445732885811436437596) (lf 1080950781652107294) (lf 1080950781652107294)))) (node (node (node (lf 1122313) (lf 8264925054926368129048) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 8486529196882861523002) (lf 1433647) (lf 1433647)) (node (lf 123709890928797) (lf 6494019600652427411464) (lf 123709890928797) (lf 123709890928797)) (node (lf 140204578824415) (lf 765699902952259616) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 2080579607) (lf 8264952078723155656732) (lf 2080579607) (lf 2080579607)) (node (lf 1515699) (lf 1112510063367127048) (lf 1515699) (lf 1515699)) (node (lf 15772442787) (lf 792721498568917006) (lf 15772442787) (lf 15772442787)) (node (lf 3195157) (lf 999889283538616356) (lf 3195157) (lf 3195157))) (node (node (lf 86441664369572614550765582) (lf 6420241649148895789096) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114341567) (lf 1112518861070893088) (lf 17114341567) (lf 17114341567)) (node (lf 1135037413930598572) (lf 990873288056193044) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3227993) (lf 8707863098672456384560) (lf 3227993) (lf 3227993))) (node (node (lf 1026919682631073957) (lf 9372026945722454507560) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 16040714439) (lf 122057803939928) (lf 16040714439) (lf 16040714439)) (node (lf 8121131093) (lf 990879885126008858) (lf 8121131093) (lf 8121131093)) (lf 864786795630952494))) (node (node (node (lf 756688309946753158) (lf 9150449835259330035736) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8781505959783715651750) (lf 9372062987713613070400) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 140202833862875) (lf 891787498379329544) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023611969) (lf 8117459193125526880288) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 48929945329673) (lf 8412724189696705167388) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825639449) (lf 16576610318) (lf 3825639449) (lf 3825639449)) (node (lf 1108016365720846534) (lf 1062939679260966926) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3211553) (lf 8191147095726255112234) (lf 3211553) (lf 3211553))) (node (node (lf 10625756967207516209176) (lf 9150368779262130241576) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 141300197695649) (lf 1112510065246175268) (lf 141300197695649) (lf 141300197695649)) (node (lf 140203773255855) (lf 738671708655091732) (lf 140203773255855) (lf 140203773255855)) (node (lf 3244397) (lf 1153030364848652358) (lf 3244397) (lf 3244397))) (node (node (lf 97318121824393) (lf 7084387488397454164012) (lf 97318121824393) (lf 97318121824393)) (node (lf 14832803989) (lf 990866690986328072) (lf 14832803989) (lf 14832803989)) (node (lf 2089207) (lf 990885382684229658) (lf 2089207) (lf 2089207)) (lf 1080966174814896186))) (node (node (node (lf 11879456905) (lf 8486529178191163850776) (lf 11879456905) (lf 11879456905)) (node (lf 97318524493969) (lf 8855464099248444571744) (lf 97318524493969) (lf 97318524493969)) (node (lf 53332690051153) (lf 8191345235418162102280) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224751809) (lf 8191345248612301635616) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 10404224882845128286226) (lf 6420241643651337650206) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 94905178124557991190806554) (lf 98416223453204) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8121000009) (lf 1153018270220419086) (lf 8121000009) (lf 8121000009)) (node (lf 3326251) (lf 1062942977796276266) (lf 3326251) (lf 3326251))) (node (node (lf 8264866511433774596240) (lf 9150422822457658785832) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1468229558448218118) (lf 96762392371248) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 7584194641) (lf 8781442893991406600212) (lf 7584194641) (lf 7584194641)) (node (lf 3277185) (lf 1062971565098647632) (lf 3277185) (lf 3277185))) (node (node (lf 1342104577746755618) (lf 9150666019036560490540) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 66526963769431) (lf 720650709317664776) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980598971) (lf 1062958370958917658) (lf 16980598971) (lf 16980598971)) (lf 1080989264559079524))))) (node (node (node (node (node (lf 155653) (lf 1144046256412147824) (lf 155653) (lf 155653)) (node (lf 837765199746654370) (lf 8486529190285791756334) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 53332287332377) (lf 74772159610888) (lf 53332287332377) (lf 53332287332377)) (node (lf 16846119099) (lf 129749620490266) (lf 16846119099) (lf 16846119099))) (node (node (lf 1812111379) (lf 9298275989428408090648) (lf 1812111379) (lf 1812111379)) (node (lf 97318390276241) (lf 9298276029010826690656) (lf 97318390276241) (lf 97318390276241)) (node (lf 53332690018337) (lf 8781650052977196253192) (lf 53332690018337) (lf 53332690018337)) (node (lf 9482770506747171700928) (lf 9445732852826087604256) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 1286173) (lf 8264916051025648255006) (lf 1286173) (lf 1286173)) (node (lf 4362559541) (lf 1112519959777230868) (lf 4362559541) (lf 4362559541)) (node (lf 8120770601) (lf 1062958370958917646) (lf 8120770601) (lf 8120770601)) (node (lf 3260721) (lf 9445723851124390985770) (lf 3260721) (lf 3260721))) (node (node (lf 11208532131) (lf 8855301938875533361192) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044231) (lf 990890336124108848) (lf 127008023044231) (lf 127008023044231)) (node (lf 8657969233) (lf 8191246162823429537812) (lf 8657969233) (lf 8657969233)) (node (lf 810731505474502680) (lf 1153052355081388112) (lf 810731505474502680) (lf 810731505474502680)))) (node (node (node (lf 2617319431) (lf 9297870665461944008728) (lf 2617319431) (lf 2617319431)) (node (lf 97318390292645) (lf 8855446060660679245876) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332555767837) (lf 9445453616455050592264) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606910172) (lf 6272631663363885400096) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 99516339626131) (lf 7379454319987958022172) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 806234502379896840) (lf 1482805) (lf 1482805)) (node (lf 141302345490593) (lf 90162369609742) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227913) (lf 8707655926492527198244) (lf 3227913) (lf 3227913))) (node (node (lf 120957017759892) (lf 9150449838557864919070) (lf 120957017759892) (lf 120957017759892)) (node (lf 11658630516849915559964) (lf 806237802525442080) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 13429788193594314358828) (lf 1062971565098647566) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3227975) (lf 1071953475720052784) (lf 3227975) (lf 3227975))) (node (node (lf 125905424130211) (lf 8855446054063609479208) (lf 125905424130211) (lf 125905424130211)) (node (lf 5973286921) (lf 16576610384) (lf 5973286921) (lf 5973286921)) (node (lf 2007219) (lf 8781641052375011262484) (lf 2007219) (lf 2007219)) (lf 900812294115098664))) (node (node (node (lf 9740205152083657170950) (lf 8486313005409049673752) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 61026049810447) (lf 9298276008120105762874) (lf 61026049810447) (lf 61026049810447)) (node (lf 1135030266232520860) (lf 8191120055436793167880) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445881518900173848766) (lf 8781415878990712094752) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10671546515) (lf 8264979100320919928860) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 98417028366350) (lf 1564851) (lf 1564851)) (node (lf 130307497681061) (lf 999887084514967566) (lf 130307497681061) (lf 130307497681061)) (node (lf 3490073) (lf 1062939679261392932) (lf 3490073) (lf 3490073))) (node (node (lf 122058542678175) (lf 8264916056523206393896) (lf 122058542678175) (lf 122058542678175)) (node (lf 17114325167) (lf 806237802793877540) (lf 17114325167) (lf 17114325167)) (node (lf 13503584177088541540398) (lf 6272613642368306118676) (lf 13503584177088541540398) (lf 13503584177088541540398)) (node (lf 3244383) (lf 9445804919216218685488) (lf 3244383) (lf 3244383))) (node (node (lf 11745419427) (lf 7084333445201925619756) (lf 11745419427) (lf 11745419427)) (node (lf 14295916691) (lf 1062971569863491678) (lf 14295916691) (lf 14295916691)) (node (lf 16712114357) (lf 765702099425329178) (lf 16712114357) (lf 16712114357)) (lf 837768496401563700))) (node (node (node (lf 11611119761) (lf 8265096191712208519192) (lf 11611119761) (lf 11611119761)) (node (lf 1450033) (lf 9150620998433449492552) (lf 1450033) (lf 1450033)) (node (lf 140202699612375) (lf 8781541966586139164680) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889525313) (lf 87966836457504) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 88520954929289) (lf 9150611967044938924060) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416622761) (lf 129750358917134) (lf 12416622761) (lf 12416622761)) (node (lf 8121016421) (lf 93464394285070) (lf 8121016421) (lf 8121016421)) (node (lf 3178789) (lf 891806190613872682) (lf 3178789) (lf 3178789))) (node (node (lf 106113677910161) (lf 8264952085320225423400) (lf 106113677910161) (lf 106113677910161)) (node (lf 1153027620231053472) (lf 806241101731463210) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 9372026984762097385646) (lf 9445471637450629873684) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3244399) (lf 8707863110767084290118) (lf 3244399) (lf 3244399))) (node (node (lf 828759099802173604) (lf 8855301941074556616748) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 48934106488855) (lf 6051198663690790535176) (lf 48934106488855) (lf 48934106488855)) (node (lf 8120901689) (lf 96762392346650) (lf 8120901689) (lf 8120901689)) (lf 1008916277358231624)))) (node (node (node (node (lf 286739) (lf 6862891440528599253016) (lf 286739) (lf 286739)) (node (lf 1053944579064422562) (lf 8264979113515059462196) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 66526426767385) (lf 1062924286098096136) (lf 66526426767385) (lf 66526426767385)) (node (lf 8658067565) (lf 122052099637274) (lf 8658067565) (lf 8658067565))) (node (node (lf 1220629) (lf 6641539521041959993372) (lf 1220629) (lf 1220629)) (node (lf 106114751733905) (lf 9150666049822886068324) (lf 106114751733905) (lf 106114751733905)) (node (lf 53332555800657) (lf 81365605449742) (lf 53332555800657) (lf 53332555800657)) (node (lf 9482761497348356702400) (lf 7305676355290286866468) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1946378261) (lf 8264925058224903012382) (lf 1946378261) (lf 1946378261)) (node (lf 3959857197) (lf 98418102239258) (lf 3959857197) (lf 3959857197)) (node (lf 13282196226605658472488) (lf 122052099571726) (lf 13282196226605658472488) (lf 13282196226605658472488)) (node (lf 3359031) (lf 9445795908718429044778) (lf 3359031) (lf 3359031))) (node (node (lf 15235080355) (lf 8486403086197690269736) (lf 15235080355) (lf 15235080355)) (node (lf 1035945575462789254) (lf 1062947930162167856) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 141303419363565) (lf 81369766690836) (lf 141303419363565) (lf 141303419363565)) (node (lf 1080947483117223960) (lf 1153042459476590680) (lf 1080947483117223960) (lf 1080947483117223960)))) (node (node (node (lf 4764852231) (lf 6420241640352802766872) (lf 4764852231) (lf 4764852231)) (node (lf 130303739125925) (lf 9298239976024551850036) (lf 130303739125925) (lf 130303739125925)) (node (lf 12839492374438441811996) (lf 738665111048454152) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70927023726687) (lf 738678305724858400) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 117108525703317) (lf 8486258964412544385052) (lf 117108525703317) (lf 117108525703317)) (node (lf 101716973625493) (lf 1112485874110955528) (lf 101716973625493) (lf 101716973625493)) (node (lf 140752589668512) (lf 5368922126) (lf 140752589668512) (lf 140752589668512)) (node (lf 3162383) (lf 891802892078989348) (lf 3162383) (lf 3162383))) (node (node (lf 52229017165851) (lf 8486511167091189219358) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362592303) (lf 98417028759584) (lf 4362592303) (lf 4362592303)) (node (lf 139104396091621) (lf 720657306387431444) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178833) (lf 1062946276331159600) (lf 3178833) (lf 3178833))) (node (node (lf 125905692598437) (lf 8486529186987256873000) (lf 125905692598437) (lf 125905692598437)) (node (lf 1925327) (lf 135804584968272) (lf 1925327) (lf 1925327)) (node (lf 2056419) (lf 9445795896623801139220) (lf 2056419) (lf 2056419)) (lf 1080956279210246184))) (node (node (node (lf 92919001325703) (lf 7822257240352062128152) (lf 92919001325703) (lf 92919001325703)) (node (lf 91277957943850287122169894) (lf 9150593972437638709312) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 69825498701911) (lf 792708306576998408) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023841393) (lf 8117360113933724549152) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 14429642887) (lf 8265006121918684200988) (lf 14429642887) (lf 14429642887)) (node (lf 1564823) (lf 98417699536910) (lf 1564823) (lf 1564823)) (node (lf 15906676901) (lf 765702099425329166) (lf 15906676901) (lf 15906676901)) (node (lf 3277083) (lf 8781641061171104284708) (lf 3277083) (lf 3277083))) (node (node (lf 18144022470681) (lf 9297933724652820332584) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362477601) (lf 1112497970618089508) (lf 4362477601) (lf 4362477601)) (node (lf 132507192058031) (lf 8117288049742616723476) (lf 132507192058031) (lf 132507192058031)) (node (lf 3514795) (lf 1062958370958999622) (lf 3514795) (lf 3514795))) (node (node (lf 26940786663461) (lf 6862999537914772619308) (lf 26940786663461) (lf 26940786663461)) (node (lf 981902380739747986) (lf 720650709317566472) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16443547861) (lf 90165859352602) (lf 16443547861) (lf 16443547861)) (lf 1080962876280012852))) (node (node (node (lf 11544002704) (lf 8265105198911463276568) (lf 11544002704) (lf 11544002704)) (node (lf 35737416605737) (lf 8855446078252865290324) (lf 35737416605737) (lf 35737416605737)) (node (lf 8265145767599913156766) (lf 1062924286098538504) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926620958785) (lf 1071944679627030560) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 6789122479188201341064) (lf 9298239962830412316700) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953526425) (lf 140749501890574) (lf 12953526425) (lf 12953526425)) (node (lf 7584145449) (lf 891809487940616206) (lf 7584145449) (lf 7584145449)) (node (lf 3309861) (lf 93464394596394) (lf 3309861) (lf 3309861))) (node (node (lf 123705863938201) (lf 9150395800859894513704) (lf 123705863938201) (lf 123705863938201)) (node (lf 1736904) (lf 990890335721455658) (lf 1736904) (lf 1736904)) (node (lf 62129856946225) (lf 8707628896098669903892) (lf 62129856946225) (lf 62129856946225)) (node (lf 3252619) (lf 129749620555856) (lf 3252619) (lf 3252619))) (node (node (lf 828759099802157192) (lf 8855337969871575646252) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1108007568553951382) (lf 666607517010395144) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905708437688) (lf 1062946276330831898) (lf 136905708437688) (lf 136905708437688)) (lf 1080980468466057300)))) (node (node (node (node (lf 1335443) (lf 6641539518842936737816) (lf 1335443) (lf 1335443)) (node (lf 59926672416811) (lf 7379562419573154644020) (lf 59926672416811) (lf 59926672416811)) (node (lf 14967087323) (lf 6272613635771236352008) (lf 14967087323) (lf 14967087323)) (node (lf 141304224768221) (lf 1062970465587003418) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 83417800140907063963435012) (lf 8264852999531353325596) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8855301943827497320616) (lf 9372063014101892137072) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 53332555735073) (lf 891794094777597966) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227907) (lf 8191120070829955956772) (lf 3227907) (lf 3227907))) (node (node (lf 51129505521685) (lf 8264952079822667284510) (lf 51129505521685) (lf 51129505521685)) (node (lf 8389091357) (lf 120958292295706) (lf 8389091357) (lf 8389091357)) (node (lf 16846266603) (lf 120952453791758) (lf 16846266603) (lf 16846266603)) (node (lf 3178813) (lf 8191246178216592326704) (lf 3178813) (lf 3178813))) (node (node (lf 55528894308389) (lf 7896161319033439420456) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436416071) (lf 1153057306105086000) (lf 5436416071) (lf 5436416071)) (node (lf 132507124990128) (lf 1071938082557263892) (lf 132507124990128) (lf 132507124990128)) (node (lf 810734804009386014) (lf 1153051255569743960) (lf 810734804009386014) (lf 810734804009386014)))) (node (node (node (lf 13355901063) (lf 8855211858086892765208) (lf 13355901063) (lf 13355901063)) (node (lf 15906250925) (lf 8855337977568157040698) (lf 15906250925) (lf 15906250925)) (node (lf 121510733455517) (lf 8707601867903835865096) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304358887647) (lf 8781388857392947822624) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 954862087250813074) (lf 6862972507520915324956) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9002839869819446395028) (lf 98415418212360) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15369789603) (lf 130849265893390) (lf 15369789603) (lf 15369789603)) (node (lf 3293455) (lf 8781541981979301953572) (lf 3293455) (lf 3293455))) (node (node (lf 34636696870927) (lf 8486529181489698734110) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953575611) (lf 990890335050367008) (lf 12953575611) (lf 12953575611)) (node (lf 1135039063399416036) (lf 891794094777647124) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3293521) (lf 8707854091473201627184) (lf 3293521) (lf 3293521))) (node (node (lf 1026915284316102818) (lf 9150620980841263448104) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 893009) (lf 135805658841168) (lf 893009) (lf 893009)) (node (lf 1859763) (lf 891800691847462938) (lf 1859763) (lf 1859763)) (lf 1026915282704957484))) (node (node (node (lf 110511187435657) (lf 9150422813661565763608) (lf 110511187435657) (lf 110511187435657)) (node (lf 131403384971431) (lf 9298239982621621616704) (lf 131403384971431) (lf 131403384971431)) (node (lf 1576312652513853470) (lf 8707655911099364409352) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 70927023808577) (lf 9445525687243228184608) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 18143619751945) (lf 8855337961075482624028) (lf 18143619751945) (lf 18143619751945)) (node (lf 2023575) (lf 12013142030) (lf 2023575) (lf 2023575)) (node (lf 7449927751) (lf 90165859352590) (lf 7449927751) (lf 7449927751)) (node (lf 3440927) (lf 792726998274670634) (lf 3440927) (lf 3440927))) (node (node (lf 10625612834976808796184) (lf 8412499016312405999656) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 141300197744817) (lf 990882084149420068) (lf 141300197744817) (lf 141300197744817)) (node (lf 140203773485231) (lf 6493992585651732906004) (lf 140203773485231) (lf 140203773485231)) (node (lf 3342697) (lf 999907975236354118) (lf 3342697) (lf 3342697))) (node (node (lf 2751766537) (lf 8486313016404165951532) (lf 2751766537) (lf 2751766537)) (node (lf 121510330785941) (lf 891787497707782152) (lf 121510330785941) (lf 121510330785941)) (node (lf 1040503) (lf 792726996127137818) (lf 1040503) (lf 1040503)) (lf 864793392700719162))) (node (node (node (lf 148437157003279) (lf 9371909843336049639448) (lf 148437157003279) (lf 148437157003279)) (node (lf 11216124835161333678124) (lf 9150593984532266614870) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 9371950412022486253726) (lf 999873890375893000) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304359002305) (lf 1062937480238137376) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 828750302635278472) (lf 8486258965512056012830) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622809) (lf 806234503185203220) (lf 16711622809) (lf 16711622809)) (node (lf 8121098341) (lf 999895880608120846) (lf 8121098341) (lf 8121098341)) (node (lf 3244331) (lf 1071950177185169450) (lf 3244331) (lf 3244331))) (node (node (lf 106113677861009) (lf 8412553059507934543912) (lf 106113677861009) (lf 106113677861009)) (node (lf 1630279) (lf 1071955129014272042) (lf 1630279) (lf 1630279)) (node (lf 70926084202545) (lf 8117360107336654782484) (lf 70926084202545) (lf 70926084202545)) (node (lf 3219847) (lf 1062970465587003472) (lf 3219847) (lf 3219847))) (node (node (lf 10994520702001000833058) (lf 9298167914032467279916) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 53332287348821) (lf 8707529810309797806088) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114833147) (lf 108857557303322) (lf 17114833147) (lf 17114833147)) (lf 1117015862554853472)))) (node (node (node (node (lf 2483200005) (lf 7895918115857467949080) (lf 2483200005) (lf 2483200005)) (node (lf 3288703013) (lf 7896107282434980642868) (lf 3288703013) (lf 3288703013)) (node (lf 16846151899) (lf 8117288043145546956808) (lf 16846151899) (lf 16846151899)) (node (lf 141304224653533) (lf 1071978764487606298) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 83418980840616371454885892) (lf 6420223628153316507676) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1482931) (lf 98415417704456) (lf 1482931) (lf 1482931)) (node (lf 70925010280481) (lf 1062930883167813646) (lf 70925010280481) (lf 70925010280481)) (node (lf 3514795) (lf 792723699739787300) (lf 3514795) (lf 3514795))) (node (node (lf 10805813397) (lf 7084387480700872769566) (lf 10805813397) (lf 10805813397)) (node (lf 8389140525) (lf 135805524607002) (lf 8389140525) (lf 8389140525)) (node (lf 16040943787) (lf 140746079010830) (lf 16040943787) (lf 16040943787)) (node (lf 3309885) (lf 96762929479728) (lf 3309885) (lf 3309885))) (node (node (lf 88255274414891845003001860) (lf 9298113868637915480104) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4899528713) (lf 1112510067527876678) (lf 4899528713) (lf 4899528713)) (node (lf 2023669) (lf 1071938082557329428) (lf 2023669) (lf 2023669)) (node (lf 783718703803252776) (lf 8781713149551467921500) (lf 783718703803252776) (lf 783718703803252776)))) (node (node (node (lf 9740061028098481635332) (lf 6862999526919656341528) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26941189349391) (lf 9150611983537613340730) (lf 26941189349391) (lf 26941189349391)) (node (lf 139103322218653) (lf 7305676339897124077576) (lf 139103322218653) (lf 139103322218653)) (node (lf 140203773386943) (lf 765699903489130528) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10268893331) (lf 8486313007608072929308) (lf 10268893331) (lf 10268893331)) (node (lf 1564857) (lf 1062947927477813256) (lf 1564857) (lf 1564857)) (node (lf 1053968771944571042) (lf 891800691847462926) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 3227925) (lf 1062939679261327396) (lf 3227925) (lf 3227925))) (node (node (lf 122608365609119) (lf 6641602578033813061672) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819325103) (lf 1071944679626792992) (lf 12819325103) (lf 12819325103)) (node (lf 1135039063399366828) (lf 999880487445151764) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3277145) (lf 8781650074967428808752) (lf 3277145) (lf 3277145))) (node (node (lf 3154452519) (lf 9298275998224501112872) (lf 3154452519) (lf 3154452519)) (node (lf 16040845519) (lf 129754385449048) (lf 16040845519) (lf 16040845519)) (node (lf 8121131061) (lf 999887084514967578) (lf 8121131061) (lf 8121131061)) (lf 1035923581471342638))) (node (node (node (lf 900803498022609030) (lf 9298023787849274884120) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1071953480082866342) (lf 8855401035659521736776) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 123710025195679) (lf 891787498916200456) (lf 123710025195679) (lf 123710025195679)) (node (lf 70926889590897) (lf 8191246169420499304480) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 48930482233353) (lf 8855446047466539712540) (lf 48930482233353) (lf 48930482233353)) (node (lf 8120639541) (lf 120958292295694) (lf 8120639541) (lf 8120639541)) (node (lf 1108016365720846502) (lf 1071946878649925646) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3244321) (lf 8707655929791062081578) (lf 3244321) (lf 3244321))) (node (node (lf 88521357631641) (lf 9297942731852075089960) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197630113) (lf 1062947929356861476) (lf 141300197630113) (lf 141300197630113)) (node (lf 9372026984762366017742) (lf 8117306064141126238228) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3309933) (lf 8191345269503022563398) (lf 3309933) (lf 3309933))) (node (node (lf 97318121808009) (lf 8264979109117012951084) (lf 97318121808009) (lf 97318121808009)) (node (lf 16443416725) (lf 1062924286097997832) (lf 16443416725) (lf 16443416725)) (node (lf 2023655) (lf 999892582073188378) (lf 2023655) (lf 2023655)) (lf 1116994971833925690))) (node (node (node (lf 11879587985) (lf 8855473066865280729112) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849705) (lf 9150612004428334268512) (lf 132503030849705) (lf 132503030849705)) (node (lf 70925010329693) (lf 8707854069482969071624) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224686273) (lf 8707854082677108604960) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1270031589472165906) (lf 6641602572536254922782) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 104466155454634) (lf 135799618797588) (lf 104466155454634) (lf 104466155454634)) (node (lf 8120999977) (lf 108857020432398) (lf 8120999977) (lf 8120999977)) (node (lf 3440943) (lf 1071950177185234986) (lf 3440943) (lf 3440943))) (node (node (lf 8265006124671624773784) (lf 7379562412976084877352) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1468229559387742214) (lf 98418102501424) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7584194609) (lf 9445525680646158417940) (lf 7584194609) (lf 7584194609)) (node (lf 711652313672171544) (lf 1071978764487606352) (lf 711652313672171544) (lf 711652313672171544))) (node (node (lf 96218878664867) (lf 9298239971626505338924) (lf 96218878664867) (lf 96218878664867)) (node (lf 53332287348761) (lf 738665108095582216) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114816747) (lf 1071965570347876378) (lf 17114816747) (lf 17114816747)) (lf 1117018061578109028))))) (node (node (node (node (node (lf 286725) (lf 1135043455203901560) (lf 286725) (lf 286725)) (node (lf 1053937981860438178) (lf 9150611976940543574062) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 66526426865689) (lf 74772696481800) (lf 66526426865689) (lf 66526426865689)) (node (lf 9372081034554964132026) (lf 130849266335770) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10134659219) (lf 9372062965723380514840) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833321) (lf 9372063005305799114848) (lf 132503030833321) (lf 132503030833321)) (node (lf 70925010329681) (lf 9445732839631948070920) (lf 70925010329681) (lf 70925010329681)) (node (lf 9482770506747171569856) (lf 8781713116566119088160) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 18143888236565) (lf 8855211861385427648542) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362559533) (lf 98417028366362) (lf 4362559533) (lf 4362559533)) (node (lf 13282196226605658701896) (lf 1071965570347876366) (lf 13282196226605658701896) (lf 13282196226605658701896)) (node (lf 3309873) (lf 8707863095373921501226) (lf 3309873) (lf 3309873))) (node (node (lf 11476967587) (lf 9150449844055423057960) (lf 11476967587) (lf 11476967587)) (node (lf 1035945575865450695) (lf 1112510066051481648) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 8657969201) (lf 8707754996888236507156) (lf 8657969201) (lf 8657969201)) (node (lf 837753103238774808) (lf 999920069864292440) (lf 837753103238774808) (lf 837753103238774808)))) (node (node (node (lf 4764803079) (lf 6420223625954293252120) (lf 4764803079) (lf 4764803079)) (node (lf 11879686315) (lf 9298167918430513791028) (lf 11879686315) (lf 11879686315)) (node (lf 68725987057693) (lf 6272631650169745866760) (lf 68725987057693) (lf 68725987057693)) (node (lf 1139548161054703836) (lf 6493992592248802672672) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 117108525670547) (lf 7822176177757792567324) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825639445) (lf 1112479277041090568) (lf 3825639445) (lf 3825639445)) (node (lf 141302345474209) (lf 93461307146254) (lf 141302345474209) (lf 141302345474209)) (node (lf 3260681) (lf 8781442902787499622436) (lf 3260681) (lf 3260681))) (node (node (lf 1302559) (lf 7896107270340352737310) (lf 1302559) (lf 1302559)) (node (lf 11658900736126495326236) (lf 806241101060374560) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 132507057873125) (lf 1071978764487606286) (lf 132507057873125) (lf 132507057873125)) (node (lf 3260743) (lf 1153018270220681264) (lf 3260743) (lf 3260743))) (node (node (lf 99517413499043) (lf 9150593959243499175976) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512009) (lf 120958292295760) (lf 13490512009) (lf 13490512009)) (node (lf 2056439) (lf 9445723839029763080212) (lf 2056439) (lf 2056439)) (lf 1008898685172187176))) (node (node (node (lf 9740205152083657170948) (lf 8855247886883911794712) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 61026049777679) (lf 8265042170506912530496) (lf 61026049777679) (lf 61026049777679)) (node (lf 1135028616763703452) (lf 8707628889501600137224) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9408965512754617893054) (lf 7305703374689027883040) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14429642899) (lf 8486340029205837201436) (lf 14429642899) (lf 14429642899)) (node (lf 1466535) (lf 135800423710734) (lf 1466535) (lf 1466535)) (node (lf 15369789605) (lf 1062937480237678606) (lf 15369789605) (lf 15369789605)) (node (lf 3162395) (lf 1071946878650351652) (lf 3162395) (lf 3162395))) (node (node (lf 999903581619609750) (lf 8412490009113151242280) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 17114325151) (lf 806241101328810020) (lf 17114325151) (lf 17114325151)) (node (lf 140203907735787) (lf 6493974571253223391252) (lf 140203907735787) (lf 140203907735787)) (node (lf 3277151) (lf 108857557385286) (lf 3277151) (lf 3277151))) (node (node (lf 15503515811) (lf 8264925065921484406828) (lf 15503515811) (lf 15503515811)) (node (lf 14698602707) (lf 1071986465699643500) (lf 14698602707) (lf 14698602707)) (node (lf 16980549861) (lf 792723697592205338) (lf 16980549861) (lf 16980549861)) (lf 864790094165835828))) (node (node (node (lf 11544002704) (lf 9150539907251877609496) (lf 11544002704) (lf 11544002704)) (node (lf 35737416622121) (lf 9150666034429723279432) (lf 35737416622121) (lf 35737416622121)) (node (lf 122610245099679) (lf 74772696924168) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926889394241) (lf 990879885126402080) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 88520954912905) (lf 9150620974244193681436) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416622745) (lf 135805524606990) (lf 12416622745) (lf 12416622745)) (node (lf 6913040425) (lf 990885382684229646) (lf 6913040425) (lf 6913040425)) (node (lf 3195173) (lf 8117459198623085019178) (lf 3195173) (lf 3195173))) (node (node (lf 123705863954577) (lf 8412526037910170271784) (lf 123705863954577) (lf 123705863954577)) (node (lf 9445602264933327044768) (lf 1112485876392656938) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9372022478413690945710) (lf 6494019607249497178132) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3285391) (lf 8781713137456840015942) (lf 3285391) (lf 3285391))) (node (node (lf 792726454291169416) (lf 9298023798844391161900) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 122609976631495) (lf 6272559592575707807752) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445950812216) (lf 96762929217562) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1035937875122503752)))) (node (node (node (node (lf 1161947396767268868) (lf 7084252369413516525592) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 1417261) (lf 8486340042399976734772) (lf 1417261) (lf 1417261)) (node (lf 103971162662587912732344344) (lf 1071931485487054856) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8658067549) (lf 129749620555802) (lf 8658067549) (lf 8658067549))) (node (node (lf 29139004497941) (lf 6862900449926877265948) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607913) (lf 9298276031209849946212) (lf 132504104607913) (lf 132504104607913)) (node (lf 70925010313305) (lf 720657306387382286) (lf 70925010313305) (lf 70925010313305)) (node (lf 3162371) (lf 765702101975515172) (lf 3162371) (lf 3162371))) (node (node (lf 51129237069845) (lf 6862999530218191224862) (lf 51129237069845) (lf 51129237069845)) (node (lf 3959857181) (lf 12013142042) (lf 3959857181) (lf 3959857181)) (node (lf 13282196226605524254760) (lf 129749620490254) (lf 13282196226605524254760) (lf 13282196226605524254760)) (node (lf 3424567) (lf 891809488611885104) (lf 3424567) (lf 3424567))) (node (node (lf 15235113123) (lf 8855337967672552390696) (lf 15235113123) (lf 15235113123)) (node (lf 1035945575865442438) (lf 1112518862144634928) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 132507192107185) (lf 990873288056635412) (lf 132507192107185) (lf 132507192107185)) (node (lf 756690508969213980) (lf 1062971565098647640) (lf 756690508969213980) (lf 756690508969213980)))) (node (node (node (lf 10134560903) (lf 6641602569237720039448) (lf 10134560903) (lf 10134560903)) (node (lf 15906218155) (lf 8265006138411358617658) (lf 15906218155) (lf 15906218155)) (node (lf 123709890978005) (lf 738665111585325064) (lf 123709890978005) (lf 123709890978005)) (node (lf 115457138711704186634747966) (lf 8117306070738196004896) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 117110136348821) (lf 8855193845887406506012) (lf 117110136348821) (lf 117110136348821)) (node (lf 828761849185206420) (lf 1112497968739041288) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 140752589652128) (lf 5905793038) (lf 140752589652128) (lf 140752589652128)) (node (lf 3211535) (lf 8117459195324550135844) (lf 3211535) (lf 3211535))) (node (node (lf 18144022421519) (lf 8855446048566051340318) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228341791) (lf 135800424103968) (lf 4228341791) (lf 4228341791)) (node (lf 132507057823917) (lf 738671705165348884) (lf 132507057823917) (lf 132507057823917)) (node (lf 3211601) (lf 1071953475720118320) (lf 3211601) (lf 3211601))) (node (node (lf 125906229469349) (lf 8855464068462118993960) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925339) (lf 129754385449040) (lf 1925339) (lf 1925339)) (node (lf 2056403) (lf 738678302235164698) (lf 2056403) (lf 2056403)) (lf 1116985076229275688))) (node (node (node (lf 110511187370119) (lf 7896044216647034552344) (lf 110511187370119) (lf 110511187370119)) (node (lf 105015240155307) (lf 9298167925027583557696) (lf 105015240155307) (lf 105015240155307)) (node (lf 53332690001951) (lf 792708307113869320) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023841345) (lf 8191147090228696973344) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 7895918115861830975622) (lf 8855301932278463594524) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023615) (lf 135801094881294) (lf 2023615) (lf 2023615)) (node (lf 16443547813) (lf 792723697592205326) (lf 16443547813) (lf 16443547813)) (node (lf 3293467) (lf 8707863092075386617892) (lf 3293467) (lf 3293467))) (node (node (lf 35736342749209) (lf 6641611585233067819048) (lf 35736342749209) (lf 35736342749209)) (node (lf 8657575985) (lf 98417297195044) (lf 8657575985) (lf 8657575985)) (node (lf 140203907735759) (lf 8191075026037589147668) (lf 140203907735759) (lf 140203907735759)) (node (lf 3211625) (lf 1071965570347958342) (lf 3211625) (lf 3211625))) (node (node (lf 31339370061861) (lf 7084360466799689891884) (lf 31339370061861) (lf 31339370061861)) (node (lf 1744981) (lf 738665108095483912) (lf 1744981) (lf 1744981)) (node (lf 16443547829) (lf 990882084149297178) (lf 16443547829) (lf 16443547829)) (lf 1116991673299042356))) (node (node (node (lf 1409180) (lf 8855401009271242670104) (lf 1409180) (lf 1409180)) (node (lf 62126769446953) (lf 9150593983432754987092) (lf 62126769446953) (lf 62126769446953)) (node (lf 9371954918371161194654) (lf 1071931485487497224) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926084087873) (lf 1153009474127659040) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 720660063086346376) (lf 6641584558137745408030) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16711688377) (lf 98416223010836) (lf 16711688377) (lf 16711688377)) (node (lf 8121016393) (lf 96762392346638) (lf 8121016393) (lf 8121016393)) (node (lf 3326245) (lf 990885382684540970) (lf 3326245) (lf 3326245))) (node (node (lf 106113677893777) (lf 7084387486198430908456) (lf 106113677893777) (lf 106113677893777)) (node (lf 1867976) (lf 1112510065648828458) (lf 1867976) (lf 1867976)) (node (lf 8657969263) (lf 7305703368091958116372) (lf 8657969263) (lf 8657969263)) (node (lf 3449251) (lf 130849266401360) (lf 3449251) (lf 3449251))) (node (node (lf 1400875) (lf 8265105209906579554348) (lf 1400875) (lf 1400875)) (node (lf 1108003719927611542) (lf 666607517547266056) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140754200477880) (lf 1071953475719790618) (lf 140754200477880) (lf 140754200477880)) (lf 1008923973939626070)))) (node (node (node (node (lf 10872832134) (lf 6862900447727854010392) (lf 10872832134) (lf 10872832134)) (node (lf 3020251173) (lf 7896071253637961613364) (lf 3020251173) (lf 3020251173)) (node (lf 14832853203) (lf 7305631303900850290696) (lf 14832853203) (lf 14832853203)) (node (lf 139105067180253) (lf 1071977664975962138) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 83418980732527781374738436) (lf 8855148809891132719132) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8855301943827497287824) (lf 9372081028500401651824) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 70925010313249) (lf 81369229328398) (lf 70925010313249) (lf 70925010313249)) (node (lf 3260675) (lf 8707628904894762926116) (lf 3260675) (lf 3260675))) (node (node (lf 6241394717) (lf 8412526032412612132894) (lf 6241394717) (lf 6241394717)) (node (lf 4362510381) (lf 135804450734106) (lf 4362510381) (lf 4362510381)) (node (lf 15906726059) (lf 122052099637262) (lf 15906726059) (lf 15906726059)) (node (lf 3195197) (lf 8707755012281399296048) (lf 3195197) (lf 3195197))) (node (node (lf 88253503491431971867082756) (lf 8265096200508301541416) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120453641) (lf 108863664291910) (lf 44535120453641) (lf 44535120453641)) (node (lf 1153054011731837104) (lf 1153002877057892372) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 837756401773658142) (lf 8707863122861712195676) (lf 837756401773658142) (lf 837756401773658142)))) (node (node (node (lf 13356032135) (lf 6641611576436974796824) (lf 13356032135) (lf 13356032135)) (node (lf 15906218149) (lf 8486511182484352008250) (lf 15906218149) (lf 15906218149)) (node (lf 139103053766813) (lf 8781388844198808289288) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304358887615) (lf 6494019613846566944800) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 954862087519248530) (lf 7084333436405832597532) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1098977826827436180) (lf 135798813556744) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15772475619) (lf 738678302235164686) (lf 15772475619) (lf 15772475619)) (node (lf 3326223) (lf 90165859713060) (lf 3326223) (lf 3326223))) (node (node (lf 52228882915343) (lf 9150620975343705309214) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575599) (lf 1112510064977739808) (lf 12953575599) (lf 12953575599)) (node (lf 1080994218402152620) (lf 81369229377556) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3342673) (lf 8781641067768174051376) (lf 3342673) (lf 3342673))) (node (node (lf 1026919682362613922) (lf 9150666016837537234984) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 893021) (lf 120958292295768) (lf 893021) (lf 893021)) (node (lf 1728691) (lf 87966299193370) (lf 1728691) (lf 1728691)) (lf 810743600102408238))) (node (node (node (lf 110512261177481) (lf 9297996766251510611992) (lf 110512261177481) (lf 110512261177481)) (node (lf 131404458746027) (lf 9372026958916594040896) (lf 131404458746027) (lf 131404458746027)) (node (lf 1576329145255452702) (lf 8781442887394336833544) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 70927023743073) (lf 891800692518862880) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 48930482233365) (lf 9150485866255372320796) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076653869361316282518) (lf 16576544782) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 131407143526599) (lf 990882084149297166) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490079) (lf 792726998811541546) (lf 3490079) (lf 3490079))) (node (node (lf 10625756950164884652056) (lf 8486285992607378423848) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 141300197744801) (lf 990890335318802468) (lf 141300197744801) (lf 141300197744801)) (node (lf 140203773452495) (lf 7305649324896429572116) (lf 140203773452495) (lf 140203773452495)) (node (lf 3178861) (lf 1062958370959065158) (lf 3178861) (lf 3178861))) (node (node (lf 3288670217) (lf 8855247897879028072492) (lf 3288670217) (lf 3288670217)) (node (lf 14295916693) (lf 74772159512584) (lf 14295916693) (lf 14295916693)) (node (lf 974951) (lf 93463857414170) (lf 974951) (lf 974951)) (lf 1008908580776837178))) (node (node (node (lf 1215997190170861574) (lf 8855446045267516456984) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 11216124835161333661736) (lf 9150666042126304673878) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1843297) (lf 1062924286098604040) (lf 1843297) (lf 1843297)) (node (lf 141304358969537) (lf 1071944679627096096) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 828750302635262088) (lf 8855193846986918133790) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1531963) (lf 806237801720135700) (lf 1531963) (lf 1531963)) (node (lf 7584129097) (lf 1062946276330831886) (lf 7584129097) (lf 7584129097)) (node (lf 3260715) (lf 1153014971685797930) (lf 3260715) (lf 3260715))) (node (node (lf 123705863905425) (lf 8486340035802906968104) (lf 123705863905425) (lf 123705863905425)) (node (lf 1468229559387750471) (lf 1112519961253625898) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 62129856716849) (lf 8191147083631627206676) (lf 62129856716849) (lf 62129856716849)) (node (lf 3416479) (lf 1071977664975962192) (lf 3416479) (lf 3416479))) (node (node (lf 1342097980676988962) (lf 9371954890327439704108) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 66526426882133) (lf 8781316786604770230280) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980599019) (lf 990900775847247898) (lf 16980599019) (lf 16980599019)) (lf 1135030261064368224)))) (node (node (node (node (lf 1105927) (lf 8264852997332330070040) (lf 1105927) (lf 1105927)) (node (lf 59926672416805) (lf 8486403092794760036404) (lf 59926672416805) (lf 59926672416805)) (node (lf 1126021967399051474) (lf 8191075019440519381000) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 139104664527069) (lf 1153043558988234778) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 83418980840616371656237060) (lf 6641584557038233780252) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1532083) (lf 135798813048840) (lf 1532083) (lf 1532083)) (node (lf 70925010214945) (lf 1071938082556772366) (lf 70925010214945) (lf 70925010214945)) (node (lf 3383707) (lf 792723700276658212) (lf 3383707) (lf 3383707))) (node (node (lf 121506840682645) (lf 8486340030305348829214) (lf 121506840682645) (lf 121506840682645)) (node (lf 8389140509) (lf 130853897093146) (lf 8389140509) (lf 8389140509)) (node (lf 15772442795) (lf 999920069864292366) (lf 15772442795) (lf 15772442795)) (node (lf 3350935) (lf 990888681219424304) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414894044026257412) (lf 8265105207707556298792) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5973352521) (lf 1112519963132674118) (lf 5973352521) (lf 5973352521)) (node (lf 2056437) (lf 1153002877057957908) (lf 2056437) (lf 2056437)) (node (lf 810740301567524904) (lf 9445795936206219739228) (lf 810740301567524904) (lf 810740301567524904)))) (node (node (node (lf 9740205143286557491204) (lf 7084360455804573614104) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026184060971) (lf 9150620990736868098106) (lf 61026184060971) (lf 61026184060971)) (node (lf 139103053717661) (lf 765686708812726280) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445881521099734106334) (lf 8117333092335960277024) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10671562903) (lf 8855247889082935050268) (lf 10671562903) (lf 10671562903)) (node (lf 1515687) (lf 1112518859460280328) (lf 1515687) (lf 1515687)) (node (lf 1876069) (lf 87966299193358) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 1071946878650286116) (lf 3277077) (lf 3277077))) (node (node (lf 104464343359638) (lf 6862963506918730334248) (lf 104464343359638) (lf 104464343359638)) (node (lf 12819325087) (lf 1071955128343183392) (lf 12819325087) (lf 12819325087)) (node (lf 1957999) (lf 1062930883167862804) (lf 1957999) (lf 1957999)) (node (lf 3195229) (lf 9445732861622180626480) (lf 3195229) (lf 3195229))) (node (node (lf 6912598055) (lf 9372062974519473537064) (lf 6912598055) (lf 6912598055)) (node (lf 1513271053890756680) (lf 1062970470351863900) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16980582645) (lf 1062937480237678618) (lf 16980582645) (lf 16980582645)) (lf 1080959577745129518))) (node (node (node (lf 900812294115631238) (lf 8486403077401597247512) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1071961176731410602) (lf 8486511190180933402696) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 123710025162911) (lf 8117459179931387346952) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889590881) (lf 8707755003485306273824) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 84628054252200188107210772) (lf 9150593952646429409308) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4362543129) (lf 135804450734094) (lf 4362543129) (lf 4362543129)) (node (lf 1108012517094375590) (lf 792726996127137806) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3277089) (lf 8781442906086034505770) (lf 3277089) (lf 3277089))) (node (node (lf 88521357631633) (lf 6862999535715749363752) (lf 88521357631633) (lf 88521357631633)) (node (lf 869299194036617376) (lf 1112518861339328548) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9372026984762366017710) (lf 8191093040436098662420) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3342701) (lf 8707854103567829532742) (lf 3342701) (lf 3342701))) (node (node (lf 101716168319113) (lf 9297996777246626889772) (lf 101716168319113) (lf 101716168319113)) (node (lf 1098999269653364884) (lf 1071931485486956552) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023639) (lf 1062942977795899418) (lf 2023639) (lf 2023639)) (lf 1135009370343440442))) (node (node (node (lf 97317584773257) (lf 9298194924635115274264) (lf 97317584773257) (lf 97317584773257)) (node (lf 106114751783057) (lf 9150666047623862812768) (lf 106114751783057) (lf 106114751783057)) (node (lf 53332690051105) (lf 8781641045777941495816) (lf 53332690051105) (lf 53332690051105)) (node (lf 141303956250817) (lf 8781641058972081029152) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1270046982769180699) (lf 6862963501421172195358) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 137451705688242) (lf 98416223518740) (lf 137451705688242) (lf 137451705688242)) (node (lf 8121098313) (lf 108857557303310) (lf 8121098313) (lf 8121098313)) (node (lf 3178801) (lf 8191345254109859774506) (lf 3178801) (lf 3178801))) (node (node (lf 1335331) (lf 7822284270745919422504) (lf 1335331) (lf 1335331)) (node (lf 127008023060679) (lf 96765009854512) (lf 127008023060679) (lf 127008023060679)) (node (lf 70926084186193) (lf 891794095449096212) (lf 70926084186193) (lf 70926084186193)) (node (lf 756688309945958424) (lf 1153043558988234832) (lf 756688309945958424) (lf 756688309945958424))) (node (node (lf 102816082665643) (lf 8486313017503677579310) (lf 102816082665643) (lf 102816082665643)) (node (lf 66526426882121) (lf 765686706262458376) (lf 66526426882121) (lf 66526426882121)) (node (lf 17114816731) (lf 5906235418) (lf 17114816731) (lf 17114816731)) (lf 1135032460087623780))))) (node (node (node (node (node (lf 155655) (lf 5829873772398985314328) (lf 155655) (lf 155655)) (node (lf 1053944579064430763) (lf 9298194936729743179822) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 53332287234073) (lf 990866690986426376) (lf 53332287234073) (lf 53332287234073)) (node (lf 2072701) (lf 140746078945306) (lf 2072701) (lf 2072701))) (node (node (lf 14161191059) (lf 6198817663272125448220) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766673) (lf 8855473108646722584676) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332689952801) (lf 8781713103371979554824) (lf 53332689952801) (lf 53332689952801)) (node (lf 9482770506746634698944) (lf 9445804910420125663264) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 2214830107) (lf 9297933719155262193694) (lf 2214830107) (lf 2214830107)) (node (lf 4362559517) (lf 135800423710746) (lf 4362559517) (lf 4362559517)) (node (lf 13282160192310947151912) (lf 5906235406) (lf 13282160192310947151912) (lf 13282160192310947151912)) (node (lf 3326257) (lf 8781650071668893925418) (lf 3326257) (lf 3326257))) (node (node (lf 15235063971) (lf 9371810772940340330536) (lf 15235063971) (lf 15235063971)) (node (lf 963883583378350214) (lf 999897535378866224) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7583965233) (lf 8781541973183208931348) (lf 7583965233) (lf 7583965233)) (node (lf 864774701003046936) (lf 1062970465587003480) (lf 864774701003046936) (lf 864774701003046936)))) (node (node (node (lf 1543626759) (lf 6641584554839210524696) (lf 1543626759) (lf 1543626759)) (node (lf 130304007577771) (lf 8855473082258443518004) (lf 130304007577771) (lf 130304007577771)) (node (lf 8389369941) (lf 6493992579054663139336) (lf 8389369941) (lf 8389369941)) (node (lf 1153060609204256988) (lf 7305649331493499338784) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 117110136283283) (lf 8264898035527627112476) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557072917) (lf 806237800914829320) (lf 3557072917) (lf 3557072917)) (node (lf 140752589668572) (lf 96760244682766) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293449) (lf 9445525689442251440164) (lf 3293449) (lf 3293449))) (node (node (lf 18144022454287) (lf 8265042151815214858270) (lf 18144022454287) (lf 18144022454287)) (node (lf 11658900736126092673052) (lf 1112485875721568288) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 139104127639781) (lf 1071986461069115406) (lf 139104127639781) (lf 139104127639781)) (node (lf 3293511) (lf 990888681219489840) (lf 3293511) (lf 3293511))) (node (node (lf 125905692565667) (lf 9298167911833444024360) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490503816) (lf 135804450734160) (lf 13490503816) (lf 13490503816)) (node (lf 2023651) (lf 8707863083279293595668) (lf 2023651) (lf 2023651)) (lf 1026913083681701928))) (node (node (node (lf 84122371432583) (lf 9297969744653746339864) (lf 84122371432583) (lf 84122371432583)) (node (lf 61027123585039) (lf 8855337980866691924032) (lf 61027123585039) (lf 61027123585039)) (node (lf 1135030266232471708) (lf 8781415865796572561416) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2105473) (lf 792721500716531744) (lf 2105473) (lf 2105473))) (node (node (lf 10671546503) (lf 8855274910680699322396) (lf 10671546503) (lf 10671546503)) (node (lf 1466519) (lf 98417296834574) (lf 1466519) (lf 1466519)) (node (lf 16443613413) (lf 1071944679626637326) (lf 16443613413) (lf 16443613413)) (node (lf 3195163) (lf 8191345250811324891172) (lf 3195163) (lf 3195163))) (node (node (lf 122058542669974) (lf 8486276985408123666472) (lf 122058542669974) (lf 122058542669974)) (node (lf 1581121) (lf 1112485875990003748) (lf 1581121) (lf 1581121)) (node (lf 140203907735783) (lf 720657309608706068) (lf 140203907735783) (lf 140203907735783)) (node (lf 3318163) (lf 990900775847329862) (lf 3318163) (lf 3318163))) (node (node (lf 15503581351) (lf 8486285994806401679404) (lf 15503581351) (lf 15503581351)) (node (lf 14430134419) (lf 666607512983814152) (lf 14430134419) (lf 14430134419)) (node (lf 16980549845) (lf 891802890870751258) (lf 16980549845) (lf 16980549845)) (lf 1008905282241953844))) (node (node (node (lf 1278096) (lf 9298113859841822457880) (lf 1278096) (lf 1278096)) (node (lf 62125695688745) (lf 8265105231896812109908) (lf 62125695688745) (lf 62125695688745)) (node (lf 140202699612319) (lf 990866690986868744) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926621089889) (lf 999887084515360800) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 101715631349909) (lf 9298194926834138529820) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711622837) (lf 130853897093134) (lf 16711622837) (lf 16711622837)) (node (lf 8121098343) (lf 999892582073188366) (lf 8121098343) (lf 8121098343)) (node (lf 3227941) (lf 8707755008982864412714) (lf 3227941) (lf 3227941))) (node (node (lf 88521223381137) (lf 8486313014205142695976) (lf 88521223381137) (lf 88521223381137)) (node (lf 1153027619828400288) (lf 98417699848234) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1974385) (lf 765693305882492948) (lf 1974385) (lf 1974385)) (node (lf 3309935) (lf 120952453791824) (lf 3309935) (lf 3309935))) (node (node (lf 828755251310133384) (lf 8265042159511796252716) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 122609976533143) (lf 6493920521460625080328) (lf 122609976533143) (lf 122609976533143)) (node (lf 140754200477940) (lf 990888681219162138) (lf 140754200477940) (lf 140754200477940)) (lf 1080973871396290632)))) (node (node (node (node (lf 1204359) (lf 8855139800492854706200) (lf 1204359) (lf 1204359)) (node (lf 26941055131685) (lf 8855274923874838855732) (lf 26941055131685) (lf 26941055131685)) (node (lf 103972048137830297584074776) (lf 1152996279987683336) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8389501021) (lf 130849266401306) (lf 8389501021) (lf 8389501021))) (node (node (lf 46731190542357) (lf 7084261378811794538524) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030800529) (lf 9150666050922397696102) (lf 132503030800529) (lf 132503030800529)) (node (lf 53332555800609) (lf 738671705165299726) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195139) (lf 765702102512386084) (lf 3195139) (lf 3195139))) (node (node (lf 6241361947) (lf 7084360459103108497438) (lf 6241361947) (lf 6241361947)) (node (lf 8389091381) (lf 16576544794) (lf 8389091381) (lf 8389091381)) (node (lf 16040960235) (lf 130849266335758) (lf 16040960235) (lf 16040960235)) (node (lf 3506487) (lf 891809489148756016) (lf 3506487) (lf 3506487))) (node (node (lf 8338730055520019054755) (lf 9150485872852442087464) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 1112519961656279088) (lf 1646665) (lf 1646665)) (node (lf 141303419363505) (lf 999880487445594132) (lf 141303419363505) (lf 141303419363505)) (node (lf 774706006990356510) (lf 1153043558988234840) (lf 774706006990356510) (lf 774706006990356510)))) (node (node (node (lf 11208302727) (lf 6862963498122637312024) (lf 11208302727) (lf 11208302727)) (node (lf 11879686309) (lf 8855301948771138011194) (lf 11879686309) (lf 11879686309)) (node (lf 123709890977949) (lf 8117306057544056471560) (lf 123709890977949) (lf 123709890977949)) (node (lf 115457138711704186634616894) (lf 8191093047033168429088) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 810733705035423890) (lf 9150341751067296202780) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1098979476296319140) (lf 98415418146824) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15504023779) (lf 120952453283854) (lf 15504023779) (lf 15504023779)) (node (lf 3244303) (lf 8191246171619522560036) (lf 3244303) (lf 3244303))) (node (node (lf 34636831121423) (lf 9150593953745941037086) (lf 34636831121423) (lf 34636831121423)) (node (lf 8523341883) (lf 98417028825120) (lf 8523341883) (lf 8523341883)) (node (lf 139104396091565) (lf 765693303332225044) (lf 139104396091565) (lf 139104396091565)) (node (lf 3244369) (lf 1153018270220746800) (lf 3244369) (lf 3244369))) (node (node (lf 125906229502117) (lf 9150611973642008690728) (lf 125906229502117) (lf 125906229502117)) (node (lf 15705260238) (lf 135805524607056) (lf 15705260238) (lf 15705260238)) (node (lf 2056371) (lf 765699900402040858) (lf 2056371) (lf 2056371)) (lf 1134999474738790440))) (node (node (node (lf 110512261111943) (lf 8264979098121896673304) (lf 110512261111943) (lf 110512261111943)) (node (lf 131403519221931) (lf 9371954901322555981888) (lf 131403519221931) (lf 131403519221931)) (node (lf 69825498701855) (lf 8117360100739585015816) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023808625) (lf 8707655924293503942688) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 1253401) (lf 9298023790048298139676) (lf 1253401) (lf 1253401)) (node (lf 1368215) (lf 98418102239246) (lf 1368215) (lf 1368215)) (node (lf 1099008066820260004) (lf 891802890870751246) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3326235) (lf 8781650068370359042084) (lf 3326235) (lf 3326235))) (node (node (lf 53330676293663) (lf 6862972514117985091624) (lf 53330676293663) (lf 53330676293663)) (node (lf 8657575969) (lf 135800692539428) (lf 8657575969) (lf 8657575969)) (node (lf 140203907735727) (lf 8707583860102396117012) (lf 140203907735727) (lf 140203907735727)) (node (lf 3228009) (lf 1153030364848586822) (lf 3228009) (lf 3228009))) (node (node (lf 26940786647049) (lf 7379508371979579588652) (lf 26940786647049) (lf 26940786647049)) (node (lf 51133264076821) (lf 765686706262360072) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443416757) (lf 1062939679260966938) (lf 16443416757) (lf 16443416757)) (lf 1135006071808557108))) (node (node (node (lf 148436083138566) (lf 9150548914451132366872) (lf 148436083138566) (lf 148436083138566)) (node (lf 11215908654132681343016) (lf 9150666041026793046100) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 9371954918371161129118) (lf 1152996279988125704) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 116061638501487749844697152) (lf 990879885126467616) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 828750302635278484) (lf 6862945487022662680606) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12416524441) (lf 806232304161914900) (lf 12416524441) (lf 12416524441)) (node (lf 8121016361) (lf 96762929217550) (lf 8121016361) (lf 8121016361)) (node (lf 3162411) (lf 999892582073499690) (lf 3162411) (lf 3162411))) (node (node (lf 123705863938193) (lf 7379535391378320605224) (lf 123705863938193) (lf 123705863938193)) (node (lf 15302557896) (lf 1062947929759514666) (lf 15302557896) (lf 15302557896)) (node (lf 7584211025) (lf 792714903646765076) (lf 7584211025) (lf 7584211025)) (node (lf 3506553) (lf 140746079010896) (lf 3506553) (lf 3506553))) (node (node (lf 25841543503907) (lf 9371909854331165917228) (lf 25841543503907) (lf 25841543503907)) (node (lf 1108007568553853078) (lf 8117233999950018412552) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056315) (lf 1153018270220419098) (lf 2056315) (lf 2056315)) (lf 1080981567977685078)))) (node (node (node (node (lf 1409359877) (lf 7084261376612771282968) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964965) (lf 8265006135112823734324) (lf 59926403964965) (lf 59926403964965)) (node (lf 16846135515) (lf 720650712538939400) (lf 16846135515) (lf 16846135515)) (node (lf 141304224719085) (lf 1153042459476590618) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 83418980840616371656237074) (lf 9150296715071022415900) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 434227) (lf 98415417606152) (lf 434227) (lf 434227)) (node (lf 70925010280529) (lf 81369766199310) (lf 70925010280529) (lf 70925010280529)) (node (lf 3293443) (lf 8781415881189735350308) (lf 3293443) (lf 3293443))) (node (node (lf 6241361941) (lf 8855247890182446678046) (lf 6241361941) (lf 6241361941)) (node (lf 4362510365) (lf 122057803939866) (lf 4362510365) (lf 4362510365)) (node (lf 16040943843) (lf 129749620555790) (lf 16040943843) (lf 16040943843)) (node (lf 3244349) (lf 8781541988576371720240) (lf 3244349) (lf 3244349))) (node (node (lf 88255274414894044227608610) (lf 8855392010868080934952) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 5973286983) (lf 135802974240838) (lf 5973286983) (lf 5973286983)) (node (lf 140753663541424) (lf 990873288056700948) (lf 140753663541424) (lf 140753663541424)) (node (lf 963857191340261406) (lf 8781650099156684619868) (lf 963857191340261406) (lf 963857191340261406)))) (node (node (node (lf 891803995751907463) (lf 7084333434206809341976) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 1062946280693907620) (lf 9298167921729048674362) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 139103322218709) (lf 9445471630853560107016) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304358756543) (lf 7305676353091263610912) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 954862087519273109) (lf 8855220867485170778140) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 93696104730989123072213014) (lf 990890333439754248) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15504007331) (lf 765699900402040846) (lf 15504007331) (lf 15504007331)) (node (lf 3178773) (lf 990882084149657636) (lf 3178773) (lf 3178773))) (node (node (lf 86441664369572614550798358) (lf 9298194927933650157598) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953575583) (lf 1062947929088426016) (lf 12953575583) (lf 12953575583)) (node (lf 1135039063399415980) (lf 81369766248468) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3211609) (lf 9445723854422925869104) (lf 3211609) (lf 3211609))) (node (node (lf 1026919682631049378) (lf 9298239969427482083368) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14966972615) (lf 135804450734168) (lf 14966972615) (lf 14966972615)) (node (lf 9224480056518695862450) (lf 87966836064282) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 837765197866680366))) (node (node (node (lf 110512261243017) (lf 8855301930079440338968) (lf 110512261243017) (lf 110512261243017)) (node (lf 855780697969082534) (lf 9298276011418640646208) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 123710025195735) (lf 9445525674049088651272) (lf 123710025195735) (lf 123710025195735)) (node (lf 70927023743041) (lf 891800693055733792) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 31337759285257) (lf 8855392004271011168284) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 12013207566) (lf 1515577) (lf 1515577)) (node (lf 131407143297191) (lf 999889283538255886) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178785) (lf 8117360119431282688042) (lf 3178785) (lf 3178785))) (node (node (lf 10625756967207516225564) (lf 8855220874082240544808) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197695665) (lf 990882085961695268) (lf 141300197695665) (lf 141300197695665)) (node (lf 140203773452463) (lf 738671708118220820) (lf 140203773452463) (lf 140203773452463)) (node (lf 3195245) (lf 1071965570348023878) (lf 3195245) (lf 3195245))) (node (node (lf 92919941079177) (lf 9297969755648862617644) (lf 92919941079177) (lf 92919941079177)) (node (lf 16443482325) (lf 74772696383496) (lf 16443482325) (lf 16443482325)) (node (lf 2040055) (lf 93464394285082) (lf 2040055) (lf 2040055)) (lf 1026922979286351930))) (node (node (node (lf 10805715081) (lf 9150593950447406153752) (lf 10805715081) (lf 10805715081)) (node (lf 106114751783081) (lf 9298239994716249522262) (lf 106114751783081) (lf 106114751783081)) (node (lf 53332690051161) (lf 1071931485487562760) (lf 53332690051161) (lf 53332690051161)) (node (lf 141304358904001) (lf 1153009474127724576) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 32437673631771) (lf 9297915704756752678942) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959775259) (lf 806241100255068180) (lf 3959775259) (lf 3959775259)) (node (lf 7584129065) (lf 1071953475719790606) (lf 7584129065) (lf 7584129065)) (node (lf 3309867) (lf 990885382684606506) (lf 3309867) (lf 3309867))) (node (node (lf 123708011454609) (lf 8855274917277769089064) (lf 123708011454609) (lf 123708011454609)) (node (lf 1468220762355195910) (lf 891811144321777712) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 8657969261) (lf 8707655917696434176020) (lf 8657969261) (lf 8657969261)) (node (lf 3441023) (lf 1153042459476590672) (lf 3441023) (lf 3441023))) (node (node (lf 1342104577880981547) (lf 8855473077860397006892) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 48934106603545) (lf 9445399573259522048008) (lf 48934106603545) (lf 48934106603545)) (node (lf 16980599003) (lf 999907975236206618) (lf 16980599003) (lf 16980599003)) (lf 1035953268285292644)))) (node (node (node (node (lf 1006706695) (lf 8855148807692109463576) (lf 1006706695) (lf 1006706695)) (node (lf 7315267629) (lf 8855337974269622157364) (lf 7315267629) (lf 7315267629)) (node (lf 1810525) (lf 8707583853505326350344) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975724) (lf 1071986461069115418) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 99516071190675) (lf 6862945485923151052828) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466531) (lf 806232303356608520) (lf 1466531) (lf 1466531)) (node (lf 141302345490653) (lf 1153002877057400846) (lf 141302345490653) (lf 141302345490653)) (node (lf 3178761) (lf 8117360116132747804708) (lf 3178761) (lf 3178761))) (node (node (lf 14832378013) (lf 7822284265248361283614) (lf 14832378013) (lf 14832378013)) (node (lf 8389042221) (lf 806234503990509600) (lf 8389042221) (lf 8389042221)) (node (lf 16846250155) (lf 1062970465587003406) (lf 16846250155) (lf 16846250155)) (node (lf 3162439) (lf 999895880608383024) (lf 3162439) (lf 3162439))) (node (node (lf 88255274414894044227608580) (lf 8855401018067335692328) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 48933703852041) (lf 12013207632) (lf 48933703852041) (lf 48933703852041)) (node (lf 2007267) (lf 8191345242015231868948) (lf 2007267) (lf 2007267)) (node (lf 837761899331797032) (lf 8781713150650979549278) (lf 837761899331797032) (lf 837761899331797032)))) (node (node (node (lf 9740205152082650513412) (lf 7379508360984463310872) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941189316623) (lf 9298194943326812946490) (lf 26941189316623) (lf 26941189316623)) (node (lf 1135030266232520916) (lf 765686709349597192) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445881521099734106302) (lf 8191120068630932701216) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10268893319) (lf 7084387479601361141788) (lf 10268893319) (lf 10268893319)) (node (lf 1515671) (lf 98416222961678) (lf 1515671) (lf 1515671)) (node (lf 7315693605) (lf 87966836064270) (lf 7315693605) (lf 7315693605)) (node (lf 3293461) (lf 1153011673150914596) (lf 3293461) (lf 3293461))) (node (node (lf 122056529404054) (lf 7084324435803647606824) (lf 122056529404054) (lf 122056529404054)) (node (lf 17114325179) (lf 1071944680231256096) (lf 17114325179) (lf 17114325179)) (node (lf 1648386740367253606) (lf 1071938082556821524) (lf 1648386740367253606) (lf 1648386740367253606)) (node (lf 3244381) (lf 8781713125362212110384) (lf 3244381) (lf 3244381))) (node (node (lf 11745435815) (lf 9372080988917983051816) (lf 11745435815) (lf 11745435815)) (node (lf 14430150867) (lf 1112518865097424988) (lf 14430150867) (lf 14430150867)) (node (lf 16712114405) (lf 1071944679626637338) (lf 16712114405) (lf 16712114405)) (lf 1116988374764159022))) (node (node (node (lf 900812294652502150) (lf 8855337958876459368472) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1071961176731410598) (lf 8855446071655795523656) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 140202833862863) (lf 8191246156226359771144) (lf 140202833862863) (lf 140202833862863)) (node (lf 70926889590849) (lf 8781541979780278698016) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 88520954929301) (lf 8486529180390187106332) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120639513) (lf 129749620252686) (lf 8120639513) (lf 8120639513)) (node (lf 1108016365720617126) (lf 891806189405683726) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3293473) (lf 9445525692740786323498) (lf 3293473) (lf 3293473))) (node (node (lf 106113677910173) (lf 7084360464600666636328) (lf 106113677910173) (lf 106113677910173)) (node (lf 1153027620231119024) (lf 1071955128611618852) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8855513644349823500462) (lf 8707601874500905631764) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162479) (lf 8781641079862801956934) (lf 3162479) (lf 3162479))) (node (node (lf 101716705222793) (lf 7379562415175108132908) (lf 101716705222793) (lf 101716705222793)) (node (lf 1761367) (lf 666607513386516488) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 1071950177184858138) (lf 2039929) (lf 2039929)) (lf 1080969473349779520))) (node (node (node (lf 96767761850504) (lf 9150666008041444212760) (lf 96767761850504) (lf 96767761850504)) (node (lf 132503030849681) (lf 9298240000213807661152) (lf 132503030849681) (lf 132503030849681)) (node (lf 53332690018385) (lf 9445723832432693313544) (lf 53332690018385) (lf 53332690018385)) (node (lf 141303419248833) (lf 9445723845626832846880) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1270046982634954770) (lf 7084324430306089467934) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 137451504287914) (lf 1062947928283119636) (lf 137451504287914) (lf 137451504287914)) (node (lf 8121098281) (lf 990900775847247886) (lf 8121098281) (lf 8121098281)) (node (lf 3211569) (lf 8707854088174666743850) (lf 3211569) (lf 3211569))) (node (node (lf 2617548835) (lf 7896071247040891846696) (lf 2617548835) (lf 2617548835)) (node (lf 118210990497927) (lf 135801497845808) (lf 118210990497927) (lf 118210990497927)) (node (lf 70926084186161) (lf 891794095985967124) (lf 70926084186161) (lf 70926084186161)) (node (lf 774702708455473176) (lf 1071986461069115472) (lf 774702708455473176) (lf 774702708455473176))) (node (node (lf 102815948431523) (lf 8265006131814288850990) (lf 102815948431523) (lf 102815948431523)) (node (lf 66526426882073) (lf 792708304429334536) (lf 66526426882073) (lf 66526426882073)) (node (lf 17114816699) (lf 120952453726234) (lf 17114816699) (lf 17114816699)) (lf 1117024658647875696))))))
set_option maxRecDepth 524288 in
private def p30505 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf5c873c4cd06e143961dc83aea197105c86550e3830a0052870c3a908811d9e3a38766a1bf0e9c1b650db805a436a86ec0771fe1436e01782d48a0b134c28250d980f63fc286bc01701b200f2354c71d0d5143562e2861ea1a7146c1278204a1a3036c2478158a19f0f0420e50cd81a62042865c4150b6d432637b86cca18f0a9c04d50a785ee1f5283fc68720fe1a22363c7730d8d1b7685386dca18b431408781151b69431673281071bfd421628e9084a18706ac0f24faf853a3eba4dfc5fd0c8126ee4dd89a70ca226fa85cc33721720512860c1a103c50bf614e833d05f942fe06d803ca043177481050bd853a0bf285dc2f71c8142e615f835c87db17741f646c58d8a02543b886b6a16f0d2c13950b5845242ce0c28208a0cb419c83247078e3a1c1a858c3bf0b6d42be0ea8fe8a15b146c2b050ab9c0e0bdc77a474b802206ca36ac74b0da942a608381111a69429e3b286a4a14b1a8435cc7730d711a8e3819071211101163b586a3008701140008042a1470b2c1ae509ba13610fa850c3d707a2423284fc48313c142761a28640a1370f5c1e8908ea047177481146bb8ed61aea84cc83d061e212284bc51d075d42560a990938d8a1dc436b5035882640d2848c7350dc31c74370508f875e423628c85170b6d421e1d09086a11718347ae50898696055a7e0c08301251d5e7e08756a10f075401f5085831a082a82bc4a320ad420e2cf85ab0c4942063198560a0ff16f4312507d845201b283dc51b04521af283cc185036140de37f87158ee61c52377d0370ddd41de3808270a0eb039402d5073830a08a40d847198eca1c62838c7650db941be37787710df91cf63b9873ca0db146c1d7506b85ee1f72833c4130c66419a834c41320cf127c23750658942047c209846f0882110c31c90638b8e187a830c51b0415417e3828732a0bb17742ec8472a0b717742ec8468a0b30b142d984da8d971d9436550578c6611ba82ac031074a0e22829c185036541461aa835905a9413e150829f00294136826848b093239e2826cf85092639c2825c48b18e54126345854f0d091c163a387049f334124825847f09163e62825d0491eee11dc7be50498902125c2468f70a08f0f641b5475b8a2a0eba238c7470eb511b623883a908d941161d583ad08d515162a68545075d410e06283ea8e17176419f870a8c83176432042fb853a0bea355c01f00de1aac3b8869f20830e8c01e503f87aa16da2f5c5d70bd540f6037903b807a40e635590378ee21a7a81ac4a108850bee19e82faa0670ce41af50318ed61a8a2f6c5d70bd940be3b98756a05b40ac19b835ca0570afc15d813c90e7175c4395029826a03ea813c17106c540960b68362a0470324810c3bf07d9407e167813ca03b1c8c3b586aea03701bc80cc00701f5405e0df82570576078a80ac34104ad221619a81bf04ee095a2f4c5d70bd10cb62c4857f0ae63dfa09bc299065a03dc2e882df017204da369c3430abd050e2e28142851b0ba419c828d06bd04de09b82b7110a1b4a809c5d90be618f2180c29d0bfe0c023b7c5c50c411a6e34d876e856b0a6c15a500d853a4032808c29b05c20ac2295c52d0369050e295861e827f04fc1658142a01f1724310500d86660bea805c5d70b860b9c2f44775895e1372384c7750e111c2e2ff86408d3b1a7438582b6a0130bdc61e50078b5e0b52361c5f30b6d1a6e34d86c2855f0a6c15742b385360aca12ec5f30c7d096e12d82c904b9401628a86bd830a0812313c7650d790ab614d82ac8c47189c2ce8622a00722844af830d12d9400614e85f905fd215e2ee80c1077e0faa422c857108a0c5c4074fff8bae16fc4314ffd8b8a18947fdc5ab099d261614e82fa85e3175c178497f8b8e1892435c5d710d525f62ed81c5096e136a1b3c98512fe0fd44be40f58b3a16b41ee40ed81ea0afc076436386ce0aec1b14987930e2604328898485e30bc42e085ea9ff3293c540866915093fde15d82c903cd3fd65288a910c9a2a4a7f9c11d07b211027f8c11f00cd3fbe08d80668ea302ac03346998d321d424d0c23500d1267617481e905920d7a4ccc12100cd17b617685ec93270adc37d88858eda1c3243bc5d705e217b20f5c1eb0596190a437c5dd0a8a0ebc1e284630bfa0fac165864090cb030407941eb8bb20fac2d6863c8383070426f41e583ca0af40f5486385e217aa1f9c86310ca21bc1f9887690e717042f342f385e617b2435c2f30bd5100620089a1134a0fcc4cc4401880226741fa899488030fe4200899290c7218443583f510c521861fc840110c121a6442887307ea21a27f6c1c7095e136a7f5c5bf0bcd3fa61cd8fcc8de31dc437746918d221bc40fa4fe7845e01a27f2c1271fc700ac0374fe183a606627efc01903a600fa37bc6990ded1bae3a386ea9fbb10642db4fdb9f6207d27ecc7730de13f5e00f80709fab00ac7e9c24100e13f467dd86e29f9f01c47d8cfb10de13f36012803e9f9708f40fa4fc9845a01a27e3c2ef03c51c7e3b8871e9f8b00fc7e1c6e51f831dcc3504fbf83b601727dec02b00e13eee3b886aa9f73038c16a4fb78d3e3ed63b886c49f671b1c7d8c7730d591b9e3b586e69f5f0cfc2ff82fc9f5b068c00a4fab85d605cc0794fa99f522a3c27b89b29f53138427289b49f4f070426d4fa581820faa7d1c0330719) (ReplayFast.packedGroup 6 0x101406e869b0bc949562e485f9217a400415d833b200a0aba2a2c5450c7d494e2878536a4a3104c927c3bb075d471601591c4a49b020c882524b8a0e1a6439352498bf20822126c223030a0eb420b86bd0412093485e5247845e01b2822c3ab208a11a41a2863ea48b127c8955243824201b28d1c017234549061ed903ea47f047c8cb512b877644aa890d1210d3d461e29d85350bea461a91ec5130a220f5c91dc3d10b6d48e635a8734a46f01ec7f7511b8106446a376c6ed0eb948d63548734a467186c21f51cd89964732918c181033148be387872ea45b09c4039922b9f761bf2914c4b3095e00541c58389076e410a913c70504e9489624f8442a4470edc42b5221876e0e2290fc1af016d43fe10990fea43b002401f521b874e228a90ccfc30331485e25e836ca42b17845255213801e02ca908c4af0b6d483e20d851f075d483620d841923dd482e0e1818ea413106c1d75207890604c401583e108a61d24902c6b52369478606d91e0a3b3411c1ec812123b22662901c3b9211d48061208072a3ff090c7de51fd8d5a1b1c07d51f9a3f202528fdc4430882171c2fa85b6a3f3001c01e51f78106473a8fac2431f9e43e28f9c07922ad1b7636e8154a3e3089403451ef8982131c2db4fdb8486060410b8fdb1f7947b601280170736419c89991a2a3d7005c00f91a30d3e3eec8dc51698d8e45a28f4c07f00cd479e1d3836aa3cb049c07351e3a37601ca8f0c01f237d477e25e86070a45477638786c8a23700ac093868f22350036365800ca3b70e9482351d980a602c28ebc5c5099d47561e383eca3a7021c1e5c3e50795474620983aea39f04ac07d51cd846206e219fd189075d0c0619f8300a397049c07d91c9a12605528e3c127238b447c07d51c3802206d28e0cfb100e546fe0988483236a46f60aa91bba0e21ac28dcc12700dd46de0418094a36b04c403751b3830a088c0d951b1848601ca8d7c3b7075d46b60c684baa28b132c8a251ab89961de28d4c1d31fd1469e06d91a5803e00f28d1c0d3007946861028209037e0cec12f519f847601c28cec07700cd1a5e37b8696a33708d403651998a1e43928a4c3a92291465e03d823300d5465635d86c8a32704d403951918bf20bf28c7c4a50885463626989f6a317134c1ba51898a26461e28885b6a30b02bc05885cf055d460e2e682b4899306c40d984c9056146062c8861b0a6d45fe1bc823909a2157a8bec70504e145ee1f08376a1f3060487c5179a19616dc28983aea2ef43ec81c803aa2eb0de48b9d01d1f7945c628a82270409452626084c706d2432c2228527075d187630e9148a28b143c1189144a2df04d4037516d8996437a8b5c6f70d7d45a63a084529f7308ac7dc516780120de28b2c61b0a65458e1d2916189960db28afc2e305614576171915b8b9e0ac28acc07b22af08cc034515589960dc28a9c68b0d1217cc32245ff867e17fc3225151895e136a8a7c23b1f79453633886209faf090c7eb514b875614d28a4d0cb075d3f8625e8fe0a28f143c8a2c58d0a6944ee03d80689f73132c1b88515030a44f40db81b305c644ea074c0e91f71450e19d90bca283114c89fc7450e4944f626385390b8e0dc289dc0ad056144e629c91378b8e188289ac413076e1d6a899c71f0d3d44c6265912f8a7210f41b84065845e0192896c3a50062016a895c63308d144a6041810d01f5449e30182fca24b0b54891c0c3018e0052890cfbb00dd447e36586b100dd447604180faa2371ab403751198dca066288bc07b044a019288ac18103e9434e11290d2a2270dac888c5cb099d443e00d819f221b026c25e83cd06e1442e1d6875ea213022400a51078106441411c80710d5a1b1c34790e302fa0bd41045105840a081c0be82f50d261b2407f5103897a0662880c2e5055d43fe11d8fcf0ed941961dd9064a1fb436c02c50fb803e3f4a87cc24303e90dee2b2846d09a20f7c1bd50f7831a135425d50f5898a13342db50f380160662878c6330d0d038e07181d8a1df00c41d2805ca1db1a543bb50e3810603fa833c4d306f1415e1bc886f8a8221863b387268ef30f641b840e7803e01ba06fc0df01ce0b523b9c3b9070d1dc620a8417098a16da3b6c23b03ed1dae09a902903bf001c03741d983b2077c16a47658062438a0a5c54d10dd04de0a581368ebf0eec82b41eb8bb207aa3a3c40910c10be614c82f88bcb17442f2462f8ba618ba316c5d30c590aa614b82a88e3b0eec83346958eda1a5237cc71d0df11bb638e86ec8d9f1c7436746b58e3a1ad2347c7730d1d1b963b986e48e371d1c38d474f8eca1de239dc7650e751a4e3b586928e731dac3a747238ed61ce2387c76b0e451a363b8868c8e1b1dc43af42b78e1e0ada34ac70d056d003634a800c8d1f1a3c00646978d2e0032349c69300191a36346800ca0870f1c821425d8bb209723bac5db0ee90a3633b828c85e7175c1794feb8bae3faa431c5d710c53fb62ed8fec8383176c0e0463d8bb218f217fc29d05fd19162ec86448c7f176431f45e78bae179a321c5d90c850226150808885630a6c15844dd8bb6137226cc5db09b13e9e2ed8fa689b7176c26d44df8bb6137a0c7c29f031d3e962ee8fa487d317741f443f18bba0fc21f5c5dd07d50fbe2ee83eea0b316a482c5005845640123a2c7650e8943ae11186bca1d3)) (q (ReplayFast.packedGroup 6 0xc644e54033808a0f641eb843121ba49d4019804720920d6407882d3171202ea023c04507ae49d4218841703fe431c5334045a4e6437402392750066105420986070c3610d430c911720fa01b40f2837106d6083425e84cf071e3e942d3818d095e02ec05f823904a6095402280df24f22e642bc8f1b1d36312c200c1d3080102fe1d683a914ce3ebc2b240bb817e02ec00a404584aa094c06f823903ca033c0448015003a1d1c3aa89b304e21004380804518e91d5629187550eba3eec383827103a20ecc6688dc923263ae23a3cbc30a461d1c3ac9031007a006400b8d528e8f0ecc6254047a4ea00cc150829d053e168c5889283002a011c026804b00620dac218874703861f92941c2a105364a0415c82c701e200ca940c11d07b202d281dc01f207601c293fc3b3155d49f614d82a1016949ee129825505a949de0e889aca4eb49d44358032a4eb18642e09273823e111a3b5cfb51f761daa937c6cb0e61449e1ce8f0ea18f3ebc1998684a0a3162c9294033823e00ca7d1c6e70d912ee638281d10b0e09c25d4c2a703a2067a3f4c0c500291f963f287a309de1fa25ccc57b24f12e2614f818d21952c460ff8a66867b13541c641ff875a0ea40fdc5db0bb21592061c18903c500ce01984131732030c19e81ff018f448c0a340c3973200cc5c484131622051c16980c70186299c0fd8014973300cc20983ad224e0824103829f031a09540a382d321962e2630c83d7088d2d7630c85cb088d2c46166834114cd0fde015807480670fdc22383d70065298e83e8d5e946311fc1de49b383aa07446194961875a162c299403387ee00cc2c5822d24a519f627f84eb14c513a627484fd0a0226ca0e1c1c307260e5c5cf41c3972a0e745cc4179875a0ea407bc5db0bb2156a019c3f7088e05ec1ad835506b20eb41d4927702f2159c33b85650472094c1ec8447079a05ec20b8333068e104c0e1867d233a41f4036820d146200cc13986ff0dfa1c0435c8fbb206203dc1d98bd5192a334408580190106431a07bd19301ee020c1d98c6924e63ae207bcd5d17e225846c7403380660ecc6b740338826020c0198b8924ea2b42019c413075a0ea486582d5235a0da4019927101ee2c446768cf308fe33ba588c083076649d478f4a3188262ee420983ad075209cc37e87011f7640c451890cb05aa46b41b4803324e249bc07b8fbd1a1a29ce691847f1a2d28c655e8b5d15ca2ebc4b0c1d5074224a600c8927803e00fa33ec2b1075a0ea433e90cb05aa06348d68209041a41f486e81e306d2249c01983b324f500ce0198388924f300c6fe8de31a6a37240ea83a3054e258233ecb1b07662c3a0e1c17b082e0ccc20985b314e641f426781e303860ecc58641c39462020c0e183b324ea2ea20e1cacf158e074425f810b115105e60bd92770cfa0fdc20b833306b60d541ac8179075a0ea4340855f0bb208e41298927038608244948b110976432c14d81b506da01540f44b1182f619f41d683a90abe08e41ac83550d0217640e18929082e0ccc1ad8415082606bc58890f4978737ac5dccd77010637ac6bb8f3924ea33d2588c3ad0752157c11c82a1015e2c42494c20d0d0217640bd841706660d6c1aa835908260ea415790dd12523e8c1c69051001e4614588ca7314620ecc5698b11161929ce5e18b1894632be41d98afe92530eb450d90cb125212ea50dc2c7006e413a494c2af088e05ec20b8333068e0b5493e918506d229cc50d808314622ee4494527d8102021453952738216005c8634a7388260da450d8a31125229cc5dc927524e524a64949271a4e249f41cb839b18c949f69388f4507463162938c39307420e7462d4a31882649e493e4a1b8826286c93c927a94370ecc6fe8d351c0237c46018dc907460f841538a1a924f19f434085d9082a104c493927107e1249e33e86810bb2111c20a8413075a0ea41f582c70196432c1c4818d06d212ea33ec3ad075219d433e855a81ef234449380f7146149de0bd8359082e0ccc1fb927e97870a6c5708bc315fe04d40859276a4ff176c53385eb0e8d49f6494927d0d661c141398f1507263c8293ed26f07263ef4686527b9bd632c45198df8a4f3104c93c8deb0b0e380a93cd279010649ec0858a6d19ea161c686527b9e72161c7bc52799aee161c6c852779132222c187888ca4eb042c5364a3384e648ac7de49299466234c07b8928a4e715e42bd8cec977315e42bd8d6e9623020c0858a6d14e623ac45e830f118d29ce2bc857b1e3d29b68c98a699f6640a2533d061210a0a7c86547478aae152c34043f782f60d6c20983ad0752186c21886190cf219cc33d855b0bb649cc93a84d521960a6c05b83f317762e045dc8b1115ae2bf42bd8135021622521f9c3f30e8e299c1fd83f714d9299e534840314e51d1e202874707fe299a0e1c013002203340e1527582f610c433d83ad075219cc2ad856104a61dd41b852738bb6105420983eb24e30b1c06580c52196063400a526f9ec637e48c98d02a4db00ac1bc526b8c561152934c3e124cf00ac1bb52658a2a0822931c02506ed498606981050106025435b8fbb23c918f6321863d057616742f445f7838e136a0e1c015209e070c16a45f58bea17dc1d7525f802206da92ec23d03ed496e08f8440a4b31a2434385bd10c5495e28d90ea86670ccc85e45b98b72) (ReplayFast.packedGroup 6 0x454e14e829f041519168a9925910c6167432253a7883a0eba9d2c03107153efe03e8fbea07b007c81e53a38bb215729d0c5c110d54e7e357870f24d14e76268926ca737094431a855ca13b43942b09251082e42729ccc48326ad4e5e17b91c0a72b0474223539383aa3fa21a8c35102b14c6e2bf931a91c313ec470451f8a3e08129c8c49d0779025606c810d01294e3e17b925ca71b17742ec846ca717087c3078522a713134c2835387866a0d7a7e0c10701a60a9c7e04085810a00529c2c34d1cd94e0e0959382a6db041c9b6909326a5473e36391cea12b04ac84a91f6a707041c0a9538181b6034c6c5534181aa4d029bfd0710e054df619c8642a6f70ec47255379847215729bbc61925614dd624c84931e4d4dce1d786018c020bfa9b8c4d707194dbe083936d85ee4cb2432d043016a02c41728864a43b48740ca536b854e06529b4c18709754d9e17b80fca6cb08f499d536382a222b29b0c2f7020e22fa9afc10702b14d7624c8d98a44b104c91250538452414a302c6390c094d6e0908444a6b3189434150ed85360a7c0da462d89263cc2070c0e1010a02c20eed0ed0c59075e0ee81d705a94d5e1f0933ea6ab087c85b40cd81c20214066535382564d229a8c21722294d3e1148068a69b121c826533b84224cea9a5c49907790aae0ee82aa8027004c0d85349820e422238bc0930d761c5a847c0d323ee1b3436486eb2062423a99ed33d0a454d1e005809aa68b0d442448156a6870ec462e534182220562155c2ab03611b1606991f7020a020c362533f8256114a99ec275205e1bfa99dc34b05ee09cc8e086fca67312541a78156a66f0eb429b533588f2124464253338a2a089c29a53318bb60e32997cbeb180647dc634532d825603f2995c185228708248a18204a4ab06dc92a8538a6530eb429c5327875614e2914c5cd055d016e03e805a9753006c5d445a78b4e48a28e3c109238d472e08491ca85c7090c17152c784224b1a2dcc2df0b714a3601590fea4c304249464637894618da274c01724c1037e27480de94370b1450d4033894a00ca992c07923e10cf61dc833ca647043487150b38a2a42ca8d6c51d2359410e2ee9042a64317741c6531f9f660402346c68d0d3e00fa98ec4bd0a714c6e1a88272a6330cd412f46d38da6156a98bc4af1f4d4c56209931389421102988c6bb0db54c3e03c8fe6a61b034c04946f1873e435a34bc69703f1076637186f103f103a61d2836c81c70e541bc405b81d2016c071805c81d300bc01680e903b20182985c0070db21ae404a530989060f84229530789324c1606a8154a60708b403653018dce1bca04fc09f0029103e1ef840ea5ff007c8da52fda12e16da8fbc10523ed4bee11a8538a5f3146c10351b7820a46da3f6c78907fe1fb2847c03b00120662216c3d1085a423a97bc0ad03714bd62fa8620a5e7145410252f188fe159c1de52ef874a0daa976cfc303294bae0e7801f00324ba6972803ea5cf047c03652e58d3e3eec8cf52e3877e0fa2970c39320cd158e1cd90668abb158c1d5855ca5bf01ec4d052dd818203ba2acc5530ab20eba92bc24f24ad051e0648146a5a30b8496842db8b760b6a317c3430c8517c62f8862ea5b7132c0db52d98212478a8e0c6f103ed0b8e8e090f8856704c470541ad85c617340d682b28b87132c29a42e78b860b9a96bc00b01fd0d8619b8360a5ab057409f42e785ce17aa969c2e70b860aba37dc1810329092e34a86fb049540462e780ad20214b462e482aea06740cc65f812b1a2940ce09a81271ce119d61768675206518de31b813b08dd4b3e7ea92cd80564b2e80e9066a5930b2c1f552c785ee4a24864925ca58b01cc9158272a587086c85b52c183023f2a95cc0d925714afe0c081f8a57b086c91952bb839e00ea95cc3a300854ade87d824125654abe08581270696034c95752b58476467c959d22b04e14ac68469250a55f054c8dd80e6a55b08ec1384325869a0c92955c0830d8e03fa954c2ef03c14a9e1dc906ca23b041488e52a5830209c4348c6910dfd4a8e17b81f8a54300ac833529f81061ae436387150126053607c814d06454a7603c80669317134c4c54027804e04b4037529b802225f41c451a9803246a2437c86f06f14a6639486b500e11da62a086f90ed14a5e25784d8a52b0104949d0a501254a468998040a51f0a9c3e7528d824e03f27f4c02507363fa48999066864b1834192528b8d9a1bdc0fc528985ee043c07f51e3824e478c0ab528785c60ab2942c1152111060e0eb818303614a0e121903aa4f304c405f5275934205bc8cd52738b0e0ef2859c22b216545fe0158fbb0e3e45fc0385233869609d2902d269005648143944377873200941f0914106ed488608480fa8a4b1494294894886f300941bc5213830a080a8e1c5c707b9448624c839f01b62f0e5e183bc8bcb104c24f923285b70b6c2f25117892e0ef2234c413076e11a2863d235077941261538808978748d40214b9981820fb25c4c2cb057603ca588c02522f5299e143836293cb004c0da49d7801207e24c7d1c300b11f9690980588ebb04d4073475987da48841f540a1814200523aac057074d1d1e1f583f28cfb43d41b840df8cfa263c273898a817f007c890803e808f2bdc1538b44808b01144f289d706062772022c04513b20c3c4e640458612))) (q (q (ReplayFast.packedGroup 6 0xf601e81f10f6202cc1d98ae08b5308bc2d4479583020fc600d93bc816702cc1f882c3058e04f409382c505720a741d988c305aa233c55d8079264a1e5417b8b6e919f47ac274838f27e1230e15c82c705360a840908999015e01e407948bf8302006c88d48b9853e0a749d5485b8a1e493a3e8c29f05364b6a3d8c1f10f6200f23e3c2f711f91ec68f987b10f8e0e7455947c787421ec6119806d23e61e4c3d88aa715362a5c16382c305720a74093813d07622adc0908a9901d62acc17b80d510291ec616391f3046601b43c982b9053a0a6c3d88acb15820ec456d812101d62b5c2a282f7093220bc41d884f063e10ec42a47b1858a0b1c8f9904f006e0074119806d0f261ec48f291b500e20ec45898b171612104c121919916391ec6163904f003a0b0c15c829d0d5e1ac4818907123460ec43d88b6b027a2c4c0798bb5024e0bdc06d88148f63040c090854515fa2bb424c812702a907c601e82c5058e2b0c1d98b37046647cc54f801f00da413c01b83a103e201c435783b120622ccc0908aef0de22cba0f8ca9f0f262c8c16282b9053a08e41218b3d228a143c2c683b9163e079c2af81d3070225bc0f889408f2f183c9474793853e0a7411392648b53076c9d7454581a6036c57e43f187660dde1d88bbc829f0a9c17b87c281670ecc58c403d964a00f455487d516ee053c57b80b3170e2b3c0988fe30d5a1b1c8fb8b0a807b053c57b80b3170e2c9401e839f170100f60698017053e0a8400a801d007a1a7c7dd91b5159d053e0a787d500fe0ec44cc8b82829f2ddc0a783911701053e5bb80b3029e2aa42da82c707e22ddc5c38b2505862c2c0a0812b17020f8449280490f2d053e0598b87029e11d45928b0b02560ddc5c04365824249f2059c9db029e2c9416182b905360a8424f836517222e043d88545019e035457b80b3015d15162a2814f164a0ae4163829d0f2603bc585834f020e16a409088cf061e22fa2d4c2c505860ae42d4829b087610dc9db47b18572053c24f8b8117220b0c1b28545164a0b1c55480f301b61e4e14e829b069e4264424885b061a10ec40645458a8a01fc3d845458a8a1e4c16182b906ca2c9414d87d10f8e284a3e8c34f17211f1e45c8b808a8b01243c98b9105860ae41b2814f05361f1414d85af0b460b0c15c85e9095612b43e684130ca619a43e885450f951e4e3e3807f0f251f1e3e38b870f262c9416182c705362e045858141025622e4024891091730e445bb87d58062413a3e3c14f093e276a024c049209d1e4e0a7879313b51ec65c08b2505720b1c14d8aa901e6036c3c14793893e2e1c59282c3058e0a6c585814102561e4a0a7c8b9164a16bc2d182c305720a741ae814f13322e0c24988c30c4a01a41168b0b214e2d8a0a7c8b905860ae41ae8b25058e0a743d887d50fa6053c09e87948f6322e416182b906ba2c9458582c705360bdc5b187b10f8e1f140a7813d0f251ec61858047060608a43d8540b8106471a4edc3b1170522e659288b909322e02465c063101520c6031883091870a7414d88c3119628dc1818a2491970a7414d83090632282a461c29d0536285c516830f149922e616182b906ba0a7414d88b9142e28b4186830b1196018c4f048b9853a0a6c45c8a0b062e0c54461806313b522e614d8303060e0c144e88063117102c605882e5016950261cf90bea80f074c02146dd8dba010aa02c6d702a9103e26884ef081e0e32a01c0c907d550061d98c1ea7ff0ecc9f141c183824a5c4be81b2a7fb085488a53fb871e411a9fcc3a7208d4fde1d88e7aa7eb0ec463d49d5842a2752349c1810d254fce1da8d8ca7e30f341b552bf8b22186c29d4563804a158a948c3b118351a4e04182f70d261bcc95f46cb842a4a8a0a6c08305ee4afc37986f50d761b2c38c814d27a53fa600c81d31fd1492e26985690736074c25f924b06f1459e1cd802503a64a4483347638b920ad23b0c5410ec21d8c7ec870f22ce07d288ec6c722394fbe1fc850aa7db0ecc7b253c9a7924f4a3a4c74923ed4fae1d993e987623d729f3c3b11f294f967bc83b51ee14f8e1da8e64a7c30ed47b353df8e8a4c229eecfd922294f6e1f082a714414cfe2c893328e934cfc36787488ed31da488a53d989ee06528c0c3ab23014e261c99388a7af44542698768a7ab16b430f53d3803604449e8c2a7012529c61f08a70a79f03041f753cd82164f2e17b928b8302085494590e2a77b0a9c0ce53a989a615a42a0474387c204ac99f81070e821d0c363870f277a03ea864c21927512c0686480f885ab2c0457f82d4a79345ac0fc518d8ade46329e3c6270dd102ce21c80b2a78b11741f550078b4a401a293c527087d0bae17580ee94c3037c5328a6109de2632270c4e124d9488600f91a283bf049c0ef9220a787146c92853c1824a40f29dfc2cf057a03ba9dec00722f5275615389d484c30af413041ef8d4207bc3475249a492450a9ddc12726cd440605a91010161098615d8260a66b4cd463c848518fd03fe07f800b03f14ee63728194a76f038405a82a105a94a8e0c092a2a627104c08e9312a76b04ac65553b382623f8a9bcc4d126f14ec619c856083ef3ec40fb53af85360a7c0d853ad83a648c273bce7707c23a0a9d5c24f20c142b612790aca7530bdc0fc800b01f102f605e80eaa6b3166c2d285d926b1) (ReplayFast.packedGroup 6 0x4a7a88dc0172529445600b91f8a1e30eb48fd4bb5a29e3f445da50db8d321a9a536c083021a29b2588c3991621429e1cb92cea143049c81e50998032459a828c22f15ed40ee3959272a04704d423f8666a00f104c92d4fc3805618cc1dd85610ab608e4268917484ab47dc243810501a64722042c51b24ae061435e880d0556450c12a82530b4a401c86d80849f5700048cf4f8f830207445734bc5846e01a25dec58b0a69224e0938892977700640e7803e830f061c26a8ae0977308d455d4bb58fa2073c107838f242e48c2494c1cf1251019608d8064970f006490c89269707161c8904b818b62133a5bbc2350a692dce10e819895cf15c457349bf8ab61b4c4df459f8b62167c1ee4a579fd621cc1b84861a23a1ab232bd01d24cd193e95088612751153e23b81350ccd0d0e2a783430c7d192e3258ff5152a2dca325c64f0cae192c52b4a958cd2194c54a4b738c9e19245294a958cbe2a525b5d2b300e12a7e11d8a9f233d2d7e241930496b704c481e4b5587320094588913321ad2d4609a91291f663f8a57bc0e9074a00c42d38af6969345ec89f9308968b04ac418909323ed2d0e30d918e967b0e44902444586e201b42988444966f47bc1b644b186da0dac2e584b1099d2cce1dd85650abe18cc2cc43ab8a260eac01892ef159e0efc1c34b2f8aea4d92592c3b700620e2498b805c96471c141394b1f87b24c4a58cd1bb10612c5e17b87d89627128c8784b0b8832106c1d683bb0c66162c82885350ab6185c9084b09879a179257fc36b15fb42849284af781d244449774af585fe180c9b94a599162018c3d74a4f838a12dc26e466787c2450493346558cce19545258657150919b610d80448cab19543368a588ccf19a4333864f149d11ee23d8f8b08f23dba23dc47b090a3d9a575cf991f1e3da42488f8495c3144425d4ad7859e0af40784acfa3de03a2565c4132256408c38e445fa4720ef222cc45f08b20eba563c4cb03652b0e30d90509583046c8ce4abb80d201b437cc11b00fd1b3e00f8127238e000c81e4351892a0d421e3c3c7018a022207fc6cf0df203fa554c29f053a088c1014a998766011a006c18105ee006c041800d26452a5e7d891148fa3073c3e849cb858a0ae40f48b2292bb0eec84047d1803e4ba21bbc2a712d10b56287925080930bdc4e54047807a0a6c150804700922bfc94083768093011c1bb8a97008e01245c582d50fa22aec3dd8bba8fa3437401e47bb873e005c06c903a85ab08e411d82411585012602382c5058e0b0c15c87bb05aa2c640248fe700d22d6c112814f16dd1eee0248067023600f2024c07b0079011e54b8049007a45643dd81f10fa2007c01e829b0542011c5b181cf15e61a841d886b90dca2dac9408b0904362bd408582a70106443a023c7bb0fa2006400f803d15322bcc0e986a10d8e1b94023806d023e046c5c18b0b15ee020c944404783020ae4162819103c20b1c150820d032a011c08d8fef161646147d5895c9533007c9728af28f7707c43e8801f007a0b1416182b9053a0a6c8ac82570f762d0c0f08b450476467c359870503aa161c4a7894d061609c23e8c1f1007a45645538aa9209e08ec3dd8aa3041e00748cf8bb90d651efe0e882708f770b1415c87d1164608c40f44049952e01240f8803d00ee2b0401e9159168616cc2d182c505860ae40f18b4504ae161c11d879b0f7a1f5426e8b490f760e4c96784ef16be1efc2c585e880932b1c58982c5057206440f1803d1532161c0e88049074a168c15c85eb0b660b1426e87ab0f521eb427187a70a5a01a2563cb1306da064401e82c50572078c54c81d10b0e01dc55fc0690a5a1eaa54cc07703e23fbc58f4a97807a2c5c5708a99157e2a5a560d1611646013c8274abf80ee1ec40f88fef158e2b2c55f814f15812a6656782c505860b1c01c83a1209e1ec40f88037158e2b2c12b8afd039e006410786a10d4e40c42c386e50e0a1cbc13883bd24622a6425e850f07720db41c0855f15ae162c24b8aea96470a7c14d84cb03692c7e5b18af7029e2c2a58ec3dd06e12c5e5708b13a2b200f257eca97003a2bce1d08fde95df14548a94aed854e24ea573cfcb047a2b6e8378270829f0a7414d814e95870a7c14e8b6f20c22f1254cca99047a0904565404b80960052559d05f07792a7e915826e95332b9c11d8b7292df007c8cf496d853e0a74932495d853a0a6c17b896f113e0c5c4ae4889845220323c8c88900c61e424afcfb126a120c60829306901b0b14161829f053a080c104851b04bd1f861ca91a2807b00f413182c305720d741d983b112da1ec43f0821b04222d0c0f8c51503e11f8616282b9007a098c161835d07660ec44b687b103c60a6c3f08b33163e02cc0e8895e8fc30b1415c803d04c60b0c1ae83b3076225b43d881e306961f8440681d116a9203616282b904c6078c1a587e1058e02cc0778831101a0744579480d82220354406483183a22d42406c787106220324b6c2c305720b1c59b8bbd15c20d2c0598b19027a2bfc5dd80ef024e035440b495f960a2bbc153810b113a24ec031879c8fc30a7414d896f12be0c2c4b647c58f8a1f4c18787e0942701fc03449dba4564d524b7c29d053624fc80180630f4124967e1923083e30a7c14e81f092230c641848a0e8f6308d43e841f1845a0822059c3d906c9)) (q (ReplayFast.packedGroup 6 0xa842da8043007e033c00b80af15f116d635086a7205e1c14291827506320c7444e428585720b140f485b30b460a7414d895f099e0ecc5a684bf128a25944b98063061a22a2027c04f23a62eb41d9804f23a62eb42d982c50faa13742d182b916f601e42c785a90bd2133c5a684bf0fee1ecc3fd828509de1ea2027c7d50ace47540278521008e2e543e7852b00562daa027c7d5175a013c03b803d16562e543e7806193b63ef2027c263058a0b0c15c806920c2222412b804f03561f941b580610ea216d401e8b2b06ba1f3c1a587b88b6b168c2da90dd07b91f960349061009e06ac16282c304c6222412b904f175a0a6c1b4804d0fca0ecc5d687cf11aa2e7c57c878101aa2caa027d04f06da013c8765061a09e00745d68263053e0a7411b906104722dac1d981d11699475654c8ad2954712f425f90ed1545474e290858d008e2dea3d6d3dd0dfd14ae2908047053e0a6c0e481d1169a14ac0d847a98f5a1ea427187a691ab437446a4b1d8b4616d458e51cf808e2aba4afc1d503a22a8a1b3c34d06cd23561da8ba48f9f0a7c14e823920c22b4c11d8b668d3b0ecc5bd45038f9e0c0c3ee45018476257c8a74331866202e434e433f898e0cfa27ec4fd115e235428088e889fb140c45184fd1159140e28184ff11a5452672691491c95472665a82431c65266e19c8640914b3f547dd86b6912704244494899824e2262214c3b31e65108e1d98c528843108c214842508422292211c99b134e108c45844298852229a8b4c3b31c25139e8b484e711c545a68b488a909c622aa8b4c4ef09f6237a8a4c47d08f2391a46ec3b1076a3bc246cc8dd11b213ec4535143a09a44fc23f8e6ea1d70ecc73d50bb84764cea4cac117021e34d2214c9950852269a7d4c33702812bae12188b288f711ec5754a8f806a0ee49b84a8ba012300a143c999050e490a530c223242526c69d28387077225f2276c5d70bb21a0206fca8b14c2037c276850313612a2e53080df151e13c44da40a9815203aa273c8e509ca22ba25bc4b71f522a2c2738a88a06708940364095802e0f3c04a47f9826a11dc3fc4ffb87f6499a7fac105164b049c3b5940480bb2c9402e4fb18a320eba7d6c01903a62a52293d23d0a4e0dc27a1c41302421de41ec844508824d6c24f85f521a93d061ef84d127493cf609891bf26162d7a79bd2671f860f7c1d6912a9723120c5c84f2f82624802385c70b0ab93c9612792f89e33056436c873d08553b7e15381968a3f06fc12f451d830a43ac111851f0a3a264e87a867d0b6e173c0db424993260922159d0331b6e0acc6564e779cee3982753c0190dfe1c0437290312439081e28a8206833f006401d4197833e00140cb4e538c06450a6f7cd7b1d3e07546174d7b83a2074c6274cf99f6207ca62bd36f0d9a1bdc9514bb59c3204c465847518ea20daa5c9c2430c9d2e46095839726ae2d243a08007239d2c5e1ed83708b3b16747fd44b38966063a543ca25060629322d5c5b10b5610724d7c2ed0bd526ae00c93ac90e342ec6de44b9831e16c42d584b9274d219e441886707ea21c214ad2590529139e27589ae896f12dc27389ad09c626c2273c4fb09de2a1a25bc4ff09ce13cc4d54383a08600541c180cb07dd07160e284b7031d078616482bb03c12a5e11d919f041e2a5a54ac135017d286600c8bb4867f483419f4a1587aa0f6c8c349ef821e21ee17b889e80af015c6bd8b91172621ea484c0571af62e445c98f2510f70ecc1d88f411e6e1bee82383d90ef204848a4844480af1bec02b90dd13dd1fe61f087f88df73c944848f3718ae015c08f8f2f073e1bea3fcd16922511bee06c801700da083467c91a50d421b941d98f4123364c0c7538edf054e074c37d405790f6394c0458f25142a3d0c2cb856f14323cdc2498f2f095a03541ce83cf10ea297c53580ed00ae0bcc1b489a314fa13ec3fc4a199e5e37bc7928a151e8615bc2cb8e5309320e7450c8a951e7a12ac12a874314be315c1d28f18952b104c1d783b71e3233e49668fe4943321ec0348b91172628647a0852913e928661d98f24942b3c9443d8e5313de37bc7978b451e7a104c1dd925105aa41b43008f410b323b7c2bc8b1693df27bc79249f5a47a0dc24f7c3b11e6d21ee7928cf900fe394c5c88b931e5e035424c89091e6e27bc1c783a500a63c6459e8f3d10f60dc41e883d725623d0c2b792a113db48bc1de487b9e4a21ec16a89ec90f73c647928f430b2e4a5c2b784d310f527be4848f371ca63cbc06a807f1e4a0db47f5839d13de3d0c2cb856f10be2a54028915114c127be5c88b9315fe3cf45a28dee93db0ecc7a0490f8a2a4caa484c3b11e4911467d691408657286450a8451121d0ca61958329129d11ee2248f9908f5240648089ed120611444fa490193de2404225890893df113422789ee952b0af4167904701dd192e32a864b1fea2a5452a518f857a0b3c079405d80620e94896805d10ae4c5c9d25185898245e2346c025072a1a328a9c9a122a6466a8bac22d2606459e0349153823e01fa7e6c019039e3f328a0c3a50062017a12ac12b04a92e0e0ea8b828c9718a432546c5802e1b1289fc1492699401e2509006a267083c96041878986061a883c41923a5033601680cc818b03148ea4b2b807a2caa5d6c04717590436086910686f70eec1bd511d8222) (ReplayFast.packedGroup 6 0x146c83d8cc500fe42d411c8955010a353a4aac2f500da040c04589550d5a1b1c87187a892ab01c47de801d1cba00541d283b912a925b63d489658eba04d404191fc92bf39a41ce8e7292b31fdc4934955878e0e1a4a9d0a71d09033606580cc928b075495c49398d5a243636380fc8faf4b3c1cb8e2a8f9f457c0db47a98fae1f3c6d8821b0f51235628a90b3030a132c92a47d79b5a1f5c6da48c38ae2075495b47a98f5236d245cc2bb04bd1f464f590c31319135e01a84d707111ea63d4839d1b6d1ea63d487cf1b62161c3eb8dad03a21f4493987330e0a09c439790310e561c7c6508dad0f9e36c45838b05125208ec12088b917f236bc6df8dbb0a3636dc9348db325de03a41dc8af721ca172c1e091848fa31f5c6d687cf1b6232841d88db911862fe400c87d1076636bc8ba8dbc918732843e78db10fae36b40e885871b6e11fc6dd88b916d609c4004800100561bfc6d986e5220603a245cc7cf1b6208ec1208daf278636fa44cc4d3047a1da2444c239101b08b4979480589a61d8611e87608ffb171c3fdc3c107b91fde81c80708fd32b6c89942858aea0a123f2c01f124e40e47e947db8ad64ada3d9c0790f651f3e3e78bf90fb647cc6de47dd817603ba3e7cdb50f9e1f5e5838b050fb636f416287a88f9f1f3c6da839f1b6d1f3e6d68db50f9e15bc3eb80191b6a1f6c6de823300da490c08181d3194234ac49382a70d4240c435c872f1b6e0ef406c847f092e02746dd8b091b811f5e3d48db48f9f36d43d48db50fae01b411987ce8faf1f5c6df8dad1b6a018c0908d2b054e1f6c6de850f0b1a494c16a8ac3227a10ec6dd8dc1056a160c2428a228fb70ecc6da47d79b6a455c3e7c3b31b791f2621c8433087a426a3d9c12300cd10b61eb842c8f530ec46dc47a7959e0f54977479786e2441c19f479383a638c23acc50f095212b43a8c3bb0b16420234dc3ff0a150b6e204808d01ba1a6c16d469d8c060cca2d9d363105116a61a091248b470b3c0f440cb81961fa22a2c3bf0eb10b1e108925c858b466c2659155247a10f497d42c386b62c4a14fc08323950a76119914a8537074c93c427d8c6641fa0f3c0370541053e54c8aae806f2a642d785a3053a0a6c01b807b22b2436433d923723e22eb45d28625169a2be45b3860f054e2c34022c2f7142100de022904f058a0b1c01b85a923e64c945a68bad16ce2b4c59582c3058e0a7414d8b0d027a049c1da82f7174a243446182a715f101162d785a3053e0a7414d87d50d3a01143c9822523e22eb41018aaf15a62cac13e827920e62d3458688cf15f2230c31285b2808b01145b3821504322d343d88bac808b1a7402281e7045e15145b38ba5169a230c57c814f1619151634e87d505860ae41638063155e2b4c5958ba511862c3409e8af901d615140828127100d079e34e87d505860ae41638aaf15a62cac5d288c30ea101162d785a3053a0a6c20f879700d22d9c0f387b1275e189414580448ea32c3409e8af901d6049c86641e7969a1f5455782c505720a740f381d30ea224f23cbc41f0d3a16bc2d182c3058e08cc312879700c62b4c5958bad022a183c586813d11311e5e2d7841f0b46189414e8b67175a183c3ee875185ee2c3234ec5af0b460a6c03d915921b219ec91b8bad0c4a2e9457c8797169919ee03d8fe68b670884022404f8d3a2eb42d9821f009d16ce3a885b3009e083433d4751975a0864027469d8d3a148402387b116991a762d9804f041a1a74290896d008e2dec1078b668d3b16cc027820d0d3a2e2c107880d16dd1a762d9804f041a085c10e867b901a2d8a2d9c04f0b6619ec2908793008e2d9c10a8b4c8cf716cc027820d053e0a745d6867b169a085c5b3820304fe01a233dc20d227600f20d8c24327ad013e0d885b315322d340278a9915a6413c00e81b10d3a089433d469d809e413c00e81b1053e0a74034827f040619ee8fa8b668ccb00ac970404f809e17a654c8bb08a57261c4dd864d0cbe199454244f983aa2daa0d8ca9916f6013c5d881b10392159c569824116d6007c0158aaf0faa2e520d8c04f03620a842958592836306c4150ca9916f506c654c81b0850b00ac12cc24116d506c60278593009e2ec416282c303622d9c12f8aee8363013c82c85a3058a0b0c15c81ed047a096449c89550a5a254c27185eb12b1013e0d88521008e013c2c689cb169a2dec4af81f116ce473c2b38285097a26ac37387cf20ed0a160d88521008e013c2c689cb169a2dec4af858b0572168c2f482c503d2473c0f8801916ce2dec16282c315a61f3c12b8284836306c45d642858fa2254c27c89588363013c0d888b9050a00f45578b67054216ce7f3822f051e4eba150d04f003a16cc2d184cf169a0db400c81d3097e48c41c78fc4850b0ae42d181b10b1e17a402785b30b5e0b1403d8fe70c3e079c26782a1097e0a145b0860b0f5d0a8614e829b0f921f5c18787fc850b0a7414d84fb0fb61f34187880483630ae4162804f03d2159c2d985a303621a741428aaf154600f4150895f099e1e9a150c5af0b460a749a78ff1154e2adc312860f20d62a6a142c567009e06c434e859905720b140f4829d053607543ce879f06060c3c3d0867b0f5d06c634e82b9058a07a414f829b050a43b40d884bd00c649fc827801d03aa0a841d085b587462e7a150c3b30536)))) (q (q (q (ReplayFast.packedGroup 6 0x34ac4a58025072a46a47f4869f1ca21c7c16a8e4d22f639224a5c58717621e8c1ca8d2b151a1a7c38f92630d4e1c140e780391296143c6d88db30b162b0c8b2820d074e1f426d9c2d51ced36c610d8daf869a09d24a5cd2b0f462a345d886a70e0a1a8437281cf00723fa40c8821b04ea0d34743861b21be12f40cb81e506320c5c52c894a9a572ec46958b27058a3892695cbb10f4600e48b6803d15e2022c0128daf1c5e0b547198d2b0d3e3eec7ea8cb49b5f00f45788b551c5536b6265853a95e336b411a82c524862bc26d6cb210df63502695ce2b0de235025d8cbb119430ec48754a138452284a2c0c5810aea3a125d8c3b1194200e43d18bb1072a00f459a8e4b151a1a7c8188fbb0e3e1cbc9318a891a5639e41d383609a5711340738cc0994300e41d8916d1c592ec63d18bb107622fe67f48e7c97630ec401c8e2d00fe26825b0c3b11c591e8e59583b11cb22d8471381d307421e8c00c82d50f52396c54a8cba8f471e8c72f8cbb003e2d847138b29007200f472b839f0766397411983a703a615bc7ef836d06d60ec435384bd098e130472c86990a1a432c91e85e1075e460473047a38f460e7c72b47a396c2389c72281cf007207941d3807f0f452ea62918197063209d25c5c5a108392dee15a821b15d92dbe245839f07792d865b08b63876239625b0cb29058a2cae1d98e5c8fd308f40e7820f0fd11d3e3a787029627160c9c84b09a2260db2583c06d20220dc2582c5cb21612b2e1d98f38813b0a9c9a383f0812f027400180968ce32b2c3388e8c9597049c6e146719b863f8c358874502423a3c9cc8e930766104c1ec84451d290976338825c951b0e547e64a89874249ca53dc393073a3aaa533c1d1186928fe9ce8b32947b020c88d4a3b87623e5a51cc3b11f3528d615f90a2945339cc0698d98941b041c69f4a0787623b22501c291204927f624b848d1d6d26f60238b4c93630ecc78a497985ee4a324bac3b11d5925ce02892a892d70ec479945bd8be616f48a649379bc60bdc7694085843e02121aec2c1059a0d7249acf0f09a63cb2499cf0d09a63c8a48ec91d048208f4670491d99da090c76945a3857e168a48cc25b067642ca0dfc1bf26312456180868291e704c433348ed875a4112273c31709cd1ec6108938e8587163c16142c58f620b12278c031136108161e2820489af0ee426b440f89e2103a473c3b92139239600b908e8d27085434948df84664142462c49f159522ee2b793889157005c98648878bae4d6243ec0191f81214608290948eeb045499c470984362ea2360c1350f5119de19a93b08ceb16fc299465d8d8e3f648644641a03a3f9231fc5db059a0b442ec82570ac917ee00581948ba3106c7d845bb843e086476941a5834a0052016c031005a0fb22a6d13f1ece11f47b444e786060c6446444e388260f5c1e88aee89bf16849ea44dd805604c403784b5a37642220c1c2bd0562060a02bc58300ad110e0e387750ab50d86508836c86bf137426f84b50c760eec2b04343a0560d8219cc43d226d0b6e2fc862485af0d3473f42a98ba617444de428d81924f12140c2bd22a103c621e897e80970bbc05d804b01e106f60d4928683770ba4140835c83270b841ae41738826110a0a1c3b31dfd04de00f92b481bb03742fe85fb026e15341d74137852219dc2cb40dd85220ce433b8b05051a4094533817302c63ebc1af82d702ee052433a8641068618fc2248547026e03740dd84bd028606f40c982a91451064e0c98313061e22ea0c9c8e7126e281c0c9887c85530c3418788e6837b0b6c4b34137852219dc1468faf0cea04dc0de852d0b3106f60de897909c625ca0dec4ef09ca28ea09bc291067219dc582828d204a299c0b981630686190422481770cea0aa409b81bd0c8218fc29790350a5a466c8ce85471bde139427384ef151a109453d41bd852219dc2cc4137826e0b6c271830d115d04de44e882712d625340de813685b70c3418788b1028622a2154c2a9110e0c3447642a989ca0aa4277830d112d0aa648a888b02860c4c48c41bb8c7e151c3208449068603740dd893511e613ec49941bb837622ac1868966837706ec1548a8910f2280c0c988de855313ec18688e4837727f451488bb1086064e0dd813681bb24745068851147a23144ba8a35017210242dd808d05b6037432e86c1147e1c242f981430552064c51c491d9f5e2472582c2e106bd071e2ad81c70ac12bbe90792fc95b708ec5364ab7826248b23b8c7791fe643a43b8465f94fa29fc32f8a48954f4bbc1e883d701d200c41d283a9082e0e143ea85a70b6d2a8e1ce849724e50e162ee85db0709235611588d495370f342084a998b1a494a542c4d526d1051615f82bb028902a617280a89423483442d49eb8826127c565843e8f9f08a40c287cf20a5272e94487a88b93172415849bb839e00643f246bd8742501a232c5f520c507a616482bb03d10816232940281871af40618204930f08cc03648d781aa104204ac0830129019603d80648eb7089c8c0875a917b492429b480f91ae22f4048880e92bf04d498f875c92ab29a43ae48b981ea0dc23b2c1bf117207a2042c20d00d20844720821b1c6239a44af82630b0e0214742859312aa331403f8241259e39743b283a501d228047f683c7274925561068e6924864fda042c069030a) (ReplayFast.packedGroup 6 0x22f605c80850f5226644b688bd128e350c727494781722cc43df48bd817232e45b18cc690df29a48b742ab8476040205cc0850556455c6504085917a02e40428079182a2f2c015886f128e08948199257049e146c921810318222f843d4801b2499251e0428079017222f44379401182608cc8a2850f0b1a2a6456192430f52304489e900118462f8417b8583054e0ad4507486f917a02e40428079182a2f2c0158c21139e304ca00822524862f843d480832066040c437851511aa30442b784d30036251a4e7d1ff0d5e1c3c33248bd810a01e445e4085810a391465c82ab1b6e1efe724839100562c9c1628e250f7e38d411693030a2a490c0818d450f52006c04190231c9a0b54728856f09a6251e82b823922091efe1c8802b042a47d472882d51c9a408c3d440858556021459585819cae32ec59482c51c4e161c1ce81d10436160472f82d51cb611fc1de87330e0a09c413a823b069a38dc730822d1585160659482c51c4e086c0e885871976090412c87bf04e200240008aa30dfe2b9c73086e51c6e186c0cc822d0a2a4c72042c2ab010a16043eb802b128e146c92889cf0b0e27a41d98e8093d30e4423f89ed22f5273e1d98e72928f1ea46a189e891f7252c39647d78a1e1f5c11a913123351f5e28782d50fae08b45619243227a0d8c25587a9056a251c10d88fb11d6353474182a7069a125c50b48fb827e352415982a711f5251e7158e2f11d70e4481147d78fae086c1c981d10b0e00ac5b5823b1c7638fc23f89ed24d11f5e7118e2b1c5e453c1c8939e8b0302141558dc1197e0e4456282d5058a330c65a8ba908fe161c0e883bd0e5a1ccc39586e50e0a1c7c13a917b069a00240008cc9032a2b0c30d858b06320c5c03188ea810b0aac03f89470b021f5c0428db30452164c0e0918d139d36ce03f82ab128e16043eb80851b6636ec4e7c3b31d091f5e116851526063ee4921913d056a1f5c10d89cf1b77074414249cf843639d46a88391139d1f5e3eb8e328b03251c155825b1662160404289e90476453c35686b31fb21c1413985931392018c45b8307251a0b1c7424b319b7638f41628b41214e2cc271ed14f0d5e1c3c3568fd904764ff43328e32928f251c6e0c3b3198936fe02a9052928f01fc1558cc716c632dc56282c5045a1454981912f252e251a5b1c575158a08441d98cc5058a226465a410185ee04d48c986ad0d8e3f645b181009b7b006c08649e9876639024e7c1d1054e273c02a893a901b08d456347bf84821ccc38287591c6e4c0c7dc8e2704361efa3acc2110b531cb43958fd91f763f2c0048fd2855727a465082ab26f50b5e3b5872a85570ec428787a91cb2330401585871a8638f411688d51c5a086c0e88b6b1cde08e440692f90eb2293c7d7855d0aca162c1dd836305ae3e644f042538a1e162c7e140cda00a0614155825324f616a40664d438476084417b81f7229d2d8e00581f293d34dec5b183b11a85251e6638cb51752134c1c981d113d201544a34d439982350c73e4dbb996e390c71b8d4387264b3a695c341203e097a104ce5304112fe688f80fc9753086c65a46978106060400d869696032c040fc4b3f94220dc259dc4bf03a22ea2511c60305fd274e15387ca83b307440ec819492db019c0818069041a38d47208e431a8638ec2ba89a101060e4471181d109a60a9c4a587210e5a1d348c593ef0779252e35c86e5221d22f605c929091770bdc0c0872d0e561b9438a91c1032a0994191486f872230623d1c4d313a5121635d8096872b465407c424b8a2a22f205cc3b3017105fe01284130e3a127c895812507be01bc80e92628267176c9d140b990de22ec3d1803912da437c25e80b923521a843728133041a08944d58e40826700945fc40b9807222ec11989870172035e54c843d23cd02e63d188bb10de08cc4c39243032200e486f84c7056a121408187a904c63fa400c8025072a2cec59f8d512352074c15380830d3e02fc346911b1f7604cc05c818102fe035c1258fbc890b252c6468a990b1a0b5456182a708763324242858314452fe6739924317f242946954bf9803201b492181031a9e1ea404180d927a12d863d48b3982162592242ccc3090a33224cdc21523e925b643788bb0f460e5401e83b119422fe459a8233228e46a4508869f198239e438f92691cdd252e7f48cc68be708543ca4293804a0e54395872f22fe252c81883a9077615642f9803f03920a4c339899a90df0ecc45d896d10de4514117806d020600e401e8b39198a328409087a91a9e020c4aa8e8116430e9c57f486f8f4622ec4b6822f00da2c841d98103004a0e547428cc50ade134c9708ca110de1c84090823904861b1c3d48d4f1c82438c17a8a60964325b401c916c95e3090c71e496d91761e8c6dd8cb51b662c8401e8233228e28447178b61130e040c4b68af09b7700941ca803d1c6615bc26983b1076621bc7168e31047247245788233130e388c3d48017020614549264db984861eea4a5c0251f761c7c038937901c522ee4a588bb1b6f0ecc7274bb18826491245dc7a3004a00e45d892e103aa437c39384bd0d3222ea6d9c3b31c612ec63d18bb1129600e401e83b316723a141d38e7315fe411c6d94db5802e438c7db90ae9b67353c5aa8e809b63490c1ec8121243e1de2695cd4f0de239ca4a5cbb10f46)) (q (ReplayFast.packedGroup 6 0x2e42c381d1257a1bf43828fbb0e663f949a58e0c959346d42438fbb207507fe86e8b1f19022f6c605902318e905e603281210a42261c8cd804703fe05e45a386fa82f30194290804703fe2b243388121130e490c1b98fe921be111437d852d02f22e3a564c0650a42011c555c1212336266482383d90ef21bec02980b7058248a2338c121130e2aac37d41ff80ca04848cd8373164e161c05c8521008e490c10681ff0ce22b3456486fa959b453c11d86b30e0a42da0ffc0650b0e14840239243041a07fc566889924861de422286fb0a5a14a41d480f715d12b360909303159a1bea0ffc065024207442c393030a42011c921820d00564b3c5b582390476111437d81ff16e92c9e032837321ba4fe2338c12123364c0c3388cca91130b54794437b951a073c10d869f170e038e7dd817d11123ef2032c39300ca0dec1d880e323e62c9a071c06507622c9c1bd806507622f6456e8373246e02e486f803711d608cc66a8caf23523fa4350869f1a421b1c38f858d1422038c68e84d126de157467240ff804a03fc5794e49842a26aa1bdc3b100ca2c9c678858706e623ac66a81d106f62b0405c8d1316c7392495e437b86e623ac66a8cf10436437c5ec86f9097a00945798ce501ff1a84042c6e5135501961d9837301fe2d8c03280b9010a0ec492381031c26049c7f286ad0d5e1b1c38786651f36495c1bd4b63876603fc04283b106e63b2491b80b916c601b494e9033041a437c63d8eff097a396e0e98e7e96c7040c70981271fca1ab435786c7206246a463d932506f74d9c77f40ff87660dcc07f811b01720ec4042837b1c2503fe1d8808508520ecc1d8808501fe41f477f8d431c252cc60e88a698e66050e38292bc81ff0ec404284290762021407f8373158202e40a18fc107662cc21bdc1431fca0ecc5b140ff876202141b990df097a0dec08d807f00d203fc8b4437b876202141b990df097a01b407f83b3010a0ec4709420b9f2a11fc7c340ff828637bc10680ff085229a4106802b16d608e41d992cf041a00ac63d8f9b00322bcc5c38e5b0a3602fc34f817d24e6049409a871f041611d47ca8faf06f5050e2bc85871e6503fe0158e830b0e2dac11d8142810b0ec41b980ff130e455c8f98233246e040c042916d0a42011c015837321be3f340938fe51f8a1ab435786c720621c3c33280fd05ea3c947ee4fcd980e37347f48fcc9f8b00ac7f292cb1f893f7663e8af31d9515761278f251f5e15727e6cc071c2a373458a80191422074c93c8e109f8b049c7f286ad0d5e1b1c8188fc516b23b2c7488a1126de3b1a7e2d1a926ce31027d8c0191d27049c4b6c1d3017d03fe1b980ff11d7466c4d08235099645848aa90df00aa4bda07fc3b106e63a4c56080b91f6203fc116851512da44f4290804707624b3c7e08fe327663f944758b151c2228447e1ce610a713f063598fbb0e0a1cac1c88fb71d8103fe7e2810307623a4c1b98ac101723ec47e08e9f1dae4dd46f3821505ee0ef407f87349f830ec47e18fcd07221ccc39587051f763f047de4fcd84363b027e2c3b11d260dcc56080b91f6201b4981820d1f8625b69ba83bd0e563eec4b64fc387623f0c7f2914f1bb13f0e3598705216e3f0611d8e911f6f074495e4fb18ade161c2c18f351e4e242459e82531e613a4e1d8837303ca1be46f790df097a3a4c08d807f00d208342968e830b0e1eaa749c37321be12f41d88def0df20794036820d0a5a3a0c2c38e87874e2632741ce9f189e3b5c73fc181170d1be698186f91f9139de67492891961398612985d10c41397e4c391e89cbb4e7c8a74e5b8e561cbc7dd90311f7a453c54682391dfe41ec76445d18776174272cc3b11a3d395e1d88bd89ca70ec46784e4d87623352724d05f072138ee012801701a638ec3f04e45876633d271fc499198538f607a900e9c7742948db4e37822a0d2c8684e3587623e1a715c2d3059a04f482e4e2781a6325a712c07f1789370668b9399196136ee28791649b6f429443e4db3846633626a4c6b927a5351691c8390888b04841ec844499931ae443e4cc386964d0265dc21b13c132e61a5834f12112cbe6778cad1a322cbc6714ca18d72025a611c01b0d2530567ec87b0855b0b841564ba99aee4c946b54b639f761cac1c88f86813b006c10d809c87230e449a54b319fca384a54bc02b152d0276088809c93b73f5412089da96570ecc63d4b2986e22c5c81f4b278766347a534c3b31d91283e1a5935e92a70eec2fa895293db3f9409386b120e24a124f4c2a7079e035404b49cf8a2a08b429a496d9fca379a4a9c3bb01ee3f741d7418983124c624a3c21b054e183419348eb824e385245ec2270a6d1e5601587949177042c3d447d7843a4a923dfc02b25691e5612190568ec308443b04697842a43e22c0d3d90f2906c62b781b08173021405c858122ae2cac034915723e23f9c4cc83b30f5208346628e411a9e38c4438802b0d2d16062c0808500d21efc11680b9117a146c92887a90766331473988eb1d011efe3df8581876616023dfc8bd017222ec1d987d70f7e393a3ebc7a90fae350c72048bb917a02e40428cb9197e32dc1c88dc1197e019c4cc8c8d0f52040c034820d13420b5465a8cc3054e006c23f88bb24e522f61d9808500d2160445e822d198a393c4a98e728b0302e472285811cb9) (ReplayFast.packedGroup 6 0x104403287b30f7e229465189cd194922964528dc304761eec6e548a581c6286454689bb0d3e377c38f82d51bae49a46ed47bf991634b450c8d2e8f672fec5fe8a9717911046071811f21ba098c03283730b0e01b486f820d218610443d981d5114a41f458a8c9b0f7e35aa452c4110f66075486e8263023e01b41b990df2186019445288bf162b042c90d48bf83aa326c6af92cf003236a405f851b026a49446d348a584c608da3d9c047023e43740328bf317b61ecc83e8d431889104686e8263023e01b41b990df2186161c032919b22ea14c429690350822075474344118b0e10444528bcd03a2042c45648a59a86020c621810b10dd1ece085808321ba30cc5ed8abd00360a9c4378c81200e0f3457e809b114a321a208cbc71a862f92142c1cf017d038e1d880e3050a104403287b31bce0dcc05c8d7310c233c2208c3b306e6038c01e80b9076222fc5b68b151c2632bc0158ac9259e384470a8a1104a60dc470b83cd1c122c4c24e85e101aa1cbc391841096db22fc1b980e30b0e0a1405c83b1020a21845b68d1f22aa458426589a1046a0f3402a8d13037203541c882a319421cb25b6cb6d06e6038c05c88bf10c201941d88d1f02464c0a5b6c8bf06e6038c05c83b110c2161c66a8ce515bb0744107801b24660a9c17b911d0dfd21867f2812710c122fe1b980e301720ec40328d391b4232640158fe515924b3c7dd8d9f1b461cac1298b74850b0ecc142837301c600f405c83b100ca22fc69c8e13180e379c11991ed1c2a32bc8a28fcd228d22fe142837301c600f405c83b100ca22fc5b68add0246491a5b6c37322da368259fc4d30f2922fe142837301c600f405c83b100ca31fc45f8b6d15ba048c8194add989e3ccc5c282551c7647b479883cd167e3cd245fc0650762038c1b980b918fe00f445f82551c7647ac8f68d1d079a347c56e8b3f1a4122fe61788bf17b131fe5f78d5b2352351434f4b7ba2fa1a9a5b6cc411dfe2db412a8e3b23da3bf41e68b3f1e012dd65898da4850b038c131806503b3048c8f440e38766038c03b83b103b22dd451f82851c2626846e64b75a3e63f9c7644a3f9e66268474f428580ee01a451f828516ea26846a18d1e96eb350c66a4b27a4de49ca51fc22d04523b22142ce9113423bfa0ecc0e300ee01a410683b103b2384c8f98fc91bce37642c381d10f7e32ba0ecc2850036038c1d881d923e64c9477f8c7f1a3d076614280e300ee0ec40ec8f331f923b5c678868f803631fa0ecc2850106038c1d88a3f0d1e0604071801b00ee01a410682a705ee076251fc08300ee01a4106919d020608b415381d112961c8468f8587005621bc7ca92cf16d63e6c11c851b147d1a3e03b8069041a46740818eff054e074477b894b0d5a1cb49398aa308fe3c0c77e8ce51faa094c780428581c601dc01c83b100ca34e46d08b271f9235cc1428d6881c70ecc071427d8ba209f2071c3b100ca038c03d91571fce47c47098c7b1b423bfc4068ec881c70ec403280e31a72379c7098c070d1e3764657823b0f7638224e6c211002e06047e2468f9bce34e446a8515045a373489e81e51bde2dea346c2b51275038e1d880e316ea1a343478c7b1e66042c6da468f87621a3c5ec8cf1101a27348cd81031b6b0bdc6da49cd82160bdc4e692ab0d41273601286f11d81203600b80250d251a3e0418373139a3ef4347916d1d3d1a3e00b802b229e08ec35686af0f761a3c818817d007e07244068ec09f7b005c63fc02b0d2527366a18c4e8d1b01946b982859a863262071c04707620a140718c7b1e66347c04183b102163ef44378ec91f2a0614114837b1f3609043dd8f8686f70eec836851b0411038e04183b111aa3f24981816d0206038c6788cd51f7a2f62071c0651bde08b428a913d056a4c0c081808310de038c74f8c2f1d8e2d6400b89cd27263b2a071c22d00360dec493868d01c61a7a4e6c3bb20da2844730932886f7313c63c821b054e27341a68c7f04a64b3c63e4285876201946b98bef1b42235428a822d2606356c89e8103039e2a3410d8c99050a1a7c3b5837b1b46367c25e8fc296eb3b5c77f80651ad23104041810b1f7a3a445ba91609f7b073c546821b1f79403e17a8f249fdb005c08645798af215bc79f4fdd8036045c10d82a70bf6086c153910e821b1454116810c9f8b073c54682a725d93f062e683709f7b0a9c4a586a09f47060400d808305ee4a2415386cd0dd61bdc0ca826703e535167dd8fe51931302603b89a090df00ac4374b279b4247cc5f741ff981247cc70c41799f460652032c06527f62c9c1d98d45007a0dcc05c81ff02f201940908999208e0f643bc8fbd00f247640298b8d1bd633d40438f2b016e3f9481185cd0d5e3ce438792b10cca3cfa7decc53181640cc5ed8c45020e3ca60938fe505ee24e26a2c1ff02f2019486e90d9084507fe0ff8b27807201941b993f883ff0ecc0ff4ae9964e26620ffc06502f207fc57489991a8a2c9c13180651d0701fc4cc4d4586e602e40bc80652486083409089990b0e411c1ec8779097a2dd40298cd91a2e02dc0e8839105461cb4372819696eb0dcc1d34ae9a1ba0ecc5ed41ff876607fa566c12705ee041c07e41ff84c605e40328999159a07fc03f8ae9164f411c0298db095d30dcc05c8dcf1fca161c6a28ec2959b05e4032837303fe))) (q (q (ReplayFast.packedGroup 6 0x192149c23b03020bdc67c41ff803a1a4a07fc6ff0dca17ec4a540e3803648840e992ec81af0ec462740658766035c1b9839100ca038c29d8cb081c701941c881ff01ae32c40718ca31fd232ca071c373046620c48a38ca5097a03fc6514065872207fc06b806506e616fc05c829301c614ec69e91ed1c3d038e1b985bf017207fc01c804701ae038c03285d71a7a2c6c00b80d316b617322ebc29306e614ec1c8429386e616fc05c81ff004a00e406b80650526175c00b87e101a647b43508dd10d721b9486f81d3097a199615393d30016066a2ebcd2d1fd234fa149c5bf06e602e40ff8039008e035c07180650526373c69e8b1b0036074c93c85cd96423862149c5bf06e602e41c881ff01ae038c03282331062163416a850f228e2a6456184bd0b9a005c069829316b62c4c70e45cd9a5a34bc07fc21501fd16fe1c890d901c50e4606b8391194e07fc032839101ae34c400b8deb01c60dcc2df80b901a62d6c6f491ed05aa37b22dfc39101ae37ac0ff80250072038c08f919b1b8a16fc6f482d51bda266c8ba8dd28b7f035c1c881ff00ca34c45aa8de483ff035c33281ff179247cc65841ff8cca038c06b81ff1fce01e46058a9d058907fe015866506e6038c1c880d70bae02e402380650d0a01e48f993251b9e34f458d8ddd054e266c70f8e0d167a07fc9288afd0a2e0dc48eb84cf13d617342df8e210eb717843e6468581c60e4406b85d706e600ac33280b9008e01946058a9d04661a145fe8831181a419c38790df098e130439790cb16261d6c607483184661e8e2c690d3149e1572342c685181a15bc59f468597f62f7c2c6914715322b0c2e28c0f056a160c4ea466581c60e4406b85d71bd60e4407180d706e602e465386651bd20b546f6856f25421c3c397934b1bc919969028de48baf437408f8bff232e302a06bc3b301ad1046848883082ff2bf480340d781c610442eb80d702fe020c082868500f24c947f38069041a19946748cd905ee006c153911d0db21cb43a08b131a52345c6e084991062348c1de81250e3a1cc62b78d268ccb3f9443786ad0d5e3eec363870f0e562b34332926716263c247828f0b07be2ec2342c0e30822035c0bf868506e61cc45ed4685820a020c7f291eb10de1abc7dd8c810e1e1cac33292671626321c1ef8bb1191105fe06b85d708220e44071806502fe2fcc94e8ba91936040c794417f80ca326c0328fe50d5a1abc7dd86c720621c3c39591a90cca2c4c6af8da91b56495c0bf8d6b26de369a06bc5d70822038c032837323e6222429d90df098e0ad43d180d70d0a00943f091ed0d42332466d468586e64a5c5ee86851799035e07185d7046601b41b991f301ad1e8e0828083046647cc7f291eb0f4621bc3578fbb0e1e1cac3328b1318ee0b545618c849113175c11991f30822011c071806506e614ec4448c8f178e3fa48d48c9d20622b0c3978b13193d22261b9853b046647cc0328fe50d5e3eec818870f0e56199458988890b22186c56183a70a6e2c0c91e836a91132fdc8d48d628baf10441c880650bae35dc7958cf50f473f940938b188e6338ec1e691e68baf10440a4839101c60d7408385d70f461cc23dfc48723ee49bc1de47318106333467780d5168a12649e98cf30c4e0b543988cf70f6715bc1de47a381060dcc7f2812710de1abc358870f20e249b4418888912691a1615384d3074e28722ebc39101c610440328d7109321d0c6ba82d51af215bc1de872b1f763f94648453b9fce01e48b644118722038c03283730172437408f90d90822466c83e8d7719ea3b6c085808305ee21bc1d38f391182400481a4411a1ba047c036820d21b210441b990df097a39145e88ccd22ea03fc66e44118822042c041837321ba437c86c804710de14ec6298ea3171a3ce47f485d7200d14ee041810b10de047c03690d921ba45d429d8531206a3b62208c37321ba437c25e811f00da083486c80650822354c6bb80ff22ea35922ebcafd1e7d14ee17b810b010621bc015853b101a3a8481a82d52002096c5758ea48a77309c628821523ea0b5462a4411a1ba2f9c91f8bf287230ecc1b984110172098c0718065072214ec1ae8d3d1c1a161c546453b87220dcc20880b90b0e14ec6e781d116c6383229dc41106e6161c05c80650a76322c5468cac8a77161c1b984110172038c032802b259e2b2429d82d51a7e2a34707453b9c162a3469d439188220dcc05c826301c61e8c1ae85870722218456e8d168723161c0328d9907221cac7dd8fe519350d768cd9155099608d41628439087a44bc2eb85d906ba14ec28786850b2d1e8e1b984110172161c3df87a30f66020c66c8d1701aa0e446a4872c8f67019464d47a386e6104405c806501c622943d988bf0a2a08b4981912f227a0ad447d92970b0e1e8c56ec0d509320e448488a0e8f47334c68c821b054e1e8a47dc26305aa2b0c66b8d1519720d8c2558499197522fe08280830b0e098c45f88fb05aa2cbc546c4990722273639a86e1198523ee2c38add19ad22fe2c38ccb19c6074410d82a711f60e42452c3730172161c64781d116c6325a3dfcfe51f761cac2c3934b0d661c1443080651f6e35623d9c487164e47da208c3b301c610443d98e0d19622c6c0328d3d21ba302c0238b550f763864120900715fa387a3d9c0e304c643748ba811f2336) (ReplayFast.packedGroup 6 0x1a4c14982351d351096032802b084a391c03b8de313423f2474d849598463b4a212c0650056502c6f14339805601948da8fe51c010a4e287913d0a6a14e42c592f483e3019454681f106724c0c0818293023637fc7328fe5024e0d2c35786b11ece1c3c838839702ae3fec0a9429380ca07c419c82931d6e0744287822d227a3f245d38ba5151a00ac1318d8d056a086c153893b03ca015403b885b06da39947b884bd236a3f440cb433980ca07c4546802b06e63bb419c88eb1d6e27540e88a19153e319c1a58ac11cc90ce60328eed04c6143c6c688d706723adc2659155046a170c97d80f5227a162c310433980361382149c50f09964554859822b0a6a14e42fc858b226d07c6546806506720a4c11681f126063f240818425023612541c7839706da2e8c7318a110aa1125603284f50436074424a8e630f5219bc2a78e6d04a6399a24ac26300fe0194081834b092a094c2548551091e279c02a89428aa33da42a684dc892b098c24a902500aa24fa27ac0651d6a38a46e4848f13d91096149822d06722a34015826300ca0dcc21283a724e2079449a89410436271a212c50f045a44f47e481f100ee10947e480770a1e08b489e81f1005601944ae885b140a36f43d48dfd240e3802212c0651d6a2d3c714839710b6481475c429386722a34131806506e60a4c27a8fef1582046c1d3927103ca24d486f806d114614c44c8897b084a05dc4c444f580ca275427a81d10aa23bac71c83970cde481477a82531ddd15460e8802b233e138454f86ad00060d2c36389ca89eb019475a8e8d1c520e5c1a5892485270ce4546802b00ca15444ea84f51ace34d4149919e89eb019400d84f509c23bac77a89df072e094a502c0651b16351c9038d8e8aa3143c0328eb50aa20e5c26383710b8e14cc2c58a04938f30ac6ab8fed1b91257657d8dbd161d154629089bd169e3a346ab885b04763ae45368dc88a9338a4a058dc886732a34287837322aa08d447585c30b1621cc28782350b86162c2b3913d09964bec8cd9161071e455401587cf067239842fa85510a92277c11d821116d625744e349df80ca359c6ea8b511ddd12561319025095a22bc4ef8a450436125475f4ac98dca1c2229dc53b233d2a6e2a88209075d2a3629080cc892b123424a8e62943708ec1078b6a940b019475f8e8d069a24924aec4ef09ca2812492c21112490f2620e84b9079200523a7ca1b1421021e043841c8cdf16141a6860d091a178454e874f0cdd251e35c86e51fb913d60e88117153a0d3481b894689c30744015919f04761ab435786e50e1e48c45b584f509c12496015919f04762a7c35986af0e0a1c3c13984eb24d91b4e2af86d304ad033603280cd1a1905e654d8370819b0334032850f02f216348f9823324a614d42e284bd006e45148ac806d09822f5465e8cd10206254c00c91a903a632ac68586a102561b1c37290f301f505e6066817891a3018c453487ba38614ca3a1c5f5171618820bcc06506e633b40bc88eb19a207443a1811b15824c0c5ea90df19c200648d484bd12491d0e032837302f223ac668874317aa01fc86f91a91f9212f4350808519c11d0e0328cbd19da0dcc4758cd103a234242878d07072e123c546858b159208b4670887b19561d0c17b8d0b0ba2257417f90170f3d21ee1168cbd1a12341c247811500c621ec25488d100aa229a43dcce115aa2b4c1b085d11956015417f887a95932b54569850f0a6a284465587431a152a3665e8d091a0e123c676834b1a220d8c2568a57242905e60328ced1a12143c64a817917aa005c0ea90af0d421a9c35c86e50e0a3f7454e8cd11a220d4611a84cb177905e60328c951a120d4403b8cab13423f240418cd119c2006c0e882a7030205e4944435180ca0d441cb8d0686a332546848cbd0226341c1e780d5091e0d44688858b19860d2c36c8f190d72181c04b9253054e08d46684351891e035408985e106a22a343f947d386961f4a54ec5851b5d2a3639186da94b34654894497b92f6264418e88a2915f32e49c28e468ccb19941b844f3915a22a427988ae8ffb040c03187fd14b124d649a8c4b03a230aa533c3710a66171c97a47fd8f3a0c3c3cf46658ffa14ca066c065019a343410680650a1e163401b9145227a451c54c84c1227601b48f9895319a22f5465e81031a1646a465582150d4204ac67086c7201e03f2066c66500ca033468649d58422086c74640cd841a2b4c6768ad500da01a445f811b00fe086c0668cd0926b07540e98e9a91af3bb41088f1c8ccb083403288d7126a34340329147097a44ec8f98cbd192a2f5466880d3002e46a40e986a10d721b94332493580ca451468648d791ae0194676806511f7086c668485b90b6174420c8a110fc216da46bc065041a34340368fb9117f33b41088ce0914b161c62748898b1636ea437d0e906e24da491d40cd8456033242fc3d122a911ce7d784728a27144c90448319052015442f45838b06445a3f9c3cf11ad1fb63aa88770fda1fca3f0c59f06e11f3624c870b96620ef232bc71d176204941ef86571fc5093e287858d049e089c99992f315322b0c2e28a4f031a093c79289530e151d461f087ee8d0b173c1ee45fb8a1e1d422ebd10b12b917368da848708bd16fe0ea8a668a771acc11d8b22805f0054017825e872308ec3dd40658726)) (q (ReplayFast.packedGroup 6 0x32e44f0475b845a449c34982d51586490c78980571bc21efc6b6474f80024462385d1f301ca00943f6870b1d5233ec7868ee11caa0d2c0e8823b0f5a09ba385c02523e6039405c870b1d32333c6e38e8b0b0e42ea385c0e5017247cc01287e3004a47cc3f680e501721d3c16a875b09320e7440685870e1520367688f1318ae37823a7c6930b0e074495e86ff0d8e0ec43a78df48fdb1fb474c82111d151fb610a821b1da11f8e6758cfd0f1f161c0e8839d14d24d2a3adcf0f1dc63d4c2c381d104762ada3a7cacd1dc9043624e84991eb1039686e91f3021a1f5407246c1879210741e28a8e821b467408180771f922b0486e80250d823aa46f88f471afa3b847a282a70106006c1e7810c8d83437401289750f1e009486e8ac100ee47cc34986c100d208340e8874f07761484023806906720dcc296837110e60ec47a88f61054e1d6a3a7cd811afe19bc6c446c18f1e00948f990dd158201dc7e4869300d21d3c360852d094e11ec0e8839d0f4a1f8c3f692e306e11e3e01290dd0b161b044ba474f9ea233f46f98d7f1dc62b6c7a946c1a3e6437403b8fc90d26161c0e886c10e270ec467f46c18f56405c3de823b07623b92349c3b11e21160e1ce85828c6b08e417a820680af161c02b459b89ae078e42b914103c60afc1f540e581d24bbc1d280310ee613041dc8385160a0efc26b80f501ca45040f182bf06c20faa2c0c20f2559130e1d2912d21de135c7e343738a1e03dc1d78a1106e50c9611d82f706490d4e24788f2852b094431a835305290c96108810f064a4e5c389449585ee24f2244c50f07762c2c1d74373883221ec1b8434f83020854153801b0b010ce615a85cf098e0dc2066cd73019a006c51f432b9d3635bc24a8de285a7006c1538709278e026a129c10f205103366f38a3f0d263b5a012c50f00ca0094131858d03ce47cc119914715321714169925725be130c066895324862b0c1298bd51a1632f464a8d111956034c1a7885085a70094119826303ce47cc03283730a1e0334127923f248649441298cd117aa338464a880d1955094e032802b04a60b4c35686af0d8e40c4997832b0736468a195cd8f1a6a4dbc6b342d38f52305c71c8e671a8e0bdc041895e84a73f8c2fc80650672399a0a0c12712723f92012c0650a1e00948cd82350206033408f9251158605046f18e010f52381c24484dd19550506012919b019a047c11a8ac306c6019445792430a1e494416285dd05a60b04166859b0b4a17645968bab02820ac485e812b065623fc185891a804b0334129806519da094c0328cd10a1e094c360925100ca2f546858d07004a2c441cc87290d522eea360c25300ca143c86e92510d8232f46558d0b19c24db42418d068d83143c92890dd045a32f46688cab027e342c561812b04361d3a129c06504a6143c9288f1f0056378c8b786ad0d5e1b1c38786c118962c4478d46c1a1ba391c8fb8d6f26de04849818ed284a7019428786c124a2216c03f899904a631a47b48e011cce363c1cc91ea84a701942879251027e17e41298fe3045a1ac4561878f20e2235a42dc50f0d824944032811f10b631a475c8f6907324bac9818eee90b71b04492825380ca094c4ea885a84a700ac032825322de1abc387893f041e0aaa129c06504a6375249fceeb162230f2492d1750d83019428790dd24a204fc36085f91fc61ac48388745124a275449f8a9710b51b06032850f24a2437409f8eb91c02399c10d8339024e041c36086ad1dde1b1c9b3493f9c7237549cc8eea924b437411686c11586235e10d8dc91c523afc08393448d831b04981485b9b920aac746474f915e0d8c11688fe8d8308b47e48ac3204a22bc47f45f982621b022aec94b0dfd110e01584428aa3341c2f08d108a9f4f7c358454d86c61e822a4c0cb07dd13861b885f524811096241854c84a7286460141f1a14a010a086c09b232a4a22066c10d00ca13846c6842518ce0e6c0f88f1d0a4203341199237130e451c54c8e65020617147308dff06723dc409386ad0d8e03f49b7825289c30194086842518ce005c1cd81f11e3a16342878521019a138475b81d3235202fc34f917f07763dc409a8dfe89c308cc54c91470b8a005c2c68ba50a1e4b7c2618e6512a6034c5ad8f7088874e7c8b74425821a01940f891f31e39094e17a8f251dd9043608681f103ce2a341b9825322da10942c6844306e649c48ac802b00ca138427a80650a92305c7d687a88a9316340158065236a04c435790310e1e46a49368c0309a208cc0848bf90aba402227ace291b9208cc093810917f20bd417b8f251d1913860328c691c023ae4733801907363a4a221d0df0982143c1dd80f7088618e492091e6884b0dcc129916d21be07c40f38a8d00ca2dfc62589351d3600641cd80bf14223c7c14dc1351bc5094e8f9810d03e2079c546806516fe3c6c14d8ac1072e2844723825306e221cc2478909115e0d8c25692148537043454681f100ca3c6c78f8ac1072e4814723410d83e2079c546810d23e645648a2802b00ca0dcc2128233228e49c4032829b1a8e2cb43d48b511422399a14dc02b00ca0dcc14d801b2816300c58780d314222d6c700429b95f61d3c14d44258a92355a14dcbeb1b1e006414d410d83e2079c546802b00ca2dfc6b784251896005c6f18b51021a3c7c76983bb1422) (ReplayFast.packedGroup 6 0x1064290804703b217441dc80e507622d6474f8def19aa161c00f8139041a08b45b5823b1d2104e68f78292807f00fc01a80e50f7d00fe1dc803501ca0e8409c806d02060ec47638dcd19aa007c3ae876b12aa04d4356869f00061b1c01f80fd1bde0bdc3ad8e90827300d4072820d045a08cc1d88e9f1bde3a442c3813719a900d601a80e5004a04e49a1413b980230ec10a90010f8d04e601a8521008e00942878139077617441d7841903b20ec45cd8f1119fe47bc1b6813b052507761a685890fc5076628783bb075e17442c6823301ee0b7a09dc22d071e4bac7724139804a00d41d88f5b19fe00641d081d3017e04d46fa40d7913e1e7c031893c806b466406b8419006a0f241dc8521008e039409c822d1f924c0c149807f02de05749c6833e82730ee429080470a1e18fc5088293041a0ec46bd8c0717b222946278c41030208ec17b858120de07ca06ec58b03b9035e1e4803523320ee4072850f01ba08b47e4930304122aec89e807f02de05b40ae8011056a035c10d8139078a10742fa86030cd904e61dc838d0aae24041d88c7881bb03941e481e5006a46641dc8a2301ae086c0e8858700d6162c99a8743094e25c44a189a70f4a0c4c468406b8f5625244bb8063115a0c34183831312d2260c96889b6806b0f248cc8521008e039428780350ba2106415780dd045a0dec034806b031a4c0c0b7815d271a44f42db40dd855e46641e4803508320ee4290804701ca143c31f8a1106c207640f2837105260dcc1ee859f0b9e170414b8a8f031e12ec547858b0a5e08340a4838f2332288c20c80190772143c09c813b04ae0374236856522460e0488440dd8ace08341dc854708ce0e3400e803f0d4e40c4382872f077a0aa413a80dd0f3e0c243d740dd80c603740bd80cf056e122c24b8da51c2e139c0858a3c856f0d342738d9d1f16045c44e42a99212124424b8f26852f0ee41bf837d08c60f1c2b2920b002904e62b38449003246641dc850f08ea116c22c8457077a0aa4396872f0dca40c401f8043124e002400e8021004606541c6829710f60b642a587e306520adc36a813911de0c2447b406b80fe048c035413b827618ec23642afa3320f2401a84190ba20ee4290804701ca143c55d820d045a18fc51191ef166e2ca458b838f03ca135422a8ae10ace162c29780110316295c19e846308ae159411c825705760cd415784bb065e14ac08d8909200609c42738ea6865f01fc1b1879f0f5e0c243d042df891217120eec3b90a1e03dc8cc84190ba217ec319855b038e135412b85b7066a185c33a8682806b46641e483b901ca079401a858b0e860b7c0ec84bb03ba08b47e4930302da05bc23d89a712860c6c4c042df8792039437c81dd806a162c52b847b094e46642b380e5079207940ee801d0742431c57941dd87721d0c29e86c10bde17f430181dd077a0e3c26b83890ee612e41c141dd8e5e40c40e98af30d7a25c44d489a7134a0aa4010802305be0a64197864903b900d607283c923320ee4287864b0cca076401a822d1f924c0c99b820902da05bc2fa876f002210741e2838d0aae1a242ef81d32332143c11682090772004499b85f5083a0f141c68773071e1344332817d097a0064284874d0ea61b9435481990336249c10d887b854e32422abc5571f5e081a01ac0e50792192c28791990772199426381e510f600d436983810ff71fec1b5464b8772143c07b80e5079207948cc85ab0a42011c27084c70df20ee407b85ab10f600d4369838106d649042fe85f50c9521ee1dc86c10bfa17d40e3864b8ac2095c15d83350bd61a0c253847b0c9624240e780571345021e2fa8743083a021c30b83c122011b061dc86c08c43413423c91428b8b14d43b7933689770ec46f744558772135425d818b0da50f26072887b2332148402383b90a1e163407b8233266e17d429a85c50c42122420e83c5151e0f043ad915906d60f2400e83810abe156c11c86291cae01c435887450762301c63c9143026a115243dd1990a42011c1dc850f0b1a03dc11993370bea14d42e28621091210741e28a8f078212f43ad836b079200741c0855f047221ec03886af20622bca43dc3b110f632bc67286e3042a4e5a43dce4919c9216e6018b0d161e378c8f788890ef2381c6fe8d35153a0e8c1538ea690a333843b58eee89c31384299476386060c243ce87630f5d20364938043197a036c68347e3956609d23dfc3b1185d1d6e2c690ad044e3ebc792470b8b0e0e749a54385824e224c031890281cb03943ea8384881b0424093847d0819124e24984991a25166e36c86d70d8e3eec80d440d8ed61b5c9a44385881a0ee41d2838506c1103628790e523e600c497783a50782166c3b9410d81aa1032072c0e5004a1c2c0868ea923e608b43ad47ad891e035414f475b804a3c340e88f451caa086c1a5875b05aa2b0c7a484ab06c6427a3adc0251caa3c341a58f45172e2e5467d8f47091e19bc7a784891e9212a43ad410da3e6039405c870b004a043474c8ccf1d5629ec24c92730e6a1b8498181032112049c6e3475b93c204c485c8902821b039405c91f30e160094116806926061d6c2c3822d043602e401287ad05aa2b0c1b1810d197212ac4f047ad8172148402380250f5a1efc2448363021a32e425689e08f7f0ec45cd47ad895244fc4f8858b1406))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39632a8ff914fa194c52440dd89e6037427f88e081bb23a427b88e281af201c4488405112d00fe01f8087144a0c545264087863e0c6c50b403f93a227cc18c89e0806b00d4012803f010e0b547a480e518b23aa400c81d319f649c493c8e55247e3c3497591751dc1021e01a8025007e3aa40728c5903a6143c043822d0f463c340f28abb043635f41538138810f00d4012803f1d52039462c8ee119f6021c786927125d5021e01f8035004a3b846f880e518b233ec00f8ea9042a308c6be82f7172a08cc54c81d9246e40047a4813f0bf223f201fc03501ca021c01f893503ca0b548cc80d7180631a46258bd522ea04d461e8a23151623bc11d894f202a0d040a38a8e81af00d4043803f05aa03948ba80d71d3633447468eb91b92275415540d7810e143c1dc803f01ca46648ba863f016600d449a8415082e037409d80d7071e2cdc42d810b15f104ee043850f077200fc072919922ea18fc0598a23006a062c03f813b00d1062e01a8087007e037428783b90c7e02cc072893503ca466420a841705aa047c44f81ff10b502ce05986fa81af035c0c5810b192a4bac6b341ff85ee33846b389651ddd062e6f18dd525d632aa09dc93503ca01fc154878d0f3e186c3b187fd055a1e8206ec9d50545035e6b7810b1bc500fe13181e7007d021e01a80e5010e2f546338c2b2332143c06b81e5126a312c10d8c03021e03745f582a7128e1bfc09c822d187a3e8c2c04139a27a1a3206ecabb045a288c54580dc81af00d4072808717aa30ac5579199077208cc0ec875b22b231a461e8a23027e17e4545821511f9021e01a813b010e3a6c75b8b4f0a4226f4072893503ca46641dc8dc9021e035c1168abb19a2355c04189551d72174420c813881af37247468a2313aa0bdc06b40dd8f3e018c44f4087806a039409d893503ca46641dc850f010e03741168209227a0a4c0be82b5097a062c1578019124e2e1c350821b0d723c746b78de3012a3c6a0c5cced192a23ec57640dd810e006401a80e5027624d40f291990772143c31f8a230316174420c80dd071e0d848278b0d16ce07fc57c40dd8a1e18fc00c8035049e04e410680dd124e1a8437282531dda3b4c4a38d6684a700640c092eb032a0a9c6b7418ba332288c072813b010e00d449a81e5031612f42638253055f0e3c3fd42a3842a3b4a129c01905460abc49386a10d8e1b94129819b170e0a9c4ea8d6e855f32ac67088bf09290a8e00c820d01ba249c5c386a10d8e094a0c5c8b9219e0dc206eccab19c20adc17b80630f3d021e01a80e5027624d40f283b90a1e2aec116863f010e03741c785b506c103762e8919901ca2aec1168a230a1e0ee431f820d003200d412780dd14220aa45338b29023614bc26a82b715c2249c0be801103161a8419e86e508c606542b282a309ce095c19a9002810f4664072813b157608b45118035126a07941dc850f010e0e3c26b836b06da12e42e583c10a6214b420e86d30bfa0e0c2b0838704ae003c15d8335245217ac3fe80af0d06019c72f900302ea11ec2738962810f46642d580e5157608b4511850f077218fc1068019006a093c157811b010e0adc49386a10d4e1b1c372870504a62e1c0ca84bd09ce13844b08567094e11ec13a88a71e3a043c6f14253801606047768dd504a63bba15bcd09195627bc67042af806a039455d822d049e143c31f820d00324314154880d0b161a8434f84e10dca12f491888511ba90aa603f88af0a99093e0f38ad325d62d9a0a5c01f12b104ee01a813b19a2007c75b915909e904ee00c826303ce0ee41198a990bea16348cc80350a1e076420e83c507821d6c034915906d61b0409f838f070212a42af855b04f216f409d814b040b17e44b6414b89523dc47778e011cce3da410a848f070904ee2008d06806b052c012803505aa04ec75780e518520e845a58521008e081474c81d5199e371c09a80bf002e1bec6aa4205a47e08cc05c8ccf1b8e490c8f58d548277052c01a8521008e0394012813b040a2ab462481d10b0e2f4c8ba8c3b0b02437c37d86ff097a2b245f4420581ca009401a814b0276079416a801903a60e84102858721be2afc03f811f00da14b474342059e26378454a8cea82770b542908047247e08cc54c824f017204fc921820518be30045e981350275081600c81d3040a0aa41d092788553324c12a8ca8840b360c6fb88cf1a01052e07280350a42011c01f9175040a0b540a58c3117f6309c6128bcd052f0844155414b8a1e00d40728521008e00fc8ba83b90c7e08140f282d5052e07540a542978a42011c7508ccd1b8a3a2417b895f01061bec6a94205840a00d40728521008e00fc0f281d102950816287803501ca1484023803f040a45d41dc863f03ca1484023803f17fe0b546289199082a105c1dc867123de2f9c1b88889021631343e4842d10e611fc46c420581ca14840238035007e07940e9814ba332143c01a80e50a42011c01f917514460ee431f8415082e0b548f7837111120f5c3e4842d0862432c197853309aa2b84008833d1f4a08141f5814b02f60afc9c38564807f46641dc82d50a1e16341198a9901ee2b0c30e84d5137d00d6012803512ea466401f84190a42011c0ec85d1077200d40728297185e2a94154822d02710aa65e68c2717f603746128325186d0a5e01a9199007e) (ReplayFast.packedGroup 6 0x1e2a170c05100fd0ade07b8051032506b60f289351345064e03f837680a315ec02840df8a9e3f8a028c0f700a2037457b819301be4f8a0c9c0e9074a00c48ed821f0a0605160d381ab002a450482187dd274a1dcc14040df89520c3427f820d045213dc21640dda5de03a403490ef0986017204ec3b51a11014607b82e125c6014403383770fde10f421c87f1089a112c3cc88031f5e0d141a081930559014617092e300a207ec7318cbd07c20e5c9348a5b0e520da402a86b5011a453c71490531c71014617092e30782087c1eb83d90a06018c028836900aa135c1a58111119a26bc06e408d897e49da028c2e125c60f0410f850300c60f641eb836d09ae01440d5834b022213f44d788cc80a30db410f850300c60f641eb92e3079a133c257805101be4e842f5814505da0adc44a881f02a22482028c36d039201447ff81ad013a234c418808d143d02761b684bd09c202747a2840b01aa0ff443f44e19a0e0e5c67d43c1876a0f02216cd09085a3bb2170c37105c201a43f5820d09e61f7c1a581fb1cc60f8427087ee89e728d47d482b70f310dde25484f30fe10b861b5838f06ee087c17081fb1cc632f422187a885c3140c1b5805300aa0e3c1b882e115d2135c08884f48a070adc09f890489eb018c0d7880e85c313d40e88949011e018c26b85b3016e260c1709228811f265c4148949011e018c45644d79afa281464a437786d60e3c25484d706ee140c0fd8e63197a0adc333450389ee13fe10f89f089ef018c08a88da89eb3ad4754920519a113ce18683771cc9130e0d584c289cf430c1b844e187d216842d884cf279e0fbc15f80cb0bd6069c4fc84051065135e7b38f471cca481c68443c18af60f0225dceb71eea08740e787db1a1112e681c90d6894f316463283b518ce047c83e8bd51cba30f224bc3b51e8d1256088904889230ed46334489a7022fac23dc0d527023192233cea907c23ad204ec2b5013a38a473193db1a8d02760159207236a3ad46c586ad0d721b9404e43c189520f047b3440b94b621b42058a7488ab0ed47bb43c19cca3d1c1868a7086ef0c3423b8e6281ef0ddc56580f706ee11541e08fa11902161c0ea846708f63c1410881371a4511ee83e811f27cd119e64083a100ca3d8c7668d2313764bac1d88f9f1e0a0f2c7ca44638fa20db222dc3b91f5e1582019c03321c911668468a8481ef0ddc22a807700d24374032845901ee43bc0d580e888b343740328af701ed11561bb83c11d0211546408b831f19115622a8e8088af049c9a4445580ca3d8c1d88f9523b63e346d3849908632734385442d869608ec29d935500121a42212c1a90376211220ec03110ae0f1c228441ba5864dfc6614415895218843f843c187660dde9f28f1f1ef20ddc7bd821f0782437468588c318d10f0678f821f0af6399c1a58d0b04824b140938e0086ef4f9478f8f790af63df41e08eb903a212fc20a84a5023e437403681e5046e26b40198b5d1fe6363c15a8376882b3de475c84bf03a2087c2bd8e67069609d437f902f0dca148c38481971b1e0c3c19081210ef2231c466859d06650f067bc821f0af6342c1e08e67023e437483e8c691dde10060ea81368783087c2008eef045241f403492d507823802200c23b267638021e5c3b9006641b21e4c62512fe439a1e2c5a113250f0609389048713098c0f3823121d20e221d5c1e5126a26e21c4c4cb10be461a1c1ceb3054e361a1bfc0e900ba4bba1b9c4cb24510aa63238a8126fa404c31e82a886c30ec47af433d86c632e4524405780ae0cf2072c65501ca0d84335865915250d86072865514aa1944528435f8582094c2e4925e86a3047c8cd41c783fe071a1a0c7d910020c3c3e5433f846236b219ec56d0b0a3c8a19ac9190a3d0cbe00f853a865321cc8aa4325875226fa0a0c10902810c7e24787f2862708bc6d942df84260b7a16cc20f05b1028e1d680a2831717640c5430d88921092184c5dd160908261d6820885d710641e542a38a320a8a13bc58f273506fe13b81be85bf15ac40242d98ae22262168c3ad0a4d0b360128b32855f0b241af405d86d2017212bcaa90a39075e10b8c56828f0e941d5413385a20b3412b813281ef0ec47ad4035862e287a012c0250a1e0d4401a402581ee00d401289a122c201548b64025828e148401280f7055e075c01a850f05b214bc0dc9155158e293c16f88eb1c790b7e30a877910de0b042e442d9828e00d42878b76855f011c5ca40a793ca029c34241fb817239520ebc0350a1e0aba0e3ca53119a0c4c51740af93ca02ba0c3c677038d03de01a8147046a00d40eb850f01ee061c1dc85350a72013c30e40f7859a0ee428782d10b4a03dc0fd90bd0b1a42cc12b42b78bf24ed465e42af89964bea149d149090e18b20ebc035099600d411a83b90525068e1dc803104a6017c3b981a30196075a051ca230c064caa009c0a300250ab63ef87d906122002155ca3505d509b61e3801484d30df4236426784ce23344568265116d099e136826904ce2282136c89b04da22d2154c65f05522a0c3348a4c8553198c330865b14950a8e20d860484a71774998424f849e2a1c51b424f849e0c641878a2c849f282c1848a16838f071c12b856083ff24445158303148107663e2850306120c643e1418b8b8e1b0a0a3c4cb006904ee31984a30d11)) (q (ReplayFast.packedGroup 6 0x28a45c1808181b2353a01ac0330b0e00cc0de80f7175a08040a4825f047e0ef43998705006a07944d981fd134605bc0ba816502ee01b4456882911ea260c10682710102022c9fa82dd047e0ef439790310e563eec1d881191a3d02461b88997097a16e42864081847e0ef439790311c6a06bc9fa4035847e097c01a83bd0e563eec04081c70122046c7f7806d02ea0ab41b483d505b607240ea80a7015e2f6c62281a5003a467a16dc20d077a1ccc38282710762347c11d8efe855b01b490f8370812308fc1de872f206238d415693f4810308fc12f803501020da453c82db02360f541ed806d20fa083404881c909f629f4173886b015d024604883470fc50b6e71a93f5047e097c1de872f20620ab60ea81afa5720ec46d0408184be0ef439790310e661a6439686c706e229ac25e82ad023601b483e90c3035e268c05a81d5010231ec605928918890ab671a82ad18f60f3c5f942ad83aa14342028042806b0db452f87e702de05dc03688d3148e083423189b3035e00d212fc39d074231d211fc47f08f23e1a100c3b11f3907fe23f84871ce507f60f289b30f5507a61d88efe837b0ecc01941a999fa330c64941a1843e2cea0c3c37123be111a08cc75d047e24a408c8b5716a60cc4368417b857a097a0b5c1d1097e2dca065c38f208e0e745f6408f88fe121c60c405188fe11e4638403381ee00cc0478e69019601440b58af6819700cc07b808f019505ae73480cb02d63d2c7b5848302f62ba46c8811109ba34320bdc16b1e9639a47b583971ee60d4c686416b9cd22eb45d780e9074a4bbc2668d0d1ed6120c0a590f502d6105c8ed92031b223dfc66191bb1e5d05ae6868e691ee61034701414b80620f0c1df84f10029032e7348c6b03aa3dac24180db0746010c352907126a6380a047c03301ee023c560807721ba364470180dd1ee63d2c68687f91ed5023e01980f7011e31ac75d8019039e3dac1d18d0d017e04d4701408f81ee00cc63580cb041a023a065c06d0206046c6868d9112ca380a047cc6b03aa3dac1d18d0d11863dfc047801f029601c400280170d5a36447ec811b20fa07d4778408f847208ec83d8ef080a33d2c7b58397240a3432025c39724d23432019c57b0066032c02880f7043e023c08f806d0096437c25e81af035605ac0ea9271094d012e08f907d043e031c0258bd5187a08ec0808c02818f047c0368ff10ef20f646d88365035e02d40ba8771001e4384129404b823e41f410f804b1b2a3bd46888f6f011308ec046404b823e01b410f81d5030e075408f907d00da0db41b8838f07a2012c1a38377192a0cbc6b3404b894a012c04488ad063a260a044c04b115a26dc8008977060e260a025c1e90b4606840638089009605ea047c0cb0922023c065821f092e07541cd8137874e118a047c0cb092200cc028821f0196023c7bb86230c1e07544db89fb03d206a44ce822914a626140ff408f843e023c08d907d03aa0ed468481371dd9061e25e81af035605ae4b488ad062e0c8499e4091910e02440c381fd130622b4183831d12ee0b6c4db409187920bc2047c20127e6075410f83f9037a0da4047806700d205ac0d781ab012220a2047c16f02ea01b40d5808e837b0e3c0e3821f11720f241f781bd06ed071e114907d02de01a20dec8b906e2071c0de85cf0b8224540ff41bd86e222e41ee83c30379071e17f82ac837b05bc03682ff038e0b9c0de81a5070212da100c21f03aa0804114907d030a01a44a4820902da4a9c0fe4201878a4fcc26684c503aa087c1fc838f060216b418685af05fa0802186c38f07dd08060fe820112910c060ea83c907de41fc345830105ce3ffc18643f988c60e8c9f043c586da0dc445c8b1d0b3e0f2427683f9045206141e287ce87f30e3c0ea82f107de4fca178d07f0d160c0417382f106190fbe10f834706ef005c0ea82750e0240c495c89271a0d0c364b489770606260a17ec133030e16da100c25b03561eac4ab8063123a22b408b8f74830f0ee484686310bea061c34341fd83d219120d6ca59012902360ea8b7b257100ce2bd80cb126a07940288377043e2524186823700d607f4100895700660bf40d6808d08b633444618ebc85fb3444461845b1f0506b62ce8051019624d40f28377061a087c4a480f7046e01ac10081fd094a06b422d85ff07560bf422788f4806731bc5ea8241006631b21a2c23b0fad0c3606581e5126a087c4a48377046e0d1418681e5126a252425d806b0a3607f422d43459856319c1a2808c87d73ff44db43c187464baa186c60f136e3ff41b885c706190dde065893503ca0e9c938898c868b3ff430789b686833adc1538d8c861b0b6c03540cb8af6014406582b780ee0372065c05101ee2b0403b90dd00d20adc06584970ea24f82065d2e307de0dc40d380ca856f0adc1a2837101ea25fc186846706820bb625f82ec868b12f47fe82ed061a0d061f08496861b29dc3078eb71b1a0744153899f037a2882176cf671d6a362c9c586ed0e110b861b5859f16110ade97183e906e2064e2d08b808123265c048896880a315ec07b8051056e305c73181d503260b841e883d707b203b46a380d9105207940f485a310c60fac43f886d07f2087c43a883308721092170cc1703aa398c03f80691332139c0768d4701b220a215bc051056e0b844cc80ed0912) (ReplayFast.packedGroup 6 0x12e15b8057009606bc290807721ba2b047e486931ca600ac1d880cc80af012c012815f0c8e015c0d78f0d1e4624cc67681fd22c223541c7826483fb06bc7868ced005607f2132c7951da507f602580771f922b0419541af809606bc012815f0c8e015c03281fc835f06bc025802502be191c02b826505b22354194825b123a154450442d984ca33ec66882d919c201dc7e44265804a343a0d7c04b1812012c012815f00ee3f2412d81ae83fb01dc7e4825b0f7a06c4682823d19bd06c6120823b1dd106be0b482410ae61ef20b4cebd1e9a2a5c779404b856e05a40fe82b721ba057c025858902d201dc16e404b82be16140b48f4b02be191c0d78f6b14ae17843ff8f6b072e191c52b85e114ca014c02a8d0d10fe26d401590a71efe06c453e84a102ee3de4528804b04ca4a620d8cbaf175a12042018f7915fa29ba0d7c16902be191c7b9919d0c4618341a68a53204e29fc2468f6a82d3057c323816900ee437415b82ed03620bcc0d741b182d201dc86e815f0c8e188c17681b10afe182c9f085e115210bce2be80650ffe178478742ed85e6402c43b8feb131d05a60af90dd0c8e188c1d98168836315f40d84169a1ba06bc0af860b1582467486e86470afe0d34529816902e2220453f82ed13fa3ad2176c5ed05da102454842dd8c8e188c032908b100106c6305880082bf057c15b835882bf01dc034820d056e43740af837705ba14840128fc907623c4451f8f3503623b5a16ec37702be437416e842886ef057c03b82b7158201941bb802518123f2412d858706721ef43e5824107050dde86e809086cb0ecc7ae4359a1ba057c032871286ab08ec1208f00861b019467f4301873a33f2178c39d1ead0b761d8815f80ee43740af8f1d05ba30247e48ac11bc6265474d82f11da50b7686e82db86023c720afc15f181201dc7e489d51582009486e82b705b509f61c3929b04d9057e86e815f08aa3e020afd0dd00ee0b74251919d15820adc0348103061a3dcc5d28d09174e3d9c6ff8d8d1e8e0e5c04182d31d6e08a47768b931eea09f41aa815e85a70e5c2bd84bf0e12074416986e30dca1c7c3a6926707ea1432186c07700d208348ce8103056e2b041da8d0d1e96380c6c88f6b01060e5c18682291de20bdc94486cd0dee1db2186c02b00d208345e28ebb054e07444a5872120ce49b47bf84d1077618cc186435586aa0d640b4888521f90d4e164915086930d240e6826e86630e5c327432f87f6101c933430d8a36156a180c3b51e41057e2eb815f04f90b7615b82dd014a01dc7e4919d02064374560852106020ec451f8d731bce4f2c76b4301814a009416e80771f9243745608c0906720ec417e8575060201944e98eac860336046ad82d91ad10bf60328f5e85bb029403b8fc9233a040c5608c0905fa0adc16e42fd9d363b4c6f182f19ade24dc94542dd814a009403b8069041a3f2486e8ac118120b6e19c829b05ba0b6c7548f8f1dc10b6e16d8eed05b23ada16dc2f105b615c42698397144e1d841538e8c85e3355c16c8d6685bb3dd46c98e051de63af47d189d285b7362c7758dfd01064b1a156c3a525de03a4263814b07b90a6e94b87e109b1078e16781e284030a6c67640f78e521ad41fb40a581ee00cc0528f21055a393c10082db1e5637ac5a28e831aed0b6e79580651e2a476c6bb8b451bd50ab6790820121ba314c67a8065003e3c54795839f1bd61d74357903121ae35dc0638af31d4508064b58f2083fb3c840328f14814b06f401980f703fa0ecc7238ced1e36120c1008f0d014a312c03f80db055a019a052cf1b090633b48ed8d6f01aa0ab40528af6855b040c5928de28403391c9038f1a83fb0ecc01981ae837b03dc0198909076606f462581fd1e362dfc0f38ced040206bc25287711ade005c06c8273853640f2100c1bd189633b400f81fd1e363a6c11083b51e3a129408f806d046e080478683cb1e463a6c62581e5126a12fc7ef85690d42118c4d68187a05e0da40c342018886378a0fec3a31e3507ce00c80be8133002c04c41bda1ba06be1da8f1c834b176c1c541a1873a0e4c787418380ca1a4a0b7c75d1b9d01be2fc806e82cb15ec13a40d1820e120c053c59b269100d62bd81a0806703dc01981bd006a034405390dd00ca07fc0a2c119026f3ac40328f5521ba1e3c05c411980ca3d5486e80b915d210c46c240d1806a06f401980a70b0e019463083a103aa034405c8b831ea9034608f806d041a04da057c0651eb9029e01a8033012301949f54035806a0e941b692ef0b960374018809123b62bdc2d380a500c610740c193a50ee6136a052c3a501ba01dc1b68031028a01b2048d2ef074a052c1b685cb00622bdc1ee809100da069c0d580a12281024601880a50156114201ac035037a00cc07b809103fe161c12f807f077a2664397873520621b840538c1f18ea330c5f940a783aa029c02140918b0e047c036820d04be046423f83bd0e5a1ccc3958fd90e0a3eec0488c8917b6129405788db20fa311411d919f04e6002418381f28123097c1de872f20621cac7dd87330d32047c036820d023205240b2808b018e0f640f289b300860344048416582ca007c494896f0de2298c6b54165928a326a08ccc751f26345c0ea801f11862dac7c8823b07963be201ac033006a161c03f8414815f07944d989a2814f))) (q (q (ReplayFast.packedGroup 6 0x327466d8cb31b6e1af21f7c2eb191e328c2b7825501060ef466b872d0e5e1cd489a86b91fb240c43708ccb1156468c0ac82f7062a275a1a7c0db1c4d0cfe65f8c8d196a1ea400b80d9054e020c94986bc86270e843988cc50102345c19f8cd885a7266409087792486261c81992470b3a0834144828306261cc417f81d300d5081686c820505a60e841a790e91fce0fbc162823105820a3c15891cc87df02041f78da9119e387a1f7c403002e34f42038d98869f0b4c2058987020610541fd83ef07e612648f0903d234a049c35090311ba2386c69f86e50e5e44d41de834f1bbd0fee20a90d907f612641ff8d59119e372a1ffc01f0032266c81e82b3024e44d46eb43fb87f6006400b83ff1a590fee1fd91a4882b036c0698d371f623562205d0d901020fdc81e81271c3e436404083f7080740f4093840b1c190fde00c80171abd0b4e00f904702420e3c4c39033248e0a741698f911c3e3e7c1cdc10723c10b4e20182d2853b0edc7a14205803e436414e81210f520e841028d511cea2d0474280d9058a38cc129c1d30715081686c83a10242040c10290e9045e3f9c1cd83f710be08c48aa84cb051e10f43a5825287ef353c0408e81002e17e481e439ba1b20edc2098e2b058a39cc6a78081002e1eec81e92830472049412b8e40840b0e843d4801f059e0e6c20a820507ee020c4aa8e70882b35044b28e2e87ef1ea400f8019040a036437880830d421ae49e84205803208146a6439b803e0edc20983af1c5644d416884750ade0ef4395872f1f7640c47eb8af31c450b3e6a780810f260e2c718429d930e40cc92382cf1d09081e1d083f7040e344c249839b1a3e036c1de89870e5a1cbc08186b920621af40218cd5039245548e683cd015a445464c420787ee081c7c48bc11f36261c08191e11f2e0b646d188cf1c29081e1fb83a1053a105400b840d1b42365c13d856f093235a410383bc882b0e842058d97119e3822206c019002e356a205c499003e42fc1fdd0310e5e1eca14ec3fb045e3f9c923829d07423e1c709840789320ffe2b7845f23c90fee00f83a107f6101c00c83ff01b6100c7c244079d8e100e2b785cc87ff40f45ad81271c210fee1ff801907f6036c5db82d91f0d0ffe7648b5905b10fee81e9283024e37641958e1287ef0fdc1fe83fb1982456468f43f9845e0fe21fece7d22b23e6a1fdc3fb045e44ec73d8e6f1a9609ec57887ba87f7007c1fc8e7b0246261a1fcd13b22b208341128ec923ea3bfa1fbc3a1246e39ec59a8cc11cfa261c2b782d90f52040c3108e7905af0b5c1de43f38032005c6b04257876e095c53083e508e50fbe7078d9b119e34621edc12717690f1677c8d6b1e1603649e0871c87870a9c41640fb890e04ac08380fa877f40c48d242eb8ade0baa1c4c3d707a248f48bc84c122c90d7e95c92350b050cfe35e8499218d0bae86386bc84bb104c1db84e315de0f9400782ea82b7128420983b709c6483c5779315087e0f9430f846b08d218dc0ad825d07e506962ee81a4846346ac11884cb07120cfc8a5835e873715bc69042538a724c9c12991888703129430d80c483ff07fc1c084991d010e4e69e8da70eba326a073c5f901cd0e2e041810b054e446a1c0c1ff1f190dde28a8227267e44e21b9c02508450d6633e90f507b611649204339822a043c3d4432b845a0632194d005099608ac0c2876503650bce1d98c60801f003c1c642ed88f2412a16ec59109590b6e28a88bc816b0edc90740b186e202c41b980b4810328a406d808085b308cc1db85130f2e0f6c1ea918923de14e429a8591226d0b4e782899b1d990b3e720899b1c610a762659155015a473492f81b7051e25f410b829d2641063628a913d076e0ebc9078419041200440c682530b6d0afe1ea910684f7089c28a84cb200a170c13d91b2856f0e9c1704207a4723f5a07dc0db02aa1b6436d86c72062081c07d4265890a1bca078c5f501e23ff41b84217a2aa132c50a4207800e50220feccb3004a32c20d8cd05004a340a0d7ccc5004a331a0c1c21723e905a6113820682bf270c45a80630f71012e08a847d009500be2b589da802708d48cd9005030a0cd448c8123002600ba025c131096a3cba016c2b721ba00b40af81830096164c6768f0d005601dc5608c091f920caa0afd0dd004a00b416d802d030503d61d28031274a1514977402d856e4374016409d84360744153855d04e100b6025802d0b26027456080f50e26019404e40f580ca01dc60480691f920ce4296852f04b606c41b887b50f8203d418782ff0f6d027686e809c818b0f649ca409d809600b42c98567013a34246878cfb1a0e134c270876119c2235466881d115820a6c64a8339054e251c4b38a1d0e421d343aa918b0a160ffc421409d809600b42c9856700ee2b046048fc900d20ce4296852f06e203d417f809d1afa3d346f88ee101064b1c7a3409d93aa05a40ec8241068e28ca016d0dd004a024486e802c80b3020c93491dd205100b6012804b00ae02746868f4b1ed601dc8ce8ac1072e01a40818e031b22110c0418f79238a128c31981250ebe11b420c80c517320fb40168015057e0b3c8608058813b06bc24b815f013906be081919c82bf2b049f0815f00ee01a411483b51bfe25e4776415f876a363475b8dff01060b4a066c4bf0e11015e2cc80250b2d) (ReplayFast.packedGroup 6 0xecc07d829186a20d7207dc3a1003e15e479c80fb0b9a031c72741fd81f20e8400f81e5076607f48ba823102520a447968ea51af20fcc79d81d301b20a9c23f927912c6209c3ce81751ca10a461d081011db23a2476a8d6508fe03641754231a2ea2aec059820d168e2e3c8fa8b6483fb15e42c98f2b1d4602942f081d30c8e295c4da40f988260edc1d980f9015e0a7407d82c506ba49d482d40fb9e7e3cac76d8db91aed03e620983af03ce03e48ba844501f604045c78f2d1d4a35e416881d306be127c4844101803e090c4cd8e9d0f76354a07dc3a103ce3b745b28e891daa359416880d908ea0baa07cc1e5003e079c79f8b8d0af2164c75181d315e61eac34f807f1f76401c7eb84e31db502be83e822922cd012600e83b1009200942144049803a0ec467883b31e66012479880af1772466c6b9810312ca379a057c3b1003a0e8474f8def003202fc09a8de6809300741d883b31e6633c40328f111e6a007c0f38f2706563b5c121899b0f763a7c5dc8d72807f0094722401d803a0ec401f80af0091032e112882c815f019486f90d901722ab4179916d0166131c15a8c2917d20a9c5f483a724e2316c07680d5107d01460328c608093019462e403f803a0ec40f3805121b200fc01283b900920ecc60f8bf318ea2f6c1898111188a302c047c12701060bdc983909301f1012601290d9053a04849219033248e08341d98c33183e302c6408c57188900fe0f383b1003a014486c80af009243a41178fe7248e040c1d9808f058a08c48aa82c115422ad4148843d08720ac424c803e811f307c643825f17e631d45ed8c0b0ade126409383bd21224c1a024c04902524364076808f019631dc61a8bf5054e0402065c12921b203b407d80cb185a15bc1ce8499179a2fec0f7c3bd024e1042065c2a7020230fc10a8bd701963012080c1110932035440488410f0610ec0318847105a0c6c188883d201a20ea07dcbe317ca08545e38bdf0197049c171408f876601240478c8717ea44d407d408f82524364076808f019631d46168c05226a15bc153813f18e6121c080812717ad040648b85910956244a065c49901aa032c6198bfb226a2d1461840cb844a40cc8f882a7108220b421c843b06e2211c18d8311107a20ec148833305b61672047d033020643645f980cb178e2f7c89a856f011e2fc207dcc7719062d146064049825243646108be11822306415383b3183e08cc4c38bcb0f52040c2b7839d011e30741db91350a26304c17f82150091023e04782d6815f079c1d8801d00a20a7409092430ce240cc10683b317b6321c6408c0b188a090c080405180a20094595405198fa01440578bef18362f641d98c7b18e215bc4c38103093203541ce83bd0e6a1b840aa8127180d02be60d8c7109322ae45ec83b318f6261c16c810318f2301c2b7839d05ad01468ac8b2a8047014463c401d8762007401180250a7a0ecc07d80af21b202e40328d851bf2233c0d840fb804a01949fc8f5c804700741d8802281c7288c1524081905e232c3c24023804a0ecc01190d904be03ec07680e307720c4c86c8025010214f4167822f248e0b4c08181ef03fa06bc6748d1719360bdc24c8b45109e348c24f8a571a52178442941ef804a020400f81ef067e383469e91bf002e488470c903d20620494397871d1626388219fd1eb26ba00820f7c01f0102353c72088710f5239cc00b80830de220bc0f787ba859f33647188d5f23d6373a071c3b901f60c4c86c80250a7a006404080e303fa06bc6748c9b0d7a0bdc10a82a7223a1a82071c0190322020400f903d059e049c6ee8d3d0302038a167c2cf0f510c4e01290d9044a146c92b903320da3c949288129085e10d434e81ff007d03ee01290d9077214f4090877924863d0c8199247097a083407d8cd91c62373c766839b1d8503ee00c831303fa06bc68b80fb1a450c4e00c831303a60f6c05f43139c821e4c73f4023804a0c4c764822f227639ec92381031a3e384c0118f86862700941d08d1f003e00640e98af3017e1a8434f86e51f760c4c77f8181067e39ec8f28e1281c7085415380e2867f44ec03d8fef041a4dac6d04313844a44ec70981271cf50b4e05182a58c02439212ac5d1049f0afc1ac4249803e081e083812723721974356420590fa45ac3654129856a0f5c7e0401d8762007409490d9017201941d982071eca3d5c6828b9d22da0e7c06d801f01663acc6fd82530409081e86c80b900ca081c6818cfd22da0e7c24c80db05d6333a103d0d901724fe40328205119e034c6fc8df322da0e7c24c82eb1b8d08160328d33020e01946bf8d33004712640114129861a007c0328f5107663d74094823300da02e4081849901b600846fa41f9890e49aa094c14922760fe41fe401d87620072011c0db0043049c8de91e4803b079c1d9820721b20814169831321d208bc7f3924702060cfc00e82c504f6132c8aa82310582169456c82ff257e10f421c8a0305621264127401d869e0e843988d2715be2b8c68b8c9b1962126412a8083077a348c39687330e5e1cd41db86b91fb21d9c81887230dc222ac8d192b902aa05641528303062a002400e80230042103c09481f90492150219fcac5058a3312189c3a105a643641898233130e040c19f834f07f60fbc24c849d090e2b6468d8d150b2217948c0838887f7)) (q (ReplayFast.packedGroup 6 0x14a471589f482df0074131915280470094007801d04c605bc0c69161065202c41c783b100462f6463e8c410eb20ef20c6c01d04c608d401283b70a26243c12d82ff07622f646038c4106aa06320b7c025001e011c00e826302de02c41d88bd9185e37bc63e8c790482086c9168135180d05be012801d06560ec40b78c7c835f003c9fa416f84c630bc6f78c41026706041078ae68163161c00e400f803a098c0b7800f035e02c407d825f0266007c2c381e903ee08ec10884f883ef3be46b581d5002e0d7c6ee83c516723c120f4c01f04c6096c2c981e9047625bc10887bd03ee14ec4e4830700c622da0f4cf091ad6075416d4133808e33a42c38d17193608445c18269011a3314818823d0e5e349c1de817914e502c60d7800f02de011c00e8263178a01fc08f806d041a07540f2825f03d2007c058813316d608ec5b88e951df205fc4948f05206211fc3978a888267098c2b382d1026605fa058c26304b6164c2c38957256e02c20f4c11f00da08340238ae519b233a42c387e91a4e05fc11f8a730ef22a2425e80850e5906be0d7800f02de0074023825f1cb2161c0f4826712de3eec39583bd0762082c5df8f870ba20e441278da084cf14f413341e9803a07a41d8821111863e6a0d7c00f02de00740ea825f0b0e06bc00f82ed04ce286c5034267876200fa0d7c5871a3e336468b8b6f0e5a1cbc363903115e6001c73b40b184763c22007c16f003a011c131802504b60bac14881d503ca161c1d0800f003e02c4120823b05822e0c74b8e43125204048188f070e5e28c2058c01d04c61e6c5b5807f041a4b9a007c01d004a05bc17582630522161c1d081e503aa096c02382f3224207fc0d78101023e3fc4036820d001e04a40588475094a05dc3f1859704ce0c5c4b440b1804a0c4411e80b11a490c4667380b188fe0c72007c0b307b2111405885dd0bb60ea400741ff803a098c14881e5004a255c3cd859700fe186c08f838112b6226c0948321129906be0ff81ae85e70bcc68c42eb804a05bc00e8263062245845dc838f0b0e075418982eb003e01c45b586af2062249c00b83b1042235a2189c025003a0c4c1d88d21047a3392189c01d0762344c6728c9904220232188c3a1003a05bc012858706260bac1d88310863b268c4a187e300c614bc453831d134d0c4e00e816f0b0e07541d88025003a098c188801f00e22dac357820d20622aec20689268623348467287e919a90b0600e82c105e6230c4dd82111d1d0bce66987e919c50bae1d8835483ff08f465b41b592fa3e9c26d81b5057a456a0c6c21105ee27020b7c047003a098c0c6816f030a08a4057907d00d201fc0e3811b02ba08240ff801d05a2097c10583bd0e561cbc7dd90310726005c134801f210d09a64a28d1683ff06141db80b5271a11ac84b83e5132505be0c6801d008e098c0ea81e504d2097c16682d105d607fc7618ecd08fe0ef43958fbb02dd07fe1688263043624a435390310e0a1cbc13a83bd069a07fc01985930796015a175c1d504c6336468b8a7304362e0c0ee8cc5006634a41e58592859b007413183b7082641b42c985870f5601fc250900720b6138a134c18d04d20074168825f04160ef439790311cb224a45034269803a06342c3826303ca075412f82eb003e0bb451c851b140e24a4134869f06da0dac7dd911100e2135411c82cc84d3007c1318019125202fc34f9031076204947dd872f1f0e01c45448aa3047211d47ce82cd0c6609a2176c9bb140d0bae0ea8cd91a3e345c00c8b8309162dbc662872d0e661cbc37287052062086c5dd92b903ba09d40048c9b1a52065408d84a3062e229a11fc2d119b2345c5398c9b039e0e7c06c8bc28417082c11f848b1f190b6692183c6831b011c00e8263004a08b455d818d030a401419a891902f705ec264418d831a0b5e00e826322e9063600e81d504c608b455d8515004a063416b83a105b20bac1d8840d0fca3b2a175c019137602fc1d881351c290b6616c8ecf1aba0b6e00b87e485b326ec51d42d7803a098c0f281d51c9a0ec464c82a7043604e2169c26303aa07943d542d184c6159c2c48032859f2f343ac8c2482030edc20983af0a22144c08f84a1168623b482d81008583346477d92eb1d890a962e985d50a85008e176802285030bdc093890d0d5a0a048dc41fd88260eec715849f17621c742c7863307ce0f9409e937703f90a060048007160108c68b8827f049507f619b868682f3047c81a90070942104c1dd905b08ca05e4462403f9dfe0094780401d803a00fc1d88c4f03fa0a4421141fd807e00741b9801d007e309c5e883b1189e079c62a83b318a619c48ba81e517ce30e412d81290ade090c10a8697054e1da44a686f309ca1b9c2f94179a4a2145c1dc811f200e128481a90f108ca0f945d8410187ca43c207cc4bd09f605e2024c29d21d2414c839825d05020ac201fc01d009203e401f80f9004a01941d98f1507423cac0808ea301f635dc6f5801701b247ac041810b207a393c4aa812520ca3ce2080c01f004a00640e98af3017e40c4092872f0b06242438e8f3925e2029207dc0c71d0503e607c8ad119de0ecc67a82c522ea02cc6668cdd19220a9c00c81d3042a060497692b881f3019407c80fb052226c207dc06501f23c5c00f83b31e2a45d411881011da103e607c81fd015e) (ReplayFast.packedGroup 6 0x26640348103041a011c67e8ee3050237ca023c3b31bf23614773808f1a0500fe86e800e803b007407280b1008e00fc148800f005a02e40328f171eae0bc475985870f99007604f801d007e003c058802d00bf0e9401891db25de03a402f9317274a06bc20e401d80ca00fc007809f016200b402380b91e2e3d5c1788ae90b0e0074848934a8163003c02380b100ca0144992929d00f201a405c8d051dd2040c6fd820d0501017e8ed92ef01d24504262805e8163003c86e803e813f003c0238af700ca4fb2023c065001e00fc04f8521008e2aac04f8119007e0a4408c809f01ca04ec007802d017215bc9818103016212647878eab19fa37cc0e8821b0482049c91640b1801e00b405c856f02de02c46678dc7069609048f140b1801e00b405c856f01860ef4180839d048235fc0588df281871ccc39a87050dc2030c09b416f801e00b405c8f0f1ada33ac6f081a103dd04ee04f80e50232003c01680b902de12642b7839d027505be7878ee302663aaa09dc7ed001e00b405c83bd0e5a1ccc39a8fd90e0a1b8409b813b1d3216a47454137835233aa08cc09f23e6003a072c521008e003c01f83a50062476c97780e922c6069491e83d109822b3c30a80e5005a03d60d7805f22824c5c9d281e301e9039607484c106fe4bbc03e805f22820a3c141853680bf0e940b7805f25ba030415e84db01e9017e9d2805f22a1027e007803f013e00b407280b9026e0ecc78a8f550932046209bc09f01ca00fc00783b3026e3c52072c00f005a00fc1d2803123b64bbc07483d70b2606bc052864706c6179c25580e503d6190c1a993a4835f0edc13e409f801e00fc04f81af21ba02e20d7c09f001e0ecc7aa839d0ade4c3c0078d031eaa12641de872d1fb23ac499286971dcd05be94d922309e1050e0b78696807f00fc1d882fd007e0ec40a1830c831b1b2c0b7d3010be5050e01f83b102860194007802d22b20d920a1c3b1007e02e4032800f02863c442ba809102c63ab40098f511dca1d6438541638696090410d92c5024e37d20a1c065001e47cc1b2413b83221fb487c8ed10187090496140a18eee17c202dc22900d236fc1b6403f82c6003c1d2836d097a458c02d83b1013e00fc7258cc11cfa38b42ba824103a2086c13882590dfe00243a7403f82c6003c04f916301420ec41d980c31f2e3cd46908ecb090e04c42c381d1007e4c0c08186a3257900fe01f8355041e48b2061c56f02c6003c1d2805b007a00c40d2809f0276458c0a380a1076205bc0a18487035e33540c681d1045a0d2c10d89e1128606fc17480c2835f121c0078f2f0262090435986b10ece1d142a08f4108a5063666a813319c9050e76381d102861ccc3858f8482df058c02d809f01420ec467882931e6204c40b7872b077a0e74793416f9f7646c476b930302061dac6f3416380b6028404f83b107663e6c7998e7b1f2a347c79781310b261ac4052874503f104ce0e881328277028402d84a88157166c94240a1801e016c01e804e813f0144007405f857a1f7202dc00f074a00c40d2802d006e01f402d907521de0b2c16480f522a23e9c2cf836e80bb088c0ed8031030a41e405d82e5013e03ba028c3a500f20db402e836a809f0e9401883b7070e0f9482a81a506da0dac25785cb262e16dc1ee805f241e02ac050806d034e0712011c11f02f2401c81a90650572013c23281630bd604ea007c3b3001d0056114818505b2005200ec0651eae38fc6c3400f801e008c0288065001e008c556801d058a4d0a00ec023001e00740128c630aea2ab41318c2903ca07441d88c5d0166437c5f48129054e086c4b4852d127502c6041809c8047003c00e826300ca008c058816f0b0e075468180af003e3b9c10892b482df00740078023016201947588f55073e05bc7b281b125d624a477390310a361cbc9288f6305a228c20b7c39f00ca26ec68140b180ca003c9f58023803a01940078263004a02c40118b9d052202cc75981290706073c10d858721be07944b485250a5a04e2011c0b1003a019400782630aea0a440ea82d70fda4adc01140b180ca003c01283610162466c00e8065001e098c1d88fb91ea23b9467f8bb907223602058c00f003a075403283b11d5a00641d087e519fd008e66787e919bd003e00e8263001e008c5ed80b102de02bc622818d19020a5c605418d803a008c00780b102de161c5ed8263015e311411d8abd008e0634643817f18164cec60f418d81620074011800f02de161c13180af188a08445ed823b01f62fcc29e825b0b261ef44e48063116e042c605416f8046003c0588c75003a2f6c619816f19020b4423f818d190e097c4d983bd0e661c142c08c4504364af40ee8c1f079632220c6c023003a05bc168800f19022f6c131853d048207942c989b30066255c323862b0c5e26e20b7c00f004602c455e8047003a098c1db841302de321c0bf906d1c4905be058801d0046003c5ed804704c614f42ba82410b2607944d982cd04b6255a058c1af0047003c0238023004a0074131816f22ea096c058818d17ba16fc623823b03fd06360b7818d01620074131917503d230c41678c2d073a28c20f4c01d03ee0904012801d04c645d412d80b103d107de012801d04c605bc8ba825b01622f3c5e6823d03d307440ff418d804a007413183b7082604041d7807f00d2)))) (q (q (q (ReplayFast.packedGroup 6 0x3c55843ff801e2c3a1fec00f175d0fee0078ba687f3003c6fe43f3801e39aa1f7c00f15f10f9e0078b9e87cb003c5d943dd801e2e8a1edc00f16590f1e0078ad4878b003c63543bd801e3aea1d9c00f1e950ec60078ef0875f003c7bc43ab801e3e021d4c00f1cd10e860078d90873f003c790439d801e3daa1cdc00f1e450e4e0078f1a8723003c78e438b801e2df21c4c00f16f10e1e0078b7e8707003c7b94381801e3d9a1bdc00f1eed0dce0078f7086df003c7be4365801e399a1b0c00f1ed10d7e0078c6886bb003c6b34359801e363a1aac00f1b250d4e0078d8c86a3003c5f5434f801e365219fc00f15f50cde0078d46866b003c6b74333801e362a194c00f1ed90c860078f7a863b003c6364317801e3dd2189c00f1f050c460078f1e861b003c7234309801e398a183c00f1edd0c060078ba085fb003c69a42f3801e3752178c00f19550bb60078e0285d7003c70242e9801e372216dc00f1c010b660078dfe85af003c70342d1801e300a167c00f1be10b360078de28597003c77542c9801e30f2160c00f1da50af60078eec8577003c77042b9801e3bba157c00f1de90aa60078e388547003c6704293801e3bca13ec00f16d109de0078f4c84e7003c7a44269801e35f2133c00f18b1097e0078ea884af003c7a34253801e3d12128c00f1e19093e0078b96847f003c7a7423d801e3ad2111c00f18cd083e0078c6e8417003c60b4203801e31920ffc00f189507e60078eb883ef003c74d41ef801e3afa0f5c00f185507a60078e2883c7003c74641dd801e3ada0e2c00f1aad06fe0078ebc837b003c5a641b1801e2d3a0d7c00f192906a60078d0e834b003c65e41a3801e342a0d0c00f19a105d60078d0682df003c684416b801e33ea08ec00f17a904660078d0c821b003c6884101801e33b2077c0d904a5023600f84b921f501f6240862b055101ae007806b1a12399403e8c67011a046c91b81871e390236007806b1ece01f463383a31a12007c7328d8d21ae1a7c7dd8fd31e3a01ec086407d801e01ac732802d00fa098c560810c80d7003c0358cbd1cc602344cc9243041a03bc60b807f074608cc112822f1cd238e471484bf1cb503be0078121253a391c85391db03f502360078e63197a351c0468e4701de04ec60b40ef801e32f472390a703f614f4077805f1c5103be2b882410036074410d82a704b209c400493b90dfd02360078d47165a398c0468c17003e0e8c06c80ef002e435c81e869f024a3eec38f806f00e2158c7338239048607ec20982571c7103be0078e63011a305c06c83a3003e38a40e9838b0f51023600791f300f203bc734406b811a047486e9237023203ec0079243041a48dc86e811d0a7a079449a810119da33442b8813319c24c0c2c98d0d00d62c7c68581bd0bfe18ac1d54101801e437491b89352486083408e810111863c6c74d83a3003202fc1008b1f1e3d04060078c4b185609042b8813304e22dac61e86ff0012000498186e502d631aa046c00f21b2047c86e853d0202466c83e806d0b26096c48e820d02de2f546838c9519da15c4046416f801e08340b7801f118601c46b78f1b0d5e036400b9031208105be007811f21ba312c5f58571116e042c6014101801e436486e893502022f546838c9519da334495c81330d421a9c670902f0dca1c148ba800f19da00d46864101801e437486c8935023e04040b7817507463c6c0c3c0e500d905d6007817482df003c0b783a31e363dac75a8221118505be0078c4b185631ac10e81a08203003c86e90d9126a047c08c816f030e04043f289bb002e355a080c00f0a7a079c6b78f1b0202036400b82731e3d061e00790dd02eb312c615813322ea30f20b7c00f21ba24d40f2811f0a7a164c0b7806700da08340d0801f118635bc78d8e9b1e42036486b8569097e20a435089ad02ea061a0d0c00f18962fac6158c6b048215c400d814584b209c4004803f0dfd0466007853d074e49c408c919b20fa164c12d891d028a280208cc00f03ca24d408c800f126a0794981816e8233003c29e811882df003c29e8593131a05162b485711e4104ee0ea83a305b504de1db91d08233096c48e8950821b003c78e8d091cca363400791f11fce45647768eb71ee612fc0a140ef801e3f9c71484bf028647c471c40418bc20102072c20d118501060e984bf0082436c28640c39fee1912060c00f1ece3c746848f471ee64c941cb8b931dd902e63c888f88127054c9888092812308a40c2907b0a362a6a032c009000200fe372816a807b163c79b401d84a20abc13b401584520edc0188413030a02d400a9097071a17dc26d8203059242f2007c00f00ca00fc016801d007a0244058c3b920aa135401883a50ee60db41b583090296174442b92c9034501961d9801d004a01947aa801d004a0ecc03293e9001e00fc01680b909320ecc00e802500ca051478a409f830a08a41bd4091803a003c1dc905509aa0e940128b08811f00c41d2877301820ee482a84d523b62a9c1b692ef01de0c240478856808f0f3c086403f807e003c03c8069003a009446f8090807f003c01b801d008e495c0ed803f074a00c48ed8aa725de03a41dc91410ee63efc262830910ae4b74047c639057640ac2378437130a0a8a023c01d004a003c57b803f801e0074012803f01720194992929d00f2) (ReplayFast.packedGroup 6 0xe8c86b8187a2b207fa077c0ef029201ac14183b50512046c0c3428982760e82077c14900d603bc33d825d876a0e7a077c283003e0524035809d051201ec12e83bd1fde0e8c17680ef07410a2620f853d03ca07dc212839f0b2612fc2b4860f07d626b2141c09d029208c4035425d829209661da806a84630ed41e2409d813a01dc7f3802c813b0524035802d23e601dc8f8853d06fe2b041da809c844f089c118424f82920cf2027c7d5009d011e2478046849b045c4f4421d84360d22058c7d5016100ce1318032836f0eb4192416182c204fa0d9c1b322ba06da0f1c3b50765070660a86ac835b04d40d640b5857e0edc05a867d212e490207ec4c7162d01d67dd8fb500ea18d407e41b1857e0edc05a91ef06ee1e5a0c6c05b00d5057e00c801f039e45da0a5c2d1028a0b220a3c40d085a0d4209bc063078503fe0ff82cd119e0cd2074c0d5092902e60a48127020e02e4816815e813b0ef41d883a107661a3c176405f82620b6a02dc09d0093012406581490a7a04040ba83c70ae20b142c9805b015e105c07f405b878e0b1408c821f0ae214f402f816b09a60e5c16f82a300b608a494b89f68093032c987811d248e04840d791ed02d6052407682f1081a0f1c11782c502320124151821905ee20bc30082fb026e204409581a2809343a4065930f023a491c09081af23da05ac0a480ed05e210340ba826303ce08bc29e80490f9e068c09f821d09061b14095882107ea1d22065c0cb029214f40748263048215c407fc07f015e268412d85930f7903a60f380cb029214f407481ff00fe0e4c05780db1332096c20b80ed0f0103a606592470242063492381210206032c0a4853d01d203fc1c783a322c20b441e280f50092115410c814481ff491c0908103029214f407f83b70092104c71584550486051c16281450432113a0a3c2d105fa007c3fb922080930edc923812121d21f3c12684c51c5609747d3804881ff03d48f082db23d60d6207ac35105a20d7c06a8483164903a60a49247024203b4117853d22da0e9c93890df0382113c1b584bd0ad20f3421c80e904ce09a427482ce81d3134c12c8a5d08122172065c53d0292017c065857101d200bc85383dd058a0e72074c241049e0d2c16283b3043e07c496240cba61e0e4c987853d0292017c0f1409d8196027407a81490a7a040408e807f01d215c42c982d281eb05d40d0810103a215c48ea80f5155606bc1a5821b02220a9c00d80ff04e903d60e8857115ee04640b584bf09a60e5c283874d0ea640bc3728707006902760658031829200c404e80e983ca14f4212917500fe096c20b879a813b00c40f281490a7a10942c9807f0f5626642b4844e806306c40a3803107ce0e4c55582410ae2074410d833316d60444003809c806300c40a34093824e020c0494031829214f41248031074a03a4977814b23b6169c07a424983c609042b881d10436429c91681f1824e0b3a0f1c251059a06f632084448363051c57b853d0b2606c41c98001073906c60cc84d3214e11141cf87210e4e15a425f8221205e1d9c12c85230a7e177c2f086070c522424052849f0d01066612880010765051e0cc81f7047a06c40de81970166051c0e28137022207e40988f2f23762d7a0cccaf7032f07dc11e90a704bd032e06581430466490c8f9811d02ea06840d782f103a60e8c06d81f110f9050e8f981490466490c076826303ce11340948143031b0ccc1fc88cf0405050e03681030286478400c80db003e42641d18fdf207a1a840938fd9059e0b6c34b832b08a9050e1688351024e035400d82a701060f0c04993d3060a0e52065c0cb02ea06840a1811d01b60e8c08c822103a6006425f856905e2041c02186a1205e1b1c3728523032e066418792d6828701e4992899902320bc40d781a1054612fc0c640cb888e078c1ce823d0406492c129856903a60524065899924860a741448283056604fc47a40cb847a0884101814901da04a4199840d02860a9c06582ca83c7114c22c9243208e08341c783a7053a078c12482e30262051416d424985920bcc06d80192141078e17481eb077a09240f1445988a6113422784550287088487c86f30dce12fc4d5814306a111561ae82c9119e0bca229c149044a490c0768129089a113c11083c306a20bf4206801908a3049c35543c381aa0f0a227c3c50742233c176444d838a0ba446781ea888f01e49928069041a111c165844b828a0fe2223c07900d208344cc93250a7a0144223844b028a0b3a225c24301ef0cc407b812705d9111e0f182bb06ba0bcc22280d50106352439040f781ee1112140c01916b509661cb8447088908761738fff20f103ce05d80f2828b041c140404180320102000c1d10ae208740a2800104b105160e882410ae208740a244478e4e1a642824445872e4a82132c111054e099434b443ba54240748ff4437857a308c16c419da72e1ada04cc221054e02640ce4435a61e4c9403c81e9055226643d48c23066d0fde1d083bd07ee036495d443183ee43e4160442f8f620b2a100c2fd0f620d72046c9bb038a023411e400f801e08021a0c00f068110b6007847a8853003c49b4425801e24d2211c00f0aa110760078a8a8833003c4994417801e247220ac00f2151104600790c4881f003c2dd440d801e4e02205c00f2155101e0078f7e8807)) (q (ReplayFast.packedGroup 6 0x429c0554143800a00440ff831101de048e903825081df03bc156407d8022023429e807d0276164c0198647093612ac12740ab84ae09a412f80ab04e503760028011011a01fc076814706be019c24181310f1205843bd407d8022023429e839f0622164c05285690c8e12ac03e40ab8226006c06a8f3c810f429c12b404ba14e09a2000c001010e09041a580ab0a7a02b4077804b03ba15c4853821b02c64b14027805e809704541a58241091e478c025841f015614f485382db009e0b3a055c0050022023409182d10672123c8f1402f824e123c0554001810e09040028011011a14f4000834b01ba048c57483830ae200bc10f92c504ae04c40278372824701fc4cc822281bb123c0914001810e03bc06e81dd00020e0a06ec005002208c457b80dd0d5e1c3c2228199032d048e120834b076a4b6417640fd876a429c1d940dd9faa07c4900405f824e017a043c0fd000a00440ff808703ee02b68b188ea810f048c008800503fe0e1c059848f022a0b3409382a1011a14f4124859b01ba013c97787a70eea055c254813f12120d1c44983850c2202b4043893081fb03f4091c011031a0e4207ec01104b9039603f89990721001601c8011011a01fc002830d01ca01a2061c3b5075100161d180ef00720044046807f000a268406d80fd01b600441c886cf0599001601c8011011a01fc09180c321f61ab435786b11fb240c483891a7000a019c0348103041a3f2c1a590d104520af2091c0db018603f60af81dd0d9e0ba2077c41f0319030e008825d07210276247809c816b126c247837a80bb076c02e914080a3126c2f0892e806f45cc222401180a2030c06d80b5006e03bc8b0838f02461b3c00884cb22aa08cc036915701fa02b41ea83ff239a0a3c8c34011816a03bc8b0805100720e9c0618123091e107c8aa83cd071e132c13d823300da040c8f0801f0a7a167c0da81b302fa00440a1824300e21ab4358873d1fb241c421581f5063643420a1c35d0572435c1db86a5071a1cec1ef80468247030c02d80b501de45841c7915504f608cc03680510186036c00f82bd048601c4357903121ae010c1a981c9015a4732077c0510186036c0778123091e027400f82e905e61a5c1d186ef1fbd048e00f818d03ba0af400c812281df014406180b5046601b408191e1006e036c0a180ef091e027417482db06563fa416740ef81b603ba091c24300e21abc81883a3234d030e13181e7016a014400f808d0466455c1ed806d018607a413d916122aa0aa41c7824300e21abc81890d7066e03de10b80ad051e4732061c051003e0234061899b0551030e05a80510032023413181e70746074c7f480bf03f617e41958364816b014404680b50752036c061848f013a0bb2061c18d070502d612c80c3076a014401b801f01ee08bc923924302060fec8f082d906e6081c0de82bd04ae061410480b481ef014406d818d01df077400c845105b1030e12c83b5011a030c923805b0245030e0468051007203b406d801f031a07740c182bd044a0d04110882d0183460c15a85cf06e10276084802080eb3ed480c807480e70634111405180a203bc046930f041608bc921822305a2049c04e82c9083a090c9308fb300e5027613d823080a30274077808d00a207ac10580c1059208540a540c1811a082c08a848f0806098c0f3841f0a7a47c416881270b36055c3ba8347041e06f413383b5078a06c41138591095204fc061897d11e224ac275892c80a3023429e91f300a24c9406081e301ee090c46e40ef81de059c987822f1fce0234105848f028e03b420f853d076a0f1413d915509960b242cf81b5048605b4145827922ba20ac41b8315106905b6265915504f6473417385cf056212dc13082dd1071059e035930f00b6088a077c09d011a03bc07681eb04160d440a3848f079e044c1268265076a1aec16483c50db61cfc28a822d085644f415a934106360f0a077d1f3011a4c94077818702ce0ed41d0416781aa0f3c1da8265076103be29e8051018307a415483a91fb607ea04ec18d04c614f4111805123e60302046c20101de00b4115808d1342466c93a823502da059c0ae8bb9003e0524077809d0a7a05ec12d841700e21ab435c8fd9050611dc4e289ff1072242c18280d9026a003c1638d2e85070d6404a82da811b08ac10080ef003e00b40468abb01ca0a72046c0ef013a0e8c046831105122ce4166422b840200b40a480ef013a0d7c0ff824104562ee41a88a6d05a108ae077802d03d607fc1158abb045a04cc164422b805a07fc0f5821b06a20a9c09c82c9279a0b4209cc515045a10940f28138840345640774149829201aa0bdc515045642cc802818523420cec0bd407d8a7a01f20c3c3b5077904ee2b3832d006502760c38263013a0a0c09d80e5157504ee0c3828301de0524035809d040204ec17e4201a1f61ab47ec86b9012a08041f7832b11aa49c40464283830e090413180ef029201ac04e853d05062aec08d8bb905a208b40f5810f083a096c16488b3152e288c30091af04cd0a0e0a4806b05a20d440a78263083e14f404192c705920cac46a829b04ce49c40f283a7084a262a0c3c0ef013a061c00f8283053b48dc55d811b26062ee410684171f9e10c2141c09d01de061c00f814900d60a24141915905990a268ac83348507061c04a86270d4a) (ReplayFast.packedGroup 6 0x2362478e3708ae0b4202fc34b0706088c16c80db024e054c36f857b03aa489a029c021003a10440438053091e0ed41768127014d014e1a582d904ae049c7f286af0d621c3c8389349065e054a019c1cf25ca067a010c033004200741318e8280670084028877907b2411c00e805f027e04844cc8ae923b203840298193208602dc173874701ae023425581510c8e00cc33f891f080a248a039c1d5007b084c95a40218042007401e80a107760fbc1d0833f04c6104c57e906d06e20d74109807301da01fc1a881470efe2f140d581d50ef901ce1dd841320da0d741d0808704d24a3417b82fc807b00841ac801d04c600f4076807f028e025a01ec131010e037c1344021804200f406a8383091e0a7c1764021807a035400e8263018601fc033810300e6123c010407380e6088a061c03d010e0ed412b886105b100861e78020807b00f407680d5003a098c03f80c308260eec928906d08aa08ec1a587810f0e154c816906906c5030e01e80ed003a098c03f80d5012f017c09f877a807b00f400e80870766025c20983bb20da0ec417680b58422051204bd207075d00f601e8097010e174492883bb08260e3c1b6836b09620f4471581c321e9025e01e8087072e03541398483012d00f606a801d016a104c1dd906d010e030c17982bb024e041432b803d09360aba061c413077641b4109823b0186195c8a7928d0d661c1498d840a81870b3c2bd933a816b0354043805f016a09cc16d8fe5020a1ac4838834b02a502d606a8483240a025e7fa82ce80430d2c3078f18803b000400e8021073501f6000839a8043008400e807d01fe107c072407d804200741cf807d08260eec83682c1010e09440158207059901f600e8311010e048a00ec021003a01f4000831d080e007c047812120660bac1038292811f000418e8355119e0baa03ec00100f24c3c992899900d208340df829306aa0bac17b818101aa020c9e4401d80420074143812120664a749238121208e0f643bc838f00a204fc02f886500fa033c5c4918f130a12cc07982e5011e041c447888d0606222a047c2db05a20a04174407d816e4b4c06b808d020e036c168405187763d0a00ec02103ce023c03c8069253a4c9498788df0252007409f805f012e035403e93bf00a202d41b8836b032612cc02680ca816b163c9df8439087a10cc9d082950d1613b4340909b03760d5c2aa87dd096612da028c05f027e12ac52b80b500a2030a05ac2db05d2120c1538912812f0d741d081c505fa075c1ac407d812e204c03e83710b3a064c17f83e9102a02d404683030cf2205a03ec58f087210f414a8985016900769878079025201a446f929d264a104c1dd85d124a2007471587c905fe145c2588a5706e243540c9843f0192035403e93bf009a063c065c0bb221103261ae83a105fa0d3c17b860b0bc2290a03ec07d024e02d41a1828d08c2219c43480c30c9a192442c40c3869e08fc0f7868f055d02d64098823061e205203ec07d05d9023e0478415016a478407a40b586be0d6446782da812f12ac40e848309360dba047c021028e03b40f3841307761744836844f1c560bfc22a8aff15fa0dc41d381fd14ae435421f807d024e0bdc429881510960fd422e884c80fb0b5c305807c811b208440c83f5103500460088af6803b163c5d8871d13d6032409e83ed003a137a010c0210722008412e408781622bda020c3a30aee010203ec5e1110501ae2fa83c880430084035838300f24c9403482bd11be095c015820705b101ae01083b500f24c9403483b111be0ecc17682f7028100f68de8fe2804300841c18021078a0e8c06d848f007a0bb202ec6a10d4a1cf435c90710856025c18c90d0807b049c08491cb02aa000c1df86da8043011c002806b00ba036c1da82570732104416c8fe500421abc23a80b50e1e00f2035c05d03ce00141da83a300d60d4c039c8cf05b101ae1fd825503ba3ec416c405d8096001400f91e125fe040c3579031076a0e8c9238fdf03b9012e1da8372808f000401bc3b5062d00460ed914100ba023a002c3b504450006000806b00020044046800500960c341208047083e0ab401b81fa800b023400080050415011e0238001000a023410580730552030c056813303d101ce0468001000a082c023841f002214f4025801303d2086c0028001011a082c120853d0ae2074401b922d03f617e402783648097023400080c2808f0004008808d061900c66619311049900060008011011a14f40238073048201f4077804b01aa015401880cb010d01564d0919b046a45842658fb900aa014c12d81b910562094583826b106d032e2478241214e097c2b8841a80fb01fc07681471f92096c3c04073800a00440ff833501de035406e8251091e044c1e784450e421cf435c842b012e004412884450e4a41c418c8158808f01f4000804700e6032c07e805b010d02861d083b506a501ce00283c5076a01ca023c449000a004429e81ff07120e2c19a839f0ad2032c1288419072e111439087270e4a1cf43b3873b0a7e03741988047063e123c08983cf048a091c1f185e10bc610ac34a80a081bb016c1c840cb8a7a2bdc065804e81570ed41c8407d80020044046853d00fa050c12080dd01de012c06a80ab1342466c8b080cb1f72014c254808704b6123c41c40ab809600440188087079e))) (q (q (ReplayFast.packedGroup 6 0x140069237073e2b041e28023077a073c00c83af05da04d41d180be8077001401183bd002a003491b839f15820f041e24023800a00540068ac1078a046c0108383175a0ff483e83b100460eec12a8af505da0ecc08782f707320e9c4604023800a0054006811b20fa0ec491b839f075e0a5c176400d800a00841c180150742008c1e2801f00760ef417680950c4e1a9400683f7073d003603d91f1001a0ec201dc00500460f140108383002a19ec1cf803b075e027c17683b1012a08ec108819c8077008c00283c500420e0c0d682ec8047001400a802d010e4c9498783b305da0ec434783bc804300145d683fd002a43741e2817f21b20ebc1cf80210742021482382ed077a0e3c09a801905090086002801507fa2eb40bf83af21ba0f1400b80d9074640f409a82ec801f098c01c81d503ca22c48418ffd1651001600780050046008400f803b0a36494401e403b80460054002802104c608dc036811f00750086011800f000a00e400a81e702f2011408d923707220b3408783910c1e07dc0f28425004222c2022c015001e079c0bc8023000a007c1da8044809701ec8f84045872207741a9807b23e210da01dc3b503ba0af40e7857b0689008e0078005002a00ec01183b5013e0af400f808105b1008e1dd8ff121d2008a01dc0150cf6003c04f85d10776079c0bc806b0076183c022811b05fe10a4166810f1191011600a809f0cf60b04307840f0ba20cd408b82ff08520b344ee906b00c6232201dc67b0721008625f8ffd1151001600a802104c600b40078403029e05fc002402f84764e5a010c015004201ec8f8800f0ba20bfc0338fe71fde030486c83bb01e20b0c02c83b506820b6402282bc801f00ec029801f005e003c01ec3b503ba0e8c7ef86a10d4e40bc3728705006900ee007806f015500be017800f00de014c0558073002a046c83e801f03aa00f2017c04b001e01bc029801f015600e4212803b06a607141d1802e8077005c06c803b0d421b941da80cd03b9012e0078069009501ce2b3857f014901a6029806f001e005403e808d043e01cc28d81c7045241ec85a818500d2028c2ac815d21ca1524480408d87220b340d6833480fb014c037800f20fa02ac00f81d50af600f601e83b50579003e0378053007200547f8807d208e0e3c042800f03f20c4497580930571003e00a8053007201bc03e80851fe2003c04680938a360f643bc904703ca10941d3859d0796439486a859914ae06dc06280a506fa05dc1b3408d80a601bc00a807d0072021408f823700d9003e823838f0072003c0fb842503e5021607d93f880fb00547f8811f00de014c01c8085015e030403e81f905b60c441ac81cf054e042c06c889d10122b5c4b9407d810a014c01c806f015e01f401c8425011a0bf40e283a3011f04d40f9408d803e005c06c8b3900760ba435086e501990216037805300e7007c03982b905b60c44040c2f721fd01ce03e80810af601ca040c29716720d72039c01f00e60bca03ec2cd16720cd2037c015246e44ec11780c100f6019c11290d900a600e415b83b901c603c40ec835b02e23e643fa80598c16183c1bd405380a60d7c002801521b2047c0368021041a15ec168813500b20794212922d047208ec164806f24e2110c133406f8a360f2c02b88e711e9016683e82970591014e00a90dd005a2b04043919d261e0b84081838f076a0dcc12b82d900b20d4a00ec2130039008601681fe803b08ec01040158002005400e83f2805f15ec25f8bbb0eae4e2a010c2710dfa1c047dd90311f56249a00ec01d002a00949ff83a8803b005400e802107763d0c01092510776104c83682d5002a0cdc01780d9007203b415483a90f52180417b821902160202017c3bb082641b416a820b07520aa404381fb005610d43d48979061900860178015248608344cc8779097a0484010803906ca01fc073924720661ab40f48085055100be0108015066e2d841b24021804a00541058365010e07ec01583e1072e499c39486b500dd007600083f2802b0054010805300020bac18b807d06390056029801d002a00041f280b2804300548f9802100a600041758317082200bc1cd407d81b60272010c01523e6007402980010242490c03e9303041a0bac149825b0696008200ec053011e014c000808d002a47cc00e810300a601f400083e506aa0bac06a812701060d2c0a986d90d724f4c16281be803b014c000801d002a261c8cd8053000201f41aa82eb037e035400d834b054e024a046c355062e1eb4175405d891e0f3c089805c80a7009400a4021847602e200ec111141900560108001011a025c010801d04c600041b18a35002a0484175902d00a60c84209849f244a1104339906908da0edc810401580020084203801d06aa0054175409780020084203803700020084203801d043e0d2c13180970b2a0c4c19687df13c6018c466810705d5025e00e834b000200842f483e5080e098c1758127020e014c1908413093e00541aa8121111e05cc2208d2b0c2618648c883d326c216dc8428292802b00040298321020e049c1a580d501064abc0a9831d0db21b5c35c865d1f764f4c1498fe3037e005413b408d806e101a02fc363205a1c72029c12701a100ce00f803280430074131802100a601fc0348411041a017c04686d71f760ed41e291e505d9) (ReplayFast.packedGroup 6 0x1c435686c727760fe2005c00722ae00041138185047a001c8f991570466261c081822702fa0024000800b040600041fc8019003e049c03a8bf90dc60bd40b4827f1fc24cca005c00723e6455c11989870206089c0be800900020fe410181270b3601d400f80190eea1b8c5fc830706164cfc25e81d30335001e0178001000e002c1fc82cb016a0c22005c02f003a000401683f90596080c0e090fa800f0ed400e802f0482001c001841f00020e741fc822d26062aec08d8013061208f41a58127043602e49628d2b0ace23fc0c4824a800f00bc0068037000e00c44d0802100fd001e0068037000d00260008308800f0004184821b003a090408a834b00460a9c00386bf0d6e1c1437586f70e363eec7da92c3043a09bc34b832706463f4c900802703be159c0e586090532002409783f105f212f438889cf04fa1a52003c2a70696045410d801d04820004003800b0dc61ba43738fbb1f6a1c643808fd32402009c0ef832706460874014812f0c120a6417c871106021a52003c01b054e086c34b86f50dee1c6435983271fa6001c213809a8017006c153834b022a086c00e82410016159c96192c50dfe1bf4093812f025a1c547dd870d064e0c8c7e982a50c120a6417c800900521c440ca81cd0d29002e00e821b032200e4005800707e23f4c25e86ad139e3f64019403980360a9c1a581150436007404d803900123f4c3568715084e0c9a01cc2a7221a0fc2006c001001900de00083b5073a00b40008037003e080a01bc003006e00e40bd8030807300dc017802d0002064410d8333054e04e201bc01d005e3f4c3568fd9000210bc00083f8806700041658697047900c6000823c805f00041c9402b8002080a011c00106650076001801c80430004001832922c2458c46a838f04a610ec165401d80020ca200ac16f002205bc00e81af022e05d41e78015046645648f981a5023a03b424780d500ba0e8c95c91150392074c35c81a10e6e132c563831f01f225f42778878803b05d40d4801502de48dc0d2848f022a00448ea83c70466455c4c3801d034203dc8aa401da46e06948f9811d01b60bc48ea83a31fd2074c0b586dd008604ac35081a31fb20cac36582a2802b05bc0ba801d002206bc01081a501aa04040d48015034226840bd807f082e0152010c2f1005a047408081af012a189c3528944803b0bc40b7801102de00740d28101004202b40d0821b03a206a42b8834b02de123c13a86fd0e021c0c38f873920e2283c9a981a3009e05ac26983970d360dd2010c1a5020201fc08e8bb91c6e3f240d086d905463f64365401d80220bc4016811d023604040d48bb92606068420b825b0546043c0e7889b05ee07844c288b2802b123c0184011876a0462007c2f715ea202a006c3b50739000e0008015001a146c00192510002003a001c0030002003c0008361003a0e4c008823d0406073c00c83f9026a2ce405f93fb066500760008203001a089402590331e4a0c2408182f525fe1ab4363932d07f1000e0008521001a0044010801d04c6146c928823d005a0e04043830904a60fe401591b9238e1ab40058003007d0086000800d003a0004131802d06121484043825306c204c47f186b30e0a1ab4372902f002200d411e401da64a0e4a008c00d24ae000483e8011005a027c08d820306c20ccc59c83f88023003483d823924ae00041c98a13061202c4129857b00c10036008800d00020b2c11e8001001e00041f383dd0a42437486c817f04060e4c039801c80230034000800f000208f4165852100220e4c5e28501004601fa008c001047a0b2c18485210022080c1fc88cf03ae0ccc0288360802300041f380790022266412983f90d1e0cca006c3b50042000416583810cf643741c9800d0405008e04382528043000418482cb0432112a006c213001900760e78344802f087c0b24015804a0e72007c3b5070100362bd8400800b044445d40018002001401081bf001e0c7400e839b002e0d54006801502364c0c1e0829280430014000800d001e005c1aa8bb9003b0014000801706aa48dc00a401780020014007831d001a005404580d922b20e6c00b81bf00660a9c10d81390525005e0028001002a0034007831d22b20e6c045801f22c205ec1c7829305d6435c108802f0d3d003e006801523e600b2006c0050002101c0028001006e003400f8039000200142f4800f002a047c86c8b1f0942401c0b9839b06aa0f341e8801701b2007413b8399207a435c09286a10d3e1ae43728fbb0e3e25bc931837905260f7c26880af08da06fc0c58099097a46b200ec015023e01b4106800f200e0f5c0028001163e0d5486c839b001a17a41f2815b0af60224149400d800a0054000800d006d003e0078005008d003e007800500020c8400e82770732110c175401d8002001400a832121b2003c01c801d06aa411c06382eb071e06fc212808e803b003c06c8005002a000486c839b0276003c00f80390b260e8c0ea80a5003a010414980af037d003e0008015000a003c006831d06420c5c13b8ac106aa1fe4175400f863a01dc1bf400da1ba0c72002c025000a0054010800d15820f14011803b076200f41d1838305da043c2e8851b246e0e7c56083c5077a073c08d806d041a2eb41fe81e5001e19bc451860707560e9c251842124820da487b403d802a)) (q (ReplayFast.packedGroup 5 0x239401840198052002400380250026009c00c8121206600fa00cc009000e004c0058038800700940098023097e00540e9801908e21c143758003005a48dc01a800c8033005401180190012001c01286a721b200ec0068237215e0f2c00e40058c8e00940048007003e00cc00a802b001a02940ea8091005e00142528771005a00c400a810b05ee438c3648021a0624ae4010400580560024003802900820484002403b8012001c005916700d900ae00480071fce08bc03d9243000a00a2000c0010055006e00480070066007c00d817f0055000600d841f0001006e01d8013000e006c91f803c8037001c00d81490083002c8f4401b8076004c14880230016006c08f8121006200a4016820522ea00ba01fc03103ae00ba01ec05b005100e600d90d9005200b406982a7032204a429080ed00721e0a01dc259076a016c0034039801600b401480210046004c07680e9044204da00ac00b00350016016803101060014005801b01a6009c09f91f702561b247da86bb0dae22ac9c1834b06320c0c18a800d248e08bc483881111fa40040c280bb015203ac17790788003000400a40378002108a019c001078d00c600082f0805f0004151402d800206ba015c001035100a600081a4804f00040d1402380020682010c00102e9007e00091d4803b00040b5401b80020472009c00102310046000810c801b0004080400b80020bc4000800b005a069400881a3001a0684004816f02ea040402d81a9004a04640098af702d5004e095839727322d24032874080230004006800902de05d4005802d034a004415193c300b606a2008c001020e04040d0821b069607b417b8011035e035400d82a701061c5c1914011800204849218237004a06a412d8417116a4034459400d800200240b78ae9000200240b7800b005a06940d7817501aa04041a580490352009408c821f0af60044151800d05e10046048822910660aac4f1400d8002002c080800902de05d401681a5009206a401281190af6087c0d7811101aa0d2c1e391d503da0bdc043816b1722068c57f925100be2bf43008371145e276442481a700ae01341368bb08013000420f8008801700048f9811900f2002c0d7800113320032005c001261e06848f981190442002c1538111264a0bc40a682a2801b0ed40b7400b8002069486e800102de00260088001004a0052003c00102dd000e1108ede8003001c00180010701000e001800106520634003c007001201ec7f780070012456400583b50012001c1d0804b07624f34176400b876a0024003867b22b20ef2004c00d000e00048f989870206002c01580090596007c00e80010486) (q (ReplayFast.packedGroup 3 0x340188af505ee004481580bd002e003a008c003003600a400a802d01a6002c000802500260024003871d01da004486a860b10a90036001801b00020eec0048007082641b4017802900622bd417b8019001a017c3e940198016000401280130012001c7f380390045005e031882e800b000c0008009000e007c0198afc800700040048007000600ac01190d90031000e0128003000a00b400a800d03aa004c008834d002e00843804005802a00340ea8057002600442bb800514ae00dc4da40058012001c921800b03ca06ac3bc4003804a004c0138009000e0054002802303a612fc0018029044200640208121005a) (ReplayFast.packedGroup 1 0x18001077600240038f430006006c0148015005a034c005800107760024003841320da00bc0128013000a17441b882190222)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30505 : (runProg 6 (evenMask 217) (s30505,get4 s30505 0) p30505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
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
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h30 h38 h52 h70 h71 h77 h94 h98 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u70 (R u65 Z68 65) 70) 98)
  have u6 := (R u70 Z247 70)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s30505 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4899 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1077,Z5547,Z1077,Z1077⟩,⟨Z2235,(R Z6770 u77 77),Z2235,Z2235⟩,⟨(R u121 Z3149 121),(R (R Z7372 u77 77) u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z406,Z5052,Z406,Z406⟩,⟨Z1238,Z5849,Z1238,Z1238⟩,⟨Z2441,Z6875,Z2441,Z2441⟩,⟨Z3311,Z7480,Z3311,Z3311⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z5214,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R Z1499 u77 77),Z6224,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u52 Z2666 52),(R Z7140 u71 71),(R u52 Z2666 52),(R u52 Z2666 52)⟩,⟨Z3547,Z7621,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z836 1),Z5366,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1801,(R Z6466 u108 108),Z1801,Z1801⟩,⟨Z2875,Z7259,Z2875,Z2875⟩,⟨(R Z4737 u8 8),(R Z7816 u104 104),(R Z4737 u8 8),(R Z4737 u8 8)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4934,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u30 Z1113 30),Z5628,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2341,Z6791,Z2341,Z2341⟩,⟨(R Z3207 u94 94),(R Z7396 u77 77),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z489,Z5077,Z489,Z489⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5972,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2465,(R (R Z7053 u71 71) u77 77),Z2465,Z2465⟩,⟨Z3352,Z7507,Z3352,Z3352⟩⟩,⟨⟨(R u70 Z715 70),Z5264,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u30 Z1519 30),Z6296,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2753,(R Z7161 u71 71),Z2753,Z2753⟩,⟨Z3644,(R Z7664 u104 104),Z3644,Z3644⟩⟩,⟨⟨Z910,Z5394,Z910,Z910⟩,⟨(R u52 Z1837 52),(R (R Z6603 u104 104) u108 108),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u121 Z2933 121),Z7280,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨(R Z4788 u8 8),Z7847,(R Z4788 u8 8),(R Z4788 u8 8)⟩⟩⟩,⟨⟨⟨Z165,Z4984,Z165,Z165⟩,⟨Z1158,Z5703,Z1158,Z1158⟩,⟨(R Z2377 u102 102),Z6812,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3260,Z7420,Z3260,Z3260⟩⟩,⟨⟨(R u91 Z548 91),Z5128,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1382 91),(R (R Z6106 u71 71) u77 77),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u98 Z2573 98),(R Z7076 u71 71),(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3433,(R Z7546 u108 108),Z3433,Z3433⟩⟩,⟨⟨(R Z773 u77 77),Z5317,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u91 Z1596 91),Z6344,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2829 u39 39) u53 53),Z7188,(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩,⟨Z3752,Z7686,Z3752,Z3752⟩⟩,⟨⟨(R u91 Z971 91),Z5419,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u121 Z2096 121),Z6668,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2975 121),(R Z7306 u77 77),(R u121 Z2975 121),(R u121 Z2975 121)⟩,(R Z4824 u8 8)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5021,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1200 u71 71),Z5779,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2418,Z6853,Z2418,Z2418⟩,⟨Z3278,Z7460,Z3278,Z3278⟩⟩,⟨⟨Z593,Z5179,Z593,Z593⟩,⟨(R u91 Z1421 91),(R Z6158 u71 71),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u52 Z2648 52),(R (R Z7099 u71 71) u104 104),(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3475,(R Z7597 u104 104),Z3475,Z3475⟩⟩,⟨⟨Z807,Z5342,Z807,Z807⟩,⟨(R Z1655 u94 94),Z6398,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2856,Z7213,Z2856,Z2856⟩,⟨Z3820,Z7786,Z3820,Z3820⟩⟩,⟨⟨Z1036,Z5457,Z1036,Z1036⟩,⟨Z2175,Z6749,Z2175,Z2175⟩,⟨(R u52 Z3069 52),(R Z7334 u77 77),(R u52 Z3069 52),(R u52 Z3069 52)⟩,(R Z4857 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4908,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1093 u69 69),Z5581,(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨Z2242,(R Z6774 u77 77),Z2242,Z2242⟩,⟨(R u30 Z3168 30),(R (R Z7377 u77 77) u108 108),(R u30 Z3168 30),(R u30 Z3168 30)⟩⟩,⟨⟨(R Z455 u77 77),Z5059,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1243,Z5854,Z1243,Z1243⟩,⟨Z2445,Z6882,Z2445,Z2445⟩,⟨Z3315,Z7489,Z3315,Z3315⟩⟩,⟨⟨Z675,Z5221,Z675,Z675⟩,⟨(R u30 Z1504 30),(R Z6242 u77 77),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u52 Z2671 52),(R (R Z7146 u71 71) u104 104),(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3564,Z7630,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z868 65),Z5375,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R Z1814 u97 97),Z6476,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2879,Z7264,Z2879,Z2879⟩,⟨(R Z4744 u8 8),(R Z7821 u108 108),(R Z4744 u8 8),(R Z4744 u8 8)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4948,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u70 Z1127 70),Z5644,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2348,Z6797,Z2348,Z2348⟩,⟨Z3211,(R Z7403 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z497,Z5082,Z497,Z497⟩,⟨Z1331,Z5982,Z1331,Z1331⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z7059 u71 71) u77 77),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3359,(R Z7531 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z727,Z5273,Z727,Z727⟩,⟨(R u27 Z1554 27),Z6316,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2786,(R Z7171 u71 71),Z2786,Z2786⟩,⟨Z3651,(R Z7668 u108 108),Z3651,Z3651⟩⟩,⟨⟨Z920,Z5402,Z920,Z920⟩,⟨(R u101 Z1895 101),(R Z6610 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2938 121),Z7290,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4794 u8 8)⟩⟩,⟨⟨⟨Z174,Z4991,Z174,Z174⟩,⟨Z1169,Z5734,Z1169,Z1169⟩,⟨Z2382,Z6820,Z2382,Z2382⟩,⟨Z3265,(R Z7427 u108 108),Z3265,Z3265⟩⟩,⟨⟨(R u91 Z557 91),Z5136,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1387 91),(R Z6116 u71 71),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2585,(R Z7081 u71 71),Z2585,Z2585⟩,⟨Z3445,Z7554,Z3445,Z3445⟩⟩,⟨⟨Z777,Z5323,Z777,Z777⟩,⟨(R u30 Z1617 30),Z6366,(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨Z2838,(R Z7195 u108 108),Z2838,Z2838⟩,⟨Z3757,(R Z7771 u104 104),Z3757,Z3757⟩⟩,⟨⟨Z989,Z5427,Z989,Z989⟩,⟨(R u121 Z2109 121),(R (R Z6732 u71 71) u77 77),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2979 121),(R (R Z7312 u77 77) u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4832 u8 8)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z296 u66 66) u69 69) 70) u102 102),Z5028,(R (R u70 (R (R Z296 u66 66) u69 69) 70) u102 102),(R (R u70 (R (R Z296 u66 66) u69 69) 70) u102 102)⟩,⟨Z1210,Z5793,Z1210,Z1210⟩,⟨Z2429,(R Z6858 u104 104),Z2429,Z2429⟩,⟨Z3282,(R Z7465 u104 104),Z3282,Z3282⟩⟩,⟨⟨Z608,Z5187,Z608,Z608⟩,⟨(R u91 Z1425 91),(R Z6164 u71 71),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u52 Z2653 52),(R Z7104 u71 71),(R u52 Z2653 52),(R u52 Z2653 52)⟩,⟨Z3493,Z7603,Z3493,Z3493⟩⟩,⟨⟨Z815,Z5348,Z815,Z815⟩,⟨(R u98 Z1752 98),(R Z6419 u104 104),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u52 Z2860 52),Z7221,(R u52 Z2860 52),(R u52 Z2860 52)⟩,⟨Z3825,(R (R Z7798 u104 104) u108 108),Z3825,Z3825⟩⟩,⟨⟨(R Z1040 u116 116),Z5468,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z2217 u108 108),Z6755,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z3100 u116 116),(R Z7338 u77 77),(R Z3100 u116 116),(R Z3100 u116 116)⟩,(R Z4865 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4922,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u30 Z1097 30),Z5596,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z2249,Z6779,Z2249,Z2249⟩,⟨Z3186,(R Z7383 u77 77),Z3186,Z3186⟩⟩,⟨⟨Z475,Z5064,Z475,Z475⟩,⟨Z1247,Z5869,Z1247,Z1247⟩,⟨Z2449,(R Z7041 u71 71),Z2449,Z2449⟩,⟨Z3320,Z7495,Z3320,Z3320⟩⟩,⟨⟨(R u30 Z683 30),Z5237,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u30 Z1509 30),(R (R Z6266 u77 77) u108 108),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u101 Z2732 101),(R (R Z7151 u71 71) u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3593,Z7654,Z3593,Z3593⟩⟩,⟨⟨Z883,Z5380,Z883,Z883⟩,⟨Z1823,Z6490,Z1823,Z1823⟩,⟨Z2900,(R Z7269 u104 104),Z2900,Z2900⟩,⟨(R Z4770 u8 8),(R Z7830 u108 108),(R Z4770 u8 8),(R Z4770 u8 8)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4955,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1134,Z5665,Z1134,Z1134⟩,⟨Z2361,Z6801,Z2361,Z2361⟩,⟨Z3239,Z7408,Z3239,Z3239⟩⟩,⟨⟨(R Z507 u66 66),Z5086,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R Z1356 u94 94),(R Z6000 u104 104),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u121 Z2519 121),(R (R Z7065 u71 71) u77 77),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3386,Z7536,Z3386,Z3386⟩⟩,⟨⟨Z733,Z5296,Z733,Z733⟩,⟨(R u27 Z1570 27),(R Z6324 u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2797,(R Z7176 u77 77),Z2797,Z2797⟩,⟨Z3692,Z7673,Z3692,Z3692⟩⟩,⟨⟨(R Z930 u66 66),Z5408,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u38 (R u37 Z1907 37) 38),(R Z6622 u104 104),(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨(R u121 Z2942 121),(R Z7295 u77 77),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4802 u8 8)⟩⟩,⟨⟨⟨Z184,Z4997,Z184,Z184⟩,⟨Z1183,Z5747,Z1183,Z1183⟩,⟨Z2401,Z6824,Z2401,Z2401⟩,⟨Z3270,Z7432,Z3270,Z3270⟩⟩,⟨⟨Z574,Z5150,Z574,Z574⟩,⟨(R u91 Z1391 91),(R Z6124 u71 71),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2594,(R (R Z7087 u71 71) u104 104),Z2594,Z2594⟩,⟨Z3451,Z7569,Z3451,Z3451⟩⟩,⟨⟨Z789,Z5330,Z789,Z789⟩,⟨Z1626,(R Z6374 u108 108),Z1626,Z1626⟩,⟨Z2842,Z7200,Z2842,Z2842⟩,⟨Z3799,(R Z7776 u108 108),Z3799,Z3799⟩⟩,⟨⟨(R u52 Z1002 52),Z5436,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u98 Z2148 98),(R Z6736 u71 71),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7318 u77 77),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,(R Z4837 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z5034,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R Z1224 u8 8),Z5819,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2433,(R Z6863 u108 108),Z2433,Z2433⟩,⟨Z3291,(R Z7469 u108 108),Z3291,Z3291⟩⟩,⟨⟨(R Z615 u108 108),Z5201,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1429 91),Z6176,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u52 Z2657 52),(R Z7112 u71 71),(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3519,(R Z7609 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z819,Z5356,Z819,Z819⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),Z6440,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102)⟩,⟨(R u52 Z2866 52),(R Z7231 u108 108),(R u52 Z2866 52),(R u52 Z2866 52)⟩,⟨Z3866,(R Z7803 u104 104),Z3866,Z3866⟩⟩,⟨⟨Z1044,Z5490,Z1044,Z1044⟩,⟨Z2222,Z6759,Z2222,Z2222⟩,⟨(R u57 Z3106 57),(R (R Z7362 u77 77) u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩,(R Z4885 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4928,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u30 Z1104 30),Z5607,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u101 Z2313 101),(R Z6786 u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3196,(R Z7389 u77 77),Z3196,Z3196⟩⟩,⟨⟨Z483,Z5071,Z483,Z483⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5962,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2453,(R Z7047 u71 71),Z2453,Z2453⟩,⟨Z3326,Z7503,Z3326,Z3326⟩⟩,⟨⟨(R Z693 u6 6),Z5245,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u30 Z1513 30),(R Z6282 u77 77),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u101 Z2740 101),(R (R Z7156 u71 71) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3602,Z7659,Z3602,Z3602⟩⟩,⟨⟨Z906,Z5387,Z906,Z906⟩,⟨Z1827,(R Z6574 u108 108),Z1827,Z1827⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z7275 u108 108),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩,⟨(R Z4780 u8 8),Z7836,(R Z4780 u8 8),(R Z4780 u8 8)⟩⟩⟩,⟨⟨⟨Z141,Z4972,Z141,Z141⟩,⟨Z1148,Z5693,Z1148,Z1148⟩,⟨Z2368,Z6806,Z2368,Z2368⟩,⟨Z3251,(R Z7415 u104 104),Z3251,Z3251⟩⟩,⟨⟨(R u27 Z518 27),Z5120,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1378 91),Z6008,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2532 121),(R Z7070 u71 71),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3413,(R Z7541 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z749,Z5313,Z749,Z749⟩,⟨(R u91 Z1586 91),Z6340,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2804 u102 102),(R Z7182 u77 77),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3727,Z7679,Z3727,Z3727⟩⟩,⟨⟨(R Z935 u66 66),Z5414,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u101 Z1996 101),(R Z6634 u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2949 57),(R Z7301 u77 77),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z4815 u8 8)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5009,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1196,Z5751,Z1196,Z1196⟩,⟨Z2411,(R Z6848 u104 104),Z2411,Z2411⟩,⟨Z3274,Z7455,Z3274,Z3274⟩⟩,⟨⟨Z580,Z5172,Z580,Z580⟩,⟨(R u27 Z1397 27),(R (R Z6144 u71 71) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2641 u116 116),(R Z7092 u71 71),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3470,Z7573,Z3470,Z3470⟩⟩,⟨⟨(R Z803 u8 8),Z5337,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1651,Z6380,Z1651,Z1651⟩,⟨Z2852,(R Z7208 u108 108),Z2852,Z2852⟩,⟨Z3813,(R Z7781 u108 108),Z3813,Z3813⟩⟩,⟨⟨Z1021,Z5443,Z1021,Z1021⟩,⟨(R u98 Z2161 98),(R Z6742 u71 71),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7326 u77 77),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,(R Z4845 u8 8)⟩⟩,⟨⟨⟨(R u70 Z391 70),Z5042,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1233,Z5839,Z1233,Z1233⟩,⟨Z2437,Z6869,Z2437,Z2437⟩,⟨Z3303,Z7474,Z3303,Z3303⟩⟩,⟨⟨(R Z639 u5 5),Z5208,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1473,(R Z6202 u104 104),Z1473,Z1473⟩,⟨(R u52 Z2661 52),(R Z7117 u71 71),(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3525,(R Z7615 u108 108),Z3525,Z3525⟩⟩,⟨⟨Z825,Z5360,Z825,Z825⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6461 u104 104),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u52 Z2871 52),Z7236,(R u52 Z2871 52),(R u52 Z2871 52)⟩,⟨Z3890,(R Z7809 u104 104),Z3890,Z3890⟩⟩,⟨⟨(R (R Z1067 u5 5) u53 53),Z5503,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z2229,(R Z6764 u77 77),Z2229,Z2229⟩,⟨(R u121 Z3138 121),(R Z7367 u77 77),(R u121 Z3138 121),(R u121 Z3138 121)⟩,(R Z4890 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4900 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1089 u69 69),Z5572,(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨Z2236,(R (R Z6771 u77 77) u104 104),Z2236,Z2236⟩,⟨(R u121 Z3150 121),(R (R Z7374 u77 77) u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u1 Z411 1),Z5054,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1239,Z5850,Z1239,Z1239⟩,⟨Z2442,Z6876,Z2442,Z2442⟩,⟨Z3312,Z7482,Z3312,Z3312⟩⟩,⟨⟨Z671,Z5215,Z671,Z671⟩,⟨(R u30 Z1501 30),Z6228,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u52 Z2667 52),(R Z7142 u71 71),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3548,Z7622,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z859 65),Z5369,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1811,Z6470,Z1811,Z1811⟩,⟨(R u52 Z2876 52),Z7260,(R u52 Z2876 52),(R u52 Z2876 52)⟩,⟨(R Z4738 u8 8),(R Z7817 u104 104),(R Z4738 u8 8),(R Z4738 u8 8)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4935,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1122,Z5634,Z1122,Z1122⟩,⟨Z2342,Z6792,Z2342,Z2342⟩,⟨(R Z3208 u94 94),Z7398,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z491,Z5078,Z491,Z491⟩,⟨Z1307,Z5974,Z1307,Z1307⟩,⟨Z2471,(R (R Z7054 u71 71) u77 77),Z2471,Z2471⟩,⟨Z3353,Z7509,Z3353,Z3353⟩⟩,⟨⟨(R (R Z720 u77 77) u94 94),Z5265,(R (R Z720 u77 77) u94 94),(R (R Z720 u77 77) u94 94)⟩,⟨(R u30 Z1521 30),Z6298,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R Z2775 u53 53),(R Z7164 u71 71),(R Z2775 u53 53),(R Z2775 u53 53)⟩,⟨Z3645,(R Z7665 u104 104),Z3645,Z3645⟩⟩,⟨⟨Z913,Z5399,Z913,Z913⟩,⟨(R u52 Z1838 52),(R (R Z6604 u104 104) u108 108),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u121 Z2934 121),Z7281,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4789 u8 8)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4986,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1164,Z5705,Z1164,Z1164⟩,⟨(R Z2379 u102 102),Z6813,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3262,Z7421,Z3262,Z3262⟩⟩,⟨⟨(R u91 Z550 91),Z5131,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1383 91),(R Z6110 u71 71),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2574,(R Z7077 u71 71),Z2574,Z2574⟩,⟨Z3437,(R Z7549 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z5320,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R u91 Z1597 91),Z6350,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2831 u39 39),Z7189,(R Z2831 u39 39),(R Z2831 u39 39)⟩,⟨Z3753,Z7687,Z3753,Z3753⟩⟩,⟨⟨(R u91 Z973 91),Z5420,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u121 Z2100 121),Z6678,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2976 121),(R Z7307 u77 77),(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R Z4826 u8 8)⟩⟩,⟨⟨⟨(R u70 Z287 70),Z5022,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1201,Z5780,Z1201,Z1201⟩,⟨Z2420,Z6854,Z2420,Z2420⟩,⟨Z3279,(R (R Z7461 u104 104) u108 108),Z3279,Z3279⟩⟩,⟨⟨Z596,Z5180,Z596,Z596⟩,⟨(R u91 Z1422 91),(R Z6159 u71 71),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u52 Z2649 52),(R (R Z7100 u71 71) u108 108),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3488,(R Z7598 u108 108),Z3488,Z3488⟩⟩,⟨⟨Z811,Z5345,Z811,Z811⟩,⟨(R Z1656 u94 94),Z6402,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2857,Z7214,Z2857,Z2857⟩,⟨Z3821,Z7788,Z3821,Z3821⟩⟩,⟨⟨(R Z1037 u116 116),Z5460,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z2179,Z6750,Z2179,Z2179⟩,⟨(R u52 Z3072 52),(R (R Z7335 u77 77) u104 104),(R u52 Z3072 52),(R u52 Z3072 52)⟩,(R Z4861 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4909,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1094 u69 69),Z5591,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z2243,(R Z6776 u77 77),Z2243,Z2243⟩,⟨(R u30 Z3173 30),(R (R Z7378 u77 77) u108 108),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z459,Z5060,Z459,Z459⟩,⟨Z1244,Z5857,Z1244,Z1244⟩,⟨Z2446,(R (R Z7037 u71 71) u77 77),Z2446,Z2446⟩,⟨Z3316,Z7492,Z3316,Z3316⟩⟩,⟨⟨(R u30 Z677 30),Z5228,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u30 Z1505 30),(R Z6246 u77 77),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u52 Z2672 52),(R (R Z7147 u71 71) u104 104),(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3572,Z7631,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z872 65),Z5377,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1815 u97 97),Z6482,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2887,(R (R Z7265 u104 104) u108 108),Z2887,Z2887⟩,⟨(R Z4747 u8 8),(R Z7822 u108 108),(R Z4747 u8 8),(R Z4747 u8 8)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4952,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1128,Z5648,Z1128,Z1128⟩,⟨(R Z2352 u45 45),(R Z6798 u104 104),(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨Z3219,(R Z7404 u108 108),Z3219,Z3219⟩⟩,⟨⟨Z498,Z5083,Z498,Z498⟩,⟨Z1347,Z5984,Z1347,Z1347⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R (R Z7060 u71 71) u77 77) u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3382,(R Z7532 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z728,Z5293,Z728,Z728⟩,⟨(R u27 Z1558 27),(R Z6318 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2790,(R Z7173 u77 77),Z2790,Z2790⟩,⟨Z3689,(R Z7670 u108 108),Z3689,Z3689⟩⟩,⟨⟨Z922,Z5403,Z922,Z922⟩,⟨(R u101 Z1896 101),(R Z6612 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2939 121),Z7291,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4795 u8 8)⟩⟩,⟨⟨⟨Z175,Z4993,Z175,Z175⟩,⟨Z1170,Z5735,Z1170,Z1170⟩,⟨Z2388,(R Z6821 u104 104),Z2388,Z2388⟩,⟨Z3266,Z7428,Z3266,Z3266⟩⟩,⟨⟨(R u91 Z558 91),Z5141,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1388 91),(R Z6118 u71 71),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u98 Z2586 98),(R Z7082 u71 71),(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3446,Z7555,Z3446,Z3446⟩⟩,⟨⟨Z778,Z5325,Z778,Z778⟩,⟨(R u30 Z1620 30),Z6368,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2839,Z7196,Z2839,Z2839⟩,⟨Z3763,(R Z7773 u104 104),Z3763,Z3763⟩⟩,⟨⟨Z990,Z5431,Z990,Z990⟩,⟨(R Z2112 u97 97),(R Z6733 u71 71),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2980 121),(R (R Z7313 u77 77) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R Z4834 u8 8)⟩⟩,⟨⟨⟨(R (R u70 (R Z297 u69 69) 70) u102 102),Z5029,(R (R u70 (R Z297 u69 69) 70) u102 102),(R (R u70 (R Z297 u69 69) 70) u102 102)⟩,⟨Z1212,Z5798,Z1212,Z1212⟩,⟨Z2430,(R Z6860 u104 104),Z2430,Z2430⟩,⟨Z3283,(R Z7466 u104 104),Z3283,Z3283⟩⟩,⟨⟨Z612,Z5188,Z612,Z612⟩,⟨(R u91 Z1426 91),(R Z6166 u71 71),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u52 Z2654 52),(R Z7109 u71 71),(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3495,(R (R Z7605 u104 104) u108 108),Z3495,Z3495⟩⟩,⟨⟨Z816,Z5349,Z816,Z816⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),Z6426,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102)⟩,⟨Z2863,Z7224,Z2863,Z2863⟩,⟨Z3854,(R (R Z7800 u104 104) u108 108),Z3854,Z3854⟩⟩,⟨⟨(R Z1041 u116 116),Z5469,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z2219 u108 108),(R Z6756 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z7340 u77 77),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩,(R Z4872 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4924,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1099,Z5598,Z1099,Z1099⟩,⟨(R u101 Z2304 101),Z6780,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3187,(R Z7385 u77 77),Z3187,Z3187⟩⟩,⟨⟨Z480,Z5066,Z480,Z480⟩,⟨Z1249,Z5870,Z1249,Z1249⟩,⟨Z2450,(R Z7044 u71 71),Z2450,Z2450⟩,⟨Z3321,Z7496,Z3321,Z3321⟩⟩,⟨⟨Z684,Z5240,Z684,Z684⟩,⟨(R u30 Z1510 30),(R Z6270 u77 77),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u101 Z2734 101),(R (R Z7152 u71 71) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3598,Z7655,Z3598,Z3598⟩⟩,⟨⟨Z898,Z5382,Z898,Z898⟩,⟨(R u52 Z1824 52),Z6492,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7270 u104 104),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩,⟨(R Z4771 u8 8),(R Z7831 u108 108),(R Z4771 u8 8),(R Z4771 u8 8)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4962,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u70 Z1137 70),Z5668,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2362,Z6803,Z2362,Z2362⟩,⟨Z3245,Z7409,Z3245,Z3245⟩⟩,⟨⟨(R Z509 u66 66),Z5103,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1357,(R Z6002 u108 108),Z1357,Z1357⟩,⟨(R u121 Z2523 121),(R (R Z7066 u71 71) u77 77),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3388,Z7537,Z3388,Z3388⟩⟩,⟨⟨Z738,Z5298,Z738,Z738⟩,⟨(R u91 Z1580 91),Z6326,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2800 u102 102),(R Z7179 u77 77),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3694,Z7675,Z3694,Z3694⟩⟩,⟨⟨(R Z932 u66 66),Z5409,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u38 (R u37 Z1908 37) 38),(R Z6624 u104 104),(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨(R u121 Z2943 121),(R Z7298 u77 77),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4807 u8 8)⟩⟩,⟨⟨⟨Z185,Z4999,Z185,Z185⟩,⟨Z1187,Z5748,Z1187,Z1187⟩,⟨(R (R Z2404 u39 39) u45 45),Z6826,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3271,Z7433,Z3271,Z3271⟩⟩,⟨⟨Z576,Z5153,Z576,Z576⟩,⟨(R u91 Z1392 91),(R (R Z6138 u71 71) u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u52 Z2600 52),(R (R Z7088 u71 71) u108 108),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3463,(R Z7570 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R Z798 u8 8),Z5334,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1641,Z6377,Z1641,Z1641⟩,⟨Z2847,Z7203,Z2847,Z2847⟩,⟨Z3800,(R Z7777 u108 108),Z3800,Z3800⟩⟩,⟨⟨(R u52 Z1005 52),Z5438,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z2150,(R Z6739 u71 71),Z2150,Z2150⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7320 u77 77),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,(R Z4838 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z5035,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R Z1225 u8 8),Z5820,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2434,(R Z6864 u108 108),Z2434,Z2434⟩,⟨Z3294,(R Z7471 u108 108),Z3294,Z3294⟩⟩,⟨⟨(R Z616 u108 108),Z5203,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1430 91),Z6178,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u52 Z2658 52),(R Z7113 u71 71),(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3521,(R Z7610 u104 104),Z3521,Z3521⟩⟩,⟨⟨Z820,Z5357,Z820,Z820⟩,⟨Z1765,Z6442,Z1765,Z1765⟩,⟨Z2868,Z7232,Z2868,Z2868⟩,⟨Z3868,(R Z7805 u104 104),Z3868,Z3868⟩⟩,⟨⟨(R Z1063 u5 5),Z5492,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z2224,Z6761,Z2224,Z2224⟩,⟨(R u121 Z3132 121),(R (R Z7363 u77 77) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩,(R Z4886 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4929,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u30 Z1106 30),Z5609,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u101 Z2316 101),Z6787,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3198,(R Z7390 u77 77),Z3198,Z3198⟩⟩,⟨⟨Z484,Z5074,Z484,Z484⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5966 u77 77),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2454,(R Z7050 u71 71),Z2454,Z2454⟩,⟨Z3337,(R Z7504 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u70 Z708 70),Z5247,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u30 Z1515 30),(R Z6284 u77 77),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u101 Z2742 101),(R (R Z7157 u71 71) u108 108),(R u101 Z2742 101),(R u101 Z2742 101)⟩,⟨Z3603,(R (R Z7660 u104 104) u108 108),Z3603,Z3603⟩⟩,⟨⟨Z907,Z5388,Z907,Z907⟩,⟨(R u52 Z1828 52),Z6580,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u121 Z2930 121),(R Z7276 u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R Z4785 u8 8),Z7840,(R Z4785 u8 8),(R Z4785 u8 8)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4979,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1151,Z5695,Z1151,Z1151⟩,⟨Z2371,Z6809,Z2371,Z2371⟩,⟨Z3257,(R Z7416 u108 108),Z3257,Z3257⟩⟩,⟨⟨(R u91 Z541 91),Z5122,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1379 91),Z6018,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2537 u97 97),(R Z7073 u71 71),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3415,(R Z7543 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z760,Z5314,Z760,Z760⟩,⟨(R u91 Z1590 91),Z6341,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2805 u102 102),(R Z7183 u77 77),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3729,Z7680,Z3729,Z3729⟩⟩,⟨⟨(R u27 Z941 27),Z5415,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1998 101),(R Z6642 u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2950 57),(R Z7302 u77 77),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4821 u8 8)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5010,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R Z1197 u71 71),Z5764,(R Z1197 u71 71),(R Z1197 u71 71)⟩,⟨Z2412,(R Z6849 u108 108),Z2412,Z2412⟩,⟨Z3275,Z7456,Z3275,Z3275⟩⟩,⟨⟨Z583,Z5174,Z583,Z583⟩,⟨(R u27 Z1398 27),(R Z6146 u71 71),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2642 u116 116),(R Z7093 u71 71),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3471,Z7575,Z3471,Z3471⟩⟩,⟨⟨Z804,Z5338,Z804,Z804⟩,⟨Z1652,Z6390,Z1652,Z1652⟩,⟨Z2853,Z7209,Z2853,Z2853⟩,⟨Z3816,Z7782,Z3816,Z3816⟩⟩,⟨⟨Z1027,Z5447,Z1027,Z1027⟩,⟨(R u98 Z2163 98),(R Z6745 u71 71),(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7327 u77 77),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,(R Z4846 u8 8)⟩⟩,⟨⟨⟨(R u70 Z393 70),Z5047,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨Z1234,Z5840,Z1234,Z1234⟩,⟨Z2438,Z6871,Z2438,Z2438⟩,⟨Z3305,Z7476,Z3305,Z3305⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z5209,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R (R Z1494 u77 77) u94 94),(R Z6204 u104 104),(R (R Z1494 u77 77) u94 94),(R (R Z1494 u77 77) u94 94)⟩,⟨(R u52 Z2662 52),(R (R Z7137 u71 71) u104 104),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3539,(R Z7616 u108 108),Z3539,Z3539⟩⟩,⟨⟨Z826,Z5363,Z826,Z826⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z6462 u104 104),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u52 Z2872 52),Z7237,(R u52 Z2872 52),(R u52 Z2872 52)⟩,⟨(R Z4734 u8 8),(R Z7810 u104 104),(R Z4734 u8 8),(R Z4734 u8 8)⟩⟩,⟨⟨Z1069,Z5504,Z1069,Z1069⟩,⟨Z2230,(R Z6765 u77 77),Z2230,Z2230⟩,⟨(R u121 Z3142 121),(R Z7368 u77 77),(R u121 Z3142 121),(R u121 Z3142 121)⟩,(R Z4891 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4901 u8 8),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1091 u69 69),Z5574,(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨Z2239,(R (R Z6772 u77 77) u108 108),Z2239,Z2239⟩,⟨Z3155,(R (R Z7375 u77 77) u104 104),Z3155,Z3155⟩⟩,⟨⟨(R u65 Z434 65),Z5055,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1240,Z5851,Z1240,Z1240⟩,⟨Z2443,Z6877,Z2443,Z2443⟩,⟨Z3313,Z7486,Z3313,Z3313⟩⟩,⟨⟨Z672,Z5218,Z672,Z672⟩,⟨(R u30 Z1502 30),(R Z6234 u77 77),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u52 Z2668 52),(R Z7143 u71 71),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3550,Z7624,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z862 65),Z5370,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R Z1812 u97 97),Z6472,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u52 Z2877 52),Z7262,(R u52 Z2877 52),(R u52 Z2877 52)⟩,⟨(R Z4739 u8 8),(R Z7818 u108 108),(R Z4739 u8 8),(R Z4739 u8 8)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4938,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u70 Z1124 70),Z5636,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2345,Z6793,Z2345,Z2345⟩,⟨(R Z3209 u94 94),Z7399,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z492,Z5079,Z492,Z492⟩,⟨(R u30 Z1319 30),Z5976,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2477,(R (R Z7055 u71 71) u77 77),Z2477,Z2477⟩,⟨Z3355,Z7510,Z3355,Z3355⟩⟩,⟨⟨Z724,Z5269,Z724,Z724⟩,⟨(R u30 Z1524 30),Z6302,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2780,(R Z7165 u71 71),Z2780,Z2780⟩,⟨Z3647,(R Z7666 u104 104),Z3647,Z3647⟩⟩,⟨⟨Z914,Z5400,Z914,Z914⟩,⟨(R u98 Z1848 98),(R Z6606 u104 104),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u121 Z2935 121),Z7282,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4792 u8 8)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4987,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1167,Z5710,Z1167,Z1167⟩,⟨(R Z2380 u102 102),Z6815,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3263,Z7425,Z3263,Z3263⟩⟩,⟨⟨(R u91 Z554 91),Z5133,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1384 91),(R Z6112 u71 71),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u98 Z2577 98),(R Z7079 u71 71),(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3441,(R Z7550 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R Z775 u71 71),Z5321,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u91 Z1598 91),Z6354,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2834,Z7190,Z2834,Z2834⟩,⟨Z3754,(R (R Z7769 u104 104) u108 108),Z3754,Z3754⟩⟩,⟨⟨(R u91 Z977 91),Z5424,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u121 Z2102 121),Z6702,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2977 121),(R Z7308 u77 77),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4827 u8 8)⟩⟩,⟨⟨⟨(R u70 (R (R Z294 u66 66) u69 69) 70),Z5026,(R u70 (R (R Z294 u66 66) u69 69) 70),(R u70 (R (R Z294 u66 66) u69 69) 70)⟩,⟨Z1206,Z5783,Z1206,Z1206⟩,⟨Z2421,(R (R Z6856 u104 104) u108 108),Z2421,Z2421⟩,⟨Z3280,(R Z7462 u104 104),Z3280,Z3280⟩⟩,⟨⟨Z602,Z5184,Z602,Z602⟩,⟨(R u91 Z1423 91),(R Z6160 u71 71),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u52 Z2651 52),(R Z7101 u71 71),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3489,Z7599,Z3489,Z3489⟩⟩,⟨⟨Z812,Z5346,Z812,Z812⟩,⟨Z1657,Z6404,Z1657,Z1657⟩,⟨Z2858,Z7215,Z2858,Z2858⟩,⟨Z3823,Z7794,Z3823,Z3823⟩⟩,⟨⟨(R Z1038 u116 116),Z5462,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z2207,Z6751,Z2207,Z2207⟩,⟨Z3075,(R (R Z7336 u77 77) u108 108),Z3075,Z3075⟩,(R Z4863 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4910,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1095,Z5593,Z1095,Z1095⟩,⟨Z2245,(R Z6777 u77 77),Z2245,Z2245⟩,⟨(R u30 Z3174 30),(R (R Z7380 u77 77) u108 108),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z471,Z5061,Z471,Z471⟩,⟨Z1245,Z5860,Z1245,Z1245⟩,⟨Z2447,(R Z7038 u71 71),Z2447,Z2447⟩,⟨Z3317,(R Z7493 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z678,Z5235,Z678,Z678⟩,⟨(R u30 Z1506 30),(R (R Z6262 u77 77) u104 104),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u52 Z2673 52),(R (R Z7149 u71 71) u104 104),(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨Z3575,(R Z7652 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z875 65),Z5378,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R Z1817 u97 97),Z6484,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2889,(R Z7266 u104 104),Z2889,Z2889⟩,⟨(R Z4752 u8 8),(R Z7824 u108 108),(R Z4752 u8 8),(R Z4752 u8 8)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4953,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u70 Z1131 70),Z5656,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2356,(R Z6799 u108 108),Z2356,Z2356⟩,⟨Z3233,Z7405,Z3233,Z3233⟩⟩,⟨⟨Z504,Z5084,Z504,Z504⟩,⟨(R Z1354 u94 94),Z5996,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R (R Z7061 u71 71) u77 77) u108 108),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3384,Z7533,Z3384,Z3384⟩⟩,⟨⟨Z729,Z5294,Z729,Z729⟩,⟨(R u27 Z1565 27),(R Z6320 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2792,(R Z7174 u77 77),Z2792,Z2792⟩,⟨Z3690,(R Z7671 u108 108),Z3690,Z3690⟩⟩,⟨⟨Z924,Z5404,Z924,Z924⟩,⟨(R u101 Z1901 101),(R Z6618 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2940 121),(R Z7293 u77 77),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4796 u8 8)⟩⟩,⟨⟨⟨Z176,Z4994,Z176,Z176⟩,⟨Z1176,Z5736,Z1176,Z1176⟩,⟨Z2389,(R Z6822 u108 108),Z2389,Z2389⟩,⟨Z3268,Z7429,Z3268,Z3268⟩⟩,⟨⟨Z560,Z5144,Z560,Z560⟩,⟨(R u91 Z1389 91),(R Z6120 u71 71),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u98 Z2587 98),(R Z7083 u71 71),(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3447,Z7558,Z3447,Z3447⟩⟩,⟨⟨Z783,Z5327,Z783,Z783⟩,⟨(R u30 Z1621 30),(R Z6370 u104 104),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2840,Z7197,Z2840,Z2840⟩,⟨Z3794,(R Z7774 u104 104),Z3794,Z3794⟩⟩,⟨⟨Z1000,Z5432,Z1000,Z1000⟩,⟨Z2117,(R Z6734 u71 71),Z2117,Z2117⟩,⟨(R u121 Z2981 121),(R Z7314 u77 77),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4835 u8 8)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z298 u66 66) u69 69) 70) u102 102),Z5032,(R (R u70 (R (R Z298 u66 66) u69 69) 70) u102 102),(R (R u70 (R (R Z298 u66 66) u69 69) 70) u102 102)⟩,⟨Z1219,Z5799,Z1219,Z1219⟩,⟨Z2431,(R Z6861 u104 104),Z2431,Z2431⟩,⟨Z3284,(R Z7467 u104 104),Z3284,Z3284⟩⟩,⟨⟨(R Z613 u108 108),Z5195,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1427 91),(R Z6170 u77 77),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u52 Z2655 52),(R (R Z7110 u71 71) u104 104),(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3496,(R Z7606 u104 104),Z3496,Z3496⟩⟩,⟨⟨Z817,Z5352,Z817,Z817⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),Z6428,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102)⟩,⟨(R u52 Z2864 52),Z7229,(R u52 Z2864 52),(R u52 Z2864 52)⟩,⟨Z3861,(R (R Z7801 u104 104) u108 108),Z3861,Z3861⟩⟩,⟨⟨Z1042,Z5481,Z1042,Z1042⟩,⟨(R Z2220 u108 108),(R Z6757 u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R (R Z3103 u108 108) u116 116),(R Z7341 u77 77),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩,(R Z4876 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z4925,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨(R u30 Z1100 30),Z5600,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u101 Z2307 101),Z6784,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3192,(R Z7386 u77 77),Z3192,Z3192⟩⟩,⟨⟨Z481,Z5069,Z481,Z481⟩,⟨Z1252,Z5871,Z1252,Z1252⟩,⟨Z2451,(R (R Z7045 u71 71) u104 104),Z2451,Z2451⟩,⟨Z3323,Z7498,Z3323,Z3323⟩⟩,⟨⟨(R u30 Z687 30),Z5241,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u30 Z1511 30),(R Z6272 u77 77),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u101 Z2736 101),(R (R Z7153 u71 71) u108 108),(R u101 Z2736 101),(R u101 Z2736 101)⟩,⟨Z3599,Z7657,Z3599,Z3599⟩⟩,⟨⟨Z904,Z5383,Z904,Z904⟩,⟨Z1825,(R Z6570 u104 104),Z1825,Z1825⟩,⟨(R Z2909 u104 104),(R Z7271 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩,⟨(R Z4772 u8 8),Z7834,(R Z4772 u8 8),(R Z4772 u8 8)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4966,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u70 Z1140 70),Z5688,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2365,Z6804,Z2365,Z2365⟩,⟨Z3246,Z7411,Z3246,Z3246⟩⟩,⟨⟨(R Z510 u66 66),Z5104,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R Z1358 u94 94),(R Z6004 u108 108),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u121 Z2525 121),(R Z7068 u71 71),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3390,(R (R Z7539 u104 104) u108 108),Z3390,Z3390⟩⟩,⟨⟨Z739,Z5304,Z739,Z739⟩,⟨(R u91 Z1584 91),Z6328,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2802 u102 102),(R (R Z7180 u77 77) u104 104),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3696,Z7676,Z3696,Z3696⟩⟩,⟨⟨(R Z933 u66 66),Z5412,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u38 (R u37 Z1913 37) 38),(R Z6630 u108 108),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R u121 Z2944 121),(R (R Z7299 u77 77) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4813 u8 8)⟩⟩,⟨⟨⟨Z186,Z5000,Z186,Z186⟩,⟨Z1189,Z5749,Z1189,Z1189⟩,⟨(R (R Z2406 u39 39) u45 45),Z6827,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3272,(R Z7453 u104 104),Z3272,Z3272⟩⟩,⟨⟨Z578,Z5154,Z578,Z578⟩,⟨(R u91 Z1393 91),(R (R Z6140 u71 71) u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2632,(R Z7089 u71 71),Z2632,Z2632⟩,⟨Z3465,(R Z7571 u108 108),Z3465,Z3465⟩⟩,⟨⟨(R Z799 u8 8),Z5335,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1642,Z6378,Z1642,Z1642⟩,⟨Z2849,Z7206,Z2849,Z2849⟩,⟨Z3810,(R Z7779 u108 108),Z3810,Z3810⟩⟩,⟨⟨(R u52 Z1008 52),Z5439,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u98 Z2152 98),(R (R Z6740 u71 71) u104 104),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7324 u77 77) u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,(R Z4842 u8 8)⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z5038,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R Z1227 u8 8),Z5832,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2435,(R Z6866 u108 108),Z2435,Z2435⟩,⟨Z3297,(R Z7472 u108 108),Z3297,Z3297⟩⟩,⟨⟨(R Z617 u108 108),Z5204,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1447,Z6182,Z1447,Z1447⟩,⟨(R u52 Z2659 52),(R Z7115 u71 71),(R u52 Z2659 52),(R u52 Z2659 52)⟩,⟨Z3522,(R Z7611 u104 104),Z3522,Z3522⟩⟩,⟨⟨Z821,Z5358,Z821,Z821⟩,⟨(R (R Z1786 u33 33) u39 39),Z6444,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2869,Z7233,Z2869,Z2869⟩,⟨Z3875,(R Z7806 u104 104),Z3875,Z3875⟩⟩,⟨⟨(R (R Z1065 u5 5) u53 53),Z5493,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z2226,Z6762,Z2226,Z2226⟩,⟨(R u121 Z3136 121),(R Z7364 u77 77),(R u121 Z3136 121),(R u121 Z3136 121)⟩,(R Z4887 u8 8)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4930,Z88,Z88⟩,⟨Z1108,Z5612,Z1108,Z1108⟩,⟨(R Z2325 u77 77),Z6788,(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨Z3201,(R Z7391 u77 77),Z3201,Z3201⟩⟩,⟨⟨Z485,Z5075,Z485,Z485⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5968 u77 77),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2455,(R Z7051 u71 71),Z2455,Z2455⟩,⟨Z3341,(R Z7505 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z710,Z5253,Z710,Z710⟩,⟨(R u30 Z1516 30),(R Z6286 u77 77),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u101 Z2745 101),(R Z7158 u71 71),(R u101 Z2745 101),(R u101 Z2745 101)⟩,⟨Z3613,(R Z7661 u104 104),Z3613,Z3613⟩⟩,⟨⟨Z908,Z5390,Z908,Z908⟩,⟨(R u52 Z1835 52),Z6596,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u121 Z2931 121),(R Z7277 u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨(R Z4786 u8 8),Z7841,(R Z4786 u8 8),(R Z4786 u8 8)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4980,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1152,Z5699,Z1152,Z1152⟩,⟨Z2374,(R Z6810 u104 104),Z2374,Z2374⟩,⟨Z3258,Z7417,Z3258,Z3258⟩⟩,⟨⟨(R u91 Z544 91),Z5123,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1380 91),Z6020,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2541,(R (R Z7074 u71 71) u104 104),Z2541,Z2541⟩,⟨Z3417,(R Z7544 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z5315,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R u91 Z1591 91),Z6342,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2806,(R Z7185 u77 77),Z2806,Z2806⟩,⟨Z3743,Z7681,Z3743,Z3743⟩⟩,⟨⟨(R u27 Z954 27),Z5416,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z2036 u8 8) u39 39),Z6662,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨(R u121 Z2973 121),(R Z7304 u77 77),(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R Z4822 u8 8)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5016,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R Z1198 u71 71),Z5769,(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨Z2415,Z6850,Z2415,Z2415⟩,⟨Z3276,Z7458,Z3276,Z3276⟩⟩,⟨⟨Z588,Z5175,Z588,Z588⟩,⟨(R u27 Z1400 27),(R Z6148 u71 71),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2644 u116 116),(R Z7095 u71 71),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3472,Z7576,Z3472,Z3472⟩⟩,⟨⟨Z805,Z5340,Z805,Z805⟩,⟨(R Z1653 u94 94),Z6392,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2854,Z7210,Z2854,Z2854⟩,⟨Z3817,Z7784,Z3817,Z3817⟩⟩,⟨⟨Z1029,Z5452,Z1029,Z1029⟩,⟨(R Z2166 u108 108),(R Z6746 u71 71),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7329 u77 77),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,(R Z4847 u8 8)⟩⟩,⟨⟨⟨Z396,Z5049,Z396,Z396⟩,⟨Z1235,Z5847,Z1235,Z1235⟩,⟨Z2439,Z6872,Z2439,Z2439⟩,⟨Z3308,Z7477,Z3308,Z3308⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z5210,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R (R Z1496 u77 77) u94 94),(R Z6206 u108 108),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨(R u52 Z2664 52),(R (R Z7138 u71 71) u108 108),(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3545,Z7618,Z3545,Z3545⟩⟩,⟨⟨Z830,Z5364,Z830,Z830⟩,⟨Z1799,(R Z6463 u104 104),Z1799,Z1799⟩,⟨Z2873,(R Z7257 u104 104),Z2873,Z2873⟩,⟨(R Z4735 u8 8),(R Z7811 u104 104),(R Z4735 u8 8),(R Z4735 u8 8)⟩⟩,⟨⟨Z1070,Z5516,Z1070,Z1070⟩,⟨Z2231,(R Z6766 u77 77),Z2231,Z2231⟩,⟨(R u121 Z3143 121),(R (R (R Z7370 u77 77) u104 104) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩,(R Z4892 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4904,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1092 u69 69),Z5579,(R Z1092 u69 69),(R Z1092 u69 69)⟩,⟨Z2241,(R Z6773 u77 77),Z2241,Z2241⟩,⟨Z3158,(R (R Z7376 u77 77) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z441 65),Z5057,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1241,Z5853,Z1241,Z1241⟩,⟨Z2444,Z6881,Z2444,Z2444⟩,⟨Z3314,Z7488,Z3314,Z3314⟩⟩,⟨⟨(R u30 Z674 30),Z5220,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u30 Z1503 30),(R Z6236 u77 77),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u52 Z2670 52),(R (R (R Z7145 u71 71) u104 104) u108 108),(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3551,Z7625,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z866 65),Z5372,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1813 u97 97),Z6474,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u52 Z2878 52),Z7263,(R u52 Z2878 52),(R u52 Z2878 52)⟩,⟨(R Z4740 u8 8),(R Z7820 u108 108),(R Z4740 u8 8),(R Z4740 u8 8)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4939,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1125,Z5643,Z1125,Z1125⟩,⟨(R u38 Z2346 38),Z6794,(R u38 Z2346 38),(R u38 Z2346 38)⟩,⟨(R Z3210 u94 94),Z7402,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z495,Z5081,Z495,Z495⟩,⟨(R u30 Z1324 30),Z5978,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7056 u71 71) u77 77),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3357,Z7511,Z3357,Z3357⟩⟩,⟨⟨Z726,Z5270,Z726,Z726⟩,⟨(R u30 Z1526 30),Z6304,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2784,(R Z7170 u71 71),Z2784,Z2784⟩,⟨Z3649,(R Z7667 u108 108),Z3649,Z3649⟩⟩,⟨⟨Z916,Z5401,Z916,Z916⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z6608 u104 104),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u121 Z2936 121),Z7284,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4793 u8 8)⟩⟩,⟨⟨⟨Z172,Z4989,Z172,Z172⟩,⟨Z1168,Z5713,Z1168,Z1168⟩,⟨(R Z2381 u102 102),Z6816,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3264,(R Z7426 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u91 Z555 91),Z5134,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1385 91),(R Z6114 u71 71),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u98 Z2584 98),(R Z7080 u71 71),(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3443,Z7552,Z3443,Z3443⟩⟩,⟨⟨(R (R Z776 u71 71) u77 77),Z5322,(R (R Z776 u71 71) u77 77),(R (R Z776 u71 71) u77 77)⟩,⟨Z1606,Z6356,Z1606,Z1606⟩,⟨Z2837,(R Z7194 u104 104),Z2837,Z2837⟩,⟨Z3756,(R Z7770 u104 104),Z3756,Z3756⟩⟩,⟨⟨(R u91 Z980 91),Z5426,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2106 121),(R Z6731 u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2978 121),(R Z7311 u77 77),(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R Z4831 u8 8)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z295 u66 66) u69 69) 70) u102 102),Z5027,(R (R u70 (R (R Z295 u66 66) u69 69) 70) u102 102),(R (R u70 (R (R Z295 u66 66) u69 69) 70) u102 102)⟩,⟨Z1208,Z5789,Z1208,Z1208⟩,⟨Z2424,(R Z6857 u104 104),Z2424,Z2424⟩,⟨Z3281,(R Z7463 u104 104),Z3281,Z3281⟩⟩,⟨⟨Z603,Z5185,Z603,Z603⟩,⟨(R u91 Z1424 91),(R Z6162 u71 71),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u52 Z2652 52),(R Z7102 u71 71),(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3491,Z7602,Z3491,Z3491⟩⟩,⟨⟨Z814,Z5347,Z814,Z814⟩,⟨(R Z1658 u94 94),(R Z6418 u104 104),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2859,(R Z7219 u104 104),Z2859,Z2859⟩,⟨Z3824,(R (R Z7797 u104 104) u108 108),Z3824,Z3824⟩⟩,⟨⟨(R Z1039 u116 116),Z5466,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z2214,Z6752,Z2214,Z2214⟩,⟨(R (R Z3099 u108 108) u116 116),(R Z7337 u77 77),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩,(R Z4864 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4917,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1096,Z5594,Z1096,Z1096⟩,⟨Z2248,(R Z6778 u77 77),Z2248,Z2248⟩,⟨(R u30 Z3178 30),(R (R Z7381 u77 77) u108 108),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z472,Z5062,Z472,Z472⟩,⟨Z1246,Z5863,Z1246,Z1246⟩,⟨Z2448,(R Z7039 u71 71),Z2448,Z2448⟩,⟨Z3319,(R Z7494 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u30 Z681 30),Z5236,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u30 Z1507 30),(R (R Z6264 u77 77) u104 104),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u101 Z2729 101),(R (R Z7150 u71 71) u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3578,(R Z7653 u108 108),Z3578,Z3578⟩⟩,⟨⟨Z878,Z5379,Z878,Z878⟩,⟨Z1818,Z6488,Z1818,Z1818⟩,⟨Z2894,(R Z7267 u104 104),Z2894,Z2894⟩,⟨(R Z4769 u8 8),(R Z7826 u108 108),(R Z4769 u8 8),(R Z4769 u8 8)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4954,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u70 Z1133 70),Z5659,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2359,Z6800,Z2359,Z2359⟩,⟨Z3234,Z7406,Z3234,Z3234⟩⟩,⟨⟨(R Z506 u66 66),Z5085,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R Z1355 u94 94),(R Z5998 u104 104),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u121 Z2516 121),(R (R Z7062 u71 71) u77 77),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3385,Z7534,Z3385,Z3385⟩⟩,⟨⟨Z732,Z5295,Z732,Z732⟩,⟨(R u27 Z1566 27),(R Z6322 u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2794,(R Z7175 u77 77),Z2794,Z2794⟩,⟨Z3691,(R Z7672 u108 108),Z3691,Z3691⟩⟩,⟨⟨Z927,Z5405,Z927,Z927⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R Z6620 u104 104),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,⟨(R u121 Z2941 121),(R Z7294 u77 77),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4797 u8 8)⟩⟩,⟨⟨⟨Z177,Z4995,Z177,Z177⟩,⟨Z1178,Z5737,Z1178,Z1178⟩,⟨Z2392,Z6823,Z2392,Z2392⟩,⟨Z3269,Z7431,Z3269,Z3269⟩⟩,⟨⟨Z565,Z5146,Z565,Z565⟩,⟨(R u91 Z1390 91),(R Z6122 u71 71),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2589 u116 116),(R Z7086 u71 71),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3449,Z7559,Z3449,Z3449⟩⟩,⟨⟨Z787,Z5328,Z787,Z787⟩,⟨(R u30 Z1622 30),(R Z6372 u104 104),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2841,Z7199,Z2841,Z2841⟩,⟨Z3795,(R Z7775 u104 104),Z3795,Z3795⟩⟩,⟨⟨Z1001,Z5433,Z1001,Z1001⟩,⟨Z2130,(R Z6735 u71 71),Z2130,Z2130⟩,⟨(R u121 Z2982 121),(R Z7317 u77 77),(R u121 Z2982 121),(R u121 Z2982 121)⟩,(R Z4836 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z5033,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R Z1222 u8 8),Z5811,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2432,(R Z6862 u104 104),Z2432,Z2432⟩,⟨Z3290,(R Z7468 u108 108),Z3290,Z3290⟩⟩,⟨⟨(R Z614 u108 108),Z5196,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1428 91),Z6174,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u52 Z2656 52),(R (R Z7111 u71 71) u108 108),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3517,(R Z7607 u104 104),Z3517,Z3517⟩⟩,⟨⟨Z818,Z5353,Z818,Z818⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z6438,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨(R u52 Z2865 52),(R Z7230 u104 104),(R u52 Z2865 52),(R u52 Z2865 52)⟩,⟨Z3863,(R (R Z7802 u104 104) u108 108),Z3863,Z3863⟩⟩,⟨⟨Z1043,Z5487,Z1043,Z1043⟩,⟨(R Z2221 u108 108),Z6758,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3105,(R Z7342 u77 77),Z3105,Z3105⟩,(R Z4879 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4926,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1102,Z5601,Z1102,Z1102⟩,⟨(R u101 Z2310 101),(R Z6785 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3195,(R Z7387 u77 77),Z3195,Z3195⟩⟩,⟨⟨Z482,Z5070,Z482,Z482⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5958 u71 71),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2452,(R (R Z7046 u71 71) u108 108),Z2452,Z2452⟩,⟨Z3325,Z7499,Z3325,Z3325⟩⟩,⟨⟨(R u30 Z690 30),Z5243,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u30 Z1512 30),(R Z6274 u77 77),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u101 Z2738 101),(R (R Z7155 u71 71) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3601,Z7658,Z3601,Z3601⟩⟩,⟨⟨Z905,Z5386,Z905,Z905⟩,⟨(R u52 Z1826 52),(R Z6572 u104 104),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z7272 u108 108),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩,⟨(R Z4776 u8 8),Z7835,(R Z4776 u8 8),(R Z4776 u8 8)⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4968,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R Z1143 u94 94),Z5691,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2367,Z6805,Z2367,Z2367⟩,⟨Z3247,Z7414,Z3247,Z3247⟩⟩,⟨⟨(R Z511 u66 66),Z5111,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u27 Z1377 27),Z6006,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u121 Z2529 121),(R Z7069 u71 71),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3412,(R Z7540 u104 104),Z3412,Z3412⟩⟩,⟨⟨Z747,Z5305,Z747,Z747⟩,⟨(R u91 Z1585 91),Z6338,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2803 u102 102),(R (R Z7181 u77 77) u108 108),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3726,Z7677,Z3726,Z3726⟩⟩,⟨⟨(R Z934 u66 66),Z5413,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u101 Z1995 101),(R Z6632 u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2945 121),(R (R Z7300 u77 77) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4814 u8 8)⟩⟩,⟨⟨⟨Z187,Z5008,Z187,Z187⟩,⟨(R Z1195 u71 71),Z5750,(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨Z2409,Z6828,Z2409,Z2409⟩,⟨Z3273,(R Z7454 u108 108),Z3273,Z3273⟩⟩,⟨⟨Z579,Z5161,Z579,Z579⟩,⟨Z1394,(R (R Z6142 u71 71) u108 108),Z1394,Z1394⟩,⟨Z2639,(R Z7090 u71 71),Z2639,Z2639⟩,⟨Z3469,Z7572,Z3469,Z3469⟩⟩,⟨⟨(R Z801 u8 8),Z5336,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1650,Z6379,Z1650,Z1650⟩,⟨Z2850,(R Z7207 u104 104),Z2850,Z2850⟩,⟨Z3811,(R Z7780 u108 108),Z3811,Z3811⟩⟩,⟨⟨Z1018,Z5441,Z1018,Z1018⟩,⟨(R u98 Z2160 98),(R (R Z6741 u71 71) u108 108),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7325 u77 77) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,(R Z4843 u8 8)⟩⟩,⟨⟨⟨(R u70 Z390 70),Z5039,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1232,Z5833,Z1232,Z1232⟩,⟨Z2436,(R Z6867 u108 108),Z2436,Z2436⟩,⟨Z3299,(R Z7473 u108 108),Z3299,Z3299⟩⟩,⟨⟨Z621,Z5206,Z621,Z621⟩,⟨(R u30 Z1455 30),Z6186,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u52 Z2660 52),(R Z7116 u71 71),(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3524,(R Z7612 u108 108),Z3524,Z3524⟩⟩,⟨⟨Z823,Z5359,Z823,Z823⟩,⟨(R (R Z1787 u33 33) u39 39),Z6458,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u52 Z2870 52),Z7235,(R u52 Z2870 52),(R u52 Z2870 52)⟩,⟨Z3883,(R Z7807 u104 104),Z3883,Z3883⟩⟩,⟨⟨(R (R Z1066 u5 5) u53 53),Z5499,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z2227,Z6763,Z2227,Z2227⟩,⟨(R u121 Z3137 121),(R Z7365 u77 77),(R u121 Z3137 121),(R u121 Z3137 121)⟩,(R Z4889 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4933,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u30 Z1110 30),Z5613,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2329,Z6790,Z2329,Z2329⟩,⟨(R Z3206 u94 94),(R Z7395 u77 77),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z488,Z5076,Z488,Z488⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5970,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2464,(R Z7052 u71 71),Z2464,Z2464⟩,⟨Z3351,Z7506,Z3351,Z3351⟩⟩,⟨⟨(R u70 Z712 70),Z5259,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u30 Z1518 30),Z6294,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u101 Z2746 101),(R Z7160 u71 71),(R u101 Z2746 101),(R u101 Z2746 101)⟩,⟨Z3642,(R Z7662 u104 104),Z3642,Z3642⟩⟩,⟨⟨Z909,Z5393,Z909,Z909⟩,⟨Z1836,(R (R Z6602 u104 104) u108 108),Z1836,Z1836⟩,⟨(R u121 Z2932 121),Z7278,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨(R Z4787 u8 8),Z7846,(R Z4787 u8 8),(R Z4787 u8 8)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4981,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1154,Z5700,Z1154,Z1154⟩,⟨(R Z2376 u102 102),(R Z6811 u108 108),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3259,Z7418,Z3259,Z3259⟩⟩,⟨⟨(R u91 Z546 91),Z5127,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1381 91),(R Z6102 u71 71),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u52 Z2554 52),(R (R Z7075 u71 71) u108 108),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3418,(R Z7545 u104 104),Z3418,Z3418⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z5316,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R u91 Z1592 91),Z6343,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2827 u39 39) u53 53),(R Z7186 u77 77),(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩,⟨Z3745,Z7685,Z3745,Z3745⟩⟩,⟨⟨(R u91 Z967 91),Z5417,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u121 Z2093 121),Z6664,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2974 121),(R Z7305 u77 77),(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R Z4823 u8 8)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5017,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R Z1199 u71 71),Z5770,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2416,Z6851,Z2416,Z2416⟩,⟨Z3277,Z7459,Z3277,Z3277⟩⟩,⟨⟨Z592,Z5178,Z592,Z592⟩,⟨(R u27 Z1404 27),(R Z6157 u71 71),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2645 u116 116),(R Z7098 u71 71),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3473,Z7577,Z3473,Z3473⟩⟩,⟨⟨Z806,Z5341,Z806,Z806⟩,⟨(R Z1654 u94 94),Z6394,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2855,Z7212,Z2855,Z2855⟩,⟨Z3818,Z7785,Z3818,Z3818⟩⟩,⟨⟨Z1032,Z5454,Z1032,Z1032⟩,⟨Z2170,(R Z6748 u77 77),Z2170,Z2170⟩,⟨Z3052,(R Z7330 u77 77),Z3052,Z3052⟩,(R Z4855 u8 8)⟩⟩,⟨⟨⟨(R (R Z404 u71 71) u104 104),Z5051,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1237,Z5848,Z1237,Z1237⟩,⟨Z2440,Z6873,Z2440,Z2440⟩,⟨Z3310,Z7478,Z3310,Z3310⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z5211,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R (R Z1498 u77 77) u94 94),Z6222,(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨(R u52 Z2665 52),(R Z7139 u71 71),(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3546,Z7620,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z833 1),Z5365,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1800,(R Z6464 u104 104),Z1800,Z1800⟩,⟨Z2874,(R Z7258 u108 108),Z2874,Z2874⟩,⟨(R Z4736 u8 8),(R Z7815 u104 104),(R Z4736 u8 8),(R Z4736 u8 8)⟩⟩,⟨⟨Z1073,Z5535,Z1073,Z1073⟩,⟨Z2233,(R Z6767 u77 77),Z2233,Z2233⟩,⟨(R u121 Z3144 121),(R (R Z7371 u77 77) u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩,(R Z4898 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30505 ok30505)

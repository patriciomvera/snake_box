import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s22648 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123156577386536) (lf 57349) (lf 57349)) (node (lf 10994520702001000833058) (lf 9150593983432754987092) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 48933703852041) (lf 7674638249566820237332) (lf 48933703852041) (lf 48933703852041)) (lf 7852433461)) (node (node (lf 11544002701) (lf 7822122132363240767512) (lf 11544002701) (lf 11544002701)) (node (lf 131403519221931) (lf 936847139119169562) (lf 131403519221931) (lf 131403519221931)) (node (lf 14967070931) (lf 7674611236765148987428) (lf 14967070931) (lf 14967070931)) (lf 9445872513900345131196)) (node (node (lf 837756402579759250) (lf 9298239962830412316700) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564839) (lf 6493884492663606050824) (lf 1564839) (lf 1564839)) (node (lf 15101321437) (lf 990888681219489840) (lf 15101321437) (lf 15101321437)) (lf 3326217)) (node (node (lf 123158188507288) (lf 9150666016837537234984) (lf 123158188507288) (lf 123158188507288)) (node (lf 106115557138605) (lf 8117306059743079727116) (lf 106115557138605) (lf 106115557138605)) (node (lf 69826572574767) (lf 9445732885811436437596) (lf 69826572574767) (lf 69826572574767)) (lf 3457381))) (node (node (node (lf 1409359877) (lf 138550143057966) (lf 1409359877) (lf 1409359877)) (node (lf 33538393350187) (lf 806234502379896840) (lf 33538393350187) (lf 33538393350187)) (node (lf 15034097864) (lf 9932832788) (lf 15034097864) (lf 15034097864)) (lf 2040055)) (node (node (lf 83418980732527781374738436) (lf 7822194189957278826520) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416605737) (lf 806241101731463210) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510733455517) (lf 936838888352776228) (lf 121510733455517) (lf 121510733455517)) (lf 9445881518900173848766)) (node (node (lf 10478164998020038606868) (lf 8264916056523206393896) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953526425) (lf 8117333079141820743688) (lf 12953526425) (lf 12953526425)) (node (lf 1876069) (lf 8707854098070271393852) (lf 1876069) (lf 1876069)) (lf 3522845)) (node (node (lf 88255274378863047984037892) (lf 9371810775139363586092) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228341791) (lf 8191147079233580695564) (lf 4228341791) (lf 4228341791)) (lf 1974385) (lf 3375485))) (node (node (node (lf 4764803079) (lf 116561118134336) (lf 4764803079) (lf 4764803079)) (node (lf 59927477723173) (lf 1112492471449255948) (lf 59927477723173) (lf 59927477723173)) (node (lf 16443482325) (lf 8117333089037425393690) (lf 16443482325) (lf 16443482325)) (lf 8389615675)) (node (node (lf 7822230220957885309060) (lf 9150666008041444212760) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1080969475564863656) (lf 1062952878165819452) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1576329145255452758) (lf 6936768498711723900970) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 70926889525345)) (node (node (lf 121506572181645) (lf 8412553059507934543912) (lf 121506572181645) (lf 121506572181645)) (node (lf 9224227824150620029098) (lf 9127526408) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1108016365720846534) (lf 129755660517446) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3522869)) (node (node (lf 8412526037914533249156) (lf 8264979113515059462196) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575613) (lf 9445669791436188024844) (lf 12953575613) (lf 12953575613)) (lf 132507057660081) (lf 94568469331996))) (node (node (node (lf 9740205152083657170948) (lf 131955757547606) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 103915728511117) (lf 1112519959240359948) (lf 103915728511117) (lf 103915728511117)) (node (lf 48934106603545) (lf 8707800036183045177370) (lf 48934106603545) (lf 48934106603545)) (lf 114852675792889672658419804)) (node (node (lf 12416393365) (lf 8855247889082935050268) (lf 12416393365) (lf 12416393365)) (node (lf 134702322458773) (lf 1466456) (lf 134702322458773) (lf 134702322458773)) (node (lf 1843297) (lf 990885382684606506) (lf 1843297) (lf 1843297)) (lf 141304224686273)) (node (node (lf 14966579351) (lf 9371846801737359360040) (lf 14966579351) (lf 14966579351)) (node (lf 35738221977629) (lf 81373255860236) (lf 35738221977629) (lf 35738221977629)) (node (lf 13429788193594314358828) (lf 129756331606096) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3342663)) (node (node (lf 26940786647049) (lf 9298167921729048674362) (lf 26940786647049) (lf 26940786647049)) (node (lf 14228717700) (lf 140746884644876) (lf 14228717700) (lf 14228717700)) (lf 2023603) (lf 102265185058846)))) (node (node (node (node (lf 286727) (lf 139649252048936) (lf 286727) (lf 286727)) (node (lf 96218878664867) (lf 9298240000213807661152) (lf 96218878664867) (lf 96218878664867)) (node (lf 114362699792520) (lf 103364025614356) (lf 114362699792520) (lf 114362699792520)) (lf 16712114357)) (node (node (lf 1294470) (lf 6641584554839210524696) (lf 1294470) (lf 1294470)) (node (lf 11745452199) (lf 1112511164086730778) (lf 11745452199) (lf 11745452199)) (node (lf 16846119067) (lf 6936768495413189017636) (lf 16846119067) (lf 16846119067)) (lf 9445872510601273245884)) (node (node (lf 981886983952621714) (lf 9372080982320913285148) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2023591) (lf 8707493781512778776584) (lf 2023591) (lf 2023591)) (node (lf 141302345474257) (lf 8707854091473201627184) (lf 141302345474257) (lf 141302345474257)) (lf 3260685)) (node (node (lf 11476967587) (lf 9372080988917983051816) (lf 11476967587) (lf 11476967587)) (node (lf 139101174472861) (lf 6494019602851450667020) (lf 139101174472861) (lf 139101174472861)) (node (lf 140203907735787) (lf 129757271130206) (lf 140203907735787) (lf 140203907735787)) (lf 3309935))) (node (node (node (lf 2483200005) (lf 123157382692916) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 936847137911209992) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 8707854076080038838292) (lf 14430150867) (lf 14430150867)) (lf 2039929)) (node (node (lf 99516071190675) (lf 9297933715856727310360) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124826914795126824) (lf 12013879338) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 139103322218653) (lf 8707800041680603316260) (lf 139103322218653) (lf 139103322218653)) (lf 70927023841393)) (node (node (lf 14832345243) (lf 8264925063722461151272) (lf 14832345243) (lf 14832345243)) (node (lf 16711622809) (lf 8707655911099364409352) (lf 16711622809) (lf 16711622809)) (node (lf 15369789605) (lf 130854501072956) (lf 15369789605) (lf 15369789605)) (lf 3309861)) (node (node (lf 125906229436579) (lf 7896161321232462676012) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575599) (lf 103363488743436) (lf 12953575599) (lf 12953575599)) (lf 62129856716849) (lf 3539325))) (node (node (node (lf 13355786375) (lf 136352327729216) (lf 13355786375) (lf 13355786375)) (node (lf 103915728511147) (lf 1112503466565697548) (lf 103915728511147) (lf 103915728511147)) (node (lf 1098999269653364884) (lf 8191147086930162090010) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16980599003)) (node (node (lf 14429659287) (lf 9371657643955939688476) (lf 14429659287) (lf 14429659287)) (node (lf 1532083) (lf 16577511494) (lf 1532083) (lf 1532083)) (node (lf 123710025195679) (lf 8117414162626811232298) (lf 123710025195679) (lf 123710025195679)) (lf 70926621089857)) (node (node (lf 1302559) (lf 9371783751342576058408) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 8781641045777941495816) (lf 1548349) (lf 1548349)) (node (lf 16040960235) (lf 999913472794493008) (lf 16040960235) (lf 16040960235)) (lf 3195197)) (node (node (lf 3154452519) (lf 8855301945472603127860) (lf 3154452519) (lf 3154452519)) (node (lf 12953559225) (lf 1062926485121859596) (lf 12953559225) (lf 12953559225)) (lf 1153054011731607728) (lf 105563585773596))) (node (node (node (lf 110511187370117) (lf 125359358771296) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304812884133) (lf 806234503185203220) (lf 130304812884133) (lf 130304812884133)) (node (lf 48934106505241) (lf 10335485978) (lf 48934106505241) (lf 48934106505241)) (lf 114852675792886373586534460)) (node (node (lf 32437673631771) (lf 7822257242551085383708) (lf 32437673631771) (lf 32437673631771)) (node (lf 9002839869819446395028) (lf 16577691740) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332690018385) (lf 8707854088174666743850) (lf 53332690018385) (lf 53332690018385)) (lf 9482770506746634698944)) (node (node (lf 15100797085) (lf 9150539916047970631720) (lf 15100797085) (lf 15100797085)) (node (lf 68723839311901) (lf 6493947545257412608012) (lf 68723839311901) (lf 68723839311901)) (node (lf 130307900350637) (lf 9445804936808404729936) (lf 130307900350637) (lf 130307900350637)) (lf 3293521)) (node (node (lf 97318121824393) (lf 9298167925027583557696) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630279) (lf 693635712381304852) (lf 1630279) (lf 1630279)) (lf 1859795) (lf 131951999451166)))) (node (node (node (node (lf 1204357) (lf 109962706092076) (lf 1204357) (lf 1204357)) (node (lf 129205167055019) (lf 9372081019704308629600) (lf 129205167055019) (lf 129205167055019)) (node (lf 893009) (lf 936830092259754004) (lf 893009) (lf 893009)) (lf 16443547861)) (node (node (lf 1812111379) (lf 7822176175558769311768) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 806241101328810020) (lf 16040452267) (lf 16040452267)) (node (lf 53332555767837) (lf 8707655926492527198244) (lf 53332555767837) (lf 53332555767837)) (lf 115457138711704186634616894)) (node (node (lf 51129237069845) (lf 7895981169550786134046) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362543157) (lf 7674539163777948139528) (lf 4362543157) (lf 4362543157)) (node (lf 1153045214564942032) (lf 130853695766576) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3227925)) (node (node (lf 15235113123) (lf 8855247897879028072492) (lf 15235113123) (lf 15235113123)) (node (lf 139100905906333) (lf 93467883945996) (lf 139100905906333) (lf 139100905906333)) (lf 140203907735727) (lf 3375481))) (node (node (node (lf 1122437) (lf 116560715481146) (lf 1122437) (lf 1122437)) (node (lf 59926403964941) (lf 806229005090111500) (lf 59926403964941) (lf 59926403964941)) (node (lf 14430134419) (lf 129752305074196) (lf 14430134419) (lf 14430134419)) (lf 13872496543863466033208)) (node (node (lf 99516071190661) (lf 8265096191712208519192) (lf 99516071190661) (lf 99516071190661)) (node (lf 132503030849705) (lf 12013928496) (lf 132503030849705) (lf 132503030849705)) (node (lf 1135030266232520860) (lf 11006574628) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 70927023808609)) (node (node (lf 121508719730843) (lf 6862999535715749363752) (lf 121508719730843) (lf 121508719730843)) (node (lf 94905178124558541550665770) (lf 103363220307976) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16443547813) (lf 114362497499206) (lf 16443547813) (lf 16443547813)) (lf 3244331)) (node (node (lf 99517145063557) (lf 9150548925446248644652) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819325087) (lf 108861046964236) (lf 12819325087) (lf 12819325087)) (lf 141303419363565) (lf 92369177608216))) (node (node (node (lf 13355901063) (lf 136352864600136) (lf 13355901063) (lf 13355901063)) (node (lf 95119232770189) (lf 1112510063635562508) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609976631495) (lf 8707709964190497603610) (lf 122609976631495) (lf 122609976631495)) (lf 17114816699)) (node (node (lf 14429708439) (lf 9150341751067296202780) (lf 14429708439) (lf 14429708439)) (node (lf 33538661720085) (lf 13960110160) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610245099679) (lf 8117459198623085019178) (lf 122610245099679) (lf 122610245099679)) (lf 141304359002305)) (node (node (lf 1302679) (lf 8412580081105698816040) (lf 1302679) (lf 1302679)) (node (lf 68723839311931) (lf 140746616209416) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040943843) (lf 1153035862406791248) (lf 16040943843) (lf 16040943843)) (lf 3350935)) (node (node (lf 15503532199) (lf 9298167918430513791028) (lf 15503532199) (lf 15503532199)) (node (lf 12953526449) (lf 8707854071681992327180) (lf 12953526449) (lf 12953526449)) (lf 2023669) (lf 125354795368476))) (node (node (node (lf 900812293645844612) (lf 139653010145376) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8707709976289488486564) (lf 936847138716516372) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526426865689) (lf 8191345245313766752282) (lf 66526426865689) (lf 66526426865689)) (lf 141304224719069)) (node (node (lf 87421711769747) (lf 9297996768450533867548) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515699) (lf 1112518865231642718) (lf 1515699) (lf 1515699)) (node (lf 70925010313305) (lf 8707709976285125509168) (lf 70925010313305) (lf 70925010313305)) (lf 3195139)) (node (node (lf 12953297049) (lf 9150548923247225389096) (lf 12953297049) (lf 12953297049)) (node (lf 68723570745373) (lf 8191048000041778364428) (lf 68723570745373) (lf 68723570745373)) (node (lf 139104396091565) (lf 1153042459476590680) (lf 139104396091565) (lf 139104396091565)) (lf 3277145)) (node (node (lf 101716705222793) (lf 9372026958916594040896) (lf 101716705222793) (lf 101716705222793)) (node (lf 126458200129735) (lf 8781343814799604269076) (lf 126458200129735) (lf 126458200129735)) (lf 2007157) (lf 94569274638376)))) (node (node (node (node (lf 1335443) (lf 136350985551916) (lf 1335443) (lf 1335443)) (node (lf 1053944578930204834) (lf 9372081032898448162936) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 892941) (lf 8707800032884510294036) (lf 892941) (lf 892941)) (lf 991351)) (node (node (lf 14161240211) (lf 8855193843688383250456) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 98417297260580) (lf 1450033) (lf 1450033)) (node (lf 123709890978005) (lf 7674737337554715590692) (lf 123709890978005) (lf 123709890978005)) (lf 141304358756543)) (node (node (lf 33537050976269) (lf 8412724190796216795166) (lf 33537050976269) (lf 33537050976269)) (node (lf 12416622761) (lf 7674584199774221926408) (lf 12416622761) (lf 12416622761)) (node (lf 15772475619) (lf 990895278289256508) (lf 15772475619) (lf 15772475619)) (lf 3244315)) (node (node (lf 55528894308389) (lf 9297996777246626889772) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808194401632412) (lf 7305703363693911605260) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1080995317913796782) (lf 3473785))) (node (node (node (lf 11074183301) (lf 131953878499386) (lf 11074183301) (lf 11074183301)) (node (lf 33538393350157) (lf 1112482575844458508) (lf 33538393350157) (lf 33538393350157)) (node (lf 51133264076821) (lf 738675007189975066) (lf 51133264076821) (lf 51133264076821)) (lf 1153058410315284664)) (node (node (lf 7822122132367603810436) (lf 8412724187497681911832) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 864788446912544936) (lf 135802303217724) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 69825498701911) (lf 9445723847825856102436) (lf 69825498701911) (lf 69825498701911)) (lf 70927023611969)) (node (node (lf 12684861581) (lf 9297969753449839362088) (lf 12684861581) (lf 12684861581)) (node (lf 103916399583387) (lf 114358336749576) (lf 103916399583387) (lf 103916399583387)) (node (lf 131407143526599) (lf 120959567364166) (lf 131407143526599) (lf 131407143526599)) (lf 3178801)) (node (node (lf 125906229436549) (lf 9371954890327439704108) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325151) (lf 8191291194421656813580) (lf 17114325151) (lf 17114325151)) (lf 141303419363505) (lf 123155503644696))) (node (node (node (lf 9740205143286557491204) (lf 123159530176596) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130303739125901) (lf 16577036300) (lf 130303739125901) (lf 130303739125901)) (node (lf 1108007568553853078) (lf 936833390794637338) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 70926889492573)) (node (node (lf 10268893333) (lf 8855211860285916020764) (lf 10268893333) (lf 10268893333)) (node (lf 103916265447573) (lf 1071971072536854608) (lf 103916265447573) (lf 103916265447573)) (node (lf 1008928926708973726) (lf 114360618450986) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 141304358772929)) (node (node (lf 14966841503) (lf 7822320299542938452008) (lf 14966841503) (lf 14966841503)) (node (lf 33539064438813) (lf 6936642381429482881036) (lf 33539064438813) (lf 33539064438813)) (node (lf 16846250155) (lf 8781641085360360095824) (lf 16846250155) (lf 16846250155)) (lf 3162439)) (node (node (lf 15503581351) (lf 8265006138411358617658) (lf 15503581351) (lf 15503581351)) (node (lf 15369674953) (lf 8707863078881247084556) (lf 15369674953) (lf 15369674953)) (lf 2007219) (lf 139648446742556))) (node (node (node (lf 95118293049477) (lf 139654083887216) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 806234503587856410) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14967087323) (lf 122056126218266) (lf 14967087323) (lf 14967087323)) (lf 139104664527069)) (node (node (lf 120409073885339) (lf 9150593952646429409308) (lf 120409073885339) (lf 120409073885339)) (node (lf 2023609) (lf 15973376110) (lf 2023609) (lf 2023609)) (node (lf 12987084341976450695256) (lf 8117504237917893689392) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3547567)) (node (node (lf 105563720745112) (lf 9298167911833444024360) (lf 105563720745112) (lf 105563720745112)) (node (lf 106115557187757) (lf 6272631652368769122316) (lf 106115557187757) (lf 106115557187757)) (node (lf 1135039063399415980) (lf 15972810840) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3318163)) (node (node (lf 828755251310133384) (lf 8265105225299742343240) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1646665) (lf 90169885884436) (lf 1646665) (lf 1646665)) (lf 8389566565) (lf 105564391079976))))) (node (node (node (node (node (lf 155653) (lf 131952670539816) (lf 155653) (lf 155653)) (node (lf 1342097980676988962) (lf 9150593984532266614870) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 14027399367) (lf 8117360107336654782484) (lf 14027399367) (lf 14027399367)) (lf 16980582645)) (node (node (lf 94568470126724) (lf 7895909108658213191704) (lf 94568470126724) (lf 94568470126724)) (node (lf 11879702695) (lf 98416626171930) (lf 11879702695) (lf 11879702695)) (node (lf 16846151899) (lf 8117333094534983532580) (lf 16846151899) (lf 16846151899)) (lf 9445872513900345000124)) (node (node (lf 981871590655615122) (lf 9372026939125384740892) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564823) (lf 6936606350433440595976) (lf 1564823) (lf 1564823)) (node (lf 141302345490641) (lf 11811881008) (lf 141302345490641) (lf 141302345490641)) (lf 3178765)) (node (node (lf 123158188490904) (lf 9372026945722454507560) (lf 123158188490904) (lf 123158188490904)) (node (lf 106115557138589) (lf 90169349013516) (lf 106115557138589) (lf 106115557138589)) (node (lf 69826438291503) (lf 129757136912476) (lf 69826438291503) (lf 69826438291503)) (lf 3359079))) (node (node (node (lf 2483101701) (lf 102266661453876) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 806237800914829320) (lf 26941055131661) (lf 26941055131661)) (node (lf 16107839688) (lf 1062930883168370708) (lf 16107839688) (lf 16107839688)) (lf 2089207)) (node (node (lf 83418980840616371656237074) (lf 7895981166252251250712) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 62126769446957) (lf 846775147645337642) (lf 62126769446957) (lf 62126769446957)) (node (lf 139103053766813) (lf 8117504231320823922724) (lf 139103053766813) (lf 139103053766813)) (lf 9408965512754617893054)) (node (node (lf 10537361557) (lf 8855211866882985787432) (lf 10537361557) (lf 10537361557)) (node (lf 16711688377) (lf 8707628889501600137224) (lf 16711688377) (lf 16711688377)) (node (lf 13134604257418382426148) (lf 8781641074365243818044) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3178789)) (node (node (lf 88255274414894044227608580) (lf 7896107278036934131756) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8523341883) (lf 96766418878476) (lf 8523341883) (lf 8523341883)) (lf 62129856946225) (lf 3391869))) (node (node (node (lf 1122439) (lf 117660629778496) (lf 1122439) (lf 1122439)) (node (lf 59926403915789) (lf 891811141905858572) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832803989) (lf 7674638252865355120666) (lf 14832803989) (lf 14832803989)) (lf 8523833403)) (node (node (lf 10268893331) (lf 9298239960631389061144) (lf 10268893331) (lf 10268893331)) (node (lf 434227) (lf 936857586157355078) (lf 434227) (lf 434227)) (node (lf 1576312652513853470) (lf 7674638261661448142890) (lf 1576312652513853470) (lf 1576312652513853470)) (lf 70926889525313)) (node (node (lf 121508719730837) (lf 8855274917277769089064) (lf 121508719730837) (lf 121508719730837)) (node (lf 9224227824150620029082) (lf 8191345235418162102280) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1108016365720846502) (lf 130855172161606) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359035)) (node (node (lf 8412526040113556504708) (lf 8855274923874838855732) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575601) (lf 990868890010189836) (lf 12953575601) (lf 12953575601)) (lf 141303419117745) (lf 95667980976156))) (node (node (node (lf 92919001325703) (lf 136353804124246) (lf 92919001325703) (lf 92919001325703)) (node (lf 130304812916909) (lf 1153019920293822476) (lf 130304812916909) (lf 130304812916909)) (node (lf 66526963769431) (lf 8781587012478017601562) (lf 66526963769431) (lf 66526963769431)) (lf 114852675792889672658419772)) (node (node (lf 101715094446217) (lf 9150395794262824747036) (lf 101715094446217) (lf 101715094446217)) (node (lf 6936804533563976614036) (lf 2023512) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332690051161) (lf 11409227818) (lf 53332690051161) (lf 53332690051161)) (lf 141303956250817)) (node (node (lf 14966841503) (lf 7896161319033439420456) (lf 14966841503) (lf 14966841503)) (node (lf 68723839311925) (lf 8707529812508821061644) (lf 68723839311925) (lf 68723839311925)) (node (lf 139104396091627) (lf 130855843250256) (lf 139104396091627) (lf 139104396091627)) (lf 3178833)) (node (node (lf 10920724719606218145828) (lf 9298059838636526469184) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 15302459524) (lf 9445804899425009385484) (lf 15302459524) (lf 15302459524)) (lf 2056419) (lf 116558836432926)))) (node (node (node (node (lf 286739) (lf 98967589650476) (lf 286739) (lf 286739)) (node (lf 102816082665643) (lf 9372026976508780085344) (lf 102816082665643) (lf 102816082665643)) (node (lf 1925339) (lf 7674737328758622568468) (lf 1925339) (lf 1925339)) (lf 16980549861)) (node (node (lf 1425542) (lf 6862945483724127797272) (lf 1425542) (lf 1425542)) (node (lf 131403384971431) (lf 16577151002) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956933029675162) (lf 7674638258362913259556) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2089087)) (node (node (lf 1286173) (lf 7379454321087469649950) (lf 1286173) (lf 1286173)) (node (lf 2023575) (lf 7674512142180183867400) (lf 2023575) (lf 2023575)) (node (lf 15101305041) (lf 8781641067768174051376) (lf 15101305041) (lf 15101305041)) (lf 3293453)) (node (node (lf 15235063971) (lf 7084333445201925619756) (lf 15235063971) (lf 15235063971)) (node (lf 103915996946589) (lf 6936741460621285212172) (lf 103915996946589) (lf 103915996946589)) (node (lf 132507192090799) (lf 140752387571806) (lf 132507192090799) (lf 132507192090799)) (lf 3342703))) (node (node (node (lf 9463472261) (lf 131953475846196) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964965) (lf 12013600776) (lf 59926403964965) (lf 59926403964965)) (node (lf 14698586323) (lf 8781641052375011262484) (lf 14698586323) (lf 14698586323)) (lf 13872528070710259515480)) (node (node (lf 117108525670547) (lf 8264952076524132401176) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318524526761) (lf 1062947929759514666) (lf 97318524526761) (lf 97318524526761)) (node (lf 139103053717661) (lf 8781587017975575740452) (lf 139103053717661) (lf 139103053717661)) (lf 70927023841377)) (node (node (lf 86322065875085) (lf 9150368779262130241576) (lf 86322065875085) (lf 86322065875085)) (node (lf 9150449853405299277976) (lf 7305757404690416893960) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16443613413) (lf 140750105870396) (lf 16443613413) (lf 16443613413)) (lf 3457321)) (node (node (lf 99517413531813) (lf 8265096202707324796972) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575583) (lf 8781496932788888633356) (lf 12953575583) (lf 12953575583)) (lf 70926084186161) (lf 3359103))) (node (node (node (lf 1237127) (lf 138551351017536) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 98415686647820) (lf 97318390292621) (lf 97318390292621)) (node (lf 1761367) (lf 846761398247063578) (lf 1761367) (lf 1761367)) (lf 16980598971)) (node (node (lf 10671546515) (lf 6346436651858344083484) (lf 10671546515) (lf 10671546515)) (node (lf 1466531) (lf 1112518863621029958) (lf 1466531) (lf 1466531)) (node (lf 123710025162911) (lf 103365502009386) (lf 123710025162911) (lf 123710025162911)) (lf 70926084087873)) (node (node (lf 1302683) (lf 7822284270745919422504) (lf 1302683) (lf 1302683)) (node (lf 35738222026805) (lf 122054918258696) (lf 35738222026805) (lf 35738222026805)) (node (lf 15906726115) (lf 13959364688) (lf 15906726115) (lf 15906726115)) (lf 3244349)) (node (node (lf 11342766243) (lf 9298023803242437673012) (lf 11342766243) (lf 11342766243)) (node (lf 141300197728441) (lf 1152998479011446796) (lf 141300197728441) (lf 141300197728441)) (lf 1153054011597390000) (lf 116558702215196))) (node (node (node (lf 110512261243017) (lf 131956428636256) (lf 110512261243017) (lf 110512261243017)) (node (lf 130303739076749) (lf 806237801720135700) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426882073) (lf 1062934181703254042) (lf 66526426882073) (lf 66526426882073)) (lf 139105067180253)) (node (node (lf 1270031589472165906) (lf 8264979100320919928860) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 9002857884217955877012) (lf 1112518865097424988) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 70925010329689) (lf 9445723851124390985770) (lf 70925010329689) (lf 70925010329689)) (lf 9482770504547611443392)) (node (node (lf 12953313433) (lf 8265105207707556298792) (lf 12953313433) (lf 12953313433)) (node (lf 33538661785629) (lf 6936669403027247153164) (lf 33538661785629) (lf 33538661785629)) (node (lf 139104127639725) (lf 999920069864292440) (lf 139104127639725) (lf 139104127639725)) (lf 3342673)) (node (node (lf 101716705222821) (lf 9371954901322555981888) (lf 101716705222821) (lf 101716705222821)) (node (lf 1468220762355195910) (lf 8117261028144852451348) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 1859763) (lf 136350046027806)))) (node (node (node (node (lf 1335429) (lf 116559775957036) (lf 1335429) (lf 1335429)) (node (lf 837765199746654370) (lf 9298276037806919712880) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 663565) (lf 8117504222524730900500) (lf 663565) (lf 663565)) (lf 16443547829)) (node (node (lf 10134659219) (lf 7895963151853741735960) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 846775147242684452) (lf 16040452263) (lf 16040452263)) (node (lf 68725987057693) (lf 8117414159328276348964) (lf 68725987057693) (lf 68725987057693)) (lf 141304358985951)) (node (node (lf 33537051025421) (lf 8264916051025648255006) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120705081) (lf 8117261021547782684680) (lf 8120705081) (lf 8120705081)) (node (lf 15504023779) (lf 140749300564016) (lf 15504023779) (lf 15504023779)) (lf 3293461)) (node (node (lf 8338730055520019054755) (lf 9297969755648862617644) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7084401006900703232156) (lf 8707628891700623392780) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 131407411994799) (lf 3408249))) (node (node (node (lf 10000375941) (lf 117660227125306) (lf 10000375941) (lf 10000375941)) (node (lf 33538393350181) (lf 1112473779751305228) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698569875) (lf 140747421515796) (lf 14698569875) (lf 14698569875)) (lf 141303956283577)) (node (node (lf 117110136316053) (lf 9150539907251877609496) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607919) (lf 16577331248) (lf 132504104607919) (lf 132504104607919)) (node (lf 1135028616763703452) (lf 1062939679261392932) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70927023808577)) (node (node (lf 10537312397) (lf 7896017203845363302440) (lf 10537312397) (lf 10537312397)) (node (lf 94905178124558541550665754) (lf 108860778528776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1099008066820260004) (lf 8707800060372300988486) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3260715)) (node (node (lf 125906229469349) (lf 9371909854331165917228) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325179) (lf 8707754992490189996044) (lf 17114325179) (lf 17114325179)) (lf 132507192107217) (lf 109961363914776))) (node (node (node (lf 13356032135) (lf 138551887888456) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125925) (lf 999897532962947084) (lf 130303739125925) (lf 130303739125925)) (node (lf 1108007568553951430) (lf 7674737332057157451802) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16846250171)) (node (node (lf 14429642887) (lf 6641602571436743295004) (lf 14429642887) (lf 14429642887)) (node (lf 93091568025198314593337380) (lf 16577593424) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 140202699612319) (lf 8707755008982864412714) (lf 140202699612319) (lf 140202699612319)) (lf 141304358969585)) (node (node (lf 14966579351) (lf 8855301938875533361192) (lf 14966579351) (lf 14966579351)) (node (lf 33539064504365) (lf 9445795890026731372552) (lf 33539064504365) (lf 33539064504365)) (node (lf 16846282987) (lf 8191345275000580702288) (lf 16846282987) (lf 16846282987)) (lf 3408193)) (node (node (lf 11745419427) (lf 9150666023434607001652) (lf 11745419427) (lf 11745419427)) (node (lf 17248559289) (lf 8781641047976964751372) (lf 17248559289) (lf 17248559289)) (lf 2056437) (lf 131951865233436))) (node (node (node (lf 7379454317793297612932) (lf 138553766936676) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8707655931444491223180) (lf 1112503467102568468) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526963769369) (lf 120956614574106) (lf 66526963769369) (lf 66526963769369)) (lf 141304224653533)) (node (node (lf 102815008792731) (lf 9298023790048298139676) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564857) (lf 1153057309192093790) (lf 1564857) (lf 1564857)) (node (lf 70925010313297) (lf 8117459201921619902512) (lf 70925010313297) (lf 70925010313297)) (lf 3227907)) (node (node (lf 15100780697) (lf 9371909852132142661672) (lf 15100780697) (lf 15100780697)) (node (lf 95507501207548606221221916) (lf 84671790792716) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 139104127590573) (lf 14898937944) (lf 139104127590573) (lf 139104127590573)) (lf 3162463)) (node (node (lf 6789194545579406164104) (lf 9298276011418640646208) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 117661167575174) (lf 9445426601454356086804) (lf 117661167575174) (lf 117661167575174)) (lf 8389599349) (lf 95668786282536)))) (node (node (node (node (lf 89070240841860) (lf 138550008840236) (lf 89070240841860) (lf 89070240841860)) (node (lf 1053944579064422562) (lf 806221308240166920) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1712209) (lf 8781587009179482718228) (lf 1712209) (lf 1712209)) (lf 1040503)) (node (node (lf 7748434236364146507923) (lf 9297915701458217795608) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622121) (lf 12013830180) (lf 35737416622121) (lf 35737416622121)) (node (lf 139103322218715) (lf 8117459195324550135844) (lf 139103322218715) (lf 139103322218715)) (lf 9445881521099734106334)) (node (node (lf 51129237020685) (lf 6420241649148895789096) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416622745) (lf 8117306057544056471560) (lf 12416622745) (lf 12416622745)) (node (lf 15504007331) (lf 12617187388) (lf 15504007331) (lf 15504007331)) (lf 3277083)) (node (node (lf 55528894341157) (lf 8265006130714777223212) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298023808193998979228) (lf 7674638245168773726220) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1144046262788374702) (lf 3506553))) (node (node (node (lf 1220741) (lf 136351925076026) (lf 1220741) (lf 1220741)) (node (lf 59927477755949) (lf 806241099718197260) (lf 59927477755949) (lf 59927477755949)) (node (lf 14832804051) (lf 8117306067439661121562) (lf 14832804051) (lf 14832804051)) (lf 136905708437688)) (node (node (lf 7822230220957885309074) (lf 9150593950447406153752) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1080961229026328744) (lf 1112510066856788028) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 53332690001951) (lf 122056797306916) (lf 53332690001951) (lf 53332690001951)) (lf 70926889590897)) (node (node (lf 14832345229) (lf 7822257249148155150376) (lf 14832345229) (lf 14832345229)) (node (lf 138001394393259) (lf 8707800026287440527368) (lf 138001394393259) (lf 138001394393259)) (node (lf 131407143526567) (lf 8707854103567829532742) (lf 131407143526567) (lf 131407143526567)) (lf 3211569)) (node (node (lf 6641602578041397330052) (lf 9372026947921477763116) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581121) (lf 114358605185036) (lf 1581121) (lf 1581121)) (lf 132507191877809) (lf 136349643374616))) (node (node (node (lf 9740205152082650513412) (lf 136353669906516) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103915728511141) (lf 1062947927746248716) (lf 103915728511141) (lf 103915728511141)) (node (lf 9076798001593970114710) (lf 8117504225823265783834) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70926889492541)) (node (node (lf 84122774184073) (lf 9297933718055750565916) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973625493) (lf 1112519963803762768) (lf 101716973625493) (lf 101716973625493)) (node (lf 1144037465621479582) (lf 8707800044979138199594) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 141304224751857)) (node (node (lf 10671579287) (lf 7896107275837910876200) (lf 10671579287) (lf 10671579287)) (node (lf 68723570860077) (lf 7674512144379207122956) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224444023324234498218) (lf 9445723872015111913552) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3211591)) (node (node (lf 15503515783) (lf 9298023806540972556346) (lf 15503515783) (lf 15503515783)) (node (lf 14295834757) (lf 8781650055176219508748) (lf 14295834757) (lf 14295834757)) (lf 2056439) (lf 92369580261406))) (node (node (node (lf 94568470126724) (lf 138555109113976) (lf 94568470126724) (lf 94568470126724)) (node (lf 1433647) (lf 806241100657721370) (lf 1433647) (lf 1433647)) (node (lf 14832853203) (lf 129752707727386) (lf 14832853203) (lf 14832853203)) (lf 139104664527037)) (node (node (lf 120407194820755) (lf 9298167905236374257692) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564851) (lf 17181335680) (lf 1564851) (lf 1564851)) (node (lf 12987084341976316444752) (lf 114361021104176) (lf 12987084341976316444752) (lf 12987084341976316444752)) (lf 3178761)) (node (node (lf 123155906789528) (lf 9371954888128416448552) (lf 123155906789528) (lf 123155906789528)) (node (lf 139101174472891) (lf 6493992581253686394892) (lf 139101174472891) (lf 139101174472891)) (node (lf 1135037413930598572) (lf 17180917848) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3375457)) (node (node (lf 828759099802173576) (lf 9371909869724328706120) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 48933703852103) (lf 7674611227969055965204) (lf 48933703852103) (lf 48933703852103)) (lf 8389566549) (lf 109962437656616))))) (node (node (node (node (node (lf 286725) (lf 136350717116456) (lf 286725) (lf 286725)) (node (lf 1342104577880981547) (lf 9371954913417183887446) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 13490512009) (lf 96766955749396) (lf 13490512009) (lf 13490512009)) (lf 16712114405)) (node (node (lf 11745353863) (lf 9150287705672744402968) (lf 11745353863) (lf 11745353863)) (node (lf 12819243183) (lf 135800021516314) (lf 12819243183) (lf 12819243183)) (node (lf 14967070875) (lf 93469494558756) (lf 14967070875) (lf 14967070875)) (lf 9445872513899808129212)) (node (node (lf 981886983952629915) (lf 9298275991627431346204) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2023615) (lf 7674476113383164837896) (lf 2023615) (lf 2023615)) (node (lf 15101321425) (lf 8191345257408394657840) (lf 15101321425) (lf 15101321425)) (lf 3195149)) (node (node (lf 2885984291) (lf 9298275998224501112872) (lf 2885984291) (lf 2885984291)) (node (lf 139101174472885) (lf 8707601870102859120652) (lf 139101174472885) (lf 139101174472885)) (node (lf 1648386740367253550) (lf 130856648556636) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3195245))) (node (node (node (lf 1409392645) (lf 105565196386356) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416811) (lf 846775145363636232) (lf 59926672416811) (lf 59926672416811)) (node (lf 16107962577) (lf 8191345242015231868948) (lf 16107962577) (lf 16107962577)) (lf 2023655)) (node (node (lf 83418980840616371454885892) (lf 8264916047727113371672) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 62126769446953) (lf 936847140192911402) (lf 62126769446953) (lf 62126769446953)) (node (lf 139103322218709) (lf 8191291207615796346916) (lf 139103322218709) (lf 139103322218709)) (lf 2105473)) (node (node (lf 10537361549) (lf 9297933724652820332584) (lf 10537361549) (lf 10537361549)) (node (lf 12416524441) (lf 7674638242969750470664) (lf 12416524441) (lf 12416524441)) (node (lf 15906676963) (lf 122058407919676) (lf 15906676963) (lf 15906676963)) (lf 3195173)) (node (node (lf 95119098552483) (lf 9150485875051465343020) (lf 95119098552483) (lf 95119098552483)) (node (lf 8523341855) (lf 8707655913298387664908) (lf 8523341855) (lf 8523341855)) (lf 70926084202577) (lf 3416479))) (node (node (node (lf 10134560903) (lf 123158187999296) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723149) (lf 1112497969007476748) (lf 59927477723149) (lf 59927477723149)) (node (lf 134705007206549) (lf 792718202718519322) (lf 134705007206549) (lf 134705007206549)) (lf 17114833147)) (node (node (lf 10671562903) (lf 7895918118056491204636) (lf 10671562903) (lf 10671562903)) (node (lf 483379) (lf 1112503470458011718) (lf 483379) (lf 483379)) (node (lf 1576329145255452702) (lf 8117360119431282688042) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 70926889394241)) (node (node (lf 121508719730829) (lf 9150422822457658785832) (lf 121508719730829) (lf 121508719730829)) (node (lf 9224218816401005428890) (lf 120955406614536) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1108012517094375590) (lf 140750776959046) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391803)) (node (node (lf 8412526040113757855876) (lf 9297996781644673400884) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17248559295) (lf 999876089399148556) (lf 17248559295) (lf 17248559295)) (lf 1153054011731837104) (lf 98966515908636))) (node (node (node (lf 110511187370119) (lf 138552827412566) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304007577741) (lf 1153057303689166860) (lf 130304007577741) (lf 130304007577741)) (node (lf 53332287348761) (lf 990876586591584282) (lf 53332287348761) (lf 53332287348761)) (lf 114852675792889672658288700)) (node (node (lf 12416393353) (lf 9297969746852769595420) (lf 12416393353) (lf 12416393353)) (node (lf 9002857885867424759972) (lf 1112511168515915868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332690051153) (lf 1062942977796276266) (lf 53332690051153) (lf 53332690051153)) (lf 9482770506747171700960)) (node (node (lf 10671595673) (lf 8265096200508301541416) (lf 10671595673) (lf 10671595673)) (node (lf 35738221912093) (lf 8781316788803793485836) (lf 35738221912093) (lf 35738221912093)) (node (lf 132507057873069) (lf 140751448047696) (lf 132507057873069) (lf 132507057873069)) (lf 3211601)) (node (node (lf 97318121824421) (lf 8855446067257749012544) (lf 97318121824421) (lf 97318121824421)) (node (lf 125358554284164) (lf 6936669407425293664276) (lf 125358554284164) (lf 125358554284164)) (lf 2056403) (lf 117658348077086)))) (node (node (node (node (lf 1161947396767268868) (lf 102266124582956) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 129204361732267) (lf 9298276029010826690656) (lf 129204361732267) (lf 129204361732267)) (node (lf 1917146) (lf 108861583835156) (lf 1917146) (lf 1917146)) (lf 16980549845)) (node (node (lf 1425566) (lf 7084306412609045069848) (lf 1425566) (lf 1425566)) (node (lf 12819226795) (lf 1062947928685772826) (lf 12819226795) (lf 12819226795)) (node (lf 1810525) (lf 8117360116132747804708) (lf 1810525) (lf 1810525)) (lf 70927023726687)) (node (node (lf 15944730714125) (lf 7822176178857304195102) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653869361316282518) (lf 8117233999950018412552) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 17248821469) (lf 122057602613296) (lf 17248821469) (lf 17248821469)) (lf 3178773)) (node (node (lf 11476983971) (lf 6862999537914772619308) (lf 11476983971) (lf 11476983971)) (node (lf 139100905971885) (lf 7674611223571009454092) (lf 139100905971885) (lf 139100905971885)) (node (lf 140203907735783) (lf 130857722298476) (lf 140203907735783) (lf 140203907735783)) (lf 3482023))) (node (node (node (lf 10000343173) (lf 138550545711156) (lf 10000343173) (lf 10000343173)) (node (lf 33538124898317) (lf 16577003528) (lf 33538124898317) (lf 33538124898317)) (node (lf 14295916691) (lf 9445723839029763080212) (lf 14295916691) (lf 14295916691)) (lf 13872528070710259515448)) (node (node (lf 117110136283283) (lf 8265006119719660945432) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751783085) (lf 846775148047990832) (lf 106114751783085) (lf 106114751783085)) (node (lf 1135030266232520916) (lf 9445669804630327558180) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 70927023841345)) (node (node (lf 121506572230805) (lf 9297942731852075089960) (lf 121506572230805) (lf 121506572230805)) (node (lf 1531963) (lf 846751502642413576) (lf 1531963) (lf 1531963)) (node (lf 134706081079461) (lf 936857580050448454) (lf 134706081079461) (lf 134706081079461)) (lf 3162411)) (node (node (lf 95119098552453) (lf 9150539918246993887276) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114341567) (lf 7674737324360576057356) (lf 17114341567) (lf 17114341567)) (lf 62129722499121) (lf 3383707))) (node (node (node (lf 1368199) (lf 139650862661696) (lf 1368199) (lf 1368199)) (node (lf 130304007577771) (lf 135799081992204) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232775721031) (lf 8117414153830718210074) (lf 52232775721031) (lf 52232775721031)) (lf 17114816747)) (node (node (lf 14429642899) (lf 8264898035527627112476) (lf 14429642899) (lf 14429642899)) (node (lf 1466515) (lf 990906279244038224) (lf 1466515) (lf 1466515)) (node (lf 140202833862815) (lf 8707709972986590625834) (lf 140202833862815) (lf 140202833862815)) (lf 141304359002353)) (node (node (lf 12819095707) (lf 7896071247040891846696) (lf 12819095707) (lf 12819095707)) (node (lf 35738222026797) (lf 129751499767816) (lf 35738222026797) (lf 35738222026797)) (node (lf 16846266603) (lf 1062963868517204048) (lf 16846266603) (lf 16846266603)) (lf 3277117)) (node (node (lf 11745435815) (lf 8855392017465150701620) (lf 11745435815) (lf 11745435815)) (node (lf 12953559217) (lf 8191345237617185357836) (lf 12953559217) (lf 12953559217)) (lf 1007733) (lf 117658213859356))) (node (node (node (lf 756688309476966532) (lf 136354475212896) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130304812884109) (lf 806241100255068180) (lf 130304812884109) (lf 130304812884109)) (node (lf 66526963769429) (lf 1071941381092212762) (lf 66526963769429) (lf 66526963769429)) (lf 139105067180221)) (node (node (lf 1270046982769180699) (lf 8855274910680699322396) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 516153) (lf 1153057309057876060) (lf 516153) (lf 516153)) (node (lf 70925010329681) (lf 140748897910826) (lf 70925010329681) (lf 70925010329681)) (lf 9482761497348356702400)) (node (node (lf 15100797081) (lf 8486466136592473571368) (lf 15100797081) (lf 15100797081)) (node (lf 68723570810925) (lf 693631314334793740) (lf 68723570810925) (lf 68723570810925)) (node (lf 139104396091621) (lf 14764703832) (lf 139104396091621) (lf 139104396091621)) (lf 3359063)) (node (node (lf 97318121808009) (lf 9150666030031676768320) (lf 97318121808009) (lf 97318121808009)) (node (lf 118210990497927) (lf 84672327663636) (lf 118210990497927) (lf 118210990497927)) (lf 1728691) (lf 138549069316126)))) (node (node (node (node (lf 1204359) (lf 117659287601196) (lf 1204359) (lf 1204359)) (node (lf 1053937981860438178) (lf 9372063014101892137072) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 893021) (lf 8191291198819703324692) (lf 893021) (lf 893021)) (lf 16443416757)) (node (node (lf 10403094675) (lf 8264898033328603856920) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 936847139790258212) (lf 16040583343) (lf 16040583343)) (node (lf 6241820701) (lf 103365099356196) (lf 6241820701) (lf 6241820701)) (lf 141304358887647)) (node (node (lf 51129237069837) (lf 9371720695450234617886) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639529) (lf 84671522357256) (lf 8120639529) (lf 8120639529)) (node (lf 15772459235) (lf 8117459208518689669180) (lf 15772459235) (lf 15772459235)) (lf 3162395)) (node (node (lf 1351717) (lf 7084387488397454164012) (lf 1351717) (lf 1351717)) (node (lf 9298023808194401697964) (lf 8781415867995595816972) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 140203773452463) (lf 3424633))) (node (node (node (lf 11074117765) (lf 123157785346106) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 806234502648332300) (lf 26941055082509) (lf 26941055082509)) (node (lf 981902380739747986) (lf 9445795896623801139220) (lf 981902380739747986) (lf 981902380739747986)) (lf 140754200477940)) (node (node (lf 117110136348821) (lf 8265105198911463276568) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030833321) (lf 891816092325429308) (lf 132503030833321) (lf 132503030833321)) (node (lf 1135030266232471708) (lf 120957285662756) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70927023743073)) (node (node (lf 12684861589) (lf 8264952085320225423400) (lf 12684861589) (lf 12684861589)) (node (lf 105016045559979) (lf 8117504215927661133832) (lf 105016045559979) (lf 105016045559979)) (node (lf 1892455) (lf 990900775847395398) (lf 1892455) (lf 1892455)) (lf 3309867)) (node (node (lf 99517413499013) (lf 9150593961442522431532) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819226783) (lf 8781541968785162420236) (lf 12819226783) (lf 12819226783)) (lf 132507192107185) (lf 116558433779736))) (node (node (node (lf 1122313) (lf 139651399532616) (lf 1122313) (lf 1122313)) (node (lf 103915460059277) (lf 1112511163147206668) (lf 103915460059277) (lf 103915460059277)) (node (lf 1108007568553951382) (lf 108861986488346) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16846119099)) (node (node (lf 1253401) (lf 6862963500321660567580) (lf 1253401) (lf 1253401)) (node (lf 93091568025198314593337364) (lf 1062963873282097232) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 140202699579551) (lf 8117504234619358806058) (lf 140202699579551) (lf 140202699579551)) (lf 141304358969537)) (node (node (lf 1564831) (lf 9298023796645367906344) (lf 1564831) (lf 1564831)) (node (lf 33539064504349) (lf 5682263784414951669772) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040943787) (lf 120960238452816) (lf 16040943787) (lf 16040943787)) (lf 3522881)) (node (node (lf 15503515811) (lf 9298239976024551850036) (lf 15503515811) (lf 15503515811)) (node (lf 17248559281) (lf 9445723834631716569100) (lf 17248559281) (lf 17248559281)) (lf 2007267) (lf 136349911810076))) (node (node (node (lf 1155085) (lf 136355548954736) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486540) (lf 1062947928283119636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526426767385) (lf 8707854079378573721626) (lf 66526426767385) (lf 66526426767385)) (lf 141304224653501)) (node (node (lf 120407194837147) (lf 8265105201110486532124) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515687) (lf 15839158380) (lf 1515687) (lf 1515687)) (node (lf 70925010280529) (lf 108863462883376) (lf 70925010280529) (lf 70925010280529)) (lf 3260675)) (node (node (lf 15101075613) (lf 8486511172588747358248) (lf 15101075613) (lf 15101075613)) (node (lf 95509714830349899919622172) (lf 8781343810401557757964) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1135039063399416036) (lf 1153043558988234840) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3211615)) (node (node (lf 828759099802173604) (lf 9372062987713613070400) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 126457260597382) (lf 7674584206371291693076) (lf 126457260597382) (lf 126457260597382)) (lf 8121131109) (lf 98967321215016)))) (node (node (node (node (lf 1089541) (lf 139649520484396) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 806225706286743560) (lf 1417261) (lf 1417261)) (node (lf 1513271053890756680) (lf 9445669795834234535956) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 974951)) (node (node (lf 1220629) (lf 9371702677753190219800) (lf 1220629) (lf 1220629)) (node (lf 62125695688745) (lf 16577232932) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709890977949) (lf 108862657576996) (lf 123709890977949) (lf 123709890977949)) (lf 9445881521099734106302)) (node (node (lf 51131384569877) (lf 6641602578033813061672) (lf 51131384569877) (lf 51131384569877)) (node (lf 16711622837) (lf 90169080578056) (lf 16711622837) (lf 16711622837)) (node (lf 15772442787) (lf 1071960072789884988) (lf 15772442787) (lf 15772442787)) (lf 3293467)) (node (node (lf 88253503491431971867082756) (lf 8855301941074556616748) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592315) (lf 792710506137124876) (lf 4362592315) (lf 4362592315)) (lf 1144046262788341934) (lf 3187075))) (node (node (node (lf 1351813) (lf 138550948364346) (lf 1351813) (lf 1351813)) (node (lf 59926672416781) (lf 1112485874379390988) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510330785941) (lf 90170288537626) (lf 121510330785941) (lf 121510330785941)) (lf 140754200477880)) (node (node (lf 7822230218758660702340) (lf 9298167903037351002136) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1080969475564880044) (lf 12617932860) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 69825498701855) (lf 129753378816036) (lf 69825498701855) (lf 69825498701855)) (lf 70926889590881)) (node (node (lf 14832607389) (lf 7896044225443127574568) (lf 14832607389) (lf 14832607389)) (node (lf 105015911211163) (lf 8781587002582412951560) (lf 105015911211163) (lf 105015911211163)) (node (lf 127008828350631) (lf 8781641079862801956934) (lf 127008828350631) (lf 127008828350631)) (lf 3309873)) (node (node (lf 8412526040113757855906) (lf 9372062976718496792620) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 70922862567473) (lf 8707800028486463782924) (lf 70922862567473) (lf 70922862567473)) (lf 141303419347153) (lf 86871887822876))) (node (node (node (lf 79791760605869319544422404) (lf 138552693194836) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318390243469) (lf 1112518859728715788) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287348821) (lf 8191291202118238208026) (lf 53332287348821) (lf 53332287348821)) (lf 70926889361469)) (node (node (lf 10268893321) (lf 6862999529118679597084) (lf 10268893321) (lf 10268893321)) (node (lf 103915996881045) (lf 135804450734168) (lf 103915996881045) (lf 103915996881045)) (node (lf 1144037465621446814) (lf 8781587021274110623786) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141304224751809)) (node (node (lf 12819095707) (lf 9150485872852442087464) (lf 12819095707) (lf 12819095707)) (node (lf 68723570860061) (lf 666609716570521612) (lf 68723570860061) (lf 68723570860061)) (node (lf 1941613) (lf 122059750096976) (lf 1941613) (lf 1941613)) (lf 3227975)) (node (node (lf 8486285992611741450374) (lf 9298059835337991585850) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15369674885) (lf 129751768203276) (lf 15369674885) (lf 15369674885)) (lf 2023651) (lf 94568603549726))) (node (node (node (lf 10470137988) (lf 139654620758136) (lf 10470137988) (lf 10470137988)) (node (lf 61026184060971) (lf 846775146571595802) (lf 61026184060971) (lf 61026184060971)) (node (lf 16846135515) (lf 140747824168986) (lf 16846135515) (lf 16846135515)) (lf 139104127525053)) (node (node (lf 120409073901723) (lf 9371954881531346681884) (lf 120409073901723) (lf 120409073901723)) (node (lf 1466535) (lf 17181892736) (lf 1466535) (lf 1466535)) (node (lf 123710025212113) (lf 8707800048277673082928) (lf 123710025212113) (lf 123710025212113)) (lf 3211529)) (node (node (lf 1008911880251736216) (lf 9298185926231953539112) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 139100906021045) (lf 6936714439023520940044) (lf 139100906021045) (lf 139100906021045)) (node (lf 1135039063399366828) (lf 122060555403356) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3490145)) (node (node (lf 828759099802157192) (lf 8265105231896812109908) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 44535120453641) (lf 8117333085738890510356) (lf 44535120453641) (lf 44535120453641)) (lf 8389566517) (lf 116559507521576))))) (node (node (node (node (node (lf 155655) (lf 138549740404776) (lf 155655) (lf 155655)) (node (lf 1342104577746755618) (lf 9150666047623862812768) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 14027399305) (lf 8117414150532183326740) (lf 14027399305) (lf 14027399305)) (lf 16712114389)) (node (node (lf 11678236806) (lf 6346436649659320827928) (lf 11678236806) (lf 11678236806)) (node (lf 16040468655) (lf 1112510064575086618) (lf 16040468655) (lf 16040468655)) (node (lf 14698569883) (lf 8707628904894762926116) (lf 14698569883) (lf 14698569883)) (lf 9335178535360133824700)) (node (node (lf 981886983818403986) (lf 9372062967922403770396) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1368215) (lf 76974940848136) (lf 1368215) (lf 1368215)) (node (lf 17248821471) (lf 120958090969136) (lf 17248821471) (lf 17248821471)) (lf 3244301)) (node (node (lf 11208532131) (lf 9372062974519473537064) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472877) (lf 8781388846397831544844) (lf 139101174472877) (lf 139101174472877)) (node (lf 13503584177088541540398) (lf 140752253354076) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3285391))) (node (node (node (lf 2483134469) (lf 117659824472116) (lf 2483134469) (lf 2483134469)) (node (lf 33538124898341) (lf 1112492471180820488) (lf 33538124898341) (lf 33538124898341)) (node (lf 5839167571) (lf 120956211920916) (lf 5839167571) (lf 5839167571)) (lf 2023639)) (node (node (lf 83418980840616371656237060) (lf 9150359763266782461976) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 91882494649641645491191848) (lf 1112511165160472618) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 123709890928797) (lf 114360215797796) (lf 123709890928797) (lf 123709890928797)) (lf 70927023841401)) (node (node (lf 12684861595) (lf 7895990182247599030312) (lf 12684861595) (lf 12684861595)) (node (lf 16711622825) (lf 8117360100739585015816) (lf 16711622825) (lf 16711622825)) (node (lf 130307497681061) (lf 129754989428796) (lf 130307497681061) (lf 130307497681061)) (lf 3227941)) (node (node (lf 99517413499043) (lf 9298059827641410191404) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575611) (lf 8117414146134136815628) (lf 12953575611) (lf 12953575611)) (lf 70926084202545) (lf 3441021))) (node (node (node (lf 11208302727) (lf 131954281152576) (lf 11208302727) (lf 11208302727)) (node (lf 97318390292645) (lf 936847138179645452) (lf 97318390292645) (lf 97318390292645)) (node (lf 16443416725) (lf 8117360110635189665818) (lf 16443416725) (lf 16443416725)) (lf 16980599019)) (node (node (lf 10268893319) (lf 8264852999531353325596) (lf 10268893319) (lf 10268893319)) (node (lf 1482931) (lf 13289021510) (lf 1482931) (lf 1482931)) (node (lf 140202833862875) (lf 8707655929791062081578) (lf 140202833862875) (lf 140202833862875)) (lf 70926621089889)) (node (node (lf 8117414155484147122316) (lf 9297996775047603634216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9224227823600260169882) (lf 8707854069482969071624) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1108016365720617126) (lf 990906273405534288) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3522875)) (node (node (lf 1368103) (lf 8265006135112823734324) (lf 1368103) (lf 1368103)) (node (lf 106115557171377) (lf 9395961868) (lf 106115557171377) (lf 106115557171377)) (lf 1085498367919390896) (lf 102265050841116))) (node (node (node (lf 92919001325701) (lf 139652339056726) (lf 92919001325701) (lf 92919001325701)) (node (lf 103915460010125) (lf 806229005626982420) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526426882121) (lf 999883785980543002) (lf 66526426882121) (lf 66526426882121)) (lf 114852675792889672121417788)) (node (node (lf 828746454143238280) (lf 7084387479601361141788) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9002857885867424759956) (lf 14765416540) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 70925010329693) (lf 120957688315946) (lf 70925010329693) (lf 70925010329693)) (lf 9482770506747171569856)) (node (node (lf 12953313437) (lf 8855392010868080934952) (lf 12953313437) (lf 12953313437)) (node (lf 68723839311917) (lf 9445399575458545303564) (lf 68723839311917) (lf 68723839311917)) (node (lf 139104127639781) (lf 8781713142954398154832) (lf 139104127639781) (lf 139104127639781)) (lf 3244369)) (node (node (lf 92919941079177) (lf 9150593972437638709312) (lf 92919941079177) (lf 92919941079177)) (node (lf 15302557828) (lf 7674539170375017906196) (lf 15302557828) (lf 15302557828)) (lf 2056371) (lf 123155906297886)))) (node (node (node (node (lf 1106053) (lf 105564659515436) (lf 1106053) (lf 1106053)) (node (lf 129205167038635) (lf 9372063005305799114848) (lf 129205167038635) (lf 129205167038635)) (node (lf 761937) (lf 8707754996888236507156) (lf 761937) (lf 761937)) (lf 16980549813)) (node (node (lf 11678236806) (lf 7379454317788934766616) (lf 11678236806) (lf 11678236806)) (node (lf 131404458746027) (lf 806237802793877540) (lf 131404458746027) (lf 131404458746027)) (node (lf 68725987057749) (lf 96768029491236) (lf 68725987057749) (lf 68725987057749)) (lf 115457138711704186634747966)) (node (node (lf 33537051025429) (lf 8264898036627138740254) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515577) (lf 81372987424776) (lf 1515577) (lf 1515577)) (node (lf 17248821457) (lf 129754184122416) (lf 17248821457) (lf 17248821457)) (lf 3195157)) (node (node (lf 15235080355) (lf 7084360466799689891884) (lf 15235080355) (lf 15235080355)) (node (lf 139100905971869) (lf 8117333081340843999244) (lf 139100905971869) (lf 139100905971869)) (node (lf 132507192058031) (lf 140753327095916) (lf 132507192058031) (lf 132507192058031)) (lf 3252619))) (node (node (node (lf 11074084997) (lf 105565599039546) (lf 11074084997) (lf 11074084997)) (node (lf 59927477723179) (lf 806225706555179020) (lf 59927477723179) (lf 59927477723179)) (node (lf 14698602707) (lf 122055723565076) (lf 14698602707) (lf 14698602707)) (lf 113643749955258445950812216)) (node (node (lf 117108525703317) (lf 7896161310237346398232) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030849709) (lf 1112510066051481648) (lf 132503030849709) (lf 132503030849709)) (node (lf 1008927827197329564) (lf 990882084149723172) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 70927023808625)) (node (node (lf 121506572230797) (lf 9371729708147047514152) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064422427) (lf 8117414143935113560072) (lf 33539064422427) (lf 33539064422427)) (node (lf 15906676901) (lf 8117504250012521594950) (lf 15906676901) (lf 15906676901)) (lf 3195179)) (node (node (lf 125905692598437) (lf 8265105209906579554348) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325103) (lf 8117459182130410602508) (lf 12819325103) (lf 12819325103)) (lf 70926083956785) (lf 3539327))) (node (node (node (lf 1630343) (lf 117661166649416) (lf 1630343) (lf 1630343)) (node (lf 103915460059301) (lf 990890333708189708) (lf 103915460059301) (lf 103915460059301)) (node (lf 103367511432038939215151126) (lf 103364428267546) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17114816731)) (node (node (lf 10671546503) (lf 8855193845887406506012) (lf 10671546503) (lf 10671546503)) (node (lf 1482805) (lf 1112510068198965328) (lf 1482805) (lf 1482805)) (node (lf 140202699612375) (lf 7674737340853250474026) (lf 140202699612375) (lf 140202699612375)) (lf 141304359002337)) (node (node (lf 14966579355) (lf 8265006128515753967656) (lf 14966579355) (lf 14966579355)) (node (lf 35738222026781) (lf 130851011411976) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906726059) (lf 1071971067906162768) (lf 15906726059) (lf 15906726059)) (lf 3309885)) (node (node (lf 11342766215) (lf 8265105214304626065460) (lf 11342766215) (lf 11342766215)) (node (lf 17248559293) (lf 120955675049996) (lf 17248559293) (lf 17248559293)) (lf 1007715) (lf 123155772080156))) (node (node (node (lf 900803497552822404) (lf 138553498501216) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 6936768500368374268044) (lf 846775146168942612) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53332287332377) (lf 1153006175592841242) (lf 53332287332377) (lf 53332287332377)) (lf 141304224719085)) (node (node (lf 1270046982634954770) (lf 9150422815860589019164) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 516119) (lf 14899634270) (lf 516119) (lf 516119)) (node (lf 53332555800657) (lf 103365904662576) (lf 53332555800657) (lf 53332555800657)) (lf 3162371)) (node (node (lf 15101075615) (lf 8855401018067335692328) (lf 15101075615) (lf 15101075615)) (node (lf 68723570810909) (lf 8117261023746805940236) (lf 68723570810909) (lf 68723570810909)) (node (lf 132507057823917) (lf 1062970465587003480) (lf 132507057823917) (lf 132507057823917)) (lf 3178841)) (node (node (lf 101716168319113) (lf 9298239982621621616704) (lf 101716168319113) (lf 101716168319113)) (node (lf 127008023044231) (lf 8707556838504631844884) (lf 127008023044231) (lf 127008023044231)) (lf 9224480056518695862450) (lf 139648580960286)))) (node (node (node (node (lf 1335431) (lf 123156845821996) (lf 1335431) (lf 1335431)) (node (lf 1053944579064430763) (lf 9372081028500401651824) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 761869) (lf 114359142055956) (lf 761869) (lf 761869)) (lf 9298276040562678857908)) (node (node (lf 14161191059) (lf 8412471985918548705304) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651750) (lf 1112503468176310308) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 68725718556701) (lf 8707709969688055742500) (lf 68725718556701) (lf 68725718556701)) (lf 141304358887615)) (node (node (lf 51131384569883) (lf 9150539910550412492830) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953526453) (lf 8707556831907562078216) (lf 12953526453) (lf 12953526453)) (node (lf 15369789603) (lf 114361826410556) (lf 15369789603) (lf 15369789603)) (lf 3195163)) (node (node (lf 55528357437477) (lf 8855274919476792344620) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808194401697948) (lf 6936768482219049484300) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1144046262788374758) (lf 3449251))) (node (node (node (lf 1155205) (lf 126456320278586) (lf 1155205) (lf 1155205)) (node (lf 59926672416805) (lf 806237801183264780) (lf 59926672416805) (lf 59926672416805)) (node (lf 1744981) (lf 7674584209669826576410) (lf 1744981) (lf 1744981)) (lf 1153058410315284664)) (node (node (lf 6641530511650192507012) (lf 9150548914451132366872) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607913) (lf 1112497972228702268) (lf 132504104607913) (lf 132504104607913)) (node (lf 1826911) (lf 8707854084876131860516) (lf 1826911) (lf 1826911)) (lf 70927023743041)) (node (node (lf 14832345237) (lf 8855247895680004816936) (lf 14832345237) (lf 14832345237)) (node (lf 105016045559963) (lf 8191291192222633558024) (lf 105016045559963) (lf 105016045559963)) (node (lf 13208400242012121219110) (lf 8191345269503022563398) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3326251)) (node (node (lf 125906229502117) (lf 9298167914032467279916) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 8117504218126684389388) (lf 17114325167) (lf 17114325167)) (lf 141303419363537) (lf 117657945423896))) (node (node (node (lf 22541666164743) (lf 117661971955796) (lf 22541666164743) (lf 22541666164743)) (node (lf 130304812884139) (lf 12013633548) (lf 130304812884139) (lf 130304812884139)) (node (lf 1108003719927611542) (lf 8707755000186771390490) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2072701)) (node (node (lf 48929945329673) (lf 7084324429206577840156) (lf 48929945329673) (lf 48929945329673)) (node (lf 103916265447589) (lf 1112518864292118608) (lf 103916265447589) (lf 103916265447589)) (node (lf 1144037465621479638) (lf 8191291210914331230250) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 141304358904001)) (node (node (lf 1826975) (lf 9371810772940340330536) (lf 1826975) (lf 1826975)) (node (lf 68723570860085) (lf 6493920523659648335884) (lf 68723570860085) (lf 68723570860085)) (node (lf 15772442795) (lf 8707854109065387671632) (lf 15772442795) (lf 15772442795)) (lf 3547567)) (node (node (lf 11745419399) (lf 9372026952319524274228) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595545776) (lf 122055186694156) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 2007251) (lf 138548935098396))) (node (node (node (lf 1206988891270258692) (lf 138554572243056) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 8707709974640019669132) (lf 1112518860265586708) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103971162662587912732344344) (lf 9445723842328297963546) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 141304224522429)) (node (node (lf 120407060603027) (lf 9371909845535072895004) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515671) (lf 16577822828) (lf 1515671) (lf 1515671)) (node (lf 106390194929471084095537232) (lf 8707755012281399296048) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3318163)) (node (node (lf 15101075609) (lf 9150593959243499175976) (lf 15101075609) (lf 15101075609)) (node (lf 106115557187765) (lf 9445426597056309575692) (lf 106115557187765) (lf 106115557187765)) (node (lf 1080994218402152620) (lf 15838576728) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3277151)) (node (node (lf 792726454291169416) (lf 9372081002112122585152) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 126458200121478) (lf 8117306064141126238228) (lf 126458200121478) (lf 126458200121478)) (lf 8121131093) (lf 102265856147496)))) (node (node (node (node (lf 872488965) (lf 102266258800686) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 806229004821676040) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353737) (lf 990873288056700948) (lf 132506252353737) (lf 132506252353737)) (lf 974935)) (node (node (lf 83417800140907063963435012) (lf 7379472332187444281368) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62126769446959) (lf 1062947929356861476) (lf 62126769446959) (lf 62126769446959)) (node (lf 139103053766869) (lf 8707755005684329529380) (lf 139103053766869) (lf 139103053766869)) (lf 9445881521099733975230)) (node (node (lf 51131384569869) (lf 7895981175048344272936) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953526441) (lf 7674611221371986198536) (lf 12953526441) (lf 12953526441)) (node (lf 1053968771944571042) (lf 120958896275516) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3326235)) (node (node (lf 88255274414894044227608610) (lf 9298023798844391161900) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523358271) (lf 8117360102938608271372) (lf 8523358271) (lf 8523358271)) (lf 1144045712696983726) (lf 3219847))) (node (node (node (lf 1105927) (lf 139650460008506) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 846775145632071692) (lf 33538124849165) (lf 33538124849165)) (node (lf 14295916693) (lf 7674611231267590848538) (lf 14295916693) (lf 14295916693)) (lf 8523849851)) (node (node (lf 7822230220957683957892) (lf 9371954879332323426328) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1080969475564880040) (lf 16577429564) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 69825364418591) (lf 140748495257636) (lf 69825364418591) (lf 69825364418591)) (lf 70926889590849)) (node (node (lf 103914386137229) (lf 8264979106917989695528) (lf 103914386137229) (lf 103914386137229)) (node (lf 7010609527555859234970) (lf 9445669789237164769288) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 131407143297191) (lf 122059079008326) (lf 131407143297191) (lf 131407143297191)) (lf 3391797)) (node (node (lf 8412490009117514285188) (lf 7084387492795500675124) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806492703664705601592) (lf 8781587004781436207116) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 141303419347121) (lf 92369446043676))) (node (node (node (lf 9740205152083657170950) (lf 123159664394326) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 130304007577765) (lf 1071955127001006092) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526426882133) (lf 114359544709146) (lf 66526426882133) (lf 66526426882133)) (lf 68726792364093)) (node (node (lf 10268876937) (lf 7084360458003596869660) (lf 10268876937) (lf 10268876937)) (node (lf 134702859460773) (lf 135804584968280) (lf 134702859460773) (lf 134702859460773)) (node (lf 1144036915530088606) (lf 9445669807928862441514) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 141304224686305)) (node (node (lf 14966579355) (lf 9298059825442386935848) (lf 14966579355) (lf 14966579355)) (node (lf 35738221977645) (lf 8117234002149041668108) (lf 35738221977645) (lf 35738221977645)) (node (lf 68726792429613) (lf 9445732879214366670928) (lf 68726792429613) (lf 68726792429613)) (lf 3260743)) (node (node (lf 1384489) (lf 9150539925943575281722) (lf 1384489) (lf 1384489)) (node (lf 15302557896) (lf 130851279847436) (lf 15302557896) (lf 15302557896)) (lf 2023635) (lf 95668115193886))) (node (node (node (lf 11543879812) (lf 139654889193596) (lf 11543879812) (lf 11543879812)) (node (lf 11879702699) (lf 1112492472388780058) (lf 11879702699) (lf 11879702699)) (node (lf 14832853147) (lf 6494019616045590200356) (lf 14832853147) (lf 14832853147)) (lf 9445872513900345131228)) (node (node (lf 120409073868947) (lf 9150666010240467468316) (lf 120409073868947) (lf 120409073868947)) (node (lf 1466519) (lf 6051162634893771505672) (lf 1466519) (lf 1466519)) (node (lf 141302345490653) (lf 8781587024572645507120) (lf 141302345490653) (lf 141302345490653)) (lf 3227913)) (node (node (lf 123158188507292) (lf 9150620980841263448104) (lf 123158188507292) (lf 123158188507292)) (node (lf 139100906021037) (lf 7674584201973245181964) (lf 139100906021037) (lf 139100906021037)) (node (lf 1957999) (lf 8707863122861712195676) (lf 1957999) (lf 1957999)) (lf 3514795)) (node (node (lf 1400875) (lf 9150548947436481200212) (lf 1400875) (lf 1400875)) (node (lf 48933166964745) (lf 8707628896098669903892) (lf 48933166964745) (lf 48933166964745)) (lf 7852564533) (lf 117659019165736))))))
set_option maxRecDepth 524288 in
private def p22648 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x114a22dc62708b51156313845488b3189c22c45e18bc2391a6fac2531be93b2613f8ec7829602323bbc7870eed3b1601e84411d8714c41f34d9388fa364a760c02f0312006a75dc2471d753afe141830c8f131de43c44ebd88120f8a75dc27f0312084c6f98559068602322c2c68d0b09354e23c85011aa50116022804706193ae601080d700b13ade09d8eb5805601f2759c0590e031d44380460b8c161a02722c509084907160208e44837b071400981bc9d630134149808a9d5f182c3434ead8856122a6c9c47b0bdd0ec66c98e8d1bca0d142a983b09d571bdc38e47178f3e1c5a746c2911d1939be2ab8e6e9d53071474182748e0b1e7c3824ea7835e07da752c03d07c53a8e1648d9298e300540444b7198e22f3408b8b7098e3044c08f8c709d43052c7274e9f8c9e1a7a4c2c98512f21ac44c44e9d851a0c3274dc043005a01b21d8c697052a166a1a1c2c907620d0a74cc5031c513a5e2f185530a8a167a74ac84d108a1ac44244e1d8c4e3872735ce6b01193a4e164834288af189c22b4e918ab217ba747c17f02f60c841eb4e8d8aaa166a745c017037d39ce14885551ce51c3e37e80618f3e1c3a02fc0610002017a743ce8709593a261dc869e9d0f1104742c43b1cf11c463c7871089bf137c26c80890852012c22b4e8383120702740c557081939fe2ac85570bdd39f6021808a9c4711e47114e7b808600ac0384e79881a39de2a985510bdd39d632e8d3a9ce7086c00b808e9cab070416d830c9c1b11e472a8e0d09b539c628584209cdf064410d4e6d8baa178c3434e6b8b161032734c03504a2020a733c64b06811d263cf87489c4b251c1a589388e5b0174712872c8f571eac0c14e658a1e38a2731c0e1061a17b422b4e6184a237323a6c7870e99397e00b808a9cbb1cb43ce87389cb715542064e599c92003c0444e5788f2136a72ac4790d2a13fc26d4e53852215546f94e518c1a1a02727c0951bd9393602180889c97155410d4e49827601f226fc6270c46137a723c2fd0bd6150a722c01f00b51c6e3c3871a9c87062413c4e418b72166a71fc189043538f6024840507e938ee1278189037d0f161e283d30619360616682cb0035357e71a808e9ab71bb42c886e68e7b1de439e4d5382ae136227ac4f51aa613a42778d809aa713d46ad84e31abd13d627584f509e2354a71cc03b08860f8271bc54f081938d60a88155061938ce01883e29c6300f41f24e2f881613622c4c589081938b606684549c03188c1d98e008d3f188c34f4e2b864e07ea19fc2c9067d38a62db84249c4f10fc2f74e258f3a1bea711c50109610cfe1d8833e9c430eb41eb4e118e0e016c37fc78f0dfd371e3108dc68c7b188431e47ab863e01b23c2ce110f551cfe5d184191a1d18e63cf87848667188431c42d58e7e0b52162c2c501d20cca70fc2c506651eb63d687aa8e6b1de439a82049c3b10a422b47558eaa1d5c3d447438f5a1d0a70dc1d10a8918de31086369c33182c2b6867e9c2f17943414e09876e16625b7c60b1c111d0608e8b6e8df31be43a042d585860b5270ac6230c8a1a6a709c2c7070a0c5c30782e69c0718947014e118f5a1e423cbc2c90ca20d1a3cac7970f29383e305868285d70b1c1754e0d8c8a1a02395c72b0f1a1e62705c2c7062e0b9a704c56d0d012f965f28115180d381e30786829c0b1884304831d0c6d380e28985448e7f1d4c3d2873e9c03194434f47838f5a1e0a6ffc1d90b1e151a6fec5e7061937ee30982e885cb0b1c17242e9858e0ba26fcc22b198e090c5c4422b845208ac5d24cc1848a3302198c2c5066131fe6488b7b046231fa3b6c7ad0ed937de322869c9beb153c6f9c189042937c606180e69bdf229c23688a083bb061c0ee4ded88fe040a344c2c90682176c18642e3858e0b8a342c6890ba61a126f5c2c90c960d126f4c627019210a422a48b38c4218144594de78c161a1c2f185329bcb0b2419f4ddd8c4237726f1c60d0d0d25a631089689bc318940ea851b0a85377e2e985e50891377619386070c7527b64f68a130d5a28526edc137088612ba6ecc13b1baf00dc03e4dd5864a07ea6e9c0e71ba304cc019c03300f9373e1358dcd806a01fa6e5c31f03f6372618083d6828300cc0a0807c9b8f0c8c31e4dc5806e0f8a45dc6211175370e01b807e91770c9c31e41fd83fa0c0c35048b7863e0c940c041fd8c4611542f2869a83ef07dc17a81fc91670c9c31d48b1916222cc45b845d117525c6194863c92d30ca431d48b5916a25c44bb845d12d122d645a896b08be259245ac46308da258a458c8af116a117c45848af88c611b44574dc183b2144c2a14dbf8c0a18d26dec7050f3e1cea6ddc089011601c403780d1076a0c946ca4db98f3a1cb26dbc25d00fd36d621585ee9b67182c2f74db1882e35c237bc6f70e6936be2a4840c9b5b170421247298ef21ca26d5c4810bdd36a62d985490aed1cbe3cf872e9b4f12142064da58082016a6d1c27d040518e630186389b43004c6cfc25900fd3676038806f1b370c940fa47598f3a1d626ccc7250f3e1bf26cbc1ed00e11dfe2d984228d9f0ee432286ce8efb037418647158f3a1c52393c78f0e4d113e3bf877c884f109c22746cf8c461334367869e9b2b18940e8830c9b270ecc32883429b2307442a141ad819211520d2c1a5035a006a315c6190c55) (ReplayFast.packedGroup 6 0x109a7f9c7ad0ef53fc611e823704762df27f7c40b1fdb16c42ba46f98df21ea25bdc7430f41280e2058a018c4a188c2cb49ff84822dea458c3fb07fa2d02372ce4b1cde0b2c6c945958b2a163c372461d916218744ff846508c228024ffc9ff08de280a30ec4710c3a11ac4fe4feb974211345ce4fe988fa11fc1488fad1fce3b5c0f88e4b002639227f3c17d1f7639ca7f2c06f00e207346cd4fe380563dba7f0c26101011cd613d87350e393f7e008807c9fbb0c940fc4fdb825237b27ecc485029e1362347c0310d1d3f5e01b83e09fab153c10c4fd3829602227e8c2d9016d3f3e02083ea9f9b1a8434d82f30ba618da7e5c58f1f9307642a14fc7890a0412324c01b1b02074c18646478c8e19242064fc5801e005c0e14295852a3f0e0aa808c9f8309f41024fbf916637741f24fbd8a1610927ddc3a71d253ee6027808a9f6f1b341db85911bed37ae307864b1d2637ac17983af1bea0b921cfc39f077d18662368618868703cc1a14fb58a9215e27d9c6450d3d3ec61258dc29f5f16d42cc4fad84fe15543c7878d081a005c7d5c14b1dae392a75dcec91d753ea632582189f4f0ee43514db7806a36da7d2c5490ae93e8e23c84d89f43102c2574f9f888e389a7cec123029e1e7a7cdce1303793e660ab80889f2f15342a584411f2b10ec2f746f1830a1bc27c9c0d701413e461ea82c08ed71c043b54f8f82921e3234ac69509b93e3633984ac834306140d047678eba1d9a7c5c1570f193e265d4823119953e1e28983f49f0b13fc2584f559eaa10327c1c5490b353dde3098f769e4315547904f819d5603ba7bfc3410ca610320b0c16101113df600b82149ef7120c2ac840c9ef3120c2408f689eef06dc1724f758aaa369a7b9c54307ed03ae386871501d53dc6050800700b1194632883b30d393dbe132807e8ee31dc43af4f6d881a3dae24484871ed13d4e01b8f53049601fa7a9c15f090a0224046840d002a0a147a981089ed3149429585ee8d1f012420283f30d1e0fd2261c71709853d9e20483e09ecb04bc6eb400d8e3600327b1c4051c71038e18680e31d353d8606884589d7f022475f808a9ebf0c6c1734f5d8312094c0df4e9d85123a7275fc3b51d7d365e01780431b2d3d6e21884569eb3127c2064f5784f6022a7aac1071ea7194c1a04f5188f212b27a7c47908193d3639782069e9737841fb4f49809601341864f47807a12242438dbb07cd3d161d9865106813d0e00b81c09e83014c18644458cf211142594f3f8322147a21ac4350bdd3bc62978ef09e7b14bc3ce4f3b839a0a5a101cdb904053ce618f81f49e6f10ec7914f3582ae3932799ceb11c6a3932798c18d00353cbe2a6854b0bdd3cb605b80b90c2a0b92795c61305d53ca6018852f04be07b41f381bd037e185400b806d01be03941734f2788fe1032792c44d07d53c8e6c985ef0a9a1032790c29104353c7e2bb857b0ce6172278ec5e908a910d604b84349e3700640df4f198a5e3a92060c44b07d502ee060801101753c5e23e847f1d253c562a7824d0429159e292852b07b2364c259856708193c4e6c98e369e23121c2f74ef78aea19e477b4ea182963a8276ac10d1da93ace75987609d7b14bc01e8ebc9de3152412f8ef08eeb1bfc02c44c38eea130a787c29101153b6e0188eda9e1b07a40364f0b8ce615d2784c4050a5e38ca783c2591b853c1618c861505cd3c0e1328dc29e0300f429783e69dff0ecc32886a29dfb144c2a14efb809e09fc0454ef983ee1fc277bcd9308193bd6044804b06193bce21484549de316d42bb4eef843a370a3bec0e50ef93bb60c482189dd70ebc7494ee989861ddc3af4ee78a5615ec30683e69dcb02d41734ee38c1a1a0a770c4791c6d3b7e3ac86fa84bb00d412e807a9dbb10b404d4edb880a01240374ed9812204440754ed78caa0d0a76ac09101d53b4e0c282029da3193c2f74ecf8c2214ca766c02903460294290843707cd3a86091879e8ea7179422b4745877e1d143a94e97809e09ec0474e67830e006a731c3d50b720afa3d7c7470f5d390e01d83e69b7714a429885ee915f00c4024840500e11e9604880ee8f4700bc0f6806c8f3f0254081479d8076110c1f3478f850e022a06cc0d901c20c323c6c28701191e1e027808e8f0311ec23e85290bdd07c62aa8e4b1c86085a0f4c1e903e20c32348c04f01111a3e0218dba8c5f176c74b461f8192398a115c21f045507f631181fc8c3b11cc45745378c3a14da213c61f084d186630c862e8c5b186431646318c3218c230dc61b0d210b4e30d868e85870b0c169475782463a823a8c2c91ccd1d1e3ab87468e431d5c39047378ea21cda38fc7510e3d1bc63cf86f08e4b1e7c39247798f1a1e023b9c7a50f451d163d287448e9f1de43a747718f0e1dc2379c78f0de51d763c7875c8ddf1e7437746f58f3a1dca006c6f500191bc6378800c8de71bcc00646ef8dde0032765c12500f9391e3718dc69c37189470d4e2d886238b26fbc6231bed37fe3128dfe92e318844b84dbf8c4236fa6e0c6251b811a6e311869a868f0b241a3434585920d12351c6230d451a76311869c86830b241a0463b8c4218ea31ac6210c691a8631186a081370b3404d42e7858e0b9a2a2c6250a89150631285409b2318946c845438c4a150a2a3c6250a8d064e1658192835b189c0d644538c4e)) (q (ReplayFast.packedGroup 6 0x10923d1c0df0f45424e7268e7d21230ed414b47278e4e1cc2847c0a900353a0674085ee825f04bc23f807d010200446f68107081a05741078f54a11b155410b508b8f7211ac42f50898c0e18d2843c1f7100539e621d84991cf113362cc859d0772154c266869e9f3b12147ce50858c8e1a0a841c54f042942062018422a0ff17042114ed7806210141f040fd81fa3b5a6cccd99033941f66ef8ee2a0f710a42294e93808639340188407084205b4037462f8c5e3a4a1bfc37f04160ebc3a842d38746190c19887af05a541e604a81009ccf014c7334f5f8a1e1092332c6410cc91d5630a80b31ebd18b61b3855f0cc517d62fa83bf862a18b2189c3130be60d4432083bf0eaa198a83bc31720eb183c17243338dba0c8c19950738c0618d2838c3b70d4141be31f861aa0db0ebc1a3506b8a5e070a834cbc9082a2f0a102cdb90409419e20c8c6aa0cb14040be50638cee12c2830c6430c35417e18c861303660ba282ec52f0aed415e3049056a0b70c741735059816a12ac6ef8de2a0af0c7431d5055863a182417250538c2a02d470550518cfa15e2710c3d900e12db60888b6c87db034c1f68e1c8dab0c8c36a8e20a09f16a420e504d8d32056426d504b865e408c7558fc08deb00ac37a4da3830a368a821c4792085412627583eaa08f3a8c26e5045809e006a821c4fd09b541060c2820684cf00d4133807ea07f00d403e4375877a0dd281ec0910e2e03ba81dc505084140e63708182a06f055c72c503586360b8a262c04f098940ce1978206a063113442f502f850e3ee2745c00f1d151e2e39b878a8a83144c2a0502d80ba1c3c04f502b801e01fa814c02b00fd0dd632e8374a04f1c7437b8206a04b04e4130807aa0470cbc08b80ee8f1304bc75a46f5827201ea2c3c24f1be50ce6134854f067114d629685270bdd13163b487630f121bd426284c10292112c04783f704f614d42c3502182d21a4280fc3cf079a172280ec31b0166039a80dc67d0a1604f42bd84b10a5a149c6c94eed84a63bb280cc5491e9e3a7c206501780fe003c04542df837e06f40c582df0bdd3ba6136808087d70ffc020844d1dd20faa80ac40307bd0ce60c483390431404e27e8420a0231494295900f9b2612b2803c189042540160448181009601341e2500388060f827ffc60d08913ff60ab86909f1b0f1c0f582c089ff11e427f8f8c9e8301447a04ff9801e023a395c03707cd18c639586309feb16bc20e476b8ed6017a7f7c04f07e53fae0208f249fd31f543e5845f0f993d0e0078f429f5b0834206401980320702760c34d1049390601883e69abf04ec0404cc7894a183433f4083828a020a660c06b0811325e22a861c973336ec4cac03d07cd26361b2836b06b226fa46ac8d5069e234c1a588d6869f23541a78355131d235646a898d06c226525cbc22d04720f746634b8985920b1c80349f987ba2e5c1178b88933332445d246e59fd62e6234bc13d073116562ca899f13260d2c4cc45958b2a26541ab898e8b2b0d441b1898c87bb08c466043b188322bda147c0b3192d07c67d68fef0762102c0f8849f08820a3c1ee859505f20c846c986ed0dce163479f459583e20a3c1ee800f1fde127c22184410d2e3eb41d8840b01ce0c1c1858d931e7e16546af428f83e2110c220849f0d2e3fbc1d8828f1ab60f4c073830b1fd2030a147c28f1f5a07c42208fef093e11e41d88de909421a5c23e847f08163fe43728fe91b26400c10a83cf04ae087473286ed0dce163479f83d907e205fc0a4847913f23ffc7fe428f83e212846eb41f1851e12d409d81f0851f376414740c79d46167a061c0c70186006a147cfad0ce219cc804847b08fa11fc205828f07ce3fd46dd82911ff10a3e338867308fa11fc2058013007a3b04312828f0dca08547518e4104f10a3e140828f04f23a4c10c4ff58a6606442898ec19d82165c2cc8ea320093b062dc86cd04f2167c10c828f1d251a5e1d8847b08fe3adc06f80dd0062026c34b83e707c20194760801b032207c433986710a6507c68048fef076211f423f84b51fea400c0b886ed1ab616c40f8469788fe11ec1d880df01ba026c01880e51f5a3fbc24f84410d2e1b9c0b58e4c8d2f188c34b8fe9008a006a7d6c2c90bb20a447d6500d826e110c01d80bea017163c1fa428b85160a3c1865009827a19dc25a5007827a0f3c33b83969fdf3fbc4b483b09fdf0ec419486710c0e181425a8fef027a04dc09d847d08fe102c76283df07ce004c03480e706063a4c725900584320a0413c50039d463eec3734ff587aa16e43764fe78b623ed21d8c40b08fe11f47f3813d026e04ec1d84709804a1c227f4c2cb0322364a7d6cff90dc90ec6148808b1f5a003c00b804f0086013410a8e4b05923a8c74983b10b3e0bcc2d88e0304f215140fd81c10baa0b9a7f3c47d08fe0a447fc90031fd23f9c3398fef1dae3fd43725003879e060a4fcc40916722d2c5998b4109d222c422689f89fff007c23f8479081238e47ff8c310e1231ea800c53907ed1c2676a810d0e361c2403b4fff88323ff62048bd7160e2f1c5d8844d177613a420089f89ff710445cd4ff988161894311859e992f185417449ff93fe2e5a644c24504863222648cc9719e208fc6484c97847208d464b4ff784662e1240ac817102a118c40c4ff58ce2184425a44278972) (q (ReplayFast.packedGroup 6 0x28948c7c2d1065e208a8c6c41314353ebe14385491f5d462e2098a2ea1cf121487348f391e60d5c473413f827e00ca8c0c043230110062008bc69b2f034422a45438832365a28cc5190a854626329855a9a9b351c20a8d4ca30f10445ee5185881e10445e8510b828638e42b3c5670f3942761f49041881238e27a9c2611ea540ce7818cbc8de706143794fe38636442a794c47b21393afe8bf8bba9b2f10545db47a38832105c6ab4777848e2c1a3afc44d1fd61a34260c75f0eee1302379c091065e1bcc39890408f13089c81941e3862a078a15cc60f05d5091e3c48ebf1fc6365c6db91850f1207b412380430f463afc2ef85db0ba20c14780825f0a5e3ca42248f1b079a19f47ed83470d2d091e12382b89b2f1e2475f8d97080e2b4a8c2c41314b93f8e75f87891b2e101c2088ad28f131e2475f918514b11e2601880431d7e177c2ee85d106120c2c7f18fb11bae14cc0c9872b003602ac224878901354616209918515a63afa8c2cebf0bba1744203909f20fe14ca8c1c4e920613afe0218ebf230300c46c0517f882645f620b8d54a29b3aac3d24f0d8b7e453275fc0430062022402190c902a23c340728ebea2f7104c653517980863f4a8bbcde103263c741fb5175881e360a8b9c44907cd45c62268826a2df103c5e7516d881e2eba8b5c4171a5d45a6208841916fd459e20c8bbaa2b71574208915b177545960648458a2c7043c813c32f14ef061411390270f490f1e13183c694eb29dc53a830c946728cc518830c9e2b09fc78a4a39947228dc1865161805e451a8afca37044e28fa8a2c10d1899385e0a5914497cb175c70b40e397ca044c08f8bea81b7036c071515d8212040c0938340a2b710646b041318cee04c28acc249042937f62ed8dfc91b70d8c46d50d9a1b2345a690c13505ba0e4a05cc43d012e02e2628cc510226047c63a4c5198a2045469041e583d6079418651578c92075c1865155833a001c02b809e9f533ea4775444588e211bc4da4435888a12cc3358434840f03bc0058206a067061481950a188f204dc8505153826a0f340c1515189fa36b28a7c44d140b13ac3468a04a29b19cc28686e8a297102c25951498cfa15ea8a3c2c7059606ea72ac03921e6005c0258e54a23f0b1c88f4e958d163a5435986b910d91c9e39381a0a28b049c0bc51438eb23f3a8a0c55b081944fe57d8afd1c6944f616482cb04353aee245840c85733aec1e6827f057144ee29c8556945b179433f4a2b945a28ac18651398a1612c289bc119023e30b289ac50508491bae31086230dd544ce3038968a1af096c86b4e9183ae1922098c47f026212c2737c21b1cde3a427a8c4fd1ea144c67518e7281831d640608d52a25f3f3c020846100b144b602190bd1e65438e09490e2a2570ebc1058296a25304dc25a50cb825211fc86551278316006a7f9c291011d186e30d8ff309f1449616b832aa24704f425a51218ab2085288fc3170619321e11a8223190d44767dc81d92121445e88b8eca8143035c08880a09f830cbc7e0511b865e197441e511984e2357a88bc00f1fa544560448015016e0c5c0bc51138c4e188c26e51119d620a5416383171de9031e1488189018e394a887c44b1aa53f6e0a58fdaa21b082c139510b8eaa0b9c30784b4a21338b41fb50bd805e039485e510787520f5a882c3ad0d41031e12780c71c95440e20691018ca60d1287fc18b0a3d43f619780ec9f0b11e47c250fb8312093c16b81c2a1f30a442aa859ea1ef0e2c0e050f586060c1c14b50f3858e0b2c0e050f183de079c18640c5818a0c32049c01b01263a72877c25100fd43b61d782969d2f052474b50eb876e0ea437350e9852239f2873c15f18e20422872c68d13e1438e23f8104a1231a448488fb8a1c310546aa50df8ce2364a86ec043005e360286dc285011a0eac15e4f1b80223c6a86cc22d047e32020b0c04b02c1435e16e813521ab0f341cd50d3809a3afa868c2850119433e027869102a23afa866c6250c4e013c1fb50cb82960412864c28502aa021a74dc0df1d35033e14390b7052a15242da859b019e0af42f383d50d3d431e31283f6a18b098c82850c38aea102c25650c182be022285fc129029631c46f650bd83de01b285dc4891e213bae10c8eeb04290df60e1837d0af542e6205857aa16f055c04650998c260b9277ace351de9033e143854921321e3c2cd82bb057a023406783b9063e3652079c39501e60e6a85ac6751f6542ce393819ca16304d406c8178a0b30aec15e831f03f1388e33e813d1c450f1e1e382c081b7036c74d504b85ba06f226fc69109bd18b62fc862c931b088482543138d7e0c4a1a7c98d069d187e313861e871f0e3c82c504d8a0e4132213c45d084d2e5e1a48b96991308f464443dd847a0f720f8c50d03e142661438fae8c3317dc30c506184ae4262804c3a320c137ae286900886fb0df46f550af82221e9283bc163076e023a829c38320a53cfe1c290769ddb153c77645578aae3cfa147c31b051d42b60648e1c9c5b189c71650ab90fa213435f887ea1530f3416046ef8dde1bec02d50a788fe04a425850a58d3e166a704ce090b2d144e2898d90a14711e4850c501095d393e2008eb8825b04b47274e33880a38ca84fc4071c65427623e8f68a13711fc09884b2a133153c19a8216a12f09b403f509589fa) (ReplayFast.packedGroup 6 0x32ec7498b1d196229fe1ff80411fd63b7c75c47018e6a329c2018735194e057c5d340598e6a329c0af8cbb15422c7400f8a7f07f2100c64e8cb100823fac3b0870100b23ae406a8bf9082e32d422181370a1644a405d8f3f030529fe39a8ca71ce229fa5d3cfef009e0fd421186910116034478e8fca96b30f240c14ab58112023400781d701b2445477a45938b26076428c4aa18e6a3a4c6534a9d9c6610140248f8715411cd654e8734886b364c21a4a9d9bb22ad254dc1251d692a461438e628e6b103c65a415f82be2e0c5ac87351522329c0af8b83174e2c7400f8a9d153630f403b8417021632d423c84fd095e32167cb840c987b2e9c58e8a91194e30f42018c9d008232c40af8b83003e32fc38187070eb21bfc7e7912f00b211942358505084a216443685bd21111cd65488ca702be2e0c39a8c850462088c65e8c8f22a229fa5d3c15f17062e9c0af8c95170532fe0af8b8307f2325661e917a8a2701241fa851300e130f60af8b83202629fa5d3c40722f52b0622190a08e6b1cd465a815f17063b845ac4a9182be2ad239acd4702bf370c0af8735028a32d41368ac08e6b01f40078f9889df05146eb415f9ba200dc6ec84ef00fe08745488c850e6a3d4c860815f21ce2dae02690ed01191cd665a8bf9192a30f4048832f216e1cd48114a9180fe37647748cb489df13bc6478d4917062a4465385bb212a32d47818ac0952335245c184ef191e1044819463b8c0e18ea3a7c549152113be5b58cb51a8e375c5b58cb502162e9c2058483090a30f46a48b831ba204e45fc8c9501223b3c6a88c85068a0cbc811871d0e9e0dd465f8e650a0e329c41a84ef196135465d3840b090612146a48b8302722dac65a8d511dd309645604d519aa201fa767cc95043a088403f8c851aa3004c7754d4996d629fa5d3cb6b196a2e9c6a3c41717052e9e72d8c850532049409c840d187a32542a49101065e0884138880c96d737645c18a1f16b3106465e4ac1882a32f255ac41317052ab68058422954338cc7678ed695331a4421084cb1fdd2a467bc840c94ff105c65a4a7d8b66109253dc3450caa440a53cc01f00ed29be021808e94db075428d85448127062404948e78dc618da46ac11514fd0d3e46a834f11ce23741a688de91cf0d7c1a988e694d700e416e81c289cf2e9c5ac811116d513962738d7109ca3542534c4f510be21b422f885894cf1a9c42544e789ce13b46a34a6389ea35d46a484f31ad503c62a5851e81970c1c17a80e68157032c07880ab1db9294e04583b50111190e3218330949f14bc3f9c03d037d04ce0998eb48e6f10c4066809a8e3f181c31b429f90061fe414f87f2840f1c7c39b82069497104400e4a43809e0fd251dc2c9059a052c0918100801b06141978029012200348574a398cfa448a518c1391dd128be55882231551288616582cd2089287e2a48f4e943b0b24163826114c503be41a882906ae21ba033c2fd05e241ac1f6825f03f50076033801d15ea104c0774723843a3f5454843ed85960b1c29781c081df0b2c166801b007e460439183ed222e46548ce91931bae374453c8a21151e042c534832f012203bc38c86ff1c9e2a621f6c72305960b3400d804f2302176417885ed05fe286c5218a351e023c641f68a4b143a28bc22480e701ae354c3db844d14a5287616382cd149d1c8e178918105fa06540f982cb059a006c027803f058e287450d8a4314760ff401181e100b61fd437e8f5705fa0bec17882ff05a228fc391919f146229ac51c4a1d85e20bf40ca81f305920b1c88b9193212e37445368a1d03c2287c3fa87f714ce2ad250fc3fd14dd287650f8a1c94db2ab45508a6d234a29ea537c02305920b1c3fa87f700b61bf45338a6f154629f4535c0910de1299e1688a6b065e299a546c2fd05e20b2c16391a280cf44f45468a9f1b6e019a546c01d227a0bf417d82f105fe104c52d9025222e3ec45608a8d1ba22aac8d28a74a27b104c7818a569eaf28bc527d00d149d298e1e68392801300248aa4a5f8a9e44f200ec031006e00748c6472385920b340a581270201007600e80370076462a00ec03d006200dc17e82f105960b1c8d38413146a007478a919f03e628ec51f81e1233100760078037082600f451a915f00620bf417d82f105fe28e48b08a5f0f1e07cc51d81e10e463d5c00e4723946a0b1c1378a3f04070b4448e401d806e152401e8a3503c2061400e82030e721c8c15481a10b4216bc29091a114c5458651a915f2352458272ece5d055146a62bf82fb05e20bfc17e8a39146a3f4c51891a5147e098c0f982971476078413e87f2a34b0b24163918ea2c328d47cc85e70afe0bec3518a5305920b1c8d2880b103a28ec168868d147e298c1e69160a2bf0bf417d82f105fe0b24163821d1faa28e48af821f14760f341c9813d149d2a468d48a9104522a828d4c23504462a3a8d3c03700cd469614c82fd05e206540f081f30fe1468e0fd81ba80cf104c52d406380ce018c00d51a18cea15d28cfc2571fab0b2c1648fd4a33b373c84b8a92a33709546e151938a9e464a8ccc2d10fe9465e16482c7104b209441783571095464e16582c92325465601b826b20d5464e12c8218a32300dc6c051618cea0e52835c2cb058e41aa0f6c1ed22c1293e2078a4e944714cc1f34a1f85920b1c50f8a231442)))) (q (q (ReplayFast.packedGroup 6 0x447a344c6890e822d5408b8b5e8e83043c3a046898232038a30fc6a712f512563aa899486e30c6c1638f4116f504b618d812d05c340d484c82cf8eaa390a145c49709262162096c31b074e1a240bb816b02e231fc05880a9059e1254463828b06e22314096911f1bfa29547348340825b34943aa817702d604b40b883a705c23eec6f2864b1cd22f3430f8df90921187e47d8b7b0cbe075c6fa8bd8892b0e9c889874b1cce447a1b8c2cf0eaa05dc0b58c7f025a02c418d83a7118e0dc488f8dfd1f763b2c5288a55149a1a442718a45089a12544fe437182d631fc0b8831b074e1a241708fbb1bca23dc1058c8885c30c2417082c70f3e1954243887f16f6263c2f781b703b6155a167c75502ee05ac63f812d015202c40b8831b074e1a2403a861f06e21d44733874b059e2dc43cf887f11922dea3a5cf9d14d21d4c7dd42cf98fe02c4054875502ee05ac0b880df025a187c1b887511cce0cb41dd80d5059e289c20b83731a6e2d0c6b5874b07fe010400f877494d33e748234a2786361d540bb816b02e231fc096861f06e21d441d38689043a21fc3cf8fbb1bca23de89088f583ae2dea43fc40b16f6263c0eb8df28ea30e9c88f86270c42444c5728adf023e3fa21b8c61f0eaa05dc0b58c7f025a05c418d83a70d1212dc463828b118a047c1b8911f1bfa2b741a087511222094c20c8aea8ea3188408f8239048a2abc57583d51b5a29a21b8c8c505c20e9c5bd81d70ea22324488837110de1fb425e887e91930b8416381b706120e9c0ed88c90caa1e7c6f2825308323142464c3a71f760d043cf85571e210a2e1d386231c023a8c7a286d70516447c105820f19da2dea463cc7f02e205ac1d3862718fa447a462c8c5118e23d425f88fc918f12f425d88f6918b231c46284b91191187e3aa817702d631fc09680df015202c40b883a71db2349430f8a27165e2cb488f84e31cce31f48188b2a8c3f05dc0b58c7f0826345c76c8d250eaa04b405880d5003e400c30f8d191a2a0ffc0208eb31cf5187e0bb816b18fe3b64692861f09c63aea76ccf9d1f763a8c32a84da9d77187c3aa817702d631fc09682e102e20c6c1d386891572447c5bd81d70ea2124424784930f95187e3aa817702d631fc09682e102e20c6c1d386890c3e2ae475d911e8c3f0c6c3aa817702d631fc058812d0826345c80182e102e20e9c344861f1d772dec0eb87cf10b2125c24887518ea2192c6fa8686956f0134044461f82d605dc1d3911f0c3e2adc88990311a49021e0268283010d04b609691290c963eea742c4910f9e37e624787ca89231f5c42e849110dd33b600a81db020612142cc8efe991301340434c7f86360b9c2e985d10bae1d541638b9898fb02c40548e6708b61794217879f1f751a260c381890d110a2e1d38317058e188c7a28eff223e06341458555042907a618d82c7061a07a406581cb839e072c5bdc0b1211d26fe0e789be8143008421c80a08987112c2614aad8aa6103227ec04f155a3ee226fc4fd08f2055c84a90b72086137c7db8f5093a3152475882871f5e380c046859b0d9e15d2301c6351b7e180c2ba49bf8396006a0d1c64d0d35067e34c83b509b5034e34880d3011100160d18005033d26e632a8eea9367016468381e1168926be223872a8a2f145c0c9499f93a20d2c4f449938bd2178c245451d832617a42f1851d1d75034e06984588a3734ac63e832f19d907560ea851b0325263e6f28341012a12247aa45639ef215a420641598ac610320a9c15302b243c21b4c50502ae0584046842506ca0da422b477f8b36165c0ec85448ecf101c3bf4567826e159a261c4c31db119a63b3841c8ccf184479b436f81da3aac10043698bca120464484da86cb136426e848319110d861b0836506e20dac4e5436586c2267c1b7898e86c30d941b48361132517365bd8e1e873f199c2e6866886db0b1c18c830c85ab0c4416a839e86b70db41ad89be922b1b6435044f58d661adc4c044e5896e13d427249139bf231fa488c911135e244c25f89b8922326cc48884b9122926ce25d84bd136527b61a6836706be2712380c68b13da1c044f84da59b263a12377c04107fa1bba5cbc02303c23692039c031080a01240394b3196621cd60f0805887bb2e5c1ee468b8d161cd20afc6b302bd019e01e80669eb7096c7c64f57a19a433a189c39d0625368e10f8da29a8f149c6a348e78646239a50ec13914390fb601e83ec8c8700f483543a38746190a347d1810d1d03360668f5a95ab007456a4f53804240b279fc26920353c760108f7085bf43cc16f4ee988fa3b3e326840c9cf70ffc7f54e63835e39ea678c14b0d21333675882951de9140e2818d2487bb0f74666822319e135461388dc29a93008c0f0805a9a8f062c29c80f0997f09642a7807f081a004c07e8218997b3ea42bd4cbb8bd214ca65ac26b0aed32c62cb8e091d3d329e2f485d5089132766df90891c8532562018e7099233c3c2aa8291002e10347d5808c990f08f46434c8fa1ee06fa644c591076e1a7261ec39b04160e5a5fcc011002a01c25c1cc8919212c7611a823d196d2a8638089ed14331c0450c4735954227b4380873495431abc35b86a913e528663618a188e031b2435987008e6b1abc35389ee8e031afc50b415f8d4e1ac44f440598e02327439a8ca700b22e0c6e88bf902be) (q (ReplayFast.packedGroup 6 0xd640198d250976139c40a8fa10ce6086c13a42ed896e459424a41c786020c24748412187ca0c6c0e481e9060205c40b5817707ae04b43aa84b50242182482a86d50dc60b9c83c81c705da0e84145835c8743061c47a435d862a0d7462680e90fbe1f6c14e87e8862b1fdc41c829d103d0bb60e481e9030e05c40bb8755096a0c240968cef06ba2dec1e181db0b3a0a2c41f8839103e160468541c7839204b40b5817102ee1d5425a83e5107a071c24882ec838f0c6c0e481e90602048430482e720aa061c1eb86e3038e201a176c49301d21fb20e3c0a9016207a4184887700360a741e18820824305c40bb8755096a04b41df8121107a04b441d83e5025a071c3fb42c58c7e12f41d2861a838f05dc0968835025a072418d81e906020f5c0b584970fc217ec352846d062a1e443c9879b0f061dcc22784fb09f212f4680831b039207a418083d70d4a071c096883f0dae20e42d6829d0b52198440f85cf0e8214dc41b4121877e0c6c0e481e9060205dc1f283d70d4a05ac2e684970bf60d7432085f70f4e1e843d487950e861c8409082e70c260b141d082ed121e17d448c43a182d61faa162c3a105890bb618a861905da387c07487da8243027409080e90fb61f9c18a87ea8b9b05dc437816b0fda0f94096816b02e205dc3aa84b50b9a41e434445cd825a05ac0b88177206a173481f898e8b9b31c40804493988e41e40808fdf0ee90efe3aa885d02e205dc3aa84b510b20f9418d81c903d20c041eb86a502e205ac096875509260efc48b89df074203a41ae86411c3e31343a390790f520b9c2f885f6877f0f94249831b039207a418083d70d4a05ac09687550be6173435284930be60efc3c98773106217de1ae86648b9b243449d83a101d20d7432085cd0cc90f960b887550f960c6c0e481e9060205c40bb875507ca195c25a905707ae1a940b5812d11f217dc36b87cf0faa123c236862b0f261e6c3b9844f09f61f1c3e986410cc216b468045f78f9e1f5432b88f90eaa1e121f2d057039207a4096831b060205ac1eb817102ee1d543eb86d10f9e17dc47e41e983d20eac1f2808c8f7b191c70345f78f9617dc3ea47858f7a1f1c3c287ca91fb1f1c3de87cb0faa1e163c287d891f736c45e5478588da1ac43c248f98bee17ec4824315862a186247bc46d0fa923be35e86ab120d23ae6938ba504422e4a474cd0f11ab105468347bd8f9e1ef425e87d88f0b18ac3c29008918b08f41128b8a8fdf062c2f7428b82160a2c24847e59a2e047408b8be68eeb33bc6018119173d1d4e0898b9e8ea333bc08f811716d11a26085883d10ba124443d80e908da3192318c6bd1ae1125647b84950fde12e43f244e796e23492272cd2b1a4a13b468b44bb978a044c6334495897612f443341e987ca1d2c09687550636447c0bb816b02e2174417282e7016241e40f4818921de086c24a8fa109cd07a618d81c9223e1744173812d02d605c483c81770c42189c1eb874b0eaa07a42728ab90c62050425a8673148209d41ee88148c63037c6e984e689cb17441738a8b2226044c08b84e50d12189c0a084b50ce6297451e827504762442272ca5502822b920f4d1130c42189c0f443e58e960724096875506360ea43a09107223e05dc0b581710c4e1744310911305ce02c483c83e5002e139414b86310d1207a6462875315be2a24553832f03d11a2601984e68c6312d47d086e10b2d13961d4911f0ba20b9c83c82e50e9643bc24a84e7096a3e847d48f770f39125688986210c4e23147f48ade87cb05ac04443c38752075c88f437189ca298a170c6b112110b3e47c88fb0d4e23f20e4c31b03920b820f1c8c90d761a9c48141c983c605c41ea8e05059e07243ea42cf82e2078c3aa87ca83930724236817703c605c43e741e991d223bc23688ea83930dc43148195059e02a4058817103c60a643aa831b092a06a47bb81b3003605dc0b583c3039202a405882b303ae07a43a586272226231456f4371a0ae05c40f187d4859f1d5418d82c7206a0b9c2e885d70ba62e6212ec5c30849078e096831b058e042c0f1825d059e40d4173816b0ba2184c1e181e511a90b3e12e810b025a05ac83c425d83c6042c12e81e302ee0f0c4c780b101520b3c0f48abf1516044c52c41e98636447c0f48e9105750b3e0bb898f01be0f540b583c303c6042c1f2812d0eaa0c6c15982cf213206a43ba90070c620dc420485c10ea21a22167c177059e263a3a8cc5112021d424c7c10b1fc6038a46ad07902023c6c81a425d84ba01ec05890348f87061c0df46318216174417282e704ba41e4273c4e70c62235455d4631823e044c54344e786120c145288a33022e29020f1c10b063605dc7bb81e309ce1e747f144e7825a05ac31884e70d132ea45b98117179d139e20b812d02d618c44808d1e81c71a2427380e302364512273c68909cd18c6085875520f240d40db899483c70974019903483931efc3e587c30faa07240f183150bee18c2480c113023e31ca3a8cba91a3e313c7c481150f810f963aa87510c26240481a80b107c924063a886130eaa38c247bc87110be12fc3f348c99202241435789088ea30c6c3a882e6918f104c5e6487f9b0e105c5f0475181621d423cfc7551e011dd625a8b6f08fa12ba3a9c4dd118a34923a8c75507c11d2e31183ad223d1d061d4862503b2) (ReplayFast.packedGroup 6 0x3a403d824b0b822bd2125c07b03ad079e2f385d90b82170c34041cb8bce176416482c7072a0e4c09e867e837314040ab8e5680f715740e581b901d201ec2f585e70bb217b46db8dd10496375c299855b0e56103425084488397370c0dc41c794962b62074c28b00f62be41c181e700f60bf417d80e9038e02340448297001e3f542b783e2838f108481d8e710bb2179c2f682c7059a052c0b4816d0916071c05b844907c1071e17e82fb001e022c0e5840c81d346042f682ff0706079c1c2845b083e0bc42ec85bd0c6e2ac417e81fb07da03a41d281c707b622d457043a585e20bf41c181e703f6107c2ec85bd0c6e0bec2f3807b0d3a15bc2b68921124a113c57d41c78706079c6c0841f0b7a0bec17882ff07ce071c52f919f010a0f5c7478181015e039a0e3cab10706079c17882fd03f60fb407485bd15f60bec2f3807b0706079c2de869d15622aa40e38058870b16f41b441e783ce2bd2145c38300f617841d241e7837201ec17e82fb03ce0a5c045800f15ea392414541e7a336370c6eb838305e239842f382fb0bda0bfc03c8a2107ca0234106840d03ce0f5c88b850f02761b5c245845709b9079e21882fd1562460417881f303ce465c1c287f883cf10c417e8ab123020bc40f98abd01d2079a218c5e70bb2128c34343e59562398417e918105e207cc0b380e90ff203a416482c70fee1fd41a58abc874b100c521438595260784512438394962b42153c41515a9079e16482c71c4a0b24163835106c624c20e3c07b0b420bf417d81ff04fa368c14b891b125e36e42b88739125a1ab4153407b83ce2bd417885d900f616e48c081c70bd6179c17e8a1d1b6e1a040fc8533058e2bec55e80590cb6201c416819910e501ee03d841115a105162018dc480f716dc0e38ab10bce17640a2826700f505162f585d90bda14cc1c1813f1bae1cac0a28448870717642f3807b8d020a6417882fb07ae2bec03d8abc858b292c523428b882a2b9a0e3c1c703cf15742d981d7803a2b420e3caf50373106452b41a98272375a074c73505fa0bec17882ff145502c620a8acc815320b41a5883c80f70ef48cb4069882e2bb2032c4cf1d3d0116436886f0d4e21c2019c06900660e041c1831b008a099c03d80b11bf5011601983cf078205ac1e68065008a05dc82b838107060ddc1c2831b203a039c05880a905ba41e41d2828b03ce075c2484065808a05dc0198383070a407425a404582ee01a4019838306ee0e1418d816b07820f3c06f8dfb20be06e407481a900ca01120d4c4b50372417c71040e980d20c6c06f8dfb0372417c3098033058e03a416283d9008e01c2074c033070605dc1e6838501d20a2c68340e9806601a482b8177079e037c1c086f5063637ec0d481b920be0f040b5838306ee0e141d2828b008a03a45e18223047a33847768d6e81d303a43e788f70f950116163807117f2011c02281010e96071a074c06508621f8c42d8859106203a400d846318e60f9442b4431886221b400d88350fce117c074885f07ca31ca218c45d08da218c00d873707cb10c47e381ac877f452c82842d38d52241a114c58305a5079e0f38b81173e087c5c741e783ce08d41118c8283cf32341148cc48393193c6d5406980d24074019838100d20a3c059861503920b1c0f382c587821df4112c5df0891079e01781e68243244c11b822480d70eac1d48a6e80d30f7c82b806907ca0724019838107060e140bb83a480d30b140bb83bf00d20724090803307020e0c18d80e701620b741e6807b191a34241218b9e80d30b140bb83bf039204840198381070601ac034807b048e34245cf82310486331471d8c8c877f00cc1c183850515075e798818d03ae084a162c3e503920484019838107060e1418d8177058a039c05882dd00f60efa162c033078205ac0bb83e507020e0c1bb838500d601a41628f1b0f860404248c74b038e447a162c03307021bd406f83c102d605dc1f281c902420e0c1bb838506360ba42e982c4877f0efc1d2c81b10320a2c40b83a50c610b161df82c50d3e3f1c145880d0f821f741d280e918c90efe14583be858b0a2c162444f8d7a1aac4de42c59036206440e87dd102e0e9435382c4877f2c741df43e5879e00ca1dfcbd1046e2e02112c22516f10e9640b881908da204a1d0c47f08f6026a1aecc87122507260bb803307060e1425a901d00660e0c1c284b5051e0e0401781c903cf079c3e141c980660e0c1c28377058e1d2c0b583c10efa0f3c87181c7a2260722090c1c70e9600cc1c2838121720e0c1bb817702d60f041e781050242072488f41cb8a9e0a5a0e4c6210c4e12545448af30396072218ac30921a50a2e1458e8485db15242bd41e983d204540888b6683d32f540868c2c8397072c0f480e90f9e1af43eb41e9907a1af441a41cb8fce1af43f641c98faa20ec07487ea838f05ac55b41b196ba2db45e1412d8c92022a090d0b909b500ce0f480330396417c81a81b10eaa0f9a019c31b039207a4180817102d605dc1eb812d0eaa0b1c1f281210c1e41d470986d1030e02c40549079038e33bc019831505da014c00d43159892045c0898d0502822e82019ccef20f200cc85087510ea6124a0e3c30102d605c40c383d70dc21b7436881770612071c00d8f4105da0c5426e8457214217947808686862b0c5483c91651a4a))) (q (ReplayFast.packedGroup 6 0x3a7c767869e8e7f0ff45cb42498e7e1e5412482551746095c3c9479b8522155410d8e7314da16642cf85b70f33134c3278e888f2f16dc74f47959d26095412b82490f2a3fec5d2479584ae092420c841319f91e4e20c8b288f2310645d1473f84aa095c12782490e6a1cfa3c2c4d31d3d1e0e39a8d0c848b0d8c12246f9879e1bb2282c01f1c2229e2120c2410a09045e5f78d27022e30a2331c01d152909162fe82450df2198a3bcd0530dcd1d16621832f19850e761d3834086630e743a283308c83349c5c18ff71331136e17b830703f5034622b80d109b50cc6320839d06a20cc2177c6ab05dd1dd61108fc08bf704f42fd476f847623120e4c62303911b6602483f286b70d9c1ad44d18d6e1dba19cc2690671131e1d68914885f1b642634009885e1342000c00100111bce11386f28ee7038488a4771809a39523b7c5a114311db6256814686ef0e9c18b837707ad0ece1d9879686230bd46e44245862209123afc61505d5002e005819c8ddf06140f086ee836b120c556408f9d3a023a0d3c1a7036a006a23bc77108ed1d4e47188e10d7623923a8c8f306960d8c478474b91a6236c46b474788fe36ba317c47722861dba140c2810c5d1b462de8f5e8c5b369c22a45f98b36380c2cb45238722148a2fac26f0b9f153c2ba4427864a1b42177c4b90f5a1db483782ef084d148e2558ee2832f065c2af85f90bea1e643c987790ee6148c2e7862c8e8737bc237847313590e7e1d583a901190b0e1cf86f905851d062b98eae818712ac6f14063864a030c03180e68be7181447341b1836204342f9408f9e92023a39cc78708ad131e263824a8e3f0c8c38f47278c9e1032390c64f1d9d166e2cb81d90b351bd67bd8e808dc729b400d435d8082035c02e422b8e4e368a090c12106ba2e4c1158b8482430d7409046e1860e07d2317c5551c964564751862e8dbb152450086d59b2636ba368c1cd01891a26134857c8d031e746ed8ec50f0110f63ce843d1b75199623e8647096519860ab817c8bc319b433d8f010a5e10fc3f785e08c8b281c50486bf13c917ee2869062821b04342fd463792d21b9a315c86f10da1afc42246098d461b9a08dcdbf21120f9a086c10d02363a4c58a41db8a8e37fc0ed808a8237043408c810b023618243158c4b20ce142c02a867d1c4644e4205847d1b5a2a145418c67188a3cfc7de8c3914fa16f40fb81e118da1a6c63786318d1a2022315c6090826043462c4625a17212c230dc54f04ae41421f8c6270c4a0fc21bec25306f9186679490b88c2719f433b85c48c13046c08685fb0c1229fc26f8c788c13325462a45fb8826043462f411b821a046c63945f7941e284435f89ea8be7307c08a8be88be30e542ca8cee877f19f41df45eb8cea095c7f345e7862e0c7c0e045e184d229aa0c6c18d0512420a2ecc2590a9e0a448418217002e023c07e8e368b9b183c17345b98c8e39422d6c30105e607ea268c4d11b2d14fe20890e08143024405045379c923ef46af800f055e022a18ec4030639144e01885128a0b08dc67744fb9f5215e227ccddf0e55139e30a8ee4887b025c01c814305ba10f405f44cf8902103225eca53052d12ee20f886c86730ce41be43f5885610321bec54f1dda0624297803d06f9014e029853f07e9128e306842b0891124e72e8da289230964814445b881a191c245444f894e12842558e86886315242da90c487db110473c43e59e2a09fc72f43a58b8236b41438fb913a10e1689385ee857737a41fb41e58116012c15d90db03c90c7654c8ba6812700e404942b7876e19147d98df70d06287c340428b864618da125c3ad1d3d03161da80c4848b17f41b182c28463182482d41cf8c120c7417441a5839e0692117c4eb045d02c652580b084272ac4123838304262ac2117c3ff0ebd084e03d82fd05f60bc417f8423210210941fc8ac714562b84270850f0a0a2bec577875f07d63e3c57c41ed9496105c56641e7949628a20e5ca4b14ae17642f6803703963c0c6e88db700fa079c0f684a7089107b603d842483cf17ac2ec8a22839700dc2f385d905920b1c7818a1d1bb236dc6e88fb100fa2b5468b8acd0d0e2a545388aa5024a197c1688a81065e2712074c68b154227da03dc0e9156201ec10e81e71faa072c10f8aa88397072c02c41e7839601ec57a823700b1072e0e580e900f6087417e82f103f60a2a0e5c07b03962bd411e824b14ad072e074807b043a3f54517902914ad03a603d80e90b82092c0e58a5704862bd20e5c24b01d2170c2e0807b043a0b2c16481e7153e296c14582b104262aac11681cb1a4d079e07485c30b82179c2ec81ed0cfe01ec10e82cb0592079c13f821283cf07b4125807b043a08bc14582b703cd08be51a8231151d079e07481e700f6087416482c70726128c07485c10b76179c2f5914083db092c03d821d05960b2416381ed05160ac415b8213072a0914118822e848b28dc1228aa285170b2c163803d037507b6125807b043a0b2c16482c7146a07b41188395151e0acc109424b9dde01ea074c0e90aba075a074c07b043a370c03d80e915aa104454a8243148d07b60f68243048a2a4a0f6ca35048228fa0e5c3cd039503a607481ec845f08bc51f41ed95aa104456a807b043a0b2c164803d228e36dc1588a47042608c455240e980f608740f6806680f7) (q (ReplayFast.packedGroup 6 0x15ec2158d170c8e0b7c2f784db0b5a062c28f853b06da070a180c3011c063822439c029043a21cc6e68e93161222c62978da890e708744158b051b9e2cea415c82b20522ef2415c03d1e021524773882a8d9f16cc6d4854914fa17e43678fb490cf2c948148b9a90bb1524134905c8b0f43ec74e85868d1314bc344442782fe109c0c142bd82fe060c21382bc816702cc0e0483f827a0f040be4029882600a2146cf01088e10fc797852f051912f625e808a907b44b42ed912d1b5e3cd42ef9179091520ae224842b1b5d1e2e40082a110891a2633e8688887b104452e41438286110c332843c87f71294780433fa0f63c020fec5b10f150306762803d07ce43fc7ca4029882220ac19f83e9083621741fd802900aa410475e80c08053217400e882b03fa0fa419f8029083620f441f8f01143e41ec433844d09d236bc24c885e90cf2954896485d867e07f41f480290836217402a8ebd1791217600e841b107a3af4526912c818f1554063465d8cba349a41fc4091e322c2241ecb0914ba44b2060c02917922c245b1804114fe3ae45ec80c10df507f60fe8029230d006621d8f008023004400c48398a9643fa0fec83903f920ee0e184db06d920e602a883883fb20ec1238f35105600a420d83e917be2e8c5eb85a903fa2f1a41dc029160d20e619f841b106f0fa475e4833998222ec845886c832315240c842818f1e1e3400b804d029605541404831852220c410a44358a56149421a483194da16621fec61909650cfe014841322de20c419f841300522f1c01483fd15822d821fec04107fa393c37d8759221e3f3a418c41300522f5c209802922de104c19f80550052106c1f48bc7081229fc71c8b60905b103c5e947778a0e401219fc33f082600a43bb4669888637aa225d1311d190cfe014833f06e7104c5d1433f88260cfa198c35106610cfe415805907d20dcc014841b105a20c42d4841117ba0cfc5838f3517ae07f622684e908962f842e4868d10c207f443c444b8a1a19cc42f907b08a611ec256433f8b520fec0148041067e19a42258d5317ad20c60148bde905b00a45e3482b805245ba3f7c61508911cfe0aa8a6e86e7104c0148ba3005201645e383fb081e2f3c1b98bd71aa63cd4225833f160d0dce0148bc7081e2f3c1fd8a5714b20fa425b844d09d20cfc58380310086393479981551ec2039442f806d0a1a05bc45d8be10d3e210c43186b310cd0cfe39f829d9dbe3f3a014c029053a3adc458429d80520fec2078d6c8053445c0144203985235fc53f8d6e80533764208840f0052080a102cd091b9e3232101c0591b9e360a014c40f18e6080c123840f1a0e0a740ca82031b863ad409c840f07d20cfc1388ce70052346479a8e4d1a4a3d840b491828053080c0148dc3043a3ad409c810b081e37441688205032a35b479a88351afa3614274904e867f370c12c8d82853b080c75a8139006e103c6e883e917d630a46038d9f17fa0cbc7268f35183e3d8419f8c25089a20ca101c411006e103c6e88203204a3dbc6db8fb11a4e31d45a38c2919d232dc02087ee840700dc2078dd1053a2fac6238c751626425c626820318820dcc6e78c3a86e70884010818506e5080e6268c4717d600dc1be854f04b230ec77381f71366080a377c2eb12390a76207829d105620b46c18037081e374484b8837006e425c3778dcf1926043c1978831207a1bf2418c0411c9e32ba377c021008202443778830906f02445938b2f021e0cbc6e78b1b106a2d247c08da2906b0b44014832f1b5e0a546f286f3104600fc1758f990bae174c24548318de633ba416c0371ba2300c5868c29212e301c19782211b9e2fdc0c2873f1e9a1bf214ec037081e20b40488f07168e34248cd8d27021e0a747308cb6905b00dc2078dd11b3e30a2415c0371ba22ff46628b2119d2024484b8cc9021e0a746e78c82853b078439f8233053920860d48d50801700a408e823305a2002c11982d11d990dce0f0873f05a2366214ec2d104030dcc37e419d830a00a4048832f20460b4438e87290dee067414e8200903f0bcc17146f180521bc23fbc1a90feb32446a847ef80421bca3f6c2590a9e368465e44fb84b2153c6d084fa8fd709a482547e98a9e095c8a4478b8a923c2a333c5250ccd000e37e80610005161601486f284fb09f46d1878b0b091f9e2088b468fc71cac4d78e268fc3191c19d47cb84ca1f2a3efc2d100051e8601585e180863f9473e42158522085219dca011b561032126c24d0af10cd612f8f010a5e10ec7cb857b0cd61e82146c2690bc215ea10bc335051a085a0c8c2571dce095c2f585491b5e0a44830908d21060cec0c88a6d0bde167c240869e8fbb15240218daf05223fcc07e8e4b14da16642cf85b10f3119a61fd84e90cd23c923bac9b904310dbe197818506dd1d967268daf01ea3ad23b1c65506891d26168882a86e701843928ecc85371dd4197914c840b0cbc0c287650ec61c943a48205033a0a6c1b947db84aa32423e5d02b0f1d020e13080828f5b1e9475587748f5314bc2be47a78bae122a101c2eb0466080a249c27d03c2087c24947a1837e06f40c586150bdd1e5609190788c5f0ffc271844d0872035c317421b8a9e086a0e8c1d11c05029e30a8e0a81471ab4359887a8007029c00180a28ca319447ba8e008f270d5c1aa87d68d3f) (ReplayFast.packedGroup 6 0xaa474b8708847f07f468b823f086a085c2da80db051b085c2da81f7051916d614c821305bd10d60fe8ebe851b0a343f8433b867615d21f6c4351da506862bc857504ae14840d08cd886df15241b741fd842e07f4149c413160d07f60fe802d0e0907f620984010526104c1f690cd0aba007416f8daf08fa11ec36781fc8a770aa421ac27b1f7107f62ae801d17463da40fe879d17c22d845e384ed01ae1dac7fa43ed88260a4c50f8bd686df15d433e90cd0a9215dc77b913b04dd0b7e2a485b514023ebc6d7853908f63c8c2958ef68527104c8b7426d8c8e15d210bc02d0526085c3b28dd72052124410e826d1a2e0b7c3478c9885bf39f413d8e4d0292042c3478c5306de333a10bc68f05be3ac46d785eb048e14ec10b42df852600b41f6429385be3adc6e8829285bf1a3c01684131d6243a479a855d003a091c2a48a45081a103c5d78435042f0b7c10b472585ee3cb2382c413176119461c383ec89f7103c67943eda2d62eb2029c4051db622bc0298d9a870f103c2098bae85bf3ac414a91791e6a010c726918100620544269813d0742006c0c985170bba390477a877d07da2d6210bc549081a45e479a80431c9a00c40a884d30742006c28b8e41093e3adc10b857a84070bac30a852b1c81020612c84fb024a02020e8c03b040500b601685491e9e0742012c027004a2fd20e8c2df0532084c1f485b5050e3e0c6d7854903a207f42ba869f093e0ee47fc83e685bf00b41c38dd905bd17ae2a487dd0522095c2f587e920c2063480c8e030b3d1666086811317cd0e1e1c380290b324374569912c8b330e1c0168daf07d239340a88eb121d20a540218031230214ec1d0801b0326145c2ee8e411c6a1df422783ed0f5514ee8c08f35086a3a6c17c81f4886b00c406f81370172110c3ce845308690e1e1c38029167214ec11a802d00520fa42a48041081238e43288d490dfa1bec7a787050eb236bc53c847f021a1662328c3ff1a9516667e78c11089a305229dc0290a7620dc58c453b805a00a41f485490a763af46508bf514fe3d3c652459794e629c42f7453ba13a00b219dc33b1c85128e0a587948677191c7cf41b5836a0cea149d0e9052636ba016c029005a35521c3c02919f500b62ae8417005907462da82871f0615245008daf1f5e1d3c18081d115223a7a132c5491dce15dc2bd85b12109080e7cf83e683cb08d41118c80808f0c1c17a8047013619220c8c85d012f3b8c7804095812e0254245406193261032005c0610e4a002a067c6470f4e1a0a016c02d019e37445ee40cf805a064414380cf0b76022c046800f17ba01f40b48424832300b40678bdd032206a46e187db07d2349c88b8e65052a0da43428de503ca080c5a341e584ca07945918b5322362c5a132cc3517fe446c5f741e59aee29fc6c44191a052101c84f8e630f41033e0148d60805b06440f2802d074a033c13282de805b374401641c9966233ba06dc7e1167100b60e482df01b600b4146cc9104dd00b60e482df07d200b406d85b30a92095c02c8b0717222f1c02086cf00460ffc02d86fd0df61c943ac81a11cf614845eb85750cea0da206dcdaf0a9216cc1f485991b5100b66d785490b6628040168e4d008610947588a531b02132406d86d10d3e45e42cb89931c35072601481c904d60a320e4c0390a920fa416f85b3039214bc7808575088e191c3688682839336bc2d9854904d236a429d8fb50bf214b42938301151a072485a41e583ca1f2c1d282de83cb15241f483871b5e07942d984a31b5e15242d9859883cb00a41f481a90bb2345c0f2911700b2336460b883518bd128e251872a83cb09ac0f24293808639f4726802b1bae0a4c07a8f3502a2134e28e8433803610cc04d43878a920fa416f85b31b5e134c3cb8da90aea0e1c137879b1d1a03f47518ff3090e1944007866f22e50e1e2a485b30f2e15d46d48e931b5e134c0fb867b0cea0e1c02c8ba3160e2f840f088030ff218d436488048f2f15242d98daf07d216662fc83010b31190e3678b068b331b4489a8e9e89a714bc78084a3894615d216fc0291775085e3ee826e83cb3c6441584088323064410e80cf80520794067419185be087401483e90322190c6e1821d02422ef432085550522085472d8217002e29b47f985990b3e134c3cb4643843a37345ee8191843a00a41468dc300520fa40c88ba2851b00ec2a48ee70a5e417445886430af616c46e786470d06292414647e18e6a33ea367c73517450b7e10e802905be1b3c067cdc3048e0a1c0678bbd0b763ac482c46cf805207967788dc3050e2ef452d8a5d0b76079216fc2df0d9e08746e18bdd043a1f846e1821300522e6c51e8b571b521d3c5d08a7f17391f8610e802907d2370c0c8c549043a06442d98da914023ed42fc830110621f84119821f171628dc3a790b48fc328d45bc874f044242d45be41918a9208745248a4716fe08cc10f8d17171a085400981908d9f0b7c01483e9043a1f8436788670a76370c58047e1843a370c5de8e9316111b3e10e8dc30a92087436785b31b5214ec7da85f90a5614941808aff14361f8411990b516051b3e5828a49148e2dfc0188233043e345c0c88b8c8a771b3c72642df90e6087416f8dcd11622f7216fc21d00aa00a46e1821d1ca600f45cd8a49177a291c5c6852f1e021524773840d0442))))) (q (q (q (ReplayFast.packedGroup 6 0xce0818027006609a46a38549068215dc2bd807b0cf619b426790cd0bdd041e31580450d82187a081c103004e00cc1348d470a9236bc86684870912019c85d853503f9040e013803304d215241a0857b0cda19146d740fb83d22ddc0868bf281ef1f5c3ea86bb0fa503be43a88790d4e21da053c84510d61adc43840358d8e1ad443e4033804e14bc0198027006a09ac1324097869e345a019c0270a5e00ca04ac8cb11b20a9446b403388620d7c0198647012e009a028c3bb00a21b2435b887c80cb047c68b405190ea1acc43c40338676152402881470a720cec0288147012a0d7c01988bb0b5a372c01385490af615240d58da701521a7c0518d2a80a33e9404a835f006622ec6e5833b004e157403280a309920144071831280cb34ac14680650f921f5c0d583630f89014645d85ad1b96009c02881051f8e42e434f81ab014602a469540659a560a343e487d706ce1f02028c0270a9215ec2d68dcb035636bc05480fb0f0a34ac0d28e2b0145011643b88750d7e211a019c09506760d7c013866f008a25c4331805102e205ac0bb83211d1e441c18183ad074e37d401982df00220402028c35f008a25c419d8051028e19bc6d780f90a92369c01390cd008a0d7c0b9879f1e86134c28d858d057501460228027012a0cec1af866f00a242e40de8f1b0462065c0718103020e05b40a784c909a20a342ec4051808a009c19d835f0aba094c02880e312e20c4c3b18dae80a30d7c2a48da70b1e36bc01390cd008a0d7c033814d01fa03ec3c2805106363d040d34051804e0cec1af804502da25c427240458cde0cec013835b008a15c47cd404586b6009c04a833b06be01940a3816700a2011414586071e01014685c81bd1e360ddc0844045804e0cec1af835b00ca059c0a381750a9243346d78da701f2121c125804501ee029c02883c3192e167c1f784950bd501161af804506e203ba032c35b004e025419d835f00ca05ec19183ab037a094c6d78763085e371c16f43ab84620c5c1bb83d71dda0eb416f43238d5a12142884065804e025419d835f0cde0eac0b783d7062e0c8c7a18daf01fa0194272c1bd04a60b7c0a7862d008a0a3408f84f301dd011669584e5008918b63e787c70f8a1e4c27242df81c60b7a264c5911bea3d121adc33b06be13241ad8181028e1524316435b86760d6c0a345d999de34ac272878b0bb1065e3e487bf0fa21f5c3ea87c10d7e065a264c18302f20d7c6d784c90a2119be1af80270cde3e92356c103020a0ddc0084645891610ac780435f804e3c24322423f86be08fa322c6ad0b621912356c5491fd919be32381908cc715c43de81bc8c8b191c2a4840d004e351c50081910cde019c6da8f0081ef15240d380f70819146e03d8d470a3518b66d385108c3f1b1c36589f28bef19142fb8a0d0d9227a22fbc6c30d821aec4f343518ea22374472835111bd17ae1b880451ae9028e85580a314ce212216fc7c70faa1f5c16f87d886271f1c3ea87d706261f222ecc9b7136a1afc4cd45b5930a187c4bb42e187721a7a167c2cf11de0b8448244f389da13cc46340658b1a01941fb44d38152134a2cac8510d4e21522c7c51102fd057e2fb815f141a1ab44f3453b8c4e431a29cc0f90819146e6d786172175134e2688d2a8677013c19d869089a33a54855433b867615247dc858f07ee002420644359e32009a218cf09004d0d7e1af83531d810d7e411835f105d0fb61f6899f13c10fb61f6836306ae27621f6c9c106a2271a1ddc84710921abc42640a9904a02a41a8836310450dbe0c4825303850d6e07a8dae8677009c78480670a9228046a3833a823f047c5db811d16b5047e08f811918250d062978026851b44dc5b3811d17a904ae095859506b6272c1a989da81d31a2c074870109a21aec4fa412b877627b42ca40959de2009e013809507d9009e0138dd90255085e77386ee8257009c5188ffd009e009c8c880370bb204aa04ac0271bb202520fec67b0af5068632a8340812b025402c412ba22e04aa04ac027146200b404a840f1a7102567fe80270bb2157400e8095006e04ae866804f1b5e37446668eb105ee134a04ac027219a013c0d08daf0aba007410b8549090e07dc01b812b1eda16c413281fd012a0a32000c7290e22000216fc6a70a350a362b7872b06e21444224861505bd025601b8487091212143f18095200206b4392862c825715245008daf090e00dc7b683e70aea1834224812b05190b7e4148801033221a2146ca01217614e428f801300f907f607a869083431f2c013c1fd004e2dfc21a8747152e1574331828d034204348858bf4834310d4146867d03fa085c16f802d004e326406d8daf16fe2c64645801f152e157433181a100ee36f41b7428d83fa085c16f802d004e326421a80db16fe322c68b823905190b7e01381fd005a326421a855d0cc60b7a013c1fd004e0fb60168d30847f202c406834b101d009e0fe8bbb086a08fc33e8431219a36bc01381a1843a1c8c30c4027886a085c11f843103fa036c0138747034201dc08683ed144200ec53843ed9b5e11ec23e90cd086207f47b4910b0fd230045fd836f0e761cbc1f641a1842e07f421a8747047e10c406d8c5f0a920684385436f9b5e11ec23e90cd08623da41b785a10a750686394873d219a19f40138ad119f6068488585a1182e) (ReplayFast.packedGroup 6 0xac35282df02e33cd41b8832280a705c41028cfd0782014c24243c182e21114102c68f040a3adc217420580560f042d78171085e06a4102442f878205c421743c19ac205c6015915b1d6e1a940d4868508223adc21a802b0352345c32d8eb50d4a16ac1de89ef02e205d44618a091b8e352c2398a1286b300c47df42058d4a1a1469380291cea21da0cec3c907820c32040c12702fd00ae1ac805300560eec1ac80811d6a04e40858eb702662a6c2ae819d19de103c1028c03188e409c662419d8776009c01583591d6a04e475b81331b9e080c207819d0b52309c0148d150e92326a0cec0291a7900ae1dd835901023ad409c810b0266373c54d8d170056322c6618c4318021d1453b402b8776009c1ac8eb50272345c015807f043a020475b81331b9e2a6c101819d1aaa305c267ccd908b2317a0cecd591836318c66e8cab033a1d2222cc09113190d66347845906b213260148bb0898b00a48b6445997760d66209917d00620eec5688d6515a6143433983591f2e3c2c1ec852f0bc10cfe8b28459067e01b417b86e08757101476b8e330a560eac2244495882e341a174c397073209a4174448588262e92222ccfd005233da21ac41519f102fe024840500622a7416e80bf07e505ee28687570252052c7ed817b02fe0f4c6f844338822150a218c02909f50ece13983b3073110be014841317650f0e0148d3a87770f0c6ec8377877645d41bb43ef809e424488e91091ccd0f0e1dd8bdd08260dda1c4c38902010eee2088376844b174411243ad80b2309c1688d1e8413013c01b9117035237446e18fb90d2209c41068151041210cc20640d39ec2034a1d5c4290db10e9e286813d079e0d9c6f5913303050dde6b091671bb214fa199c09b137d02fe7168333017d0da665182d118250d9e28686770df106ae2eb8cba80a73b5c7198dc3115e014c0d5435f808601b21aec40d0b260fda029c1af00a5025e1c9809686b739ec19782070ec10cce6f480b680df010c03740ff81fe006a145d0571bba07020f8c1f11cb50a063438de31d85041e81486470e82378c39540a7808a009c05382df020e1a34145835e820f009c0228d62814f011408380270d4a3854053868d05020a2e2758d4a8503009c3528e1510e1029e013835d014e0ccc01a41079e061a9401382810d1a0d9c1ad835f051644147e6810685171a9450b86c50d7a27c41458a1486b70d9c14c8213008a1a940138ad306b242241ad8d4a86cf011475f4281808a009c140886b06bb13ac6a74281804e011456d829904261a9414083591a9e42241adc4eb0bee44141ae4359a022430a140c045004e2efc20b8d58808b0d9c352835b008a0a042b98dc2850300dc1f384a50a21011601386a506ce38541b480450d1a21e2022c35b0052009c1b3804506b2129476b8d42808b0d6c013836706d201141ac84a51e0207dc688828110050d6e1b4835a86d717d42be4367804e0da43528367034603ba1b4c045004e0b7a145c71f051614ac86141158a5615d2022c1150d1a01121b3c6a5004e42246df86030c7a18d408d8e4107be0bdc17a85d7001e102422a851907ed0d7e3528a0b220a38541af40458b4a1a9401380451c2a21e2022c0270b4a1a941b38879220a01121b3cfcd10f10006011800086b3009c1ac435f9f9a17da1aec8710d5221ba08ac0271e0604521adc4ed10d50d66209882c86ab103c69e411588262f7a088c111022a2d92088c10d17a604445ba41a383461c9c34d406ba17a01aa1a0c5a509da1a34262433b8d4241c439f406b80d60f5a191c51110d5000616882270de60cbc08787a50e3a000438c431592a613d44c142df85be0c5467d41038e86040a067c0cf08190c8619088d913220d544cb432186420dac1ac89c2864323b41a988e0862b169c6b14115985604545f84313895a05d425943018a9e094c2bc42ed84be1ea216fc5af0b4a3442161c1a11efd0aee8448f00806b0aec01a88750d6221e215dc87110da1abc435428d848e424a140c735169d0206518808084d73bec140426588161dd20dec3ff037905ae17e816a8497437489642318826461210ac555042907f6293883883d316242db85910f3202320f1c5fd0585075e0138f1e837b00841ae41ab87b2144a0b5c3070629030631481e280673ff41b4402d9b2a1672013c02d006615740eb81ab0182152401385b1068232d43398650818305ac060419185f20c240fd40c18aba00b401981d70356009c2a48f011eb2009c060802d00663c64780907b0a220dc44198d35081e34b2060c3410aba00b401981d70356009c2a481910ae206f45278a6d03d219ac33e879d01820be42e641e9804e1574016803303ae06ac0c88571068200f4132802d0066009c2ae81d7035606442b88f01068206f430785490fd60fd422441918aba00b401981d70356009c7808daf0c8e127c0c841d7803a2b0a0b5cf3502d5004600880ad0fdd06ae0eb802702d600cc01685490356010c6d7847d03d215d40458dff159203020f4c5270a5a15bc36e41d782d620f401341ab86820bb20d2c81910361a9c40e4197882616620b5c033081210d20a7c59510a5053616b8394823f0c0434f85f8806715740eb80270066433476280270066351c36a4033804e3c240194103914a11144d54045808a040c36186c910f5040e42486bb1095)) (q (ReplayFast.packedGroup 6 0xba2188c41306210c9e2098bd281fb03f4730832701fa01b414c8208864f03f4191ca3103d503f607e824b88262f7207fc2990e6a421a07ec01d082601b420d80270622153c14c90cd009e103407f916f1dc211f423d8f690fd2075c10e80fd08021cd4154873d0ed2092c20e43118b522f7a07ec27b01fa1e1a07fceed031200f407f837c85c7052c3ca8123067a2ad2146c089001e1dca03cc04f219a01e47dc86912122294c0b080ab05ea1922130ceed1bea38dc1d78f1683d732fc348418d84a63bb46fa8f5d06de06341d7836c80a7014c3ca41718ce21bd20a9c6730b7e054a08dca310d2232fc88e4093807237d41b782db0125041e1428fc280db041c6ec806d0235041e0368372817f159c71c4083827a428a036c083081e01b46ec8f030fcd020e149806d881e01b405f81070836009c01b841102e20f0c0418d270052303c7b28c571f621e3c6db8cd3007e161464f41718836009c01481411a75041e81780bf80da103c05f84111bb23c0c6e182611a4e36dc7d88d3b196e33a402091171ba231d42c28c28817f01b405ccdd9017d01b6209806d0836009c817817080db02e403640e19cf6113423b40b9881e0a0c208841304260a345ee90cd009e084c7ab8efb19e20bdc05c81eb020e093414d80e116ca2eac5c38b9500022dd214dc2630cfa04f41fe424d809e10ec04d845500360f6c7f741eb807a07ac19a40e181c2092e5e384e917ad03862008bd701c2092c5f08341083903862df83a7049a2ea205cc03b08861e7409b80e1017219947b4428d88262f7423c840d219a3e5c2a58479219a013c7dc86910b260fdc22884cb1e4619e4256428388262f3a126c6730b7e0bb41ea850d0dd21bb477f905507d9092e2d0804588362f5c0228be08407080c31242318af614ec797421b896614ec6c94203896212d430c83d907e107d6048810f05a23d4a0f8d0f5009e43340fa40fd9c6e03f40048f4b0435054602790cd1f721a44529815103e207d6848911d05ea0fdc716915683e31a447dc804f1c6e0a244c980091ee5064e0a58ea1094643440d041538a9e0932024c653009104ce1a7856b06a1041e17b82f522ed037e6ef855a81bb00ec7b340bf9f720a0c6788efb0d223ff402780371b6e37446eb851d00361cdc05583f71dfa1caa052c6470186379c3954073883634ac0228d2480a70cdc06c40498caa1032023c3cf0cee17ec28686e70c46364a015c053006200ac03d8035079e0124039813d0cee37ac2fd850d214e10ec052802705c604cc02340a580e600ac01a80530352171c08380a480e701240c980dd00a606a426283ab03e10126015803500a619a4029813501be00ac01a83cf00f602fc283817d03ea0124202807307e614ec1ac815309aa1b9c33a8a9c817f014c09a81f5017e009c19d41f581ba014c0d48193098907c606e8053035208c20c9c41301b9011e021808b14a60a3418480468267095c3f4861907360be46fd4107879e19dc286804304960c9c04540a5879e04f433b850d214e0c8c0f880a481bb014c0d48bbb1e6a014c0158035079e03742e3867522fa04f46f585fb0a1a3934220847d03063e9c31b40dd8086014c0158035079e0c4409e86771bd6143404581832266356a052c3b304e61b9c0e7839a80df15042a386e307ce0c1c76e405380a601bc083409f821e0a6a037ceb70d1e01b2029ccfb1a2e041c01580350a1a04cc2e38673214e014c75b806f06fa2eec2cc8c171ac6336414d8c5e80df345c083802b006a143409985c70ce6429c34780431e6a07d4029820300de357475b8bbb0d1e34c402980250a1a19cc853859904720fe460b8d4b00ee113438187070eb21c447928059000e0b4404f89cf08de0292037c043006201bc03883e11b3a037421d8332826700ac083803500a6010c018807b011639342c58151081a0e8400d8133020e3adc013824b0326104c21e824a8327292420c8ad6826739340a88eb121d20a5428681930a2e1774720877d078a113c0c140538a1a037c09b80530645041e0838cfb0237103c68341078d1e00ac08385c702362a6c0998dcf092240a4101856f0e56377c1a2833f081e00a469c433f9a2e355460b84cf18c632ac8c78cdc83eb00c419f411b9d7e1a3c0354107805600d43478027020e0dc48748027005600d4083827522f2046c0fa80e3028e1f020fac027005600d408381f50462345a083ce4d0086022c75a81070fea059c0b4824b064f18846ad41f5804e43a406f81331d3609d41188f350d1e39347b090e9052a45e46f28eb1004e00ac01a8043006235340fa824b15ae105456741f583ea3ce4193831902560d3c73686df03261874055801a867738cc29280df067601ca1b8c4310a8633f219dcd911c790c8e22191288623009c3d142e3804e19cc286807b04d2388c80f85fb0d2e3bfc23e847b21721b9c3108534840b0bac82a82e3062e174c3044171805210445d9411b8ede0f7447540538dbe40e201ac5cb004e1722015c68f0236014c01580351e6a01142078d0508263adc5d0411b99f600d60298027006a00ac16f86a502e23adc036c413099101ae0148386806b014c013802b0d4a0b7c10280350d12345c1de804300d6211a01ac053040a00c401586a50236009c16f80431e6a0cec01a80ef00a219f418881771e7201b2102c053004e) (q (ReplayFast.packedGroup 6 0xfb4048898d042e0dc2003c5350046019488b80371b8615046cf821d030a001c1ea840f07860ffc02080d703c21cb46d14007a22e008c1978789040e1cc439987610dfe1c4438d874d0142408c076851d086210bc19e8007029207841ba83ff1cf6017421a83f101aa1dda0c2c35509260dbc20083ff0082035c0f081f480cb06b421e833503c2035c21c81bd0e1e019208dc535030a093410182bd222e37441f9824b08b2046a0c2c535030a133c88b8dd103d60fbc23b916306b1061629a802b030a146c88b8dd107da11148b1811a830b013c29a81c303fe06340c28ffd232200dc0f88fb8830b06141138023035a10f40f08da305a242ca0f8ca5303e1070e0c6817d0237013c88b8ffd023607ac20083530d220fdc24984e30292130a0c6cdd102f9024e2c8879d0a4a3c4a01ccf010a5e00f419c82530312070c01c809300960632329c41507dd1946013858c8c97105c6b646458e6a2d0231bc23509e9090620a8d3880e701cc320423b8a6a090411d82bc8c5b105c61345998b322f72315c4151ad918a609d903e88eb134c11b824c88d311a4427846b10a111a623a846910c5047e2d28549023d02ce6ea80b28c4b09a4690461fa11236fc395400d83523ec429a800d09d911ce400880508da118c23987fd0ffe42b43d84619882a2f3a307c5d71459181e01584b08bfb04d47e845f98d0603a22fbc42b1da117d64d1889f08d6269208ac42b022917ae1a88d2a822b3ffc08a84488bc3329c014453d882a14f2248c4910cb9176639a88b48b1f12342c745d3865e14d2140c6470501124632f86590921037e65380de891b123420b84328b9b0ffc69f45039e560bac30a872a8923140c69544338866149a1f8c49101420fc212cc0591b460d1210bc0370a9e096406d81f7042d172e09c8fe08b93105427a442f9e0610ba2e3c41509c9170e20a84fa81ff015407f40479712011a140c03d050116de0108f9285c728ec171436186c21d2a2d9c11321f9029e25b80a68b63102c65845af8ece009a0b5c2f502d50e961d280268b5329f401345a58b66009a2cfc4411b49004621680108b33105c6c145978c8e19fa2cad0891b7e26522bec4151b1d13c6278815e84b70ffc2be41c3837e3c140e1407984b60f3409a90d71a4201e4325867f0ba2175c3068b9880f3143c2e180788b2314ac2238e428007000c02e458f8866132a2c6c4170832132a032c0650fbe14d22c4c4150a4d161621d8e7e8afb10646a0457b8b7a39122b3c60b0ac703a40958d2a82631424098409797620ffc583401d803a025a1b4c01d06d1019600e806481b7007406d4025803a00922a1c01d0b2d079600e81e48a8300743f2453f803a436229ec01d1acd14ee00e8d628a73007456b4535803a345a296c01d177d149e00e8bbc8a3b0074538451b803a2c1228cc01d1719145e00e8bc08a27007460b44f7803a13da288c01d1ac113ee00e8b3a89eb007465444f3803a34ca276c01d19b513a600e8c1889cb007467e44d5803a33fa269c01d19f1133e00e8bb6899700746ab44c9803a2b32262c01d1aa912ce00e8bb88963007459b4493803a2fea248c01d1829121600e8c1a88ef00746094445803a2c2a21ec01d16b510d600e8c1c88630074539442f803a300220ec01d1679106e00e8d58882700746b44411803a317a207c01d17cd100600e8c3e87fb007463043f5803a318a1f9c01d186d0fc600e8c5c87df007462d43ed803a2c421eac01d18a50f0e00e8c428783007467d43b3803a2ce21d5c01d1a950ea600e8d5c870f00746b24373803a2b4a1b8c01d163d0dbe00e8cc286b3007466a4355803a333a1a9c01d19ad0d1600e8cd88683007466f433f803a337219ec01d18150cee00e8c98866f00746984335803a2eb2199c01d1a5d0c9e00e8ac48647007459a4311803a2cfa174c01d16490af600e8c8a852700746564283803a3202126c01d1945092e00e8bf4840700745bf41d9803a32aa0eac01d152906b600e8b9a82fb00745dd41598b863d7a0a8c0d703e901e61ea8f910dd60af2039cff113fd01b63d79008803b0074036841b005501b6123801d88220072035c32f040d00a66ef84490ab60fd200ec02900d60074599406b803a00a46a0806d1bb201aa036c029003a1c12035c029003a106c013835500d6373c035801d00da16a40148037081e326c2498d9f19a101ae00e806a808b164c206401d808a2d34039801d0836009c0368299064600dc02790cd1bae3ee45298dc303e2158c03c872a80e70a4c022c0731bb201148ba40fd8532048413987351df101ce1258045803a3ff4022806d0532106c0138dd9006e445c0a840459ffa106c01380fd00da0a64022803d07dd01167fe80fd003a103c20d8027009e4334036829900e60c9c188804480e7106c013804f219a01b414c85a9050601160228f97088210ec2068d930932127c2508525040615d4137901f00e60fdc0d6800902f901ce8668f97081a11fc2208d93017e07540ec853d049a1e1c17b8e34808b01b414c81f70e6a013c86682e907ee38b47ed808b017e106c01390f508aa175c2f2847b20da1034039850d082617240224073895a28e433981590ad60bac039894312460d4c49b42e9a19a02fc20d806d05323ee40ecc0270b263f246e081d90baa075c14b90ed04de0bcc1d4867d027a) (ReplayFast.packedGroup 6 0x6ec895824f21ce051a058c0af0162055c2839113007a07b472b8ec50d263ff421480cd1c3a0bfc025838483db020c00240b1815e055c28380831e6a02c20dbc2a7099102c601e8f012226001423c8e571d8a0f9c20686930a523d9c2ad845114421bd2057c1570a0e444c7d184d909ba120c2408699015e2e6403d8425099206dc0588417058906de01e8d80815f06d40578f98836b141c0ab8fa30106097400240af82ae141c26e86991fb238bc04191131f4613642418481016202bc85b41af83da0b12057c04b009a005c0078297015e086477582c91b76161a057c24f000a109403d86d7200a05fc05781468163013400780831b6e01fc85b8251052d020e79a81571f32003c027804b06e23d9c70e836901620dbc04180711ba23cd47cc800f009e3e2c3fb83711ece08946668ca70096387485b8157035e22dc1b28e2f036a184430a8f4281630dbc1b88071016106be1b78dd702e605d47cc8071009e3cd40078f8b0fee0dc47b380831ba2089403f8ccd0c3e10241f181b7035e0caa095c31f06da04aa1b7c36f06e33a64019436f8106009c21980830ca10da6283869486ab17b422b40839aa6140450f84791f32012c027815708ae38742eb80831c1a12b20dfc83b037d02c656a903701610d4e3528209006a248a177c48f09720bbc3bd84f6869f102c7e9814b002a023408483af22b90c460158310853f0a7c36286b913110cfe6ef8eac867b0cf4368803316950cbe19781190f590cf619f834f217e0cf20c7c40b0296023485f8423022a0f64251857706fe15d2078c4410876199c79180f10aae063a19fc33f069e12dc36881a3063a034c5a78b5116662d042268a050a160cf21a7c071160d0cfe25b85a51b5e3ef44c982bd8b4a1b44758908105790cf620b818485d31424043842482c71a740b182e88673005c7458f2104e900ae123802a864f181c12384b0839709d472480f58afa361a001c02101ae000a016ce65007a00cc14a869f1d6200b48798a59199900b60fd81cb050e16ec01640eb87b2012c00b803d00aa0274075901d01ce0c940e040eb813a0f6401e8e6500660a547588055064e107c2dd80eb08560cd40c18181094203d46ef848a866b005c2f383d703f63a2c1c08f42864f02741ec80171cca165401e829500661a7c2018eb100aa10947de8ca71bbe08942a2877f0b3a15241438cc7064e03a42f3911103f60702193ce6517c103ae1ec8437002e00f473280330806109403d8e6b0292052c5b980eb0216060c2f38ccd14ca29148248a5481d7024407585b685bf18a488c4087827a142c2e286130bf63e141e7847d05be021c0bf42df827a391c0c18971226637aa15fcc2f1e4a30320e4cbd7178e08bc5d8407180e2009c6ec8004815343346424071a22e02a43958dc3006e01f46e880710aca16f420684a10856377c15f4071806e01f46e180a90e5637440e48dcf001a0d242818d9f14f601c421241c98ad615c425581150819063e00b818f097902a66e88dcf001a0d242818dc30ade109401b807d0ae6367c88b8a7b00e305d4054400d806e425c29a8071001a1b446954071806e367c7268e7d0b5e101c038400d8d4a14d46e1803700fa373c78181f703920b7c1938d25001a16942b285710ade068c206872b1b8a1284844841f1a3a348c27185b4801b0c9c29a8dcf006e3c0c0e481f70d4a01f42128175001a187c0288333876e1a7a193c5350d4a00ca16fc5350d4a0b7c0198d2485bf3c0c677857f1b9e00dc6cf82de86473e9c35182e9876e023216fc059199608cc69442bfa22e00cc24542bd8a8a16c214fc9570d56255213ec6470e421b9a129c647198d08e630685968443433419340a1814206b411085188467169c13e40718086091c1da8f3b00e108b611688a3136211c44d4422d845a228423589ac845b118422f88a6844f08cc11c8202842f19cc808420985be009c28885ab0781081e420884908be210a100c20110b611ac3da420188c2117c3dd41f1800a009c2c741eb804e00120e1c8c30d4e23020dec40320fd064e22684c11e49063620f89fa830b2d1474984c482a31dbc4fc411b85720d3a068c5e50906046c06884d68237120c76740b98b4e4392050c239045a0dba043cfa70dcd019620c8d7680a700ac20e400d853e0afc6774005800a1312005c14b010e0b8c0c98123079a014c0bc40058016445c002800b1ba202e478182471b6e105427d83fd09d213cc27a80410019002e20b817c800b1314002800b082e10540d485268017001420b8a3102f900161d580050016131429e841700ca171c29a841509d2149c88b8dc307fa0944048898d09d901966e8848c801714d4032858d001600ac26784cb08ea134c191824d08ee0da488b8209006e375c0f083ef0666042c0de80910401002e2e385350056162410480370b8617240f0841509d213cc00586fd037901962c68dd108650016002917f1b9e05f2003c6ff0e223c72002c53500560eac003841d09aa106c0ec823303c2105c29691171ba20fd4242809105a20284389870d0e521c5400290230a421fb419f40078a6a0eac8bf8007049a080c15e91171ba20fcc1258091131a00dc6cf8282800f046c29a802b000e133c26983230666445c6e881e107fe01041f7815108ed001e08d853500560634003851b05d2111488b823305a2)))) (q (q (ReplayFast.packedGroup 6 0xcc6e8841506b20934000847682133ec4005824700660ff427684f50002374427441019dd21a8a07cc07102f9002e07c90bf001645fa07cc00b222e05f203fc089011a003c157807e813305ac2dd902f050e023426685450bc61544852400b82b2002a047caf7082a2ba203cc8831102117c442402994ea0c345758af10c5e2b2a005c00b050e3b1a005c08f217e071485f802902ba000c350808f001601e42e885db0cfe052c04682b30c42028a03ccec900f205ac014807b02ba0c34001800b217e1a8404780f909d63f4c1e8800f0212107c04c8e170d0a028c6df83e28133057404780030d4200a485f800b01f2052c7e9801509d60f4408480990912107c04682af001e0c6c0b981010342435466383e08213052c04081810d0a25c40af40f9800642fc6be8029029602341578fd3002a0f4418e82470066000c2e6800b217e0574350808f0212107c04c812702f2385c07c86851a4a12444f189a7069a2772093c15d02963f4c00a80290132122420f808d055e003c85f831b02e604040d090d51c320f8a084c14b01020604342897109e1002e18e800b222e2f82005c02900f642fc034800a81cf1a341ff844d031a453a03cc04b02b60222014c2990426052c0448015001e109403c80291bda129c1f3402980f2052c046827f0112109400b800f002a05ac348854702ba000c350808f07ce422404c840b0912147c66380e70202128c093817502e600a411286151dea0cac155856281cf052c044842500f2003c0ae80030d220f9c0478015011a09fc04c8489198e422488b81a1079a05c40e3800b8016079a04cc1090092457203cc08f0296022400a808d04fe07546df842502ba000c3508423081a3c9c24483d9222e01e408084a3024e05d43428171038e3d1c79582770acd01e6001814b0112023c00a808d04fe07547938691081a36fc0ae81a1079a01e42ee85d50016165c0f64079811e052c0448015011a09fc0ea840d02ba06847938099001601e42e885328133000c0a58089011e0054046827f03aa3c9c206815d03420f3470b84871b7e012c348824701ce0be404c81ed82e2079e0018d8b011e091c01981c503c3361c619862f1a890756205851523120422047c14b011d063e2b4856b0c2d023e001815d07ca36b42e08299011200540078f6f03c2023c080810904261b44244847f0816180c0ba818f07ce3dac70781d483c3098c044804b02ba0f942e0816b03c23d6c6fe81e683c3170413183e503c215e42a6834e83c31704044824704c600540b581ed03c20b020f6c37b0711079e1a7905c83c33f7470b415d850a057404641d582e2071e0348a64838b18ac6bb41bb8a5e07da0dcc7350f7d06de21282b1056a405a0dac08d05560caa08dc11b1a3506be42b847110c5067e20f819f0976117442d419f88be118c42c418588ba224a0bfc129072905461ee815111d501ce5c1807282e31a7c0744157809239ba096ca53025904e609c8a3b0296048c1468ccc8103052c040414d8942103209cc4a31fa6052c1718b6a815f08740a68120806702bc5a6803308322c1a094c049068d03561fd82ec8193207c10240af867a0eca04cc6471b65023e161815d075e0232041c67d0af6000c285813d034628e484482ce80673764019406385223c3c2aa87db1ef900ce0c28071082a2d32001c063000600ca031c0630006020c79a81ed08f2354c206864d0d3a0c0c83b800f009e38747b34063810606e400240038a0e000c03d8425011e000c0318ee1232606ba031c00300c63d3c0db406380c6000c2f682ff0a0e055c717820d0e71018e001821300f602bc2838063011e3f5421281d5046e2b52047c00304260a6417d819e80c7000c0578f3504260a6417d85070106067c17882fd04260a640f9807b1faa10940e381e703aa2b540f085a31245000e05781570a0e444c041800300c600141d584791cb241340bf8139036a3b8413c80d50376026482a808f0cc2040c09b875e811f032418d808e813306ec057800302ae020c0028e5902fe04e40da8ee101aa09e429a84790a0e395c889823f1d463f6c094809902e20d820ddc00302ae020c00281b508f24134283911307a6058404741b5800605fc041800508f241340cfc08302ae2adc14b90b682ff141c0ab80830006001472b869308f2018c8898ffd216e09fc0b0900508ae42b42f484ff228104e60ab80830006001472c8063015e04f433b83cf1bd6388c832828f215a0e6c1cb910d0f0d035611d864081630a740e240638006055c28380831f460012001c1570a0e3ff40b090b70006067c1db81bb09b9000e283815702c2444c55b83c502fe401406a90b71f3200fc00b800f002a137c36880af1e6a455c06c8063065202c47ec81b508420fe40fa83d90216093c10c813911d2000c1288185161e10e45a042518e6a22d4315424f9aee2d342ec8d0e83eb0fe41f3843703ea166410cc4190c3107d60858139000506ae4a8897d06622502066c94712720d2c4aa400380b223a400184151a4e2d346188c7b0e6a07d2001c1851ada26cc61383ad000502c67cc800f02c21b447fe80af215a115c0d583e6815f055c2839113015e02c47fe8ab702c20d5480283c502fe06ec8268159019906ee2408456819b3e6400b800f002a42dc0b08157156e137c041829722ae03640318e610636) (q (ReplayFast.packedGroup 6 0xa600e8bc709de002a00ec065000200741d5800b1a06000c28586d11ae616a46bd81a31af21a3401481f70c8a2022014ce9307550076000800b0756340c85f850b18d20074610810d083235dc36885a91af635e40418d1b04c20cbc671401d8756002c2858ae315c21a02005c64b178e18ac0388d76800b001481f8bc715c22b8c671803900c900160008dd7178e10646348e9303ee340c6bb805919c61914002823502261fc412b8d1a800b00040fb81b900650006014807f000a36b42858d6d00d2001403f8dad00ea0f3400583e5020e04a413185c12152091c0b5907f003a07e418c839302d2022401f81df000600041fc8033003e035c02e86fb0eb235f4123803301aa39ec69c4075800601fc00283a502b2068c00583e5020e04a406a80d3000201a4086809d0b8201d40a38079012203046e38e050c0604cc68f409180fe001400e815900d20f940058d2b197231dc8b18cea80f3002c034809d000201d40a3801d000a01fc1f28107025205640018299042604340b58dad048e00cc3238ee317ca41cc7078e070d06116c1f385d1031e003c77a808907a205b403c811a803b001403f81590532084c034809d0b823c04176801d20f901a6001829904260244002807f0b823ef4083816b1b5a01a41e883cd02ee05d40b78ef50112174400a800f05ca02dc08040698532084c048807f000a0e940ac81a30b823ef4083816b0002091c05d81f90c7a3bd416085d10bb601a413185f881770244002816b00fe091c00583e5020e04a40ac82f901b23f7445d83190176098c1c981350052001403f85c11f7a309a05dc299042601fc05e854b0a9a033c7cf80ba819f0014005807f07ca041c09485c11f7a000403a814701c604cc20b8c06817b001403f81590b823ef4005840d132603e405d80cf000a01fc2e08fbd0016000403a80e3028e0f94083812902b205c42f540bb800a01fc6d6803b017602f40b48c7081f3001403f840d0b8241fc084811481b30be414c821300fe001483f81590b823ef400583c701b210343018993020203e4084c3d904da3e7a080c62d000103e603f80050b820b040ac8fbd020e0004721857302e2105c6c340d9800a01fc2e082c10532084c2a5854d0ad2074403f800500160f94083812902b217047de800100ea051c07180d91c0a04cc60440d9800a01fc2e082c10ad6056408381711865035618e8004812301fc0028299042617046d68f0105da0354323801d02b23b8a00ec00500fe36b42e080d51e02002c1f2825f21b604a40b58f5b1dea0f34312822480331aa40e140058006042403f83a5000a024477d90cd009e03e400c83a907560a64109800100163d5c86480451f721a4417b83d1020204a406c8f0d022e0fdc6f085931f92006c20685d507b618d414d853505d6044c08e8351003a15c424d80a7070d047624e81650c39045e03f83a5000a0a6410980911eae0f4402790c902023c340058efb02520bdc3488fb90212433407c8019075600040048ef308aa103414d85d70a6a14fc1758635022604cc0b2902106560aac08141098122433403f83a5000a0a6410980be81230ea407c801900fe0e9400283ab0002002c1238033081202440ec833b1c7239ec117824b0eb60a4c086871702a616fc3d28283074e174a048c247081201fc1d280051c720ea407c807f074a00141d582470066144c29d83370122010473d822f0eb60e1c3788153068903e60058410808b3fbc5218fb90d220024022401980fe0e9400282990426091c75e8f01003214bc762825f009e02a424f823080f3035c03c40d9809e0e84716835c80ff000420c807e813311042c2407f80fe0c74288407f80fe000c6c4407f9aee01fc000824700660a6407c8099042614e42798e7b0eb61c5c13582950f1a3ac427681491daa0fac2d984e909c214d406c915281f336342888d41048e00cc11781591b1d01fe0058c7a8053105c000c001013203e4000800b024e37447d8807102b6041c2e581590252349c342802907a2042408b831b06a205cc0b2807f0849045e01483d10002049c0ac85cb1b6e374408b81b70c3e140c19541178052049c00083d102b2172c6db8dd11bae370c30f850302d206d2084cd27022e04740878c748053041c14c821302b60424093800300e2374407c816b048e00cc7ab802906163bd20adc0010a6e049e07c812717b9030606088c905a623fa093c003000236b4285800120fe0fe46d684e10b8204240b5824700660a640ad812704262f6c5da8a6117a60fac31780410da2041c77a814916ca064c5f183d10b22327485890850d15056e0de8000824f04245d88247000200cc5eb822f02b22f82084cbc700e22f1c6e880f91b6e3ec40058cb319ca31ac61191630b96349a07cc00102b2042407c8099063a000c123803303922f7a084c00117c203e62ae81070532084c0b58dd11b6e14dc2e58159006e375c6e1861f0a0603e408482af05560ab4212817306563bd42e885dd044a288a084c15902d602340b3816902ca06dc195913e81f305642e585370d0a374408382990426000c0b580f901160234025816702d205940db832b1dea177c1128c9715c503e615782ad02e1026614a85bb000610947328098800305f46db80f902fa002c01b8e49204a14d4084865301f205f401b8e49204a14d40848fb1048e) (ReplayFast.packedGroup 6 0x20e00080330e6a1e0c4d984e31a0501f645588b9112a22b445e88bf0332157c31f824480e706144484037800201ca014c3290189006e00084250b8a1b6c723801b0296060c132876c8037000421285c50db60ba400d8813102e11bc005401b800207dc44388a51152228424789b2802f0004210909f002a00b421285c5002e003c01b803b07b6294c04484bd024209cc06580291c8e1b6c00d90570135006e161807c802f0004016807f0842427c00a84250b8a100c1f38e1d002e09c46e1815100360bcc161808f00fb00040a882710066415c72386db01fa17c200dc63b011d005e000802d00fe108420183e71c3a005400b8089011612f40e982f5003618ec055807d0105005e000802d00fe10842018e1d002a10942e2804d010a0bcc1e58297011a025400b809d04e6026c30a80870bc102760008820812b0004026802d0842005403f84031c3a02141798297011a10942e283cb027e0b6413980950db6026e079817e812b00040414085800201fc21285c500f618ec186804b002e04fc041c12104e6023a025c39f0109005e00086130c1a178200ac001005a10942e2807b007a265400a80171c7601fc025863b00ea0b74041812d009a3a2c1868381071a021687586e707720232041c011085a04c404d4075800207047a181870979012e00082f505ae3d0c25e4017800200544ca803d005a108421285c50806076c03d80171d0606242ab90570c2a012c16d831700ea10342ac80990d0e021203ac42b1b261122025c61505ce02b4041801b00963a7200bc001002a265401e8421005a109420181db00f6005c03f807500fa09d4048c7c31d1612f203ac07514a6139c7a1407f80020c1c02584bc80eb0c340268ab703ba02ac3244017800200544ca803d005a108421285c50806076c03d82f505e612f400b8f431d161dc4145807f0c2a09d46eb838f0dce01d416f80de80eb103487f85f6802b00044ca803d005a10942e2909f09b616b46ee806106da07ec18f801500c63f1403a827504fa00046eb8995005a10942e280c3010b1b9c001832280eb000484f806103f60c7c6ea8183000210944ca8075005a023484f803d00c207ec00a831f1bba16b42e280851c7e156406180030c1102160248342810710fc22381571f3d01d6000909f00c2018c0fd8085116d018e000909f00c207ec18f8995007a00b4212807b0112022c25e8189003602ac2134061809a07340454015800237742d684250b8a0bd418f8319064a43ec25e80151f8a000400182e9030617f41c8805d9bbe1822016c001213e00cc001805d00c6108414a8e65084a3ac42d4831d07f21a7c03d802d03be07dc45d84db032237541b681fb007a265445b831f0296060c08580ab089e018470d80c70252020c2fe8ddf1d5a10342c5808b007e3f1410e852309a201d2041c001063e16e413a84d1025634aa016c00100ba109403d85a9052a018c041803d132a00b4666809119220b0c754875504ea0ce416d83171e363f4c89381830b3e051a016c08300ba16a418582f9076200b2048c083007a38ec732805d0b2a2654212807b0b520a540018ccd05ae0f240e08f43010244940c58089011604a40b2859f0b160e5c307845a811f2054005402d80c6427c0164083800201742d48063011e020c09080171e1d023e001805d063a3994031909f01a616a40198091011e002a048c0010b520a540199057211225c46e3907307ce0604007814b1e1e04a407e82730be1023e0008473102a1cd413c824904e5020e000821d042a1fcc090407f807a179a03cc2e106660232034c0e11a89018e0008dd70e5601747148425211207a46e18063006e01c40018821024a37640d48dd1050213e47568e6b02ce13440e5405d8002000c84f803300ba01c46e281450e56018c6eb841f094e20840d481751ba20a54732859505021a7c0748d8b03c2002a032c62f1a190176000806500760f8c20f805d1c8602d4223879d000604d40918175052a39940b4844b05861a7c64e80690b2e09d42b14065800201740858003213e00cc285817520420a5473281691d621a7c044808d001e005c01f829107c60f9c1fc841f211201a46ef8ca7044a1dfc129834f01d2051c6898065191e06fc0ef821d00eb23ec2828e6501d62d9a032c0fd00650176287800300ba107c1f183df001e00ec045858b081a12646ef8fd31d590176001805d132a405472183e7001e142c0008a530d3e022478780d31fa605bc0b6812900c21dfc2a4827302421f040d880e3045a073c1c940618aa2018202ec00300ba178c2a9840d0b62193c2cd831d0a890176000805d00d2094c001909f0a16108c14a8eb12102329c11283db21121a7c3bf8e8d069e01d40328001052a1a7c74681291d62333417b807904ea0b5c0ce839680f3000417b8129037e005c044816f02e20e6468980fb1a560544095809480eb000413981210f82069407d405d800201a4001909f0f3a00ec21f84470c6a0a54758869f1d1a01d42458129081a023c73b82cd058e0b2c05b80b302ee017203ac0010272280c75040698002000c6d78549085612645018575022a04e422d406585e207ec879405d8002331c13983970ac500a6081800a803b1cd4124400b801600745e3813b0002002c00e8bc702823084014812f18d2346c0878d03207e3ad40fb86450f7d))) (q (ReplayFast.packedGroup 6 0x117423087b8806f217c23787b6805b067c42f885708da218a014c005063a096c02a80170e6a00f401183d90a62000c069850f083e36fc03c859701ea028c077817702ea16ac10080f71b06215c24b88648047000c18e80d3000a10841f084e10a1e10dc11c8dbf00f2053c23480691b15005e0008003063a034c0028015002e1fec03088b31baa11a43d940178002000c18e80d3000a0f6400e8061116637540fd831f0c3a0804103841f0546218200ac003063a034c002801507b2005c00ec7ff0ffa1174230845f10021ec4402850f12e1005e00080611d4e22cc6ea822c802b00043fd8ea71021004e009831d000a000c732811f08320004687401380161064007c001001e1b44687400f8002000c18e800f1a1a0004689822f19e9003e0008d10801311844b54005801200b44ca80050006003c0388dd71cc2129c6e8911701be0cfc206400f8006003c00580091d4a00b418e89950052001420f83f9007a427c019850f0b2a068c00980511a8a2f8400a844d1b1500564308843054a02c2009c0010a1e05bc1cf8089156e0cd2007c001001d00260008009001f0c74002800f1a1e004c3958dd7094e2352009c0010f21003e000909f00e22e8c007879d0929003e0008cf5001600cc602850b0006019468340098002427c019873503ee0024016831d1a860014001850f034634fc3188d448013427c01980590046002c39a8005005a0ffc0208009001e004402d84170df61d6473d80030a1635f2008cbdf0b46169c5ee86d117c1003e39580011bae129c6e180710006445c6e8882102d20cfc7d6808c80130004002909f006607dc39a800b07fe1fec20f80fe800b000484f80330842100c002862103220024007873508e6002a007c00115650026000909f000a0644311862106120c14212802d007a003c35285c51eba12f400a83350011003e0008995007a427c00281910c4618842ed8425005a2bf42de83b114b2375c1338e6101861de403a40058002108401684250806076c03d83f9213e001403885bd0022005c0098995001e03c443f4013800216f401981f70e6a004c0058be11a8a200423980b108ca42244b8845d1121004e0018001006607dc06987350b7a002c02c801317be2ec40738bd68027004c40084730ae2371c14f4017800200b42108403084a00142de8011213e00cc6898d11001633d400180d301ce3432008c1a301a2058a007c001000a108401684250806076c03d899501e200e42de82bb007a427c0078075002200540d38571009a13441cf8334802b0004048400f800200b4212807b000a00e403f85bd057600f484f85ad00c2018c1b683351f8a00262b884d0800b000484f8015000a370c00780091a1e00040fb805917ba004e11a87f08013000484f8015000a370c00781f70012016411b87f080130004001909f0842100c00a8009005200146e1800f03ee002c02c8cf5174634342268243123d003e00080330c86106400087351a1d00160008009084a005c00a807b213e00cc00282791bae003c39a801d0026343a00ec0990299004e00084151365003e00084210806109403d8017005a0024002801504f2375c001802903fe427c0fb85c50d4a00cc0928dd91ba20cfc0528ddf01921034191820f041a022c046804d02aa05940b38ef500260c3c0d580370016003c23280cd12660d8c4a640138026226c4458357111100162108403001200a400b8015213e00cc00e8004805338740b0907a8027227444a8893111612e403683a2800b00040048017005a10942e2800305d20f3c0408005041e0124756840c800b00040168421084a17141e7808105d2000c00b82550692087400481ff213e00540fb86a507f200cc002818302160e2c1c881351bbe0cfc191840d0dce083431d808b061e00fc0d580370026003c2828bc6801f003c06b8465126625342ff82d48027222c44683311135003e4b9846511390016000802d084210942e283cf01020ba40018009002e427c00a81f70806076c899828f000a0e4409a804b00b9001612a83490aae07fc352807b005a00141cb86470d9a3e7c756840d041a00a400788cd125225d4009897a801f003c231897312da08a4493402991a225fc4c3892b0027160c088400f927a118c4a240098002005c0ff909f002a07dc01684250b8a01ec019872b07ce003c529808901160a240098279041608342068009003a3bd40a582e900520ca40b288b5000900a6000830f07a6000c1a481f70d4a060c1c5839106561b4c0148037100e015c198893d12760bbc4a44057929a252c1778956806f24fc4bc8331129d00a600081f70066006c06b8087011d006e03988948027000c000801307ce003c0448421005a109420181db002e155c84f80150b8a01ec069800b000205240fb80330c3a22d40b287350f0600a4041801a805312d486f84ae803700041f58cf48027000400b83e7001e022c14480890292294c0098e430e56108401684250806076c2ab909f002a07dc2e286a500f60fe401990571c8e1b4c36d8029003600dc1a48c3d072a042c19682111dea03cc024840d061e18cc2f780091b26120403e800b01ae2fb407687190eba021c0478057057d023e49a897b12ca253c30082d4810f00040fb8083010b11bc232896280fb00040fb807d0106224444488971136066c247855f03c5) (q (ReplayFast.packedGroup 6 0x4c0178f011d8a07f431d80470a6a00741a2809f082100360278044801700140be4001800a002c01380010692003430d8003001e1a24008400f80160e1c000800f0792009c001800b220a04f433e863d0182005c189914b213611f423d8575021a14ac292803c802f009c001800b001e4414000813d0cfa0f2431e80c10876110400b905106f2432c086801c802f15342a5803d217e0432008c0130a2e12cc29685190466080a007c017000204f4005802700260d24006861b0cfa00448a583bf0aea09a46df852101d2003c18840178006002c01381a280230004005867d211203a41c3400f8a2e104c1a082930e6a0084025400b804e000433e800b00060d9c6f585fb0a1a44cc23e86e9007e1a8a005c3cf000300140008003075100060028535001201c400584b70002003c78c80291e5605f400e80590a1a046416883871b7e1d4c2538016801f01c40088373001d00460058011001214d425b80010a5e0f647958017804e004c28683ab070e008c1de8059002e0b4400e4017939a27244e989d5002e05dc2388018802f272426389d6802301c4310800f0a1a36fa007c0010aea00a44ca802b1f2d002e25b8001000a0024009802700e214d4053853b02fa0074853838708220cbc1a283010b9e013402c82d1014e0e1c1b98383096e14ac29282171b2610ec0548453066e45c40054001800219cc0028003070e029c1d440018ce600047de83868003126c71b8fbd001e19ac339849b1b5e000c34d84a9094a19e400480710a6a000478082eb0022005c1ce80230641005e0098535077a00cc4d0898b11ae26742c08119002d003e7de86790ce60adc24d84a9094a14d40388f01007636bc011800f0062009401683e70d1a15cc4dd400f804641cc01d8013001e1cd401a8315119e0dfc0b7817d020a00e2019c53500260ef42968003017212ca017c02f00a60144019400f80aa003a019c35f0065014e072803280a307bc019404f880a00ca018c031006500be01780328087010c019400780aa001a00dcfd50035013615c80c88097087c11540198cae0062024c259002501068bc817a807f055441f403d8012150a01dc227002500e60048196806f0794009402ba1ba019a012c003064d00860048024803b0024289401780121212003c021000a01dc38386ff000e017c21b8016803700142a78e371e52006a00bcf010039004e0028012801300dc01c802b0426088405f802b002e010420c8008805700f401f803b00720884015804b003900f601f8f63007e00ec79e801c8077010401c8221007600f405f804b02fa08f431b403b8076288402480410072088405f804b22d213d2025c443026e199401d8a210f3a013c76281430d0214a4286860b043501267b180330076065402a8a21001e01043f8803904420eec049910b002101060a0807106ed00fe71c802b081100f616682c7201900e601b844300560fa406e40379ba207c2000c001014100d60008352805b0004029402980020daa011c0010411007600080da803700040eb40178002139200ac0010069004e00083c080230004137400f800207da004c001035900160028dc3043a3a4c00483f900160054000800f00160c740028dd70216370c10e8dd9222e06a40018e930066004467784151a0a33cc4d98c471cf639843b0806b19890046007800b063a00146eb810b1b8608746ec91170352000c74980330e6a398412084151a3e35f4673835b18e5003e0058003063a3a4c0028dd91ba201c40198d831b1235043178c30801300040028dd9222e37446eb8071000610842118fd70a1e05a419f8e6b0b890016749803300260024738800f20d2000400180090842143c03c801109fa00147588e0321f2034c14a800f1b7e39c474980330026025c00d80170c862f842988597029d006e00081f703663a9c6ea81fb0a6217d418f859702a2026c0578e17011a01248364017800625744b0895b08be11ac4ac888f047205b44af890b0d4e12fc6c540118002003c00484210a1e1714211400f8002000c00484210a1e01e400284231b7e3a4c01980130aba06ec18e856d003a002c04b895d12c2257c3538be0801300040018e930066004c002801700122e745d2800f0a4a0af46d740098002001474980330026005c00e80030806034c1ec8bdd001606ec29586d10012047c00840098012107c00d401d8002190c2978bdc802f002c00080051d2600cc00980170c8614c42ae8003004636fc03c8be1003a00a4285841f0b2e03ba014c023000a36fc201800301a60f6401684248047143c21285a100023a4c019801317460004287842500f6001474980330026005c32185290a62100c5d8800301a60f642908a5917ae113473d875b0c72008c2b084150cae403c5e74023854200b42f98842803b00042d58ba2802f002c00080030806034c00283d907f23a4c0198013003a005c0308e2b1baa1b940d787b68037259c4b7846108be22644b48980801322d430289690036021400489648027002c009800100060154002831d01a600a4011852f03761b4439a87ff1b7e005c23388048053000c18e80d300aa0014738850b1f7a0fe41ec807b005a005c3108dbf0c0a1b6c39a87810959008e001831d01a60154002825b002e1cd401e853100460f640148425005a25a401b88590f6a119442b4037806e) (ReplayFast.packedGroup 3 0x2800103d60eea000c001000a37648ad400180020014288400180060024038800b0026007c00085a1000a0dcc1d580150ce61434853801d01ae29fc08683371f7209ec006800700ee0fe43858f190e7a1cd4154400d800a01c4005821d0446006c1a24003800600141d44009800a003400080250756000c01880150a1a010419b844d001e0df40088059003a1434004800300e2002c00085a5021a1f3409e8535009a0b444134011800201ec313907b042e0f9a007c0010b4a00b400a804100e2002c0078021003a00dc08680770e161bdc024400f80021694021802d002a0104018800900de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22648 : (runProg 6 (evenMask 217) (s22648,get4 s22648 0) p22648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h71 h72 h80 h98 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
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
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s22648 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4792 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1063 u5 5),Z5799,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z1836,Z7230,Z1836,Z1836⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4912,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1178,Z6262,Z1178,Z1178⟩,⟨(R u101 Z2313 101),Z7493,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3206⟩,⟨⟨(R Z665 u69 69),Z5188,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1387 91),Z6719,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u80 Z2465 80),(R Z7667 u108 108),(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3359⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z5412,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1537,Z6953,Z1537,Z1537⟩,⟨Z2815,Z7836,Z2815,Z2815⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4824 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1097,Z5974,Z1097,Z1097⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z7274 u52 52) u108 108) u116 116),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z481,Z4957,Z481,Z481⟩,⟨Z1212,Z6402,Z1212,Z1212⟩,⟨Z2362,(R Z7539 u108 108),Z2362,Z2362⟩,Z3262⟩,⟨⟨(R Z694 u16 16),Z5320,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u91 Z1426 91),Z6812,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2541,Z7720,Z2541,Z2541⟩,Z3458⟩,⟨⟨Z906,Z5463,Z906,Z906⟩,⟨(R u27 Z1565 27),Z6977,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2859,Z3873⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4850 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1113,Z6060,Z1113,Z1113⟩,⟨(R u98 Z2160 98),Z7326,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u57 Z3112 57)⟩,⟨⟨Z511,Z5051,Z511,Z511⟩,⟨(R Z1253 u72 72),Z6522,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R (R Z2403 u39 39) u45 45),Z7567,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,Z3278⟩,⟨⟨Z715,Z5357,Z715,Z715⟩,⟨Z1495,(R (R (R Z6865 u52 52) u108 108) u116 116),Z1495,Z1495⟩,⟨(R Z2641 u116 116),(R (R Z7791 u52 52) u116 116),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3570⟩,⟨⟨Z933,Z5591,Z933,Z933⟩,⟨(R u80 Z1635 80),Z7015,(R u80 Z1635 80),(R u80 Z1635 80)⟩,Z2901,(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4879 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1135,Z6096,Z1135,Z1135⟩,⟨Z2227,Z7374,Z2227,Z2227⟩,Z3179⟩,⟨⟨(R u80 Z603 80),Z5123,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1353,(R (R (R Z6638 u52 52) u108 108) u116 116),Z1353,Z1353⟩,⟨Z2435,(R Z7612 u108 108),Z2435,Z2435⟩,Z3305⟩,⟨⟨(R u71 Z768 71),Z5381,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1512,(R (R Z6913 u52 52) u116 116),Z1512,Z1512⟩,⟨(R Z2775 u53 53),(R (R Z7812 u52 52) u116 116),(R Z2775 u53 53),(R Z2775 u53 53)⟩,Z3651⟩,⟨⟨Z1001,Z5691,Z1001,Z1001⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R Z7033 u52 52) u116 116),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,(R u121 Z2938 121),(R (R Z4772 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4798 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1069,Z5848,Z1069,Z1069⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z7244 u52 52) u116 116),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z4939,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨(R u71 Z1186 71),Z6276,(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨(R u101 Z2322 101),Z7501,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3210⟩,⟨⟨(R Z670 u69 69),Z5192,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1391 91),Z6728,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2475,Z7675,Z2475,Z2475⟩,Z3376⟩,⟨⟨(R u65 Z862 65),Z5417,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1542,Z6959,Z1542,Z1542⟩,⟨Z2834,(R (R Z7843 u52 52) u116 116),Z2834,Z2834⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4831 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1101,Z5998,Z1101,Z1101⟩,⟨(R u121 Z2093 121),Z7280,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3052⟩,⟨⟨Z488,Z4964,Z488,Z488⟩,⟨(R Z1224 u8 8),(R (R Z6434 u52 52) u116 116),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2371,Z7543,Z2371,Z2371⟩,Z3266⟩,⟨⟨(R u80 Z701 80),Z5333,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u91 Z1430 91),Z6826,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u98 Z2577 98),(R (R Z7728 u52 52) u116 116),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3495⟩,⟨⟨Z918,Z5473,Z918,Z918⟩,⟨(R u91 Z1584 91),(R (R Z6988 u52 52) u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2869,Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4856 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1123,Z6072,Z1123,Z1123⟩,⟨(R Z2166 u108 108),Z7338,(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z548 91),Z5072,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6588 u52 52) u116 116),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2412,Z7582,Z2412,Z2412⟩,Z3282⟩,⟨⟨Z724,Z5362,Z724,Z724⟩,⟨Z1500,Z6872,Z1500,Z1500⟩,⟨(R u101 Z2729 101),(R Z7798 u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3599⟩,⟨⟨(R u27 Z941 27),Z5604,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u80 Z1644 80),(R Z7019 u108 108),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R Z2910 u116 116),(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,(R (R Z4883 u8 8) u72 72),Z182,Z182⟩,⟨Z1139,Z6178,Z1139,Z1139⟩,⟨Z2232,(R (R (R Z7379 u52 52) u108 108) u116 116),Z2232,Z2232⟩,Z3184⟩,⟨⟨Z621,Z5129,Z621,Z621⟩,⟨Z1357,(R (R Z6660 u52 52) u116 116),Z1357,Z1357⟩,⟨Z2440,Z7620,Z2440,Z2440⟩,Z3314⟩,⟨⟨(R u80 Z807 80),Z5387,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1516,Z6920,Z1516,Z1516⟩,⟨Z2786,Z7817,Z2786,Z2786⟩,Z3694⟩,⟨⟨Z1021,Z5736,Z1021,Z1021⟩,⟨Z1765,(R Z7181 u108 108),Z1765,Z1765⟩,(R u121 Z2942 121),(R (R Z4780 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4803 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1083,Z5852,Z1083,Z1083⟩,⟨(R u38 (R u37 Z1908 37) 38),(R Z7265 u108 108),(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u1 Z411 1),Z4943,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u71 Z1190 71),Z6354,(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨Z2342,Z7509,Z2342,Z2342⟩,Z3234⟩,⟨⟨Z678,Z5214,Z678,Z678⟩,⟨(R u27 Z1395 27),Z6771,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2482 u108 108),(R (R Z7683 u52 52) u116 116),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3415⟩,⟨⟨(R u65 Z875 65),Z5439,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1546,(R (R Z6967 u52 52) u116 116),Z1546,Z1546⟩,Z2841,Z3858⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4840 u8 8) u72 72),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1105,Z6038,Z1105,Z1105⟩,⟨(R u121 Z2106 121),(R (R Z7287 u52 52) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z3076 u52 52)⟩,⟨⟨Z499,Z5022,Z499,Z499⟩,⟨Z1234,(R (R Z6478 u52 52) u116 116),Z1234,Z1234⟩,⟨(R Z2379 u102 102),(R (R (R Z7548 u52 52) u108 108) u116 116),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3270⟩,⟨⟨Z707,Z5340,Z707,Z707⟩,⟨Z1469,(R (R Z6835 u52 52) u116 116),Z1469,Z1469⟩,⟨(R u98 Z2587 98),(R (R Z7772 u52 52) u116 116),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3521⟩,⟨⟨Z923,Z5485,Z923,Z923⟩,⟨(R u91 Z1591 91),(R (R Z7005 u52 52) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2887,(R (R Z4735 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4865 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1127,Z6080,Z1127,Z1127⟩,⟨Z2207,Z7350,Z2207,Z2207⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z557 91),Z5085,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1324,(R (R Z6614 u52 52) u116 116),Z1324,Z1324⟩,⟨Z2421,Z7599,Z2421,Z2421⟩,Z3294⟩,⟨⟨(R u80 (R u71 Z755 71) 80),Z5367,(R u80 (R u71 Z755 71) 80),(R u80 (R u71 Z755 71) 80)⟩,⟨Z1504,(R (R Z6880 u52 52) u116 116),Z1504,Z1504⟩,⟨(R u101 Z2738 101),(R Z7802 u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3613⟩,⟨⟨(R u91 Z971 91),Z5636,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u80 Z1649 80),Z7024,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u121 Z2930 121),(R (R Z4762 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4888 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1143,Z6202,Z1143,Z1143⟩,⟨Z2239,Z7383,Z2239,Z2239⟩,Z3196⟩,⟨⟨Z645,Z5136,Z645,Z645⟩,⟨(R u91 Z1378 91),Z6680,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2447,Z7640,Z2447,Z2447⟩,Z3319⟩,⟨⟨(R u80 Z815 80),Z5394,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1520,Z6927,Z1520,Z1520⟩,⟨Z2794,(R Z7822 u108 108),Z2794,Z2794⟩,Z3729⟩,⟨⟨Z1032,Z5749,Z1032,Z1032⟩,⟨(R (R Z1812 u97 97) u103 103),Z7186,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2946,(R (R Z4784 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4810 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1093 u69 69),Z5872,(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨(R u38 (R u37 Z1915 37) 38),Z7269,(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u65 Z450 65),Z4948,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1201,(R Z6374 u108 108),Z1201,Z1201⟩,⟨Z2356,Z7531,Z2356,Z2356⟩,Z3247⟩,⟨⟨Z688,Z5292,Z688,Z688⟩,⟨(R u91 Z1422 91),Z6798,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2525 121),(R Z7712 u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3445⟩,⟨⟨Z898,Z5452,Z898,Z898⟩,⟨Z1550,Z6973,Z1550,Z1550⟩,(R Z2855 u103 103),Z3862⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4845 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1109,Z6052,Z1109,Z1109⟩,⟨Z2130,(R Z7313 u108 108),Z2130,Z2130⟩,(R Z3101 u108 108)⟩,⟨⟨Z507,Z5036,Z507,Z507⟩,⟨(R Z1248 u72 72),(R Z6508 u108 108),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2388,Z7556,Z2388,Z2388⟩,Z3274⟩,⟨⟨(R u80 Z711 80),Z5350,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1481,(R (R Z6859 u52 52) u116 116),Z1481,Z1481⟩,⟨Z2632,(R (R Z7783 u52 52) u116 116),Z2632,Z2632⟩,Z3545⟩,⟨⟨Z929,Z5493,Z929,Z929⟩,⟨(R u91 Z1598 91),Z7011,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2894,(R (R Z4744 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4869 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1131,(R (R Z6088 u52 52) u116 116),Z1131,Z1131⟩,⟨(R Z2221 u108 108),(R Z7370 u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3172⟩,⟨⟨(R u80 Z592 80),Z5098,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1345,Z6622,Z1345,Z1345⟩,⟨(R Z2430 u103 103),(R (R Z7608 u52 52) u116 116),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3300⟩,⟨⟨(R u80 Z760 80),Z5373,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1508,Z6906,Z1508,Z1508⟩,⟨(R u101 Z2746 101),Z7806,(R u101 Z2746 101),(R u101 Z2746 101)⟩,Z3642⟩,⟨⟨(R u91 Z980 91),Z5656,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u98 Z1752 98),Z7028,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u121 Z2934 121),(R (R Z4767 u8 8) u72 72)⟩⟩,⟨⟨⟨Z290,(R (R Z4900 u8 8) u72 72),Z290,Z290⟩,⟨Z1147,Z6238,Z1147,Z1147⟩,⟨(R u101 Z2304 101),(R (R Z7388 u52 52) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3201⟩,⟨⟨Z654,Z5175,Z654,Z654⟩,⟨(R u91 Z1382 91),(R (R Z6694 u52 52) u116 116),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2458 u16 16),Z7661,(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3339⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z5401,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1528,Z6946,Z1528,Z1528⟩,⟨(R Z2803 u102 102),(R (R (R Z7828 u52 52) u108 108) u116 116),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3756⟩,⟨⟨(R Z1039 u116 116),Z5761,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1818,(R (R Z7211 u52 52) u116 116),Z1818,Z1818⟩,(R u57 Z2951 57),(R (R Z4788 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4795 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1065 u5 5) u53 53),Z5820,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u98 Z1845 98),Z7232,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u121 Z2973 121)⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4913,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u71 Z1180 71),(R Z6266 u108 108),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u101 Z2316 101),Z7495,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3207⟩,⟨⟨(R Z666 u69 69),Z5189,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1388 91),Z6720,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2469,(R (R (R Z7669 u52 52) u108 108) u116 116),Z2469,Z2469⟩,Z3372⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z5414,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨Z1538,(R (R Z6955 u52 52) u116 116),Z1538,Z1538⟩,⟨Z2824,(R (R Z7837 u52 52) u116 116),Z2824,Z2824⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4826 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1098,Z5978,Z1098,Z1098⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),(R Z7275 u108 108),(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z482,Z4958,Z482,Z482⟩,⟨Z1216,Z6406,Z1216,Z1216⟩,⟨Z2365,Z7540,Z2365,Z2365⟩,Z3263⟩,⟨⟨(R u80 Z698 80),Z5323,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u91 Z1427 91),Z6815,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2563 u52 52),Z7721,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3488⟩,⟨⟨Z909,Z5465,Z909,Z909⟩,⟨(R u27 Z1566 27),(R (R Z6978 u52 52) u116 116),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2863,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4851 u8 8) u72 72),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,Z6066,Z1114,Z1114⟩,⟨(R u98 Z2161 98),Z7335,(R u98 Z2161 98),(R u98 Z2161 98)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z541 91),Z5052,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6570,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2404 u39 39) u45 45),Z7570,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,Z3279⟩,⟨⟨Z716,Z5359,Z716,Z716⟩,⟨Z1496,Z6869,Z1496,Z1496⟩,⟨(R Z2642 u116 116),(R (R Z7792 u52 52) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3589⟩,⟨⟨Z934,Z5594,Z934,Z934⟩,⟨(R u80 Z1640 80),(R Z7016 u108 108),(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2905,(R (R Z4754 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,(R (R Z4880 u8 8) u72 72),Z175,Z175⟩,⟨Z1136,Z6098,Z1136,Z1136⟩,⟨Z2229,Z7375,Z2229,Z2229⟩,Z3180⟩,⟨⟨Z605,Z5124,Z605,Z605⟩,⟨Z1354,(R (R (R Z6640 u52 52) u108 108) u116 116),Z1354,Z1354⟩,⟨Z2436,(R (R (R Z7614 u52 52) u108 108) u116 116),Z2436,Z2436⟩,Z3308⟩,⟨⟨(R u71 Z770 71),Z5382,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1513,Z6914,Z1513,Z1513⟩,⟨Z2781,(R (R Z7813 u52 52) u116 116),Z2781,Z2781⟩,Z3689⟩,⟨⟨(R Z1011 u52 52),Z5715,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z7036,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,(R u121 Z2939 121),(R (R Z4775 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4800 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1070,Z5849,Z1070,Z1070⟩,⟨(R u101 Z1901 101),Z7257,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z4940,(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨Z1187,(R (R Z6280 u52 52) u116 116),Z1187,Z1187⟩,⟨Z2325,Z7504,Z2325,Z2325⟩,Z3211⟩,⟨⟨Z671,Z5198,Z671,Z671⟩,⟨(R u91 Z1392 91),Z6756,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u80 Z2476 80),Z7676,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3378⟩,⟨⟨(R u65 Z866 65),Z5420,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1543,Z6960,Z1543,Z1543⟩,⟨Z2836,(R (R Z7845 u52 52) u116 116),Z2836,Z2836⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4834 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1102,(R (R Z6014 u52 52) u116 116),Z1102,Z1102⟩,⟨(R u121 Z2096 121),Z7281,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R Z3073 u52 52)⟩,⟨⟨Z492,Z4984,Z492,Z492⟩,⟨Z1228,Z6438,Z1228,Z1228⟩,⟨Z2374,Z7544,Z2374,Z2374⟩,Z3267⟩,⟨⟨Z702,Z5337,Z702,Z702⟩,⟨Z1446,Z6830,Z1446,Z1446⟩,⟨(R u98 Z2584 98),(R (R Z7729 u52 52) u116 116),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3512⟩,⟨⟨Z920,Z5474,Z920,Z920⟩,⟨(R u91 Z1585 91),Z6990,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2874,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4857 u8 8) u72 72),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1124,(R Z6074 u108 108),Z1124,Z1124⟩,⟨Z2170,(R Z7346 u108 108),Z2170,Z2170⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z550 91),Z5073,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6592,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2415,(R (R Z7584 u52 52) u116 116),Z2415,Z2415⟩,Z3284⟩,⟨⟨(R u80 (R u71 Z752 71) 80),Z5364,(R u80 (R u71 Z752 71) 80),(R u80 (R u71 Z752 71) 80)⟩,⟨Z1501,(R (R Z6874 u52 52) u116 116),Z1501,Z1501⟩,⟨(R u101 Z2732 101),(R (R (R Z7799 u52 52) u108 108) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3601⟩,⟨⟨(R u91 Z964 91),Z5606,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1645,(R Z7021 u108 108),Z1645,Z1645⟩,(R Z2911 u116 116),(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,(R (R Z4885 u8 8) u72 72),Z187,Z187⟩,⟨Z1140,Z6182,Z1140,Z1140⟩,⟨Z2233,(R Z7380 u108 108),Z2233,Z2233⟩,Z3192⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z5131,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1358,Z6664,Z1358,Z1358⟩,⟨Z2441,Z7622,Z2441,Z2441⟩,Z3315⟩,⟨⟨(R u80 Z809 80),Z5390,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1517,Z6921,Z1517,Z1517⟩,⟨Z2788,(R Z7818 u108 108),Z2788,Z2788⟩,Z3696⟩,⟨⟨Z1026,Z5737,Z1026,Z1026⟩,⟨(R (R Z1787 u33 33) u39 39),Z7182,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u121 Z2943 121),(R (R Z4781 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4804 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1089 u69 69),Z5869,(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨(R u38 (R u37 Z1909 37) 38),Z7266,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z434 65),Z4944,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u71 Z1193 71),Z6358,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2345,Z7516,Z2345,Z2345⟩,Z3240⟩,⟨⟨Z679,Z5215,Z679,Z679⟩,⟨(R u27 Z1401 27),Z6773,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u121 Z2516 121),(R (R Z7684 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3418⟩,⟨⟨Z878,Z5441,Z878,Z878⟩,⟨Z1547,Z6968,Z1547,Z1547⟩,Z2845,Z3859⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4841 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1106,Z6040,Z1106,Z1106⟩,⟨(R u121 Z2109 121),(R (R Z7289 u52 52) u116 116),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3091⟩,⟨⟨Z501,Z5026,Z501,Z501⟩,⟨Z1236,(R (R Z6480 u52 52) u116 116),Z1236,Z1236⟩,⟨(R Z2380 u102 102),(R Z7549 u108 108),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3271⟩,⟨⟨(R u80 Z708 80),Z5344,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1470,(R (R Z6852 u52 52) u116 116),Z1470,Z1470⟩,⟨(R Z2589 u116 116),Z7773,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3522⟩,⟨⟨Z924,Z5487,Z924,Z924⟩,⟨(R u91 Z1592 91),Z7006,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2888,(R (R Z4741 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4866 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1128,Z6082,Z1128,Z1128⟩,⟨(R Z2217 u108 108),Z7362,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z558 91),Z5089,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1329,(R (R Z6616 u52 52) u116 116),Z1329,Z1329⟩,⟨Z2424,Z7602,Z2424,Z2424⟩,Z3295⟩,⟨⟨(R u80 Z757 80),Z5369,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1505,Z6882,Z1505,Z1505⟩,⟨(R u101 Z2740 101),Z7803,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3615⟩,⟨⟨(R u91 Z973 91),Z5647,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u80 Z1651 80),Z7025,(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u121 Z2931 121),(R (R Z4764 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,(R (R Z4892 u8 8) u72 72),Z191,Z191⟩,⟨Z1144,Z6204,Z1144,Z1144⟩,⟨Z2242,(R (R Z7384 u52 52) u116 116),Z2242,Z2242⟩,Z3198⟩,⟨⟨Z647,Z5146,Z647,Z647⟩,⟨(R u91 Z1379 91),Z6688,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2449,Z7654,Z2449,Z2449⟩,Z3321⟩,⟨⟨(R u80 Z816 80),Z5396,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1521,(R (R Z6928 u52 52) u116 116),Z1521,Z1521⟩,⟨Z2797,(R (R (R Z7823 u52 52) u108 108) u116 116),Z2797,Z2797⟩,Z3750⟩,⟨⟨Z1036,Z5750,Z1036,Z1036⟩,⟨(R (R Z1813 u97 97) u103 103),Z7187,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u57 Z2947 57),(R (R Z4785 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4811 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R Z1094 u69 69),Z5954,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z2011,Z7270,Z2011,Z2011⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z455,Z4950,Z455,Z455⟩,⟨Z1206,(R (R Z6386 u52 52) u116 116),Z1206,Z1206⟩,⟨Z2358,Z7533,Z2358,Z2358⟩,Z3258⟩,⟨⟨Z689,Z5313,Z689,Z689⟩,⟨(R u91 Z1423 91),Z6800,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2529 121),(R (R (R Z7714 u52 52) u108 108) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3446⟩,⟨⟨Z901,Z5457,Z901,Z901⟩,⟨Z1552,Z6974,Z1552,Z1552⟩,(R Z2856 u103 103),Z3863⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4846 u8 8) u72 72),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1110,Z6054,Z1110,Z1110⟩,⟨(R u98 Z2148 98),Z7314,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨Z508,Z5039,Z508,Z508⟩,⟨(R Z1250 u72 72),Z6512,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2389,(R (R Z7557 u52 52) u116 116),Z2389,Z2389⟩,Z3275⟩,⟨⟨(R u80 Z712 80),Z5354,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1482,Z6860,Z1482,Z1482⟩,⟨Z2633,Z7784,Z2633,Z2633⟩,Z3546⟩,⟨⟨Z930,Z5505,Z930,Z930⟩,⟨Z1606,(R (R Z7012 u52 52) u116 116),Z1606,Z1606⟩,Z2895,(R (R Z4748 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4873 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1132,Z6090,Z1132,Z1132⟩,⟨Z2222,Z7371,Z2222,Z2222⟩,Z3173⟩,⟨⟨Z593,Z5100,Z593,Z593⟩,⟨Z1347,Z6624,Z1347,Z1347⟩,⟨(R Z2432 u103 103),Z7609,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3301⟩,⟨⟨(R u71 Z761 71),Z5374,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1509,Z6909,Z1509,Z1509⟩,⟨Z2748,Z7807,Z2748,Z2748⟩,Z3644⟩,⟨⟨(R u91 Z982 91),Z5661,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u98 Z1753 98),Z7029,(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R u121 Z2935 121),(R (R Z4768 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4901 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1148,Z6246,Z1148,Z1148⟩,⟨(R u101 Z2307 101),(R (R Z7392 u52 52) u116 116),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3202⟩,⟨⟨Z657,Z5176,Z657,Z657⟩,⟨(R u91 Z1383 91),(R (R Z6698 u52 52) u116 116),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2461 u16 16),(R (R Z7663 u52 52) u116 116),(R Z2461 u16 16),(R Z2461 u16 16)⟩,Z3351⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z5402,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨Z1530,Z6947,Z1530,Z1530⟩,⟨(R Z2804 u102 102),(R (R (R Z7829 u52 52) u108 108) u116 116),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3758⟩,⟨⟨(R Z1040 u116 116),Z5767,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1823,Z7219,Z1823,Z1823⟩,(R u57 Z2952 57),(R (R Z4789 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4796 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1066 u5 5) u53 53),Z5822,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R u98 Z1848 98),(R (R Z7234 u52 52) u116 116),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u71 Z343 71),Z4918,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R u71 Z1182 71),(R Z6268 u108 108),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u101 Z2317 101),(R (R Z7497 u52 52) u116 116),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3208⟩,⟨⟨(R Z668 u69 69),Z5190,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1389 91),Z6723,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u80 Z2470 80),Z7673,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3373⟩,⟨⟨(R u1 Z836 1),Z5415,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1539,Z6956,Z1539,Z1539⟩,⟨(R (R Z2830 u39 39) u53 53),(R (R Z7838 u52 52) u116 116),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4827 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1099,Z5986,Z1099,Z1099⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z7278,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z484,Z4959,Z484,Z484⟩,⟨Z1219,Z6418,Z1219,Z1219⟩,⟨Z2367,Z7541,Z2367,Z2367⟩,Z3264⟩,⟨⟨(R u80 Z699 80),Z5325,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u91 Z1428 91),Z6821,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u98 Z2573 98),(R (R Z7723 u52 52) u116 116),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3489⟩,⟨⟨Z910,Z5470,Z910,Z910⟩,⟨(R u27 Z1572 27),Z6979,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2867,Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4852 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1115,Z6068,Z1115,Z1115⟩,⟨Z2162,(R Z7336 u108 108),Z2162,Z2162⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z544 91),Z5065,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6572,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2406 u39 39) u45 45),Z7572,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,Z3280⟩,⟨⟨Z717,Z5360,Z717,Z717⟩,⟨Z1498,(R (R Z6870 u52 52) u116 116),Z1498,Z1498⟩,⟨(R Z2644 u116 116),(R (R Z7793 u52 52) u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3591⟩,⟨⟨Z935,Z5596,Z935,Z935⟩,⟨(R u80 Z1642 80),(R Z7017 u108 108),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R Z2907 u116 116),(R (R Z4755 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,(R (R Z4881 u8 8) u72 72),Z176,Z176⟩,⟨Z1137,Z6100,Z1137,Z1137⟩,⟨Z2230,(R Z7377 u108 108),Z2230,Z2230⟩,Z3181⟩,⟨⟨(R u80 Z608 80),Z5125,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1355,Z6656,Z1355,Z1355⟩,⟨Z2437,(R Z7615 u108 108),Z2437,Z2437⟩,Z3311⟩,⟨⟨(R u80 Z804 80),Z5383,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1514,Z6915,Z1514,Z1514⟩,⟨Z2783,(R (R Z7814 u52 52) u116 116),Z2783,Z2783⟩,Z3690⟩,⟨⟨Z1016,Z5734,Z1016,Z1016⟩,⟨(R u98 (R Z1762 u97 97) 98),Z7177,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R u121 Z2940 121),(R (R Z4776 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R Z4801 u8 8) u72 72),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1072,Z5850,Z1072,Z1072⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R Z7261 u52 52) u116 116),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z4941,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨(R u71 Z1188 71),Z6282,(R u71 Z1188 71),(R u71 Z1188 71)⟩,⟨Z2329,Z7506,Z2329,Z2329⟩,Z3219⟩,⟨⟨Z676,Z5199,Z676,Z676⟩,⟨(R u91 Z1393 91),Z6758,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u80 Z2477 80),(R (R Z7678 u52 52) u116 116),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3412⟩,⟨⟨(R u65 Z868 65),Z5431,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1544,Z6963,Z1544,Z1544⟩,⟨Z2837,(R (R Z7849 u52 52) u116 116),Z2837,Z2837⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4836 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1103,(R (R Z6016 u52 52) u116 116),Z1103,Z1103⟩,⟨(R u121 Z2100 121),Z7282,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R Z3074 u52 52)⟩,⟨⟨Z495,Z5005,Z495,Z495⟩,⟨Z1229,Z6450,Z1229,Z1229⟩,⟨(R Z2376 u102 102),Z7545,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3268⟩,⟨⟨Z704,Z5338,Z704,Z704⟩,⟨Z1447,(R Z6832 u108 108),Z1447,Z1447⟩,⟨Z2585,(R Z7769 u108 108),Z2585,Z2585⟩,Z3517⟩,⟨⟨Z921,Z5478,Z921,Z921⟩,⟨(R u91 Z1586 91),Z7001,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2875,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4858 u8 8) u72 72),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1125,(R Z6076 u108 108),Z1125,Z1125⟩,⟨Z2175,Z7347,Z2175,Z2175⟩,(R u121 Z3142 121)⟩,⟨⟨(R u91 Z554 91),Z5081,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6606,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2418,Z7585,Z2418,Z2418⟩,Z3292⟩,⟨⟨(R u80 Z753 80),Z5365,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1502,(R (R Z6878 u52 52) u116 116),Z1502,Z1502⟩,⟨(R u101 Z2734 101),(R Z7800 u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3602⟩,⟨⟨(R u91 Z967 91),Z5621,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u80 Z1646 80),Z7022,(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u57 Z2915 57),(R (R Z4760 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4886 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1141,Z6186,Z1141,Z1141⟩,⟨Z2235,(R Z7381 u108 108),Z2235,Z2235⟩,Z3193⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z5134,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u27 Z1363 27),Z6672,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2443,(R (R Z7629 u52 52) u116 116),Z2443,Z2443⟩,Z3316⟩,⟨⟨(R u80 Z810 80),Z5392,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1518,(R Z6925 u108 108),Z1518,Z1518⟩,⟨Z2790,(R (R (R Z7819 u52 52) u108 108) u116 116),Z2790,Z2790⟩,Z3716⟩,⟨⟨Z1027,Z5747,Z1027,Z1027⟩,⟨Z1800,(R (R Z7184 u52 52) u116 116),Z1800,Z1800⟩,(R u121 Z2944 121),(R (R Z4782 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4805 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1091 u69 69),Z5870,(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨(R u38 (R u37 Z1913 37) 38),Z7267,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z437 65),Z4945,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u71 Z1194 71),Z6370,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u38 Z2347 38),(R (R Z7518 u52 52) u116 116),(R u38 Z2347 38),(R u38 Z2347 38)⟩,Z3245⟩,⟨⟨Z680,Z5221,Z680,Z680⟩,⟨(R u27 Z1403 27),(R (R Z6775 u52 52) u116 116),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u121 Z2519 121),Z7699,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3441⟩,⟨⟨Z883,Z5443,Z883,Z883⟩,⟨Z1548,Z6969,Z1548,Z1548⟩,Z2850,Z3860⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4842 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,Z6046,Z1107,Z1107⟩,⟨(R Z2112 u97 97),Z7291,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨Z504,Z5029,Z504,Z504⟩,⟨Z1240,Z6498,Z1240,Z1240⟩,⟨(R Z2381 u102 102),(R (R Z7553 u52 52) u116 116),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3272⟩,⟨⟨(R u80 Z709 80),Z5345,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1475,Z6857,Z1475,Z1475⟩,⟨Z2594,(R Z7776 u108 108),Z2594,Z2594⟩,Z3524⟩,⟨⟨Z926,Z5491,Z926,Z926⟩,⟨(R u91 Z1596 91),Z7007,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2889,(R (R Z4742 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z4867 u8 8) u72 72),Z141,Z141⟩,⟨Z1129,Z6084,Z1129,Z1129⟩,⟨(R Z2219 u108 108),(R (R Z7366 u52 52) u116 116),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z565,Z5090,Z565,Z565⟩,⟨Z1330,Z6618,Z1330,Z1330⟩,⟨Z2427,Z7606,Z2427,Z2427⟩,Z3297⟩,⟨⟨(R u80 (R u71 Z758 71) 80),Z5371,(R u80 (R u71 Z758 71) 80),(R u80 (R u71 Z758 71) 80)⟩,⟨Z1506,Z6901,Z1506,Z1506⟩,⟨(R u101 Z2742 101),(R (R Z7804 u52 52) u116 116),(R u101 Z2742 101),(R u101 Z2742 101)⟩,Z3619⟩,⟨⟨(R u91 Z977 91),Z5648,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u80 Z1652 80),Z7026,(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R u121 Z2932 121),(R (R Z4765 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,(R (R Z4898 u8 8) u72 72),Z247,Z247⟩,⟨Z1145,Z6222,Z1145,Z1145⟩,⟨Z2243,Z7385,Z2243,Z2243⟩,Z3199⟩,⟨⟨Z648,Z5165,Z648,Z648⟩,⟨(R u91 Z1380 91),(R (R Z6690 u52 52) u116 116),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2452,(R (R Z7656 u52 52) u116 116),Z2452,Z2452⟩,Z3323⟩,⟨⟨(R u80 Z819 80),Z5398,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1524,Z6930,Z1524,Z1524⟩,⟨(R Z2800 u102 102),(R Z7826 u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3752⟩,⟨⟨(R Z1037 u116 116),Z5751,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R Z1814 u97 97) u103 103),Z7207,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u57 Z2948 57),(R (R Z4786 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4812 u8 8) u72 72),Z35,Z35⟩,⟨Z1095,Z5962,Z1095,Z1095⟩,⟨(R (R Z2036 u8 8) u39 39),Z7271,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z459,Z4951,Z459,Z459⟩,⟨Z1208,(R (R Z6388 u52 52) u116 116),Z1208,Z1208⟩,⟨Z2359,(R (R Z7535 u52 52) u116 116),Z2359,Z2359⟩,Z3259⟩,⟨⟨Z690,Z5314,Z690,Z690⟩,⟨(R u91 Z1424 91),(R (R Z6802 u52 52) u116 116),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2532 121),(R Z7716 u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3447⟩,⟨⟨Z904,Z5460,Z904,Z904⟩,⟨(R u27 Z1554 27),(R Z6975 u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2857 u103 103),Z3866⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4847 u8 8) u72 72),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1111,Z6056,Z1111,Z1111⟩,⟨Z2150,(R (R Z7316 u52 52) u116 116),Z2150,Z2150⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨Z509,Z5040,Z509,Z509⟩,⟨(R Z1251 u72 72),(R (R Z6518 u52 52) u116 116),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2392,(R (R Z7561 u52 52) u116 116),Z2392,Z2392⟩,Z3276⟩,⟨⟨(R u80 Z713 80),Z5355,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1487,Z6861,Z1487,Z1487⟩,⟨Z2636,Z7785,Z2636,Z2636⟩,Z3550⟩,⟨⟨Z931,Z5507,Z931,Z931⟩,⟨Z1621,Z7013,Z1621,Z1621⟩,Z2899,(R (R Z4751 u8 8) u72 72)⟩⟩,⟨⟨⟨Z165,(R (R Z4874 u8 8) u72 72),Z165,Z165⟩,⟨Z1133,Z6092,Z1133,Z1133⟩,⟨Z2224,Z7372,Z2224,Z2224⟩,Z3174⟩,⟨⟨(R u80 Z596 80),Z5115,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1350,(R Z6632 u108 108),Z1350,Z1350⟩,⟨(R Z2433 u103 103),Z7610,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3303⟩,⟨⟨(R u71 Z764 71),Z5379,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1510,(R Z6910 u108 108),Z1510,Z1510⟩,⟨Z2753,(R (R Z7808 u52 52) u116 116),Z2753,Z2753⟩,Z3645⟩,⟨⟨Z985,Z5670,Z985,Z985⟩,⟨(R u98 Z1758 98),(R (R Z7031 u52 52) u116 116),(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R u121 Z2936 121),(R (R Z4769 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4902 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1152,Z6250,Z1152,Z1152⟩,⟨(R u101 Z2310 101),(R (R Z7394 u52 52) u116 116),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3204⟩,⟨⟨Z660,Z5177,Z660,Z660⟩,⟨(R u91 Z1384 91),(R (R Z6700 u52 52) u116 116),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2463,Z7664,Z2463,Z2463⟩,Z3352⟩,⟨⟨(R u80 Z826 80),Z5406,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1533,Z6948,Z1533,Z1533⟩,⟨(R Z2805 u102 102),(R (R Z7833 u52 52) u116 116),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3762⟩,⟨⟨(R Z1041 u116 116),Z5789,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1825,Z7221,Z1825,Z1825⟩,(R u57 Z2953 57),(R (R Z4790 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4797 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1067 u5 5) u53 53),Z5847,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R u98 Z1857 98),Z7242,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u121 Z2975 121)⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z4937,(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R u71 Z1184 71),Z6272,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u101 Z2320 101),Z7498,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3209⟩,⟨⟨(R Z669 u69 69),Z5191,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1390 91),(R (R Z6727 u52 52) u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u80 Z2471 80),(R (R Z7674 u52 52) u116 116),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3375⟩,⟨⟨(R u65 Z859 65),Z5416,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1541,Z6957,Z1541,Z1541⟩,⟨(R Z2831 u39 39),(R (R Z7839 u52 52) u116 116),(R Z2831 u39 39),(R Z2831 u39 39)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4830 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1100,Z5988,Z1100,Z1100⟩,⟨(R u57 Z2067 57),(R (R Z7279 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z485,Z4963,Z485,Z485⟩,⟨Z1223,Z6432,Z1223,Z1223⟩,⟨Z2368,(R (R Z7542 u52 52) u116 116),Z2368,Z2368⟩,Z3265⟩,⟨⟨(R u80 Z700 80),Z5332,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u91 Z1429 91),Z6823,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2574,(R (R Z7727 u52 52) u116 116),Z2574,Z2574⟩,Z3491⟩,⟨⟨Z914,Z5471,Z914,Z914⟩,⟨(R u91 Z1580 91),Z6986,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2868,Z3876⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4855 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1122,Z6070,Z1122,Z1122⟩,⟨(R u98 Z2163 98),Z7337,(R u98 Z2163 98),(R u98 Z2163 98)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z546 91),Z5066,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6586 u52 52) u116 116),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2411,Z7575,Z2411,Z2411⟩,Z3281⟩,⟨⟨Z722,Z5361,Z722,Z722⟩,⟨Z1499,Z6871,Z1499,Z1499⟩,⟨(R Z2645 u116 116),(R Z7797 u108 108),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3596⟩,⟨⟨Z936,Z5601,Z936,Z936⟩,⟨Z1643,(R (R (R Z7018 u52 52) u108 108) u116 116),Z1643,Z1643⟩,(R Z2908 u116 116),(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,(R (R Z4882 u8 8) u72 72),Z181,Z181⟩,⟨Z1138,Z6170,Z1138,Z1138⟩,⟨Z2231,(R Z7378 u108 108),Z2231,Z2231⟩,Z3182⟩,⟨⟨(R Z615 u108 108),Z5127,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1356,(R (R Z6658 u52 52) u116 116),Z1356,Z1356⟩,⟨Z2438,(R (R Z7619 u52 52) u116 116),Z2438,Z2438⟩,Z3313⟩,⟨⟨(R u80 Z806 80),Z5386,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1515,Z6916,Z1515,Z1515⟩,⟨Z2784,Z7815,Z2784,Z2784⟩,Z3691⟩,⟨⟨Z1018,Z5735,Z1018,Z1018⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z7180,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,(R u121 Z2941 121),(R (R Z4777 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4802 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1077,Z5851,Z1077,Z1077⟩,⟨(R u38 (R u37 Z1907 37) 38),Z7262,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z4942,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨Z1189,Z6350,Z1189,Z1189⟩,⟨Z2341,(R (R Z7508 u52 52) u116 116),Z2341,Z2341⟩,Z3233⟩,⟨⟨Z677,Z5201,Z677,Z677⟩,⟨Z1394,(R (R Z6760 u52 52) u116 116),Z1394,Z1394⟩,⟨(R u80 Z2481 80),(R (R Z7682 u52 52) u116 116),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3413⟩,⟨⟨(R u65 Z872 65),Z5432,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1545,Z6965,Z1545,Z1545⟩,⟨Z2839,(R (R Z7850 u52 52) u116 116),Z2839,Z2839⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4838 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1104,Z6034,Z1104,Z1104⟩,⟨(R u121 Z2102 121),(R (R Z7283 u52 52) u116 116),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3075⟩,⟨⟨Z498,Z5021,Z498,Z498⟩,⟨Z1231,Z6472,Z1231,Z1231⟩,⟨(R Z2377 u102 102),(R Z7546 u108 108),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3269⟩,⟨⟨Z706,Z5339,Z706,Z706⟩,⟨Z1455,Z6833,Z1455,Z1455⟩,⟨(R u98 Z2586 98),Z7770,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3519⟩,⟨⟨Z922,Z5481,Z922,Z922⟩,⟨(R u91 Z1590 91),Z7003,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2879,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4860 u8 8) u72 72),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1126,Z6078,Z1126,Z1126⟩,⟨Z2193,(R (R Z7349 u52 52) u116 116),Z2193,Z2193⟩,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z555 91),Z5084,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1307,Z6608,Z1307,Z1307⟩,⟨Z2420,Z7597,Z2420,Z2420⟩,Z3293⟩,⟨⟨(R u80 Z754 80),Z5366,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1503,(R (R Z6879 u52 52) u116 116),Z1503,Z1503⟩,⟨(R u101 Z2736 101),(R Z7801 u108 108),(R u101 Z2736 101),(R u101 Z2736 101)⟩,Z3603⟩,⟨⟨(R u91 Z970 91),Z5625,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u80 Z1648 80),(R (R Z7023 u52 52) u116 116),(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R u57 Z2923 57),(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4887 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1142,Z6190,Z1142,Z1142⟩,⟨Z2236,(R Z7382 u108 108),Z2236,Z2236⟩,Z3195⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z5135,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u27 Z1372 27),(R (R Z6674 u52 52) u116 116),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2446,(R (R Z7639 u52 52) u116 116),Z2446,Z2446⟩,Z3317⟩,⟨⟨(R u80 Z813 80),Z5393,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1519,Z6926,Z1519,Z1519⟩,⟨Z2792,(R Z7820 u108 108),Z2792,Z2792⟩,Z3725⟩,⟨⟨Z1029,Z5748,Z1029,Z1029⟩,⟨Z1811,Z7185,Z1811,Z1811⟩,(R u121 Z2945 121),(R (R Z4783 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4806 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1092 u69 69),Z5871,(R Z1092 u69 69),(R Z1092 u69 69)⟩,⟨(R u38 (R u37 Z1914 37) 38),(R (R Z7268 u52 52) u116 116),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,Z2998⟩,⟨⟨(R u65 Z441 65),Z4946,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1196,Z6372,Z1196,Z1196⟩,⟨Z2348,Z7519,Z2348,Z2348⟩,Z3246⟩,⟨⟨Z681,Z5282,Z681,Z681⟩,⟨(R u91 Z1421 91),Z6776,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2523 121),(R (R Z7708 u52 52) u116 116),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3443⟩,⟨⟨Z896,Z5450,Z896,Z896⟩,⟨Z1549,Z6971,Z1549,Z1549⟩,(R Z2853 u103 103),Z3861⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4844 u8 8) u72 72),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1108,Z6050,Z1108,Z1108⟩,⟨Z2117,Z7312,Z2117,Z2117⟩,(R Z3100 u116 116)⟩,⟨⟨Z506,Z5033,Z506,Z506⟩,⟨Z1245,Z6500,Z1245,Z1245⟩,⟨Z2382,Z7554,Z2382,Z2382⟩,Z3273⟩,⟨⟨(R u80 Z710 80),Z5348,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1476,Z6858,Z1476,Z1476⟩,⟨(R Z2616 u52 52),Z7782,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3525⟩,⟨⟨Z927,Z5492,Z927,Z927⟩,⟨(R u91 Z1597 91),Z7010,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2893,(R (R Z4743 u8 8) u72 72)⟩⟩,⟨⟨⟨Z149,(R (R Z4868 u8 8) u72 72),Z149,Z149⟩,⟨Z1130,(R (R Z6086 u52 52) u116 116),Z1130,Z1130⟩,⟨(R Z2220 u108 108),Z7367,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3158⟩,⟨⟨Z580,Z5091,Z580,Z580⟩,⟨Z1344,Z6620,Z1344,Z1344⟩,⟨(R Z2429 u103 103),Z7607,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3299⟩,⟨⟨(R u80 (R u71 Z759 71) 80),Z5372,(R u80 (R u71 Z759 71) 80),(R u80 (R u71 Z759 71) 80)⟩,⟨Z1507,Z6905,Z1507,Z1507⟩,⟨(R u101 Z2745 101),Z7805,(R u101 Z2745 101),(R u101 Z2745 101)⟩,Z3620⟩,⟨⟨(R u91 Z979 91),Z5649,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1654,(R (R Z7027 u52 52) u116 116),Z1654,Z1654⟩,(R u121 Z2933 121),(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z4899 u8 8) u72 72),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1146,Z6224,Z1146,Z1146⟩,⟨Z2245,Z7387,Z2245,Z2245⟩,Z3200⟩,⟨⟨Z651,Z5171,Z651,Z651⟩,⟨(R u91 Z1381 91),(R (R Z6692 u52 52) u116 116),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2456,Z7657,Z2456,Z2456⟩,Z3326⟩,⟨⟨(R u80 Z822 80),Z5400,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1527,Z6931,Z1527,Z1527⟩,⟨(R Z2802 u102 102),(R (R (R Z7827 u52 52) u108 108) u116 116),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3754⟩,⟨⟨(R Z1038 u116 116),Z5752,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7209,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u57 Z2949 57),(R (R Z4787 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4814 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1096,Z5966,Z1096,Z1096⟩,⟨Z2054,(R Z7272 u108 108),Z2054,Z2054⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z480,Z4956,Z480,Z480⟩,⟨Z1210,Z6390,Z1210,Z1210⟩,⟨Z2361,Z7536,Z2361,Z2361⟩,Z3260⟩,⟨⟨Z691,Z5319,Z691,Z691⟩,⟨(R u91 Z1425 91),Z6810,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2537 u97 97),(R (R Z7719 u52 52) u116 116),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3449⟩,⟨⟨Z905,Z5462,Z905,Z905⟩,⟨(R u27 Z1560 27),Z6976,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2858 u103 103),Z3868⟩⟩,⟨⟨⟨Z88,(R (R Z4848 u8 8) u72 72),Z88,Z88⟩,⟨Z1112,Z6058,Z1112,Z1112⟩,⟨(R u98 Z2152 98),Z7324,(R u98 Z2152 98),(R u98 Z2152 98)⟩,(R u57 Z3106 57)⟩,⟨⟨Z510,Z5041,Z510,Z510⟩,⟨(R Z1252 u72 72),(R (R Z6520 u52 52) u116 116),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2401,(R (R Z7563 u52 52) u116 116),Z2401,Z2401⟩,Z3277⟩,⟨⟨Z714,Z5356,Z714,Z714⟩,⟨Z1494,Z6862,Z1494,Z1494⟩,⟨Z2639,(R (R Z7787 u52 52) u116 116),Z2639,Z2639⟩,Z3564⟩,⟨⟨Z932,Z5587,Z932,Z932⟩,⟨(R Z1629 u16 16),Z7014,(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2900,(R (R Z4752 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4876 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1134,Z6094,Z1134,Z1134⟩,⟨Z2226,(R (R Z7373 u52 52) u116 116),Z2226,Z2226⟩,Z3178⟩,⟨⟨(R u80 Z602 80),Z5116,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1351,(R Z6636 u108 108),Z1351,Z1351⟩,⟨(R Z2434 u103 103),Z7611,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3304⟩,⟨⟨(R u71 Z765 71),Z5380,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1511,Z6911,Z1511,Z1511⟩,⟨Z2771,Z7811,Z2771,Z2771⟩,Z3647⟩,⟨⟨Z989,Z5677,Z989,Z989⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R Z7032 u52 52) u116 116),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,(R u121 Z2937 121),(R (R Z4770 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4903 u8 8) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u71 Z1177 71),Z6252,(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨(R u101 Z2311 101),Z7489,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3205⟩,⟨⟨Z663,Z5187,Z663,Z663⟩,⟨(R u91 Z1385 91),Z6717,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2464,Z7665,Z2464,Z2464⟩,Z3353⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5409,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1535,Z6951,Z1535,Z1535⟩,⟨Z2806,Z7834,Z2806,Z2806⟩,Z3763⟩,⟨⟨Z1042,Z5793,Z1042,Z1042⟩,⟨Z1827,Z7224,Z1827,Z1827⟩,(R u57 Z2955 57),(R (R Z4791 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22648 ok22648)

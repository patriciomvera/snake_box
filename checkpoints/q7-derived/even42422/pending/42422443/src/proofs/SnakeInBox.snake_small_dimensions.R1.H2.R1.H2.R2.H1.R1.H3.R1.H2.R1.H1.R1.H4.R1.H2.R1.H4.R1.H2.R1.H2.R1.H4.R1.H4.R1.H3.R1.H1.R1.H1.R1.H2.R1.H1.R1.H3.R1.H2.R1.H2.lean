import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s30426 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 57349) (lf 57349)) (node (lf 125905424130211) (lf 1135014320561684532) (lf 125905424130211) (lf 125905424130211)) (node (lf 8412670172896167502018) (lf 103363488743436) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15772459235)) (node (node (lf 40134926082057) (lf 3375425) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062952877964951692) (lf 1117018061242564708) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 15906480269) (lf 8117261028144852451348) (lf 15906480269) (lf 15906480269)) (lf 16175177957)) (node (node (lf 46731190542357) (lf 3162479) (lf 46731190542357) (lf 46731190542357)) (node (lf 516153) (lf 9298059818845317169180) (lf 516153) (lf 516153)) (node (lf 16443416773) (lf 120958896275516) (lf 16443416773) (lf 16443416773)) (lf 8389599349)) (node (node (lf 1286173) (lf 963877533110681628) (lf 1286173) (lf 1286173)) (node (lf 12685107381) (lf 9371846814931498893376) (lf 12685107381) (lf 12685107381)) (node (lf 53332555817045) (lf 120959567364166) (lf 53332555817045) (lf 53332555817045)) (lf 16980549853))) (node (node (node (lf 1204359) (lf 3473689) (lf 1204359) (lf 1204359)) (node (lf 11745435815) (lf 963877535526600768) (lf 11745435815) (lf 11745435815)) (node (lf 8486430125394151096454) (lf 7674728317161321299980) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 130307497681061)) (node (node (lf 147336437276676) (lf 3162443) (lf 147336437276676) (lf 147336437276676)) (node (lf 131404458745999) (lf 7379481339386699038744) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040714439) (lf 7305757411287486660628) (lf 16040714439) (lf 16040714439)) (lf 132507192090855)) (node (node (lf 7822122132367603810436) (lf 3375481) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825639449) (lf 8855464061865049227292) (lf 3825639449) (lf 3825639449)) (node (lf 122609976533143) (lf 130855172161606) (lf 122609976533143) (lf 122609976533143)) (lf 16980549813)) (node (node (lf 121506572230797) (lf 878307491057238046) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362592315) (lf 84671522357256) (lf 4362592315) (lf 4362592315)) (node (lf 9298167940976811344076) (lf 130857722298476) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 17114816735))) (node (node (node (lf 4630618117) (lf 3408169) (lf 4630618117) (lf 4630618117)) (node (lf 97318121824421) (lf 1117002671837872200) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455598217) (lf 81373390077966) (lf 114912455598217) (lf 114912455598217)) (lf 1612345298024710182)) (node (node (lf 7600842271574514024582) (lf 3473751) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1450159) (lf 6641584557038233780252) (lf 1450159) (lf 1450159)) (node (lf 15101206729) (lf 108861986488346) (lf 15101206729) (lf 15101206729)) (lf 62129856946225)) (node (node (lf 14429642887) (lf 3408255) (lf 14429642887) (lf 14429642887)) (node (lf 16711622825) (lf 7379535391378320605224) (lf 16711622825) (lf 16711622825)) (node (lf 14295834777) (lf 103365904662576) (lf 14295834777) (lf 14295834777)) (lf 8389615707)) (node (node (lf 10551816850382935736334) (lf 954870334661230632) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114325179) (lf 7231916385199915925512) (lf 17114325179) (lf 17114325179)) (lf 105784551419033653416149022) (lf 17114603713))) (node (node (node (lf 2617319431) (lf 3391797) (lf 2617319431) (lf 2617319431)) (node (lf 163834346553378) (lf 1080981571400237142) (lf 163834346553378) (lf 163834346553378)) (node (lf 1695883) (lf 96766553096206) (lf 1695883) (lf 1695883)) (lf 909419)) (node (node (lf 114361021595784) (lf 3539297) (lf 114361021595784) (lf 114361021595784)) (node (lf 16174686377) (lf 9297942725255005323292) (lf 16174686377) (lf 16174686377)) (node (lf 1744981) (lf 114360215797796) (lf 1744981) (lf 1744981)) (lf 16174948529)) (node (node (lf 32437673631771) (lf 1026927927625547800) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738222026781) (lf 9298239972726016966702) (lf 35738222026781) (lf 35738222026781)) (node (lf 6241869851) (lf 108864268189756) (lf 6241869851) (lf 6241869851)) (lf 68727732019293)) (node (node (lf 303139) (lf 1026916381881040942) (lf 303139) (lf 303139)) (node (lf 12953526449) (lf 7231763265011608305676) (lf 12953526449) (lf 12953526449)) (lf 193520556802128) (lf 1135043461647171776)))) (node (node (node (node (lf 155655) (lf 3326221) (lf 155655) (lf 155655)) (node (lf 11342749829) (lf 954870335869190202) (lf 11342749829) (lf 11342749829)) (node (lf 8412670172895966150788) (lf 122055186694156) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15772442787)) (node (node (lf 9740205152083657170950) (lf 3522881) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 7449485359) (lf 1144039659006836836) (lf 7449485359) (lf 7449485359)) (node (lf 5436465167) (lf 96766955749396) (lf 5436465167) (lf 5436465167)) (lf 9298240007368016167116)) (node (node (lf 83418980732527781374738436) (lf 3342703) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 516119) (lf 8855392004271011168284) (lf 516119) (lf 516119)) (node (lf 134705007206549) (lf 130854501072956) (lf 134705007206549) (lf 134705007206549)) (lf 8389566565)) (node (node (lf 33537051025421) (lf 1026927927893983260) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021021) (lf 9298239987019668127816) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725718605853) (lf 129755660517446) (lf 68725718605853) (lf 68725718605853)) (lf 16980353213))) (node (node (node (lf 1335435) (lf 3195163) (lf 1335435) (lf 1335435)) (node (lf 8486285992611741450374) (lf 1035935129564659776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120453701) (lf 108861046964236) (lf 44535120453701) (lf 44535120453701)) (lf 130307497435301)) (node (node (lf 1155205) (lf 3178833) (lf 1155205) (lf 1155205)) (node (lf 1071961176731410574) (lf 6420178592157042720796) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16040714383) (lf 8117459186528457113620) (lf 16040714383) (lf 16040714383)) (lf 140203907735759)) (node (node (lf 7822230220957885309060) (lf 3473785) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120705081) (lf 9150666010240467468316) (lf 8120705081) (lf 8120705081)) (node (lf 16711868629) (lf 130855843250256) (lf 16711868629) (lf 16711868629)) (lf 9298276040562678857908)) (node (node (lf 121508719730829) (lf 1008913529518686238) (lf 121508719730829) (lf 121508719730829)) (node (lf 4228341807) (lf 84671522357256) (lf 4228341807) (lf 4228341807)) (lf 9298154428528259072156) (lf 140204578824415))) (node (node (node (lf 9463472261) (lf 3195179) (lf 9463472261) (lf 9463472261)) (node (lf 97318121808009) (lf 1008922877850550356) (lf 97318121808009) (lf 97318121808009)) (node (lf 745551) (lf 90169483231246) (lf 745551) (lf 745551)) (lf 130857387704518)) (node (node (lf 11879440521) (lf 3178845) (lf 11879440521) (lf 11879440521)) (node (lf 132503030849705) (lf 8264898035527627112476) (lf 132503030849705) (lf 132503030849705)) (node (lf 5839167571) (lf 96767358402586) (lf 5839167571) (lf 5839167571)) (lf 1657386792662171696)) (node (node (lf 1261021641035644936) (lf 3539327) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4228358203) (lf 9150485872852442087464) (lf 4228358203) (lf 4228358203)) (node (lf 16711950489) (lf 8117504237917893689392) (lf 16711950489) (lf 16711950489)) (lf 8523833403)) (node (node (lf 105014032031887) (lf 1026927928699289640) (lf 105014032031887) (lf 105014032031887)) (node (lf 1581121) (lf 7231970428395444469768) (lf 1581121) (lf 1581121)) (lf 140202699579551) (lf 16980517089))) (node (node (node (lf 4764852231) (lf 3359031) (lf 4764852231) (lf 4764852231)) (node (lf 12685025421) (lf 1026943869671735392) (lf 12685025421) (lf 12685025421)) (node (lf 1794187) (lf 8191246159524894654478) (lf 1794187) (lf 1794187)) (lf 16846266603)) (node (node (lf 10109185061857406386195) (lf 3539301) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 33538661720085) (lf 8264979100320919928860) (lf 33538661720085) (lf 33538661720085)) (node (lf 51132995510293) (lf 129753378816036) (lf 51132995510293) (lf 51132995510293)) (lf 1007715)) (node (node (lf 10404369013426501156891) (lf 1135014318682636312) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723570860061) (lf 8855337974269622157364) (lf 68723570860061) (lf 68723570860061)) (node (lf 104576584825608357357961242) (lf 129754989428796) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 14020088513050675347548)) (node (node (lf 15235080355) (lf 1135014320159031342) (lf 15235080355) (lf 15235080355)) (node (lf 581699) (lf 81373255860236) (lf 581699) (lf 581699)) (lf 15101321425) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 3293455) (lf 548883) (lf 548883)) (node (lf 15369412773) (lf 1026927929907249210) (lf 15369412773) (lf 15369412773)) (node (lf 56629748359175) (lf 7231862344203410636812) (lf 56629748359175) (lf 56629748359175)) (lf 59930162520101)) (node (node (lf 11342651529) (lf 3227973) (lf 11342651529) (lf 11342651529)) (node (lf 4228243471) (lf 1135033563021803622) (lf 4228243471) (lf 4228243471)) (node (lf 7449862223) (lf 114359142055956) (lf 7449862223) (lf 7449862223)) (lf 69826572574767)) (node (node (lf 99516071190675) (lf 3482023) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515687) (lf 8265105201110486532124) (lf 1515687) (lf 1515687)) (node (lf 1540282755446358038) (lf 122058944790596) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 7852564533)) (node (node (lf 51129237020685) (lf 1116999920441557020) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953559197) (lf 76974940848136) (lf 12953559197) (lf 12953559197)) (node (lf 68725718556701) (lf 8781650092559614853200) (lf 68725718556701) (lf 68725718556701)) (lf 139104127525053))) (node (node (node (lf 1597603) (lf 3359007) (lf 1597603) (lf 1597603)) (node (lf 26940786647049) (lf 1144021520621748288) (lf 26940786647049) (lf 26940786647049)) (node (lf 1477220814650114056) (lf 8781641047976964751372) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 1062975421309026468)) (node (node (lf 25840603750407) (lf 3293521) (lf 25840603750407) (lf 25840603750407)) (node (lf 35737416622121) (lf 7895918118056491204636) (lf 35737416622121) (lf 35737416622121)) (node (lf 12396716473473078771784) (lf 120956211920916) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 9372026984762366017742)) (node (node (lf 2080563207) (lf 3219847) (lf 2080563207) (lf 2080563207)) (node (lf 12953526453) (lf 9372062967922403770396) (lf 12953526453) (lf 12953526453)) (node (lf 15101255833) (lf 130856648556636) (lf 15101255833) (lf 15101255833)) (lf 206716307144760)) (node (node (lf 990895282651873420) (lf 1080971123556745246) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341871) (lf 107761266884616) (lf 8523341871) (lf 8523341871)) (lf 69825498701915) (lf 17114833137))) (node (node (node (lf 10000375941) (lf 3440943) (lf 10000375941) (lf 10000375941)) (node (lf 828759099802173604) (lf 1080980471888609364) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1695949) (lf 108861181181966) (lf 1695949) (lf 1695949)) (lf 1071983720075411622)) (node (node (lf 14026907785) (lf 3162463) (lf 14026907785) (lf 14026907785)) (node (lf 12953460905) (lf 9371702679952213475356) (lf 12953460905) (lf 12953460905)) (node (lf 6107586579) (lf 8781532969282489057306) (lf 6107586579) (lf 6107586579)) (lf 132507192107217)) (node (node (lf 1261038683667202056) (lf 878300893584719896) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 138001394393243) (lf 9298167911833444024360) (lf 138001394393243) (lf 138001394393243)) (node (lf 1117015867253227672) (lf 120958090969136) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 16980598971)) (node (node (lf 122608365592719) (lf 1144021519011135528) (lf 122608365592719) (lf 122608365592719)) (node (lf 1441187619047702584) (lf 108860778528776) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 9371954918371161129118) (lf 16712081601))) (node (node (node (lf 13355786375) (lf 3522871) (lf 13355786375) (lf 13355786375)) (node (lf 15906349221) (lf 1117015865977405536) (lf 15906349221) (lf 15906349221)) (node (lf 14832771277) (lf 122055320911886) (lf 14832771277) (lf 14832771277)) (lf 62129722712165)) (node (node (lf 10403111059) (lf 3457383) (lf 10403111059) (lf 10403111059)) (node (lf 11363716799950764670996) (lf 9297996768450533867548) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 12544308438262509764628) (lf 114361021104176) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 2056437)) (node (node (lf 120407060603027) (lf 878294296783290396) (lf 120407060603027) (lf 120407060603027)) (node (lf 68723570810909) (lf 8855446063959214129210) (lf 68723570810909) (lf 68723570810909)) (node (lf 14832853147) (lf 114362363281476) (lf 14832853147) (lf 14832853147)) (lf 14020088509751603462204)) (node (node (lf 55528894275619) (lf 900827139937992756) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630403) (lf 81373255860236) (lf 1630403) (lf 1630403)) (lf 1843421) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 1204357) (lf 1204357)) (node (lf 2751782947) (lf 1135014320964337722) (lf 2751782947) (lf 2751782947)) (node (lf 98531217821732469624815622) (lf 96766418878476) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 64328208785445)) (node (node (lf 1155211) (lf 3162439) (lf 1155211) (lf 1155211)) (node (lf 97318524477583) (lf 1144046259834699888) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966989007) (lf 129752305074196) (lf 14966989007) (lf 14966989007)) (lf 61029808201775)) (node (node (lf 99516071190661) (lf 3473779) (lf 99516071190661) (lf 99516071190661)) (node (lf 1368215) (lf 8855446047466539712540) (lf 1368215) (lf 1368215)) (node (lf 14967038151) (lf 120959567364166) (lf 14967038151) (lf 14967038151)) (lf 16712114389)) (node (node (lf 86322065875085) (lf 783713205909569566) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100905971869) (lf 78074452492296) (lf 139100905971869) (lf 139100905971869)) (node (lf 12839492374438441811996) (lf 129757136912476) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 1720444884832075838))) (node (node (node (lf 2483101701) (lf 3227941) (lf 2483101701) (lf 2483101701)) (node (lf 10920688686960707141640) (lf 1026930675532202056) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 14027399367) (lf 5682263785514463297550) (lf 14027399367) (lf 14027399367)) (lf 1892455)) (node (node (lf 1216014783430770703) (lf 3490133) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1369155862660497448) (lf 9150296715071022415900) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1513271053890756680) (lf 130851816718356) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 9372026984762097385646)) (node (node (lf 10671546515) (lf 3441021) (lf 10671546515) (lf 10671546515)) (node (lf 12953526441) (lf 7379562407478526738462) (lf 12953526441) (lf 12953526441)) (node (lf 15101239497) (lf 1933420) (lf 15101239497) (lf 15101239497)) (lf 2039993)) (node (node (lf 34636696870927) (lf 878300894658461736) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953575583) (lf 122054918258696) (lf 12953575583) (lf 12953575583)) (lf 69825364451415) (lf 17114800353))) (node (node (node (lf 13221798021) (lf 3244337) (lf 13221798021) (lf 13221798021)) (node (lf 828759099802157192) (lf 1008923977362178134) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1679499) (lf 129751902421006) (lf 1679499) (lf 1679499)) (lf 8255283307)) (node (node (lf 114358739894408) (lf 3375457) (lf 114358739894408) (lf 114358739894408)) (node (lf 16174817457) (lf 7895990175650529263644) (lf 16174817457) (lf 16174817457)) (node (lf 14698602707) (lf 129752707727386) (lf 14698602707) (lf 14698602707)) (lf 132507191877809)) (node (node (lf 12416393365) (lf 954870333587488792) (lf 12416393365) (lf 12416393365)) (node (lf 137451571470490) (lf 8412616113201252728878) (lf 137451571470490) (lf 137451571470490)) (node (lf 1794139) (lf 8781713125362212110384) (lf 1794139) (lf 1794139)) (lf 16846250171)) (node (node (lf 999903581552459918) (lf 900827139535339566) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575613) (lf 129751499767816) (lf 12953575613) (lf 12953575613)) (lf 53332690051153) (lf 1144052860462170304))) (node (node (node (lf 13355901063) (lf 3522875) (lf 13355901063) (lf 13355901063)) (node (lf 129754989985956) (lf 1035953271707844708) (lf 129754989985956) (lf 129754989985956)) (node (lf 15906480325) (lf 84672327663636) (lf 15906480325) (lf 15906480325)) (lf 1639378441600868458)) (node (node (lf 29138736029715) (lf 3244397) (lf 29138736029715) (lf 29138736029715)) (node (lf 1098981675520925860) (lf 7896107269240841109532) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 121510330785941) (lf 129754184122416) (lf 121510330785941) (lf 121510330785941)) (lf 2056403)) (node (node (lf 8043492070650799079562) (lf 878307490923020316) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11658900736126696718364) (lf 8486403099391829803072) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 14698569883) (lf 130855037943876) (lf 14698569883) (lf 14698569883)) (lf 139105067180253)) (node (node (lf 10773348921001831055364) (lf 1026927929504596020) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 55531042054213) (lf 8117261023746805940236) (lf 55531042054213) (lf 55531042054213)) (lf 6913040483) (lf 3211529))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 155653) (lf 155653)) (node (lf 12148056227) (lf 1144021519816441908) (lf 12148056227) (lf 12148056227)) (node (lf 7822338331541218279556) (lf 107761535320076) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15369789603)) (node (node (lf 9740061028098481635332) (lf 3408193) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1433647) (lf 1117018065000661092) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 84672327663636) (lf 5436465223) (lf 5436465223)) (lf 16980517101)) (node (node (lf 46732801155093) (lf 3211631) (lf 46732801155093) (lf 46732801155093)) (node (lf 466983) (lf 9371846795140289593372) (lf 466983) (lf 466983)) (node (lf 14295802005) (lf 122058407919676) (lf 14295802005) (lf 14295802005)) (lf 8121131109)) (node (node (lf 15944730714125) (lf 1008892087766876188) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399665309) (lf 8855446071655795523656) (lf 103916399665309) (lf 103916399665309)) (node (lf 68725987057755) (lf 8781641079862801956934) (lf 68725987057755) (lf 68725987057755)) (lf 16980549821))) (node (node (node (lf 1335431) (lf 3490073) (lf 1335431) (lf 1335431)) (node (lf 15503532199) (lf 1008913531800387648) (lf 15503532199) (lf 15503532199)) (node (lf 8486466154191170060422) (lf 8117450174931155845132) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 125909316706469)) (node (node (lf 17985282052) (lf 3195211) (lf 17985282052) (lf 17985282052)) (node (lf 855780697969049742) (lf 9150395792063801491480) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 13893165199) (lf 8117414150532183326740) (lf 13893165199) (lf 13893165199)) (lf 140203907735787)) (node (node (lf 7822230220957885309074) (lf 3408249) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120639541) (lf 9150611967044938924060) (lf 8120639541) (lf 8120639541)) (node (lf 999917328870719638) (lf 120960238452816) (lf 999917328870719638) (lf 999917328870719638)) (lf 16443547861)) (node (node (lf 121508719730843) (lf 900827138461597726) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362592303) (lf 6493947543058389352456) (lf 4362592303) (lf 4362592303)) (lf 8265136760400524181660) (lf 17114718431))) (node (node (node (lf 2483200005) (lf 3424553) (lf 2483200005) (lf 2483200005)) (node (lf 92919941079177) (lf 1135017070347386952) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490495625) (lf 6936669404126758780942) (lf 13490495625) (lf 13490495625)) (lf 131407143526599)) (node (node (lf 9597722761) (lf 3490135) (lf 9597722761) (lf 9597722761)) (node (lf 16174686383) (lf 6862945485923151052828) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 120956614574106) (lf 16174948553) (lf 16174948553)) (lf 62129856716849)) (node (node (lf 7895918115861830975622) (lf 3441023) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622809) (lf 7379562412976084877352) (lf 16711622809) (lf 16711622809)) (node (lf 16711852185) (lf 107763951239216) (lf 16711852185) (lf 16711852185)) (lf 8389615675)) (node (node (lf 10551960982613777399830) (lf 963877533915988008) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819226783) (lf 7305703361494888349704) (lf 12819226783) (lf 12819226783)) (lf 105785658228184424664121374) (lf 16980582641))) (node (node (node (lf 4764803079) (lf 3424565) (lf 4764803079) (lf 4764803079)) (node (lf 12685025445) (lf 1117010368419266646) (lf 12685025445) (lf 12685025445)) (node (lf 1794243) (lf 103363622961166) (lf 1794243) (lf 1794243)) (lf 1007723)) (node (node (lf 1204243) (lf 3375461) (lf 1204243) (lf 1204243)) (node (lf 16174817457) (lf 9371729701549977747484) (lf 16174817457) (lf 16174817457)) (node (lf 51132995625029) (lf 120957285662756) (lf 51132995625029) (lf 51132995625029)) (lf 1085498367919390896)) (node (node (lf 50031738724379) (lf 1035935126880305176) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723839311931) (lf 8855274923874838855732) (lf 68723839311931) (lf 68723839311931)) (node (lf 8255168603) (lf 114361826410556) (lf 8255168603) (lf 8255168603)) (lf 68727732019261)) (node (node (lf 319523) (lf 1026927929101942830) (lf 319523) (lf 319523)) (node (lf 869299194305118384) (lf 7674485122781442850828) (lf 869299194305118384) (lf 869299194305118384)) (lf 15101321437) (lf 3162371)))) (node (node (node (node (lf 286727) (lf 3162383) (lf 286727) (lf 286727)) (node (lf 15369314469) (lf 963877535123947578) (lf 15369314469) (lf 15369314469)) (node (lf 1630279) (lf 1146892) (lf 1630279) (lf 1630279)) (lf 8634112179769926238370)) (node (node (lf 9740205152083657170948) (lf 3547567) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 61026184060943) (lf 1144039662764933220) (lf 61026184060943) (lf 61026184060943)) (node (lf 6375989319) (lf 103364025614356) (lf 6375989319) (lf 6375989319)) (lf 1957999)) (node (node (lf 83418980840616371656237074) (lf 3375473) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 319511) (lf 9150539909450900865052) (lf 319511) (lf 319511)) (node (lf 9003002017000365523092) (lf 108864805060676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8389566549)) (node (node (lf 51129237069837) (lf 1035935127148740636) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953559221) (lf 9372026963314640552008) (lf 12953559221) (lf 12953559221)) (node (lf 68725987057749) (lf 130855172161606) (lf 68725987057749) (lf 68725987057749)) (lf 139104664527069))) (node (node (node (lf 1597579) (lf 3277083) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 1080971125838446656) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 8117504218126684389388) (lf 40136939708425) (lf 40136939708425)) (lf 134705543946405)) (node (node (lf 1286285) (lf 3211601) (lf 1286285) (lf 1286285)) (node (lf 8781505959783715618958) (lf 6862900449926877265948) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 108861583835156) (lf 1712209) (lf 1712209)) (lf 140203907735727)) (node (node (lf 1237015) (lf 3506553) (lf 1237015) (lf 1237015)) (node (lf 3825541145) (lf 9298239962830412316700) (lf 3825541145) (lf 3825541145)) (node (lf 14430150809) (lf 122060555403356) (lf 14430150809) (lf 14430150809)) (lf 2039929)) (node (node (lf 846763051944411276) (lf 1026907585788018718) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228341791) (lf 90169080578056) (lf 4228341791) (lf 4228341791)) (lf 9298167940976408625308) (lf 140203773386943))) (node (node (node (lf 10000343173) (lf 3244331) (lf 10000343173) (lf 10000343173)) (node (lf 101716168319113) (lf 1026937272601968724) (lf 101716168319113) (lf 101716168319113)) (node (lf 876623) (lf 96766553096206) (lf 876623) (lf 876623)) (lf 130857387704486)) (node (node (lf 14026924169) (lf 3195229) (lf 14026924169) (lf 14026924169)) (node (lf 12953460911) (lf 8855193845887406506012) (lf 12953460911) (lf 12953460911)) (node (lf 6107603027) (lf 103364428267546) (lf 6107603027) (lf 6107603027)) (lf 1657386792661942320)) (node (node (lf 1261038683667218452) (lf 878287699444989976) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4094124059) (lf 9298059825442386935848) (lf 4094124059) (lf 4094124059)) (node (lf 16711753881) (lf 114361021104176) (lf 16711753881) (lf 16711753881)) (lf 17114833147)) (node (node (lf 122606218076303) (lf 1080971124227833896) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738356260913) (lf 7305757404690416893960) (lf 35738356260913) (lf 35738356260913)) (lf 9371954918371161194702) (lf 16980517057))) (node (node (node (lf 9597689991) (lf 3408183) (lf 9597689991) (lf 9597689991)) (node (lf 15906349233) (lf 1026943873429831776) (lf 15906349233) (lf 15906349233)) (node (lf 1925259) (lf 108861181181966) (lf 1925259) (lf 1925259)) (lf 16040943843)) (node (node (lf 10134659219) (lf 3359079) (lf 10134659219) (lf 10134659219)) (node (lf 11363716799950966136868) (lf 8412553052910864777244) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 12544308438262509879364) (lf 130852890460196) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1007699)) (node (node (lf 10404369013426366930962) (lf 1144021517937393688) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738221977629) (lf 8855446060660679245876) (lf 35738221977629) (lf 35738221977629)) (node (lf 14967087323) (lf 130854501072956) (lf 14967087323) (lf 14967087323)) (lf 14020088513050675347516)) (node (node (lf 124255955353763) (lf 1144021519413788718) (lf 124255955353763) (lf 124255955353763)) (node (lf 680003) (lf 6493920523659648335884) (lf 680003) (lf 680003)) (lf 1843423) (lf 3318163)))) (node (node (node (node (lf 548899) (lf 3326223) (lf 548899) (lf 548899)) (node (lf 15369281669) (lf 1035935129162006586) (lf 15369281669) (lf 15369281669)) (node (lf 56630687948871) (lf 7674584201973245181964) (lf 56630687948871) (lf 56630687948871)) (lf 55531981545509)) (node (node (lf 13490135177) (lf 3260741) (lf 13490135177) (lf 13490135177)) (node (lf 7449468943) (lf 1144040762276560998) (lf 7449468943) (lf 7449468943)) (node (lf 6375989263) (lf 120956211920916) (lf 6375989263) (lf 6375989263)) (lf 69826438324327)) (node (node (lf 117108525670547) (lf 3359091) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515671) (lf 9298122869240100470812) (lf 1515671) (lf 1515671)) (node (lf 1540282755446259734) (lf 1605700) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 7852433461)) (node (node (lf 51131384569877) (lf 1135014318951071772) (lf 51131384569877) (lf 51131384569877)) (node (lf 16980123837) (lf 7674476113383164837896) (lf 16980123837) (lf 16980123837)) (node (lf 12839366271999406669852) (lf 129756331606096) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9335178535360133824700))) (node (node (node (lf 7158066364012550996100) (lf 3440927) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 954873085252239432) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455614661) (lf 122055186694156) (lf 114912455614661) (lf 114912455614661)) (lf 1099004218327990436)) (node (node (lf 1215997190170861574) (lf 3342673) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 62125695688745) (lf 8264852999531353325596) (lf 62125695688745) (lf 62125695688745)) (node (lf 1513262256791076936) (lf 8707854076080038838292) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 9372026984762366017710)) (node (node (lf 5838725143) (lf 3375485) (lf 5838725143) (lf 5838725143)) (node (lf 12416622761) (lf 9372080982320913285148) (lf 12416622761) (lf 12416622761)) (node (lf 16711868617) (lf 1818718) (lf 16711868617) (lf 16711868617)) (lf 25233924152)) (node (node (lf 990895282651824268) (lf 1116999920575774750) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8523341855) (lf 108860778528776) (lf 8523341855) (lf 8523341855)) (lf 69825498701911) (lf 17114833121))) (node (node (node (lf 13221601413) (lf 3457327) (lf 13221601413) (lf 13221601413)) (node (lf 792726454291169416) (lf 1117009268907638868) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1679555) (lf 120955809267726) (lf 1679555) (lf 1679555)) (lf 1925227)) (node (node (lf 14027202701) (lf 3211615) (lf 14027202701) (lf 14027202701)) (node (lf 1450153) (lf 6862972507520915324956) (lf 1450153) (lf 1450153)) (node (lf 14430150867) (lf 108861986488346) (lf 14430150867) (lf 14430150867)) (lf 132507192107185)) (node (node (lf 10268893333) (lf 878304192119652376) (lf 10268893333) (lf 10268893333)) (node (lf 104466222637210) (lf 8855464068462118993960) (lf 104466222637210) (lf 104466222637210)) (node (lf 1117010369560772760) (lf 122057602613296) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 17114816747)) (node (node (lf 855771350710796430) (lf 878300895061114926) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1441187619047702576) (lf 114358336749576) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 9371954918370892693662) (lf 16711950529))) (node (node (node (lf 10134610055) (lf 3359035) (lf 10134610055) (lf 10134610055)) (node (lf 15906152589) (lf 1135030264486920288) (lf 15906152589) (lf 15906152589)) (node (lf 15906513101) (lf 8781650056275731136526) (lf 15906513101) (lf 15906513101)) (lf 68726792478821)) (node (node (lf 14161240211) (lf 3539303) (lf 14161240211) (lf 14161240211)) (node (lf 101716973625493) (lf 9371783744745506291740) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832804051) (lf 120958090969136) (lf 14832804051) (lf 14832804051)) (lf 2007267)) (node (node (lf 102815008776339) (lf 878297595318222876) (lf 102815008776339) (lf 102815008776339)) (node (lf 11658630518499585720348) (lf 7822320312737077985344) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 14967070931) (lf 120959433146436) (lf 14967070931) (lf 14967070931)) (lf 16980599021)) (node (node (lf 55528894308389) (lf 954870335466537012) (lf 55528894308389) (lf 55528894308389)) (node (lf 1728707) (lf 84671790792716) (lf 1728707) (lf 1728707)) (lf 15101305041) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3375385) (lf 1335429) (lf 1335429)) (node (lf 3154452519) (lf 1144021520219095098) (lf 3154452519) (lf 3154452519)) (node (lf 98531217821735768159698950) (lf 8781442889593360089100) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13134604257418382426148)) (node (node (lf 1171595) (lf 3211591) (lf 1171595) (lf 1171595)) (node (lf 131404458762415) (lf 1135043458626453624) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040730831) (lf 7231862348601457147924) (lf 16040730831) (lf 16040730831)) (lf 110621361578709332567834702)) (node (node (lf 117110136316053) (lf 3506547) (lf 117110136316053) (lf 117110136316053)) (node (lf 104465954029718) (lf 9150593952646429409308) (lf 104465954029718) (lf 104465954029718)) (node (lf 14967038103) (lf 122059079008326) (lf 14967038103) (lf 14967038103)) (lf 16712114357)) (node (node (lf 103914386186389) (lf 878297595452440606) (lf 103914386186389) (lf 103914386186389)) (node (lf 16980091037) (lf 7231763262812585050120) (lf 16980091037) (lf 16980091037)) (node (lf 123709890928797) (lf 130856648556636) (lf 123709890928797) (lf 123709890928797)) (lf 1720444884831944766))) (node (node (node (lf 4630585349) (lf 3309861) (lf 4630585349) (lf 4630585349)) (node (lf 10920724715757726105608) (lf 1026930679290298440) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 114912455614601) (lf 81373390077966) (lf 114912455614601) (lf 114912455614601)) (lf 61029808365639)) (node (node (lf 9961593105864873598982) (lf 3359063) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1369155863667154990) (lf 9297870667660967264284) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14027432137) (lf 96767358402586) (lf 14027432137) (lf 14027432137)) (lf 9372022478413690945710)) (node (node (lf 14429642899) (lf 3539325) (lf 14429642899) (lf 14429642899)) (node (lf 12953526425) (lf 8855337962174994251806) (lf 12953526425) (lf 12953526425)) (node (lf 16711950549) (lf 1949806) (lf 16711950549) (lf 16711950549)) (lf 2056315)) (node (node (lf 52228882915343) (lf 878304193193394216) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114341567) (lf 1114120) (lf 17114341567) (lf 17114341567)) (lf 69825364451359) (lf 17114800321))) (node (node (node (lf 1105927) (lf 3309873) (lf 1105927) (lf 1105927)) (node (lf 163831125229602) (lf 1026938372113596502) (lf 163831125229602) (lf 163831125229602)) (node (lf 1695939) (lf 130851414065166) (lf 1695939) (lf 1695939)) (lf 893035)) (node (node (lf 936845489046913160) (lf 3440993) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1974449) (lf 8264925057125391384604) (lf 1974449) (lf 1974449)) (node (lf 14430134419) (lf 103365099356196) (lf 14430134419) (lf 14430134419)) (lf 16175177937)) (node (node (lf 12416393353) (lf 963877532842246168) (lf 12416393353) (lf 12416393353)) (node (lf 137451705688218) (lf 8855337970971087274030) (lf 137451705688218) (lf 137451705688218)) (node (lf 6376104027) (lf 107764756545596) (lf 6376104027) (lf 6376104027)) (lf 16846119099)) (node (node (lf 999903581552427150) (lf 954870335063883822) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953575601) (lf 130851011411976) (lf 12953575601) (lf 12953575601)) (lf 1585320401457348688) (lf 1144052860462039232))) (node (node (node (lf 13356032135) (lf 3178813) (lf 13356032135) (lf 13356032135)) (node (lf 129754184581260) (lf 1080989264223535204) (lf 129754184581260) (lf 129754184581260)) (node (lf 13758931085) (lf 6493947549655459119124) (lf 13758931085) (lf 13758931085)) (lf 1639378441399517284)) (node (node (lf 46730922074131) (lf 3260781) (lf 46730922074131) (lf 46730922074131)) (node (lf 1098981675520925844) (lf 8265042150715703230492) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14832804037) (lf 130853695766576) (lf 14832804037) (lf 14832804037)) (lf 1859795)) (node (node (lf 8043618172539944263818) (lf 900805696709787676) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953559227) (lf 8855337980866691924032) (lf 12953559227) (lf 12953559227)) (node (lf 16846119067) (lf 8191291226307494019142) (lf 16846119067) (lf 16846119067)) (lf 139105067180221)) (node (node (lf 10773348927598900822020) (lf 1035935128759353396) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953868501719538221060) (lf 84671790792716) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 6778806307) (lf 3227913))))) (node (node (node (node (node (lf 286725) (lf 3260685) (lf 286725) (lf 286725)) (node (lf 15369281699) (lf 878307492936286266) (lf 15369281699) (lf 15369281699)) (node (lf 8412634141899923931268) (lf 108861046964236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15772475619)) (node (node (lf 9740205143286557491204) (lf 3440961) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4228259887) (lf 1135032459752079460) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 8707556838504631844884) (lf 6376005711) (lf 6376005711)) (lf 16980484325)) (node (node (lf 46732801187861) (lf 3285391) (lf 46732801187861) (lf 46732801187861)) (node (lf 466967) (lf 8265096193911231774748) (lf 466967) (lf 466967)) (node (lf 16443416725) (lf 1540156) (lf 16443416725) (lf 16443416725)) (lf 8121131093)) (node (node (lf 33537051025429) (lf 1008913529384468508) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685107357) (lf 8855473093253559795784) (lf 12685107357) (lf 12685107357)) (node (lf 68725718605909) (lf 122059079008326) (lf 68725718605909) (lf 68725718605909)) (lf 16980484317))) (node (node (node (lf 1597575) (lf 3522841) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 1026926277485690944) (lf 15503515811) (lf 15503515811)) (node (lf 8486466157489704943750) (lf 8781532961585907662860) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 134706081079493)) (node (node (lf 17985404941) (lf 3293515) (lf 17985404941) (lf 17985404941)) (node (lf 1071961176731410598) (lf 7379562404179991855128) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040845519) (lf 103364025614356) (lf 16040845519) (lf 16040845519)) (lf 140203907735783)) (node (node (lf 7822230218758660702340) (lf 3424633) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543145) (lf 9298185919634883772444) (lf 4362543145) (lf 4362543145)) (node (lf 15101255893) (lf 1704016) (lf 15101255893) (lf 15101255893)) (lf 16443547829)) (node (node (lf 121506572181645) (lf 954870333990141982) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592287) (lf 7231817306008113594376) (lf 4362592287) (lf 4362592287)) (lf 9298167940976811344028) (lf 17114718399))) (node (node (node (lf 4630683653) (lf 3457321) (lf 4630683653) (lf 4630683653)) (node (lf 97318121824393) (lf 1144024269602144328) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027399305) (lf 8117261024846317568014) (lf 14027399305) (lf 14027399305)) (lf 127008828350631)) (node (node (lf 11879440525) (lf 3539287) (lf 11879440525) (lf 11879440525)) (node (lf 106114751783081) (lf 7379454319987958022172) (lf 106114751783081) (lf 106114751783081)) (node (lf 16175079633) (lf 1261594) (lf 16175079633) (lf 16175079633)) (lf 62129722499121)) (node (node (lf 1253401) (lf 3473791) (lf 1253401) (lf 1253401)) (node (lf 9150449853405299277976) (lf 8265042157312772997160) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16711950537) (lf 8117459201921619902512) (lf 16711950537) (lf 16711950537)) (lf 8523833451)) (node (node (lf 10551960982613777399822) (lf 1008913530189774888) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325167) (lf 96766150443016) (lf 17114325167) (lf 17114325167)) (lf 140202833862815) (lf 16980582625))) (node (node (node (lf 1543626759) (lf 3506485) (lf 1543626759) (lf 1543626759)) (node (lf 11879620749) (lf 1135024766928781398) (lf 11879620749) (lf 11879620749)) (node (lf 1925315) (lf 107761669537806) (lf 1925315) (lf 1925315)) (lf 16040960235)) (node (node (lf 1812111379) (lf 3391845) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 7822230220953321111580) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 122056797306916) (lf 46734814781461) (lf 46734814781461)) (lf 1007733)) (node (node (lf 10404224882845128286226) (lf 1080971123154092056) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33539064504349) (lf 9297996781644673400884) (lf 33539064504349) (lf 33539064504349)) (node (lf 6376087579) (lf 120958896275516) (lf 6376087579) (lf 6376087579)) (lf 68727329366109)) (node (node (lf 11208532131) (lf 1080971124630487086) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 78074720927756) (lf 1597507) (lf 1597507)) (lf 123710025212113) (lf 3195139)))) (node (node (node (node (lf 548871) (lf 3211535) (lf 548871) (lf 548871)) (node (lf 125906229469349) (lf 1008913531397734458) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630151028807) (lf 129751768203276) (lf 56630151028807) (lf 56630151028807)) (lf 1876069)) (node (node (lf 10268778631) (lf 3178821) (lf 10268778631) (lf 10268778631)) (node (lf 3154436111) (lf 1080990367493259366) (lf 3154436111) (lf 3154436111)) (node (lf 7449731143) (lf 107762072190996) (lf 7449731143) (lf 7449731143)) (lf 69826572574823)) (node (node (lf 83418980840616371454885892) (lf 3441009) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1396149973103722518) (lf 9298113862040845713436) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1761367) (lf 114362363281476) (lf 1761367) (lf 1761367)) (lf 8389566517)) (node (node (lf 51131384569883) (lf 1080949681804935196) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557138589) (lf 9150666047623862812768) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332555767837) (lf 120960238452816) (lf 53332555767837) (lf 53332555767837)) (lf 139104664527037))) (node (node (node (lf 1335443) (lf 3326235) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 1116999922857476160) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453641) (lf 114358605185036) (lf 44535120453641) (lf 44535120453641)) (lf 1099008066820260036)) (node (node (lf 13758603405) (lf 3244369) (lf 13758603405) (lf 13758603405)) (node (lf 1071961176664227982) (lf 7379409283991684235292) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412361) (lf 114359142055956) (lf 53331750412361) (lf 53331750412361)) (lf 140203773485287)) (node (node (lf 2080579607) (lf 3539321) (lf 2080579607) (lf 2080579607)) (node (lf 8120639529) (lf 9372026939125384740892) (lf 8120639529) (lf 8120639529)) (node (lf 15101255881) (lf 1802332) (lf 15101255881) (lf 15101255881)) (lf 25233924212)) (node (node (lf 990878240020267148) (lf 1026927928028200990) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523341883) (lf 96766150443016) (lf 8523341883) (lf 8523341883)) (lf 1826911) (lf 1148555359906676926))) (node (node (node (lf 11074084997) (lf 3309867) (lf 11074084997) (lf 11074084997)) (node (lf 101716705222793) (lf 1026937276360065108) (lf 101716705222793) (lf 101716705222793)) (node (lf 876635) (lf 103363622961166) (lf 876635) (lf 876635)) (lf 127008761233574)) (node (node (lf 14027202703) (lf 3277149) (lf 14027202703) (lf 14027202703)) (node (lf 132504104607919) (lf 9150341751067296202780) (lf 132504104607919) (lf 132504104607919)) (node (lf 5704933395) (lf 8117450182627737239578) (lf 5704933395) (lf 5704933395)) (lf 1657386792527724592)) (node (node (lf 10330428896601853558792) (lf 878288798956634136) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8254890043) (lf 8265096200508301541416) (lf 8254890043) (lf 8254890043)) (node (lf 1117015867253227720) (lf 8781587024572645507120) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 16980599019)) (node (node (lf 122608365592731) (lf 1116999921246863400) (lf 122608365592731) (lf 122608365592731)) (node (lf 35738222010417) (lf 103363220307976) (lf 35738222010417) (lf 35738222010417)) (lf 8265145767599913156766) (lf 16980385985))) (node (node (node (lf 10134560903) (lf 3424567) (lf 10134560903) (lf 10134560903)) (node (lf 15906250893) (lf 1035951072684589152) (lf 15906250893) (lf 15906250893)) (node (lf 8634058124478226382986) (lf 114358739402766) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 16846282987)) (node (node (lf 10403094675) (lf 3408231) (lf 10403094675) (lf 10403094675)) (node (lf 11363716799950966136852) (lf 8855274910680699322396) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 12544200348022960848916) (lf 107763951239216) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 811091)) (node (node (lf 10404369013426501148690) (lf 878288799225069596) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 68723839311925) (lf 7379562422871689527354) (lf 68723839311925) (lf 68723839311925)) (node (lf 14832853203) (lf 7674737355146901635140) (lf 14832853203) (lf 14832853203)) (lf 14020088513050675216444)) (node (node (lf 1351717) (lf 878304193998700596) (lf 1351717) (lf 1351717)) (node (lf 811075) (lf 7231790286609372577804) (lf 811075) (lf 811075)) (lf 15101321425) (lf 3326211)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391763) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526037914533249156) (lf 1080971125435793466) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98530627489893313900199942) (lf 7231916387398939181068) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 64328745918533)) (node (node (lf 13490266249) (lf 3293509) (lf 13490266249) (lf 13490266249)) (node (lf 61026049777679) (lf 1117024662070427760) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731087) (lf 122055723565076) (lf 7449731087) (lf 7449731087)) (lf 69826438291535)) (node (node (lf 99516339658901) (lf 3391859) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564839) (lf 9371909845535072895004) (lf 1564839) (lf 1564839)) (node (lf 14967038163) (lf 129755526299716) (lf 14967038163) (lf 14967038163)) (lf 16980582645)) (node (node (lf 51131384569869) (lf 1144021518205829148) (lf 51131384569869) (lf 51131384569869)) (node (lf 12685058205) (lf 76974940848136) (lf 12685058205) (lf 12685058205)) (node (lf 12839492374438441861148) (lf 130855843250256) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2089087))) (node (node (node (lf 872488965) (lf 3490079) (lf 872488965) (lf 872488965)) (node (lf 31339370061833) (lf 963880284506996808) (lf 31339370061833) (lf 31339370061833)) (node (lf 13490512069) (lf 129751768203276) (lf 13490512069) (lf 13490512069)) (lf 9003074083391570215076)) (node (node (lf 1216014782356905990) (lf 3391829) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 62126769446959) (lf 8412426952121298173980) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271052884099144) (lf 122055723565076) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 8855513644349823500462)) (node (node (lf 10671562903) (lf 3391869) (lf 10671562903) (lf 10671562903)) (node (lf 12416622745) (lf 7379454321087469649950) (lf 12416622745) (lf 12416622745)) (node (lf 14430052505) (lf 129757271130206) (lf 14430052505) (lf 14430052505)) (lf 2040053)) (node (node (lf 1302559) (lf 1135014319085289502) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 114358336749576) (lf 12953575611) (lf 12953575611)) (lf 53332690001951) (lf 17114833089))) (node (node (node (lf 11074183301) (lf 3178801) (lf 11074183301) (lf 11074183301)) (node (lf 828755251310133384) (lf 1135023667417153620) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1794253) (lf 122055320911886) (lf 1794253) (lf 1794253)) (lf 7449976939)) (node (node (lf 14027202697) (lf 3277151) (lf 14027202697) (lf 14027202697)) (node (lf 16174686377) (lf 7379481341585722294300) (lf 16174686377) (lf 16174686377)) (node (lf 14698586323) (lf 120956614574106) (lf 14698586323) (lf 14698586323)) (lf 16175194321)) (node (node (lf 10268893321) (lf 878307490654584856) (lf 10268893321) (lf 10268893321)) (node (lf 137451705696443) (lf 7379508373079091216430) (lf 137451705696443) (lf 137451705696443)) (node (lf 1117015867253129368) (lf 129754184122416) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 17114816731)) (node (node (lf 999886538786652302) (lf 878304193596047406) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1441187619047669808) (lf 120955406614536) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 9371950412022486253726) (lf 16175079617))) (node (node (node (lf 11208351879) (lf 3391803) (lf 11208351879) (lf 11208351879)) (node (lf 15906349197) (lf 1144037463741677664) (lf 15906349197) (lf 15906349197)) (node (lf 14027432077) (lf 129751902421006) (lf 14027432077) (lf 14027432077)) (lf 68727060930661)) (node (node (lf 945840594210685075) (lf 3178861) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 103915996881045) (lf 7379562406379015110684) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916741) (lf 122057602613296) (lf 14295916741) (lf 14295916741)) (lf 2007251)) (node (node (lf 120409073901723) (lf 878300893853155356) (lf 120409073901723) (lf 120409073901723)) (node (lf 11658900736126696767516) (lf 8265042170506912530496) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 16846151899) (lf 122058944790596) (lf 16846151899) (lf 16846151899)) (lf 16980599005)) (node (node (lf 10773132748219717271556) (lf 1008913530995081268) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1859779) (lf 6493947545257412608012) (lf 1859779) (lf 1859779)) (lf 1843409) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 3408153) (lf 1597573) (lf 1597573)) (node (lf 6912548903) (lf 900827140743299136) (lf 6912548903) (lf 6912548903)) (node (lf 8486466157489772093634) (lf 7305757406889440149516) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 13134604253569890156580)) (node (node (lf 1269899) (lf 3227975) (lf 1269899) (lf 1269899)) (node (lf 131403519221903) (lf 1144050657881211000) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448463) (lf 8117306064141126238228) (lf 14027448463) (lf 14027448463)) (lf 110620845065368920025317422)) (node (node (lf 117110136348821) (lf 3539315) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515577) (lf 9298167905236374257692) (lf 1515577) (lf 1515577)) (node (lf 14430036119) (lf 1622086) (lf 14430036119) (lf 14430036119)) (lf 16980549861)) (node (node (lf 121506572230805) (lf 878300893987373086) (lf 121506572230805) (lf 121506572230805)) (node (lf 9298023808194401697948) (lf 78074452492296) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 139103322218653) (lf 129757271130206) (lf 139103322218653) (lf 139103322218653)) (lf 1720444884026638398))) (node (node (node (lf 1409392645) (lf 3326245) (lf 1409392645) (lf 1409392645)) (node (lf 10920724719606218145800) (lf 1035937878545055816) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13490512009) (lf 6936642382528994508814) (lf 13490512009) (lf 13490512009)) (lf 61029808136231)) (node (node (lf 11745222791) (lf 3408215) (lf 11745222791) (lf 11745222791)) (node (lf 1369155863667154984) (lf 9371657643955939688476) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 15101206733) (lf 103364428267546) (lf 15101206733) (lf 15101206733)) (lf 1974385)) (node (node (lf 10671546503) (lf 3359103) (lf 10671546503) (lf 10671546503)) (node (lf 16711688377) (lf 7379481348182792060968) (lf 16711688377) (lf 16711688377)) (node (lf 15101239449) (lf 130857722298476) (lf 15101239449) (lf 15101239449)) (lf 8523849851)) (node (node (lf 52228882882575) (lf 878307491728326696) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325103) (lf 129751499767816) (lf 12819325103) (lf 12819325103)) (lf 69825364418639) (lf 17114734817))) (node (node (node (lf 1006706695) (lf 3326257) (lf 1006706695) (lf 1006706695)) (node (lf 163834346455074) (lf 1026938375871692886) (lf 163834346455074) (lf 163834346455074)) (node (lf 1794255) (lf 90169483231246) (lf 1794255) (lf 1794255)) (lf 7449960547)) (node (node (lf 114361021612172) (lf 3490145) (lf 114361021612172) (lf 114361021612172)) (node (lf 12953460905) (lf 8412499009715336232988) (lf 12953460905) (lf 12953460905)) (node (lf 14698569875) (lf 107763145932836) (lf 14698569875) (lf 14698569875)) (lf 16175177905)) (node (node (lf 828746454143238280) (lf 1008913529116033048) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548349) (lf 9150485876150976970798) (lf 1548349) (lf 1548349)) (node (lf 6241869907) (lf 8781532987974186729532) (lf 6241869907) (lf 6241869907)) (lf 9372081034554964132026)) (node (node (lf 8191210140077751713934) (lf 963877534318641198) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559225) (lf 78074720927756) (lf 12953559225) (lf 12953559225)) (lf 193520556818524) (lf 1144052859925168320))) (node (node (node (lf 7305658333200028598407) (lf 3309885) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129754989985932) (lf 1080989262411497539) (lf 129754989985932) (lf 129754989985932)) (node (lf 15906611405) (lf 6936669407425293664276) (lf 15906611405) (lf 15906611405)) (lf 1639378441600868452)) (node (node (lf 46732801122323) (lf 3309933) (lf 46732801122323) (lf 46732801122323)) (node (lf 1098979476296204436) (lf 8855337961075482624028) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16443482325) (lf 107764756545596) (lf 16443482325) (lf 16443482325)) (lf 137455329886418)) (node (node (lf 8043618171440365453450) (lf 900827138327379996) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557187741) (lf 9150485886046581620800) (lf 106115557187741) (lf 106115557187741)) (node (lf 9224371956933029675162) (lf 114362497499206) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139105067049149)) (node (node (lf 10773348927599102173188) (lf 1080971125033140276) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 11953940559313576148996) (lf 90169349013516) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7181492323) (lf 3326217))))) (node (node (node (node (node (lf 548869) (lf 3293453) (lf 548869) (lf 548869)) (node (lf 12148088997) (lf 900827140340645946) (lf 12148088997) (lf 12148088997)) (node (lf 8412670170696942895236) (lf 120955675049996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15504007331)) (node (node (lf 9740205152082650513412) (lf 3506497) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3288719375) (lf 1135032463510175844) (lf 3288719375) (lf 3288719375)) (node (lf 7449747535) (lf 90169885884436) (lf 7449747535) (lf 7449747535)) (lf 16980484301)) (node (node (lf 83417800140907063963435012) (lf 3309935) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 516135) (lf 8412670146501176623132) (lf 516135) (lf 516135)) (node (lf 121510330671253) (lf 129754989428796) (lf 121510330671253) (lf 121510330671253)) (lf 8121131061)) (node (node (lf 51129237069845) (lf 1026906486276390940) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980091067) (lf 9150666034429723279432) (lf 16980091067) (lf 16980091067)) (node (lf 51133398294557) (lf 8781650087062056714310) (lf 51133398294557) (lf 51133398294557)) (lf 16980484285))) (node (node (node (lf 1204363) (lf 3162395) (lf 1204363) (lf 1204363)) (node (lf 15503581351) (lf 1026927930309902400) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 7674737324360576057356) (lf 1646665) (lf 1646665)) (lf 134706081079461)) (node (node (lf 147336437276676) (lf 3342667) (lf 147336437276676) (lf 147336437276676)) (node (lf 1071953480082833550) (lf 6198817663272125448220) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14966972559) (lf 107762072190996) (lf 14966972559) (lf 14966972559)) (lf 132507192058031)) (node (node (lf 7822230220957683957892) (lf 3449251) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543129) (lf 9371972895929856196636) (lf 4362543129) (lf 4362543129)) (node (lf 14430150857) (lf 129756331606096) (lf 14430150857) (lf 14430150857)) (lf 16443416757)) (node (node (lf 121508719730837) (lf 963877533244899358) (lf 121508719730837) (lf 121508719730837)) (node (lf 8523358271) (lf 8191047997842755108872) (lf 8523358271) (lf 8523358271)) (lf 9298167940976811278492) (lf 17114587327))) (node (node (node (lf 4630814725) (lf 3162411) (lf 4630814725) (lf 4630814725)) (node (lf 101716705222821) (lf 963886881576763476) (lf 101716705222821) (lf 101716705222821)) (node (lf 936859236700815496) (lf 84671925010446) (lf 936859236700815496) (lf 936859236700815496)) (lf 131407143297191)) (node (node (lf 14026924173) (lf 3490139) (lf 14026924173) (lf 14026924173)) (node (lf 11879702697) (lf 7822176177757792567324) (lf 11879702697) (lf 11879702697)) (node (lf 8855446076609906966728) (lf 129752707727386) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1657386792662171728)) (node (node (lf 10330428896601853558792) (lf 3506559) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1531963) (lf 8855337967672552390696) (lf 1531963) (lf 1531963)) (node (lf 15101141145) (lf 108863462883376) (lf 15101141145) (lf 15101141145)) (lf 8523833435)) (node (node (lf 87421577519247) (lf 1026913083346157608) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325151) (lf 8781442887394336833544) (lf 17114325151) (lf 17114325151)) (lf 140202699612375) (lf 16980582593))) (node (node (node (lf 2617368583) (lf 3522869) (lf 2617368583) (lf 2617368583)) (node (lf 15906250917) (lf 1144031966183538774) (lf 15906250917) (lf 15906250917)) (node (lf 1925339) (lf 7674737325460087685134) (lf 1925339) (lf 1925339)) (lf 15906726115)) (node (node (lf 1812127763) (lf 3457381) (lf 1812127763) (lf 1812127763)) (node (lf 33538930286613) (lf 7379535384781250838556) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327672045637) (lf 1343524) (lf 64327672045637) (lf 64327672045637)) (lf 958547)) (node (node (lf 10404368998033204142098) (lf 1116999920173121560) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723570860085) (lf 7379562419573154644020) (lf 68723570860085) (lf 68723570860085)) (node (lf 8255135771) (lf 122058407919676) (lf 8255135771) (lf 8255135771)) (lf 68726792364093)) (node (node (lf 15235063971) (lf 1116999921649516590) (lf 15235063971) (lf 15235063971)) (node (lf 565315) (lf 5682263784414951669772) (lf 565315) (lf 565315)) (lf 15101321437) (lf 3227907)))) (node (node (node (node (lf 286739) (lf 3244303) (lf 286739) (lf 286739)) (node (lf 125905424130181) (lf 1026922978950807610) (lf 125905424130181) (lf 125905424130181)) (node (lf 56630687899719) (lf 130851279847436) (lf 56630687899719) (lf 56630687899719)) (lf 59930162520133)) (node (node (lf 110511187370119) (lf 3195205) (lf 110511187370119) (lf 110511187370119)) (node (lf 7449468967) (lf 1117019164512288870) (lf 7449468967) (lf 7449468967)) (node (lf 5302181903) (lf 108861583835156) (lf 5302181903) (lf 5302181903)) (lf 62129856897071)) (node (node (lf 83418980840616371656237060) (lf 3457393) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1564857) (lf 9371900838335818137628) (lf 1564857) (lf 1564857)) (node (lf 52232641372183) (lf 120959433146436) (lf 52232641372183) (lf 52232641372183)) (lf 7852564565)) (node (node (lf 33537050976269) (lf 1080971123422527516) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472885) (lf 9298240000213807661152) (lf 139101174472885) (lf 139101174472885)) (node (lf 68725987057693) (lf 122059750096976) (lf 68725987057693) (lf 68725987057693)) (lf 139104664395965))) (node (node (node (lf 1597587) (lf 3490077) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 1135014321366990912) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120437257) (lf 120955675049996) (lf 44535120437257) (lf 44535120437257)) (lf 1099008066820260004)) (node (node (lf 1171471) (lf 3260753) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 7822131141761518780444) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 8191345242015231868948) (lf 62128917192777) (lf 62128917192777)) (lf 140203773452463)) (node (node (lf 5838675991) (lf 3187075) (lf 5838675991) (lf 5838675991)) (node (lf 8120639513) (lf 9298275991627431346204) (lf 8120639513) (lf 8120639513)) (node (lf 16711950551) (lf 129757136912476) (lf 16711950551) (lf 16711950551)) (lf 206716307144760)) (node (node (lf 990895282651873428) (lf 1035935127282958366) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228243487) (lf 103363220307976) (lf 4228243487) (lf 4228243487)) (lf 53332690034775) (lf 17114833145))) (node (node (node (lf 13221568645) (lf 3326251) (lf 13221568645) (lf 13221568645)) (node (lf 6789194545579406164104) (lf 1035944475614822484) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1486246157188972610) (lf 107761669537806) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 130857387475110)) (node (node (lf 11879424137) (lf 3293533) (lf 11879424137) (lf 11879424137)) (node (lf 16174686383) (lf 9297915703657241051164) (lf 16174686383) (lf 16174686383)) (node (lf 6107619411) (lf 107762474844186) (lf 6107619411) (lf 6107619411)) (lf 16175194349)) (node (node (lf 1261038683667218440) (lf 878294296514854936) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 11585104751533025091610) (lf 9298113868637915480104) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1008923978503880856) (lf 8191345257408394657840) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 16980599003)) (node (node (lf 122606218043535) (lf 1135014319756378152) (lf 122606218043535) (lf 122606218043535)) (node (lf 11806208975238779568176) (lf 107761266884616) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 9371954918371161194654) (lf 16712081633))) (node (node (node (lf 11208302727) (lf 3473719) (lf 11208302727) (lf 11208302727)) (node (lf 12684927117) (lf 1080987068958376032) (lf 12684927117) (lf 12684927117)) (node (lf 14027432133) (lf 120955809267726) (lf 14027432133) (lf 14027432133)) (lf 1941613)) (node (node (lf 14161191059) (lf 3424615) (lf 14161191059) (lf 14161191059)) (node (lf 11363716797751741415444) (lf 9150422815860589019164) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12544308438262509879316) (lf 108863462883376) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1666398940121808978)) (node (node (lf 102815008792731) (lf 756690503801831452) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311901) (lf 8855337977568157040698) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846135515) (lf 8117504248913009967172) (lf 16846135515) (lf 16846135515)) (lf 14020088513050138345532)) (node (node (lf 55528088969251) (lf 878307492533633076) (lf 55528088969251) (lf 55528088969251)) (node (lf 1614019) (lf 8117234002149041668108) (lf 1614019) (lf 1614019)) (lf 15101305041) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 3227925) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 1116999922454822970) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 8117360102938608271372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 59930162274341)) (node (node (lf 7379454317793297612932) (lf 3342661) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 91277957943850287122137102) (lf 1135039060579942512) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448519) (lf 1212436) (lf 14027448519) (lf 14027448519)) (lf 69826438291503)) (node (node (lf 117108525703317) (lf 3424627) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564823) (lf 8412724189696705167388) (lf 1564823) (lf 1564823)) (node (lf 14430134471) (lf 130855037943876) (lf 14430134471) (lf 14430134471)) (lf 16712114405)) (node (node (lf 10478164998020038606868) (lf 878294296917508126) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980091061) (lf 8781280757807751200776) (lf 16980091061) (lf 16980091061)) (node (lf 12839492372788973043740) (lf 122060555403356) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1720444884832075870))) (node (node (node (lf 1409359877) (lf 3195173) (lf 1409359877) (lf 1409359877)) (node (lf 10920724719606218145828) (lf 1008916280780783688) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 110514274869385) (lf 130851279847436) (lf 110514274869385) (lf 110514274869385)) (lf 1099008066820014244)) (node (node (lf 1216014783430647814) (lf 3473749) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 62126769446953) (lf 8855148809891132719132) (lf 62126769446953) (lf 62126769446953)) (node (lf 1513271053890756686) (lf 129752305074196) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 9372026984762365821102)) (node (node (lf 14429659287) (lf 3416479) (lf 14429659287) (lf 14429659287)) (node (lf 16711622837) (lf 7822203200455068467230) (lf 16711622837) (lf 16711622837)) (node (lf 16711868569) (lf 130856782774366) (lf 16711868569) (lf 16711868569)) (lf 16712114361)) (node (node (lf 52228882915351) (lf 1144021518340046878) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953575599) (lf 120955406614536) (lf 12953575599) (lf 12953575599)) (lf 69825498701855) (lf 17114800369))) (node (node (node (lf 13221666949) (lf 3211569) (lf 13221666949) (lf 13221666949)) (node (lf 828759099802173576) (lf 1144030866671910996) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1925325) (lf 1163278) (lf 1925325) (lf 1925325)) (lf 7315742819)) (node (node (lf 96766553849992) (lf 3318163) (lf 96766553849992) (lf 96766553849992)) (node (lf 1581233) (lf 7822203199355556839452) (lf 1581233) (lf 1581233)) (node (lf 14295916691) (lf 122056126218266) (lf 14295916691) (lf 14295916691)) (lf 16175194289)) (node (node (lf 10268876937) (lf 900827138058944536) (lf 10268876937) (lf 10268876937)) (node (lf 1126004373065261210) (lf 7379562416274619760686) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1117015867118911640) (lf 130853695766576) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 17114816699)) (node (node (lf 999903581552459926) (lf 878307492130979886) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1441187618913452080) (lf 122054918258696) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 1843297) (lf 1144052860462170336))) (node (node (node (lf 13355835527) (lf 3506491) (lf 13355835527) (lf 13355835527)) (node (lf 103365905514636) (lf 1035953267949748324) (lf 103365905514636) (lf 103365905514636)) (node (lf 14832738501) (lf 130851414065166) (lf 14832738501) (lf 14832738501)) (lf 1639371844329750628)) (node (node (lf 1220629) (lf 3195245) (lf 1220629) (lf 1220629)) (node (lf 846777897163456660) (lf 7822320292945868685340) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14295916693) (lf 1441840) (lf 14295916693) (lf 14295916693)) (lf 2056419)) (node (node (lf 6862900449933387776138) (lf 878304192388087836) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11658900734477227950108) (lf 8412616123096857378880) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 14967070875) (lf 129755526299716) (lf 14967070875) (lf 14967070875)) (lf 16980598973)) (node (node (lf 10773348927599102173218) (lf 1026919680415924276) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1613893) (lf 7674539165976971395084) (lf 1613893) (lf 1613893)) (lf 1859683) (lf 3178761)))) (node (node (node (node (lf 1138823) (lf 3424537) (lf 1138823) (lf 1138823)) (node (lf 6912598055) (lf 954870336271843392) (lf 6912598055) (lf 6912598055)) (node (lf 7896134315035445444742) (lf 103363488743436) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 130307497681093)) (node (node (lf 1155085) (lf 3490121) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 1144052856904466556) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966972615) (lf 8117360107336654782484) (lf 14966972615) (lf 14966972615)) (lf 110621361578709332567638062)) (node (node (lf 6641530511650192507012) (lf 3252619) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543157) (lf 9371954881531346681884) (lf 4362543157) (lf 4362543157)) (node (lf 122609976631495) (lf 129755660517446) (lf 122609976631495) (lf 122609976631495)) (lf 16980549845)) (node (node (lf 103914386186381) (lf 878304192522305566) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564735) (lf 81372987424776) (lf 1564735) (lf 1564735)) (node (lf 139103053717661) (lf 130856782774366) (lf 139103053717661) (lf 139103053717661)) (lf 17114816751))) (node (node (node (lf 2483134469) (lf 3375401) (lf 2483134469) (lf 2483134469)) (node (lf 10920724719606218129416) (lf 1080973874818842696) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14027399365) (lf 8117234003248553295886) (lf 14027399365) (lf 14027399365)) (lf 1612349146651181094)) (node (node (lf 11745353871) (lf 3424599) (lf 11745353871) (lf 11745353871)) (node (lf 12953460911) (lf 6420223628153316507676) (lf 12953460911) (lf 12953460911)) (node (lf 16174948557) (lf 107762474844186) (lf 16174948557) (lf 16174948557)) (lf 62129856946257)) (node (node (lf 14429708439) (lf 3383707) (lf 14429708439) (lf 14429708439)) (node (lf 12416524441) (lf 7084360464600666636328) (lf 12416524441) (lf 12416524441)) (node (lf 16711852233) (lf 8781532974780047196196) (lf 16711852233) (lf 16711852233)) (lf 8389615723)) (node (node (lf 52231030431759) (lf 900827139132686376) (lf 52231030431759) (lf 52231030431759)) (node (lf 12819325087) (lf 130851011411976) (lf 12819325087) (lf 12819325087)) (lf 69825364418591) (lf 17114734785))) (node (node (node (lf 1543577607) (lf 3375413) (lf 1543577607) (lf 1543577607)) (node (lf 163834346553390) (lf 1035945575126450262) (lf 163834346553390) (lf 163834346553390)) (node (lf 1925327) (lf 8117360104038119899150) (lf 1925327) (lf 1925327)) (lf 8255299691)) (node (node (lf 114361021612168) (lf 3514795) (lf 114361021612168) (lf 114361021612168)) (node (lf 132504104607913) (lf 9150368772665060474908) (lf 132504104607913) (lf 132504104607913)) (node (lf 8043744303020015894674) (lf 108862657576996) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 132507057660081)) (node (node (lf 1269787) (lf 1026904287253135384) (lf 1269787) (lf 1269787)) (node (lf 35738222026805) (lf 8855446057362144362542) (lf 35738222026805) (lf 35738222026805)) (node (lf 8255152219) (lf 8117459208518689669180) (lf 8255152219) (lf 8255152219)) (lf 2072701)) (node (node (lf 1335331) (lf 1008913530592428078) (lf 1335331) (lf 1335331)) (node (lf 12953559217) (lf 6493893502061884063756) (lf 12953559217) (lf 12953559217)) (lf 193520556818512) (lf 1144050660901912768))) (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (node (lf 129754989887628) (lf 1080989267981631588) (lf 129754989887628) (lf 129754989887628)) (node (lf 14832738445) (lf 7674539170375017906196) (lf 14832738445) (lf 14832738445)) (lf 139104396091621)) (node (node (lf 29139004497941) (lf 3342701) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098981675319459988) (lf 9150485866255372320796) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14832803989) (lf 108864268189756) (lf 14832803989) (lf 14832803989)) (lf 2007157)) (node (node (lf 8043618172539877081226) (lf 954870333855924252) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139101174472891) (lf 9298059838636526469184) (lf 139101174472891) (lf 139101174472891)) (node (lf 1810525) (lf 8781587036667273412678) (lf 1810525) (lf 1810525)) (lf 16980549869)) (node (node (lf 11342749859) (lf 1116999922052169780) (lf 11342749859) (lf 11342749859)) (node (lf 11953940565910645915652) (lf 96766418878476) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15504023779) (lf 3178765))))))
set_option maxRecDepth 524288 in
private def p30426 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19b433586fc9e0b026c7824f1b86620f8a6bfcd871afe12446bd4d87890e12146c34f19805e11b278bc14502413c5636a8f138f461ada788c7150f253c3e3a883549e1b0fd437e4f0b86760f8a784cdfd11e9202643f8808919724c44654ef989563be2783c5eb0ba13c160608f0380d6038277fc56b0f463bfa780c56b1dff179c2e84efd8956037a77dc09d01da384a77cc2af01c13bde076857702f13bd601a80a29de700d40434ef182420e34092482b920a20aa777c6d70d6d3bb602780969dd71ddc3c186fc9dd301c421b84209dcf3b8c0514ee58ece065433c8dcb01493b8e6e586789dc31cd437e46ab8fc21aac3ed485b91ae216a751c0411d45141e02b84770a0e100a47ec21d1b451aa646b88fc8ba7016420345cf8ba611742e746a38d521a8c2364edf87020bec17c835300aa080c07680329dbb013c22184069db70d0412b4ed98e7a1a443cc4ed7822a3b5619a82fa999302747644c1999923b5476b80991831202e405892f0fed3b5e0c58cf29dab3b540c0846908b213fc2d44ed581322ffc66481831911229e453844e9da7223c4554ed180823b3e0518ecd89663b2e404887f11653b261df8352858b026c16247fb923e1fea664c09d19913ae615182270d61266604d809901ba17d404d8c4b013a32ec04c80dd1d7207640ea8cf503763b1c36a82a719f60a4c4cc4eb98132026c06e87bf1d713b1e04d80991d8b3ae406e4e679cce24f2761c80d1d8324c447b4ebf9c5e0bb275ec117035924964428701124e24943974ebb813a026c1dc813f03a50766234809d08c2026c2e885cb0a36076275cc4590132118404d84c7088a035a75bc161069d3ad6189830f03a53ace4408eb1927e24f2757c5650376059a756cea101453aae406888f9262223a754c1671d4f37443ff4ea39d460282752c4ff0b453a8e1fd8ea1901221fc44b4e9f825e383274ec89d123e203a74dc8d1125e22a2444c889111624ea431c92710c53a6608182ec90e724fc4394e9787860a8a5d0c18b17413a566a58e939a8e10a46a14e9184461932162c3b705893a3e1118e32858b088416282a29c871c1c7214e8d8a321732745c33f01220572744c4f30df9390e1918e429d0f0ccc390820705f13a161e286b49d070c5418782569c8f02647234e8182ae049272fc31504a1376e2078d1c91771c146e187311cce22ea41fc237061a376c41f4e358266370a5fcc19317f1388e71a8e2290cf0f0472f47f38fe6219a45ac937116938d607b809d013238d273fc187197d39f60978e7b9caa1cc273cce53029939de1c881b09ceb04b40a74e738e0a1cc2738c38f066239be39082fa9cdb02047184e6b82c23312734c2af01b9399e49f89209c4f389c0a54e65865a393a731ce4b0479211648888449cc3026c1618e509cbf02743ab835a9cbb1c1c3984e5b820a16340b08c809cb3221472bc927124939560a78e538fe224aa728c6ab054d244e04e89129c9f08f4726c7311c97211448889289c930cc417d4e478d0609f2430c70701fe1fbe17688610fde391649187309c871cc41758e419c5a248a71fc3c703a507661dc81d283ab075418b81d89c6b38d40c88e3d830e2fca711c09d0132388a651c4c7095e349263ecc7d0316328a71dc07f01b138e63f988889c47388c63c4e378bde168a71ac09d013232c466a8183185d207e493881e92270ed41a948c1918223c648888f08feb1fd448986ee9c6717fc3264e31881e2f42717c8831c5b24dc43048698fea21a41864e2b910a210e493884291d724fc4754e2982960c346ed881a917b132445e8dc29c4f207c4938884921f24444874e2584520c6a711cbe91047062c64947f18fe2208a710c7570df90aa62fc82a89c3f055c04b4dbd8eae36f270ec09b0132037270dc8eb127e20fa70cc65b0cf1385e49f88ba8553103c32042a7854e0c541544e1583ca08a240cc9051031384e2b881789c231d441ac4b3f86520c8c59f4e0f8e3e1e4a706c3a31c170f541868ddb110118de11286070c9518c631886f30c6d3826391862c87c30cfc12b43db87c20f6c18d4db78a32107a448c8f910a7247c448485180a636da14bc297061a2144493886c88430fc4210425987621e7414b89451222214a129c25306220962703c2271c0b17fc3254e03807e380605182b91bff200449888569bfb24bc42347e98146200c3f4889107f937ee4028df9920a23326fbc3e70c2e0ff2426c3e70c2e011c1fe47eb8fd621326fac66508d937ce02383e707fa07ec6f8c8951077235c41d4def8ae61bf2424c931109137b614580b69bd702dc6e6cdcd109137a62bb846c9bcf011c118842b1bcb018c0434de38cc20a2412e4de18a2222f637788bd126e245244cc92f1131377e36086769bbb196c33b4ddb927e21a26ecc069016d375e05b844b04b937563ff8dd3925e202a6e8c92f104d373e4148dcd926220326e5c8fd11ae201a6e4c8031073247c41c4dc7860a0c241e84dc58b161c2c3b648dd91be23726e1c4c90a21370625286b89b7f088c18d4dbd87820d6a6ddc3c10eae0d5a6dcc4a90181083e100820f006536de23d84049b6b0e941ea4db38d5e36c611386509b5f088c3254dad8a4604dc2ab4dab8bf2186a6d4c0ab0365369e169828181560a026d2c31f06be0f3a6d1c5f90c7d08260ff820900652a8e18f83271545) (ReplayFast.packedGroup 6 0x3fd67fa8dd89ffb124c0dd80b89ff7047c39381209ff3028c7fbcea107f93fd6406880101453fce33486670df93fc608f81210e4e0be27f7c75f0ab2165a7f6c0e503063aba7f5c417050618e435a4f8b8cc207847c54fe99b221bf4334846c9fcf19844354fe58cc2113a7f1c3ef08f211b27f0c4791fc13f4e2498fd29fc318a46224fd784623f5c7ae4129882e3a746ec4123825200640914fdf9dea3d347794fdd8af21bf27edc47d0d123d263c587791b223d2437e4fd9877a3c3a6f3cde71faf3d3477a4fd5832213a47514fd3837602d27e8cdd31f693dc602c86291ee13f3e6ea8dd89f9b11f47e5c7850d11247640387ff0fd6374c48e4fc9801602da7e3c479086e18a47bd4fc589d20fea7e1cfb51f83203440080a49f7f1ffc0534fbd80b218a42044fbb9f5a10027dcc3c10eae1eb27dbc61b11ce21ba7dac2871bb13ece24a82931b0d0c36478830c9f63140c2044f8d892a3e32416c565114e20b40b34faf8cd2199c7d6c4f50a021bf241ac835128e1e6a7d5c43510a13ea63d185ca9f4f03940c381668eb71d6c79f4fa59ba602d27b7c05308fe3dba7d1c7230c6919ce33985969f43078412e4de9894a37a27cfc4031f3b1c8c3174f9b8886100a7ccc52b083d3e5e28c841c9f2b0a1c7bc880d016d3de6424865b050e113c009825c9bd73de41fe4935850e37ac49a4f9388560fea7c7cf8f04b93e4646485929f1f213c4534f8d80ba37b2476c8e511d93e2e149825c8837143420d4f8983ca00ca0b4c56102d13e1e0c8803d014d3e1602b84088c47188c31586fc9f0713a41ff4f818e2e17fc3174f7f9c721bba7b1c9070d3900466e8856102ce00444354f418ac203940b54f1581da05e277fc03501413aa62b289189b6f017405a4da58942107a6c3c05d016d35fe444876c927f128c03b80c0926f03b409049358cb60a1c12f49318eae0f041aa492f85163762493c1bb1d5e002405a424d8caa0a2c34f40bb801602ea122c245049a0c6a48fc05d0ffe374c05b491d816e246e005825c907f00d441f47e980821fa248cc03d1d51245e2418f6280df0f9c037491589523d02488c4a51e29208e0c188229203127c6db43fb87ce0fea1ffc3e707fd0ff61f383fc88370fa420d441987d2106220bc3e9082d10561f4841491bf0e846d248a19afe120c6c3488b894a3bfa43cc88b10f12096445882490ff249c4504815924e20523f6c87f0fd9213e43f884e907b21fc41e482d90fe20b2409c87f1025113e498844e802b24c400a4837926220da2b4c8df0ad1230e46f88c29173237c45c489f91be227a417c8df105d239e48888e691cb24dc48a40e9926e03a246bc9371269234649b88e490eb24dc43a4831927e20c243ec8d710f91f9e48f87e6913b247c44e486b925e21aa3f1c92f0fc5231e4978900914b24bc46846ef923a1bba451c91b0ddd228648b86ee90df24643774569918e15a2227c8a3089d21b6452844e90d72284227430d90de0c3240ac86d06191f96435830c81d3205407440158fca00523f6c7ed00291f9e3f380148fc71f8c00a4f7d813a026c0ea4dd9891e37627bdc04f08093b761f78edc9db30ec476c45d387de174a709c09d1c252cfe1968b3e82f702740bd4177813a05da0bec09d02f905fe04e817e884b0fc4212441d87e210726dcc09b1b71030604d80c095470ca45514179813a05e226fc3f309bd100e1f7840288470fc4211441f87e2107a305c3f50c1510061f7840088130fbc204440787de101a202c3ef0809141e1f7850690a30fbc428490589c2168a46ac90511a93aa60c180e51d52029a7bcc88f0ff13dde250846c9b2315bc6c84f7587e210d42834f73893e3a3270ac45108ba168a14cc2991c29241e46b89069ee311dc7b7c3ef09f610227b6c04f08ee0fbc27d844308053dae03483e90ff2203444d8085010e02d405b8415025e0ebc10d883e80df010430b87e880db01b4037831a9ed3195434f483f9de60214195883e9c37386c11b4f67912219da7b2c42900823d9425a47fd90fe1ff27b2c8ab100202827b1c42d09693d861f7847709f601642014f5f8ece16527aec0631de53d6e38e87929eb30cc419d811e9eaf071c18d4d918ada1bf26bfcd7f091612346c84871861a222c4384f118fba3c443ef4829926220a27aac9431ea7395c3964f5187de11bc2014f4f980234040c58cbc9e9b1fe4400c93110013d2e10582529e930fcc2364f478bd2131a7a2c4e10aad31161f78059080930e6622818d032630e2622cc3f030a311277bc09d1ded2336466890511253d0e2b585a2927b24f449f88d90bbd3c8e3b386789bff37fc15e48479e46211a7a0c7a505421ada79cc3b91e72076a79fc3bf06ad3cf639c81590aa12fce79e8195031a2fca79ecc070312330a799cf331a3a123c62b4f3b8dee19b432686ba9e673cb40638f329e730c4c1f14f3789fe168279ac6fd1e3a0fd42364f33855e09f2477c92711dd217643f885c89a7134c37e4ea58bc63a9248ac9150ddd3cc6028819901da049a797c1350786074a41ac8df10693cb668e84831a493cae3d486fc9e53164c47bc8cb1155022e47b893111550226045800101113c9e18b83e29e4b1ca437e4817923e205a46dce5711b5209e4138f23925e223245fc927117d0d0e1a1831a9e0f1e8c7834f218be2169a78fc46d1e3b)) (q (ReplayFast.packedGroup 6 0x10228b4cdad0a99459e031842b010945960308868803700b400d8124a2c7393411b5161815609f28afc0c51869451e26484ee9d9b3b340504f7787e23dda405c05d091236dc4059146a2bb01dc251841e9e333c640be515b886a10028acc42f0965455e24386c30969390672082eea02705f48098178a2ab01540929153805a08528a8c48f1e81453e24484b2a29b06ec6db4c5d98ba319430b8c74a297188c02c84089f4b01747d280869057039401e882b02d5452629184470a9937ae01d8deb228d44de08d9136a28f10bc01d8084a28b01040515143891202da8a0c8a90969249e6e88dd30926249a89fc801115612d2802c041200944f642983fca27704ec01951398c861092415c82b100a029a89bc72705f944d63c087230b4938ae1d182b1043638aa899c5b31b8544c675888d89c1b0ac410d8e0ca25f122425a512d896a0114880512b88ce11543678688a0cf1c1c83351299cae2432893c0411d5a0fea892c48309692f0e034805d1785448e02e8086a13f015408f47e987ce1fa2755ceab1bb13cb615d8f2d10b6427a757cdcf1d5d44861f89069120201dc06b511f89361b54263511d8caa121c435511b8d8a12da777c7a31ddd0dd61bb8375063e0bba88cc6c10cf1445e0da85cca22b06447c391139bf6164a888c51d1b7d443e2ad8485089d4436294841ea217200c400885311560fec25984e10bae16922d5c069082d16962d284550b553b8e77180a69e8301a420a410d9e8204341b38596a2131d9c2cb4fa78ac23e9a883cecb096d441632d8260a207018c20a51019da60fea87fc041014119ce1f3804109d2064405087ff1006201443588531bf219cc1ff4e13804215c40d0817d1c26169c1df83871e1d38ae1928e2aa1fb10f404b8537083d43ee10e823aa1f31c0c39650f78d4e43d6113864aa1e7088412850f18aee05ea715c23d0e9f38ac1ea474d8e9a1d3c236502180ae10d481050ef817e076a876c3b10f3143ae144825ea1d310a425950e787ce10bc3f450e58e920d3a871c3b506ad438638585910ed9437e39e8798a1bb1c2c193836d1d31436e382814b1ca61cba86cc3a707a1435e1d283d0a1ab11bc7bd439987323b5a869c705216943463908ed69e7f05bc79f50cf874a4336194872f1cb20f42225c44b115a12d2865c6c5122d432624484b5116602da848c473098d386e0dd8565212202d26fbc8031002214c6fb8e1b07f9431e2b584a508d9431601f80a29b831e8c6e050a3a146245a852c5f12149430e476863ea1830a4c4068dd8a17f168c2d585590ebe42f643588f50cf1078e0f1821f04b9386e03187f91136021404384170656386a85dc8ed11f93786031855b1bc1416e82d8f1491a308dc468861aa17315c42d148d191a2210285bc4670b4542d63978e59079d42ce2f38fa8a16313cc27e8ff2a15f066478a4fa9894a3ea27d2cfa50fed41ae42488010cb6113c0518559000a41ac0be50ad9092200432d844f014a028c0b1800504c142ae7d288a89167204c45950a990d622a241ec83d11fd1ff63fe88b281d3005407487e4a14f1e8c2e750a58f0a16820fcc1e103f1428e44e88aca143129c2e6509f916212d284ececb014520b6072882ca13700f405150999ba6215284bc00b20d93c7e1f88f1e908f011c4238df6a12b15dc0ed4935891e24d2849c6650d6d424640988a69def072c77b50778e4a41da7b1cf6310d9423e1fe8895112e20ec3fe81f90016021a846c75106ad420632a9081208d37c66f881f8a1170ea414b5089891a3f92843c7fd010d42162ba857320a9420e32d867721031aa4436507f808e185c1ff507d8cb621aa83dc069091e02d283cc51d083d3c5e01d83fb1e2e02126f0c55f0aba00ec2158415010a04bc6f04f1789c23c5a816c7f5205937861fd83fd082a105c27385f91bc13a962b581a51d4941de10882f8a0eb196c22750738f461ac2825c50320953c7e2508f1ea0e30a2c05c506f850e41b632d825ca0d70d1c130500982fa40240bc506980e20fc421e89009bdb12546f6506786461cba832c2931bb1418e18c82a4a0c3211c1fe505f8c0a109282ec5a70b461c7c3a686fc8d5b15ac28c85e3084a1ab42e5505b877e05f27e2c0451f89416646b876aa0af15ec2bc90558c3e189437e5053901a3b046ef50519f1637346ec504f8d3a241c408504d89f6412e21a8402a093089430381eaa08f185c6ef50458bc61682821c6550ab221aa6efc6551bbd40de02783ef08f23dec201861f1f5e40dc7d6504182b6055418d503f8e3a18ba81ec49110d540ee1fc8a26853f0a7c150831aa073073c0e8831aa06f15ec2365035833a40ce076817ca06311b40be875906a940be2b585a0a05b24cc3b54879869e1bbe43c86ee83cb079418d502b8be21682288c4170832122c2884f0585423c12814c66104b93d5e0e48f56a04f22e445150259fe611b270dc21d1c3623f2811c057204311e42818402a03f008c10a501d9e3a37a280dc15902a60c6a80ccdcd017140061f890009c3f012c70f4937833a24da80bc04d012e092406e501580f60c6a809c3bf06a9404628a84dea01f02d46eacdd5014140363328de9813a37a2805c5a902fa40261df8f0ea00f017404250059fee0282801c221077a0aaa6ebc28703c2375a3f3c1e103ea03e43f350018cca3dda7ffcea11f05) (ReplayFast.packedGroup 6 0x328c51c430594d21d7c234845908c2150c29b8f2f1496168452d89ab0b9a162c2da8d2a85e30b340ee83c90ebe39843f042cd83ba219c50783a106c61ee418282df124a2a02162ca6903ba219c50783a106c61d0c22c84610f6e29ec1e8888311ae3714525853f05890b2653d8a6908b211842a582c59472131c2578d6283bb077451282c513c20b241ae836324310b2616289e103ba28943af82f10fba1f6c39c82cd064a0c9c4e3895f04420b2490d42cd859a0bc616289e11512077451283a70e7a026c2f583051efa26ac16f88811d621e648ff868b0b7e0a9c52d82af0a4a14bc52590d315010b7e18285f50132026c43a42c59512077451283a70132026c16282df05e217d4182854910eb39a41e74549910a220472b8eb11db229ec3e7921115010c161948327150215244af42f183ba1d7c3ed8a69144a2a2439e82cd060a0c9c4af85430a6e292c52d8dc52266385c49942cd859a077451290d915110b360ee875f0fb629a45448a25074e22041668eb1149647fc29485b314b50b7e1ae836d23c227da166ca8903ba28941d3873d1102220c75888d723fe37142db835d06c626ac6648a0e858b077451289c70562086c19282c50e021c2c5408a4b0a52150c52d8e9f12bd0b164e382df130e077451282b1064a0b145408a89074e1d7c04e809b059a0d741e788811d623b648ff8a7b0b5a1f3c0ea8a690b6e26aa16fc1dd144a0ac419282c515022a241d3873d06de0f3c44088831d62235c76c876d14f6163c3e78a68859b11a422c809d013206c40d585f11e6d0b1654481dd144a0e9c3af809d01321cac39787db125a17c471c83cf06ba0dbc0d8898683bb0b140ee89e0858b2a2439e809d01360b141db89c705be1f441668a81054e0a8c380832d0d160c6439789211d621e643cb83b30b5a47ca16fc3b7059611ac230809b1d720a9a0eeca890e7a1d7c235845901320ec40ee8a7b0d123b644a08e2d10ea235c16f82d1242647a413e839104f6283c4fb835d130e07b4386876d069e061c17842df938e0acc16b899883bb0ec439e809d01361f543e88a6915021c0416f89c7065a1cbc4908eb10f3616b42db85b31356296c1dc813f03b90b7e3e88a8105be26641448f5521d9486e0488256a433476c5075217a0ce27da90ac12f029542d619287072169484e4338a8923f22a1404c827d04f60d741bd838103da28944fb83a7063e1c341758e2d11060f428f4c09905ae47a2908c7010e5d306604c827b03da30641cb87af13ee2a0418f920a983307b45428c19072a27dc18f870d05d530661e4898718320e7415b8207138d483e38682eca4071d241d0809b24061e644f0868b05820a9a906c09d013206c44c383611e9d482e38382eaa4131c8417c5207a3f22a12902c11503553cbe04e809b1e5d480e348874921d9476e04e91daa4031d0c1a751ff8e7a1e6a1dec3bd06b547f61de86b6a3f71fc473a51f9813a0e1c70851f79d621e628fac8dd0bbd47ce0ee89aa9d673acc86b416b9bfa374412f825b089a003c0b551f18e5e1db48d6c8d71245406624a90191f1518de24a86369b9337240fd50cd8e024332753c561235a3a9c0524ebb813a026c0ea846908c23aec3e687b50b9547be2348459013a02640d581b1023a16828f6c7490f3547ae1998725041a0bf28f4c38b04f9479e3a485b70f35019e032806710291d3e192874f046d479619b82faa3c70cdc38d82f89fd7123c7f551e188d6116404c8333040e09dc13f82f905aa1c943908688a3bf1c9c08e8e48a3bb210c11b51db877a0d4a8ecc00d016d475e15c8325057547560f08de2a38f1e048e351d38f1e1bf2073c0e7025a059a8b2c05f22c9474628e8647063542667c6828b213145066e99140a29b124c8a651cfa356426684c82b8a39b1bf478e83f5218d472e23286baa1d7198487551c9867e093a8e3c7750df946de031842d236d471618c824ea36f46dc48b42f7866a0bda7cbc49f1f2d18de31b80b6a2df14648b748f791ee16528b6cd870436017405a8035010a04b41d7916ca38742a425851c18e363b5a8dad1b50ffd18de40889070d3d008e01186370841242634e884f909e24228dfc497087646f60388420a37717fc32451b98912017425a91b78ffa021a8dacdd31f6546ce3f58260a3630d2c0c6816aa35f0ccc17b4ef783363bda8d6c18b02cd37ee6fd80a4a3570a1c05b51a98c4e188437e51a7a20e3e1a8d2c5d9090a12da8d1c04f080d468619182eea33f1d9c32a8ee2a33b08748cdc5f90c81466625480770c8610828cbc4870d7e12da78cc09d0af60d4478c5189891e4622622c46f1889197e32a865f1f6d46564a1879a9fd701a46e988991fd602da7cdc04908f63e6a8c9c55b1ebd4646362865b096e022c33b518f807610bc1fd518d80820fea8c5c5f90cb223b46d151899132374c0348f41016a143488b41e383c6368a8c3c471230b17bc263518380c6105a482c1811209460623985ed0db6131a480c3f1086a24028bfc07722270fc448050a5a2260292845c56b0dcf11f485244f1a1160982276c4f10dce13b20a8c58b0e1613c20a4c151060a05228bec73d0f2d405603c9014a2f711ec20150b9834242e28bcc31904ad45de49387fea2eb125c24c8522a2e7364c8b8c4291b1145be2b5849f0b9545b61958e28a2d70624493440980a6))) (q (q (ReplayFast.packedGroup 6 0x411e8148f09208d48a630b8676a44f0a2434e522587720f8a911c3bf02e6075a5e9cd7d08562f4a910c1991249485e90b8c0aa43f10bc5dd521d918e215290cc0c318151e3e90685a30f1e364290bc0c3177610bc6925213a41a1e046c8520d8b4e169427e8d90a06b15c481a4823904648340c88cc2a41b208c63c520b832a348a903c12d21a543f60d990fd0361322e90381950322322a903cd01031e324a750c0a71d420fea5d3c5610ab62e9a413cfc5104e3e9a901c04123f3427425a4143890e120c69040eb8b8a17242a8407380e6073c28d80eb02a6050a8f9cd2d0322325a8f7c4291a3940a60f090289fd311f47f451eda2262f5a8f4c47d0d12119c2d051e7891a440a8f0c6dd094e0a743328f12a3bf12142b2886aa07b156c330903ca36310a425a51a1885244928c9c4a703960b04060518189c242928bdc5f5098d44e6076819b00aa0bd40934fdd8af63f72769ced3097144de45591a4a1fb03b40bf50ef8de21bdc31950e5827e0c6a86dc3fd1da632f24fbc04713ed386e2498e1aa16b0adc85a501985264062753c18b1d4d384e23f8e129bd710bc6f550d580e243f2415c1831055434e19790daa19f1c04867493580d224d2356c49f0d590936360824c938f123c4e350d18ac246c285cc7030e6142be1e190ee9fab0f9c7ea4f83808a3e0a84bc3232415421e1d391fe8b57123c2d5504d875a47b2825c7072341411624c9180a023128489c500b8ae64042752c47f1d493ffe02b904a9ecf3d9c1fe438d871a477a7ecc05322f5102623d84089f7b0cd489b43998e420e627d8c66104c13e266e7816c9efb12d476983fc9ea704d40ed4f4f8ae2169a2e0c55b0b813d06392862c9d0b3a143584f3781da008c0194daf8bfe36ba797c43d1c3d3c360208fff1f0d24168c6890521fd3a8e1f38ea29df7067477d4ec5886e3dea75dc44121a93ae62b790549cef120c21691829cd315ac8224e618ab6445272ec499230d106e31c841b0b99391e82080969c23125c20f4e0d893e11b26f8c4291099375e4548dd31156212414390972355340e41c884a999304440194cbd890a17642594ca3833a3c5a499c7f512661db262fc3f31e19306623f81a501da15c480590ae97e700e45efc231236d2a26473861c950b10fc4284a818c1a377a53dc077120129de24386bf096929a61f4855b091621aa52dc0571f61292e2ad8596947311e47de4a25809e10dc2014a0f88ee41323adc47f217105d60ba875a93ef37c41fe49e18462017401c8987010d271e2158f409357014c27d917a9333124c05a49878fee374c3fc88491bad225e84388968d73156c81e46b3870e3f6222fc6b908be1aca4afc5d9223a23248c9492581da05da43ac3f100f63e22433ccbd0376340a2a4c7430ed914be38487430cea1daa234c71105d90bc65f98f4e85bf16d471a42d58e4e046c76a42cd843e1a3c6d142c58e060776196872e83b30cbc739416182c20d740ee8a8503b228943e38a81058a250c72b82c9138e478490b42c9865a1cca162c09d03ba2a140b0835d1c220b1450741d983ba2a140b0835d03b20b6c72341d983ba2a140b0835d013a3844507835f13ee0d844c390d112be0c9c8f089c703b22a241d68a7b056e0f544408eb12405076604e81dd150a05841ae8e11141e1ed43d787b1144a2a0453d83a106be11a419489f7125a478471c89c7056e0f520b0c1dd150a076451282c902c22a2443387af141e2a0416f832905872214156ce570e6505860ee8a8502c247e4507416185aa27843a481d9144a0e9c16482df11023ac43cc868b10e6439416681dd150a026c161839b14f6261c346816114ee26ac11383c305590b563a481d9144a0e9c16482df11023ac43cc88851cae0b340ee8a850d2229ec3e182d5072e2a044fb8b3f1cb90b360ee8a8505921e240ec8a250132026c1668a0f07420b7c44088731d620bc4544874921ca1e6434582a713c20a4c1448bdf18be0e6c0c5898685e30b240ec8a25059a283c16f88851cae11a2164c2c903b2289404e81dd150a3844507809904fa1e1490642c983b2289415782f1059111a60ee846915090bc64408eb1110a395c04e81dd150a384450783a1241a17c453482f1151211a63d78a81060b0ca439942f1a3da16b42db8f7d135507660ee8a850f9a1ed45348a8905e23aec0ec89ab0b6e340a178c1dd150a1f343e5809901360f7c76242df8742077454283d1063e0e5c4fb42cd83ba481a164c09d03ba2a147088a0f07420f3c16f8329064e2a044af87c305910b160ee8a850f9a1ed475d8a69151226ac12ac3ad23cd07760ee8255144a1eec5408701059a0b147a98938859b1d7c0ee8255144a1f044338a0f06ba0d9c1b489f723de261a162c1dd04aa28943dd8a810e021f045348867141e1d0c04e80990eda15fc2c78e77130d09560ee8867141e1d0c3af846b08b20d8c1d082cd14d20bc44f0830512be0c9c1e890cd110a22044418a8110c6207c46b87390f6e0b146e28a7b0d12292c60c852904c6296c0978e0d10d2053c4e3821700fe0952182c2cd03ba219c50783a106c60c148668a80860b29a40ee875f08d2116423087b70a86152c53d8a4b0b4228e4263858b095e3632178c2cd14d2077417887b714f6219c50783a106c61d0c22c8461060a257c19383d11106235c6e28a4b0a7e) (ReplayFast.packedGroup 6 0x4a4635f9290a5631d7c7505163865a458a901c61724c1474624292029ff32f342158d608847124c435437580e2108a1a6c65b1dc61b2c486886306ea0d3443f4f099e1229da48dc041123537de2b591889237123c6fb43799dea3d348034295852a3bd21bbc60d1ff10b9e24491f8852b125402e87ff1006374c3fd80b5016e0a54042429789421f843ee87390f4a041e80a841f23a21082030c53f0fc100260c780410146200c40b87fb100e1fac32d80850016002402f80611236098408383a905ce0a5a1a4c35d05ca0bec1bc8377063a0d341a487f511020f52957c6550d7e19e2956c6550d7e19da955c49525530a4c48ec91d01454a9e2448fc98146201c3ff87eb1ba63f248365101a20212d28cfc195233d20fe14d87a508bd0a5609683af052a20fa947c041251d4a961a5818902d63efa059c283036a02ca951c1590a0a155a744c4fd1d114a8623885f3223d3a8602085a10b4e13840c08ea0a53f15c40d185a6a13f0bd484f502f88e21794817514780820ff48c6860d228d4a7635f848723f14996932831aa537088476d4dbf849636fa94cc0e31d4d4426274855b22110dfe1da837f1e1d4a5e2158f5c81f703ec042415b82b63492853c5eb214d4a562b1886aa527148c2a652878ae205fa0adccf702b64a063628d38a43f1c7431a51ef9cce1e62898c79b226217720add28702b6487a8efc4872501073e214842f17a1056e0e78d3902b60104051880719ce494491c415ba50e109c8f784a300d6108431c81cf008234e405188011156201c48387ff013e0f9c8348d33090a12dc0ad8d3b0caa44742d8869a82b741a4699815b23be33128f7d1ef250d4a462439202a51f120c6fb528d86c60aea943c1cf250e027c070528b86620c6a943ccf7250e073c0208d390d8a028c40088ab096a1214944d0691a654a1e67b81cf008234e436280a3100222ac8928d1ca13b427489252858ebe3862941c34b21d54a0632a869ca4ff14340da85c0a3bf196c8ef527d8ac213a40c38592a4f7162c1fd52798ece19f293bc2890cc207847c7465f8cba197a93ad0751155498e16a82fb0e4216920e7c1cf1a4949861fe88910cf5485e32a86b8a39b1954246886aa2ab02140438f7f828a08ac8aa4f3d89ee49d20e7d219242e073c93048a38bb212c488788aa8ad315a445141cf839e33da799c28308bd23b63ba8781239912e62d085290fad07463238424839f073c69c844b19cd073e69c8bbb11da3ccc8ab8d3b1e7a1b1425a8485097201dc2eb84a31a5a34cc0e88519084a40447d487a30c8e15dc2b985750b9e331437e81b5039e209c39a831b24ee325a79ed1571a7611fc36284b5090a01dc04d92629e672eec69c88ed115622c4454885b120e3ccc79e92791e7a00ec44783fd0c1e18548c786c507ce3dfa934cd2d1f8a325a7bfc8491d82386483a85851efe34c279ec88f231e3b043629269090a00ec1fe860d09c238646968d331f8a09bc79e5269911e463c3628ec107ce386483a85851a593cce5dd8d3911da3ccc9349279890e34ea934cbbb1a7223b479988ab111e463c458890710b622a4362803b111e0ff4307861510923b041f38f7f1a753cce23f88ab111e463c27080770d8a026c799848524c71ab46994f3388fe3b041f390751c3215643af902a91db23b48658d1c91db00ec455888f07fa183c30a918f1162241c42d88491d8222a436283e704de3ccc9318f7f007622ac44783fd0c1e18548c788a911323b043628d211a1249a48db9103230619e426488fd0ec623b2931c68b007622ac44783fd1a3a49a4931527782b214142a8527581de402a79ec0770ebe12a428c81d1084a40443238f3d0ece32942f58fa900e615cc2ba831b0dfa0bcc39c87289e7b32c4039831b0bd63cf2356c3f10d5949a60319268a28f13848aa44cf899e23b2813c4c9204e451a939c76724e3195433c526f979a1d9c5ea526d8f521d72935c28905751ab635690c681f703ec3f15033833240ca934c483007622ac45488ad111e22643fd918f07fa460c88180870e1e0874264918aa4cf23c4494444b8d8a112a7bfc655051243ac43586790576475c34f874306c6132c7bf90d8a4cb0bcc8aa52638c1e185401d86c507ce432c24191b7115622a4760888f089e226433c918f09961d0485d9182a4c3486407048e39b56368c47588e29c9719543608e4aa4bf1b046ca525da4722252423c847248d496e1ca8214a4b3158488e52579e1212c2831c31720c549566fe906ca4a70ee41c883e2a4a3185c673524f86da390a7b3c84920d9392e02386171ecd08ee725823aa49b092c121831aa497066c0be52238396302209cc1392445069e0d385a2a493133c47681e2a48f196c7d0444b909a011c30b885308963d9a922c6bf1aad490e3618da0a4830d2c68252278cc2489a0adc4a300d610f42108647083e1474026815b012e092c6df8f57247948fe2e487da83a3074491ec2a1127d48ee1e283b70fb548e6354865b1bba1fac41d81f905663e8291bc429185148d641e867a8bab175429885d0a467195436090bc983313fc60c523191ba176a782c65b1e0942061f390809e13447445441a98bc611fc2b581a90b453c16784922882b7056c8208f571e09411e14490469e133c247d0522f8d5219ea916c0ed0332048284fc0ed0336427a915c5f12419)) (q (ReplayFast.packedGroup 6 0x129435a52fd870a06ca706c577013a0fc47065037813a40da97dc04107ce158497d41a78bca069a1a6c80d113622ac1a652fb90d61ffc97a512f802e01ec7028404869b0d3489752f98caa1b0479145158bce15ac7d487a30a2a23b425c487b8bda447a303cec51f3a28921b9c0c502b505ae1a5816b10f60dca112c2250c0e193285dc5f921754bde333860aa21b14fc8864f679ece20328f9d1f31815407e026901f012d4bd60c580a09e0f1294783413b89b604ec07a499980ba2662851d0a31ced41ae400848901460294003818120d542b640080a3000e42b2979c077094610820b3c82902cd4bc631c9226a053373481452efa2ae1b0c45591f91092378e0028de29b0f12246c352ed89fe048a975c0c904314ba613386329e27129478952e78cca11f486352e58192056a971d165110139862ec8e60a5c312ac06e52df815e0372781cf031b71442e02090050146060488552dd8956038296dc42908953c161438f04a5b33734923444d889a165a96bc5031fb14b56214821883f7078402181faa5a7014c50752d1885e0862967c47d20014b3614e84a90cca1b4c35a4ecd807a3b32965c70d0a914b263868743110a2204431887305da0d3c07b92c782be06b2956c121066a049a6e5d0c51b964ab2962c00d22394b0e2178008a58318342708406a49703b41a8924a9e6f128c21a807700ae0fc404d8f36a57f181432552bd8e4a1bf212fc36304bd38a628b8e28a53b18a452d448d818a1232714c0f31c51498e19a9262891b123469250a18aee072c85051e984ce34e2246c48d181516663af8598891b03245dd842d006a123494e8d38891b099c24650b18be21e1423e91e921621a228e8c47d23a14a9e30691e8891b339c9538d25181610b401c848d014647e440387ff0fd6226473b868f20513ae627d85f10dba1e1437391e90ada3ae295cce5721f14ad61a381cb21e14aae076924aa54f03245dd529f865a08da66cccd9069635a2948c0ed20d54a3e47a92ac99370624608c03f014d24263308909205107ee17481fa97db326c5f680431821326e01f803d193537260c782e91b92029a934c08b255948de2148d8aa0c3011c8309028a3a748dc6164ff18bb23022640c1351fe131f663e8189032a32028e8c791253d1df63be91d2998333040c18c8ea28f451c5cf5155889a098284ac4390aee3a3488981cd202938de84a817c9bef0e54092490588e237dc2f287ff111a2412714c4f309bd091e2b58f728483091c120831a9a0f341c0ca8d2e994711c42b8884189fe38da10cc2191c521b7e64b8fd51a59086610c8ca31082315c36f80410912028c8938ed1100613842eb885307fa18347a146df8d7a1b7c692804105cd08667148c5700120abc64b8219177544f625580d89c2301c421d8e10a1d3120c874421980820f9c0519127100644f438780a310061fec10c87fea28f063c5d750e791563cbe4008ef486f3138c32f421986f20174891832b01f607bc10c4e298082210462b8e2906ee035479749278316249a797cf2f1a4a01040518801115623046968cbd25123472797cf2f1a4a449c27084891da2175c7a1c78523d13cbe02086bd0da60b9c2fd8d949c53315c42080f725762eec36f84730bea38a40acc49702b138a602080a310061fec3ff8dd306f238a468e4df7893217946fb4e298082448c247832b00ba361c05a821b1c5131ce412814a91a3121c63948c18082028c401885307fa200445587ff1132374c89382e71182453a43ecdd3113223022fdc66110f9086610c85fb11a13a362f484971d1938a609683af1c513b4e1418fa0998f17bc70a9186974317947a14b499a5e062c66348c1869a2302420c0091a71158e76983fc851b2e845db40098012035400480c905190d260388f2e851b3494004807f00820f9c157834903da013412480a30fd2449c94e8c570ffe202430a860f1a76196c1738489254e374c44c86bd114e3b44141828d0ab2132c2eb8581118234b468e84a121ce34cc2b188e5087a4354420892304721cb45a450e789421e8c2e586b70a3e11ac22b92b89e6718e479948c18b56454483d8dd9043e368c46082de9e2f0eec35b4ef3877e05e2651c0d51a49246e0cd8f1490fb0104955400980122eea1a6cdd90d1e16aa14ac4971235002600480cd0082028c0378009069a200c42982af0082315c43e9269052a125c69d86d9123710e48c3487d855e010462b891b1a390d361a480090082028c40187fb224e13843f4860d04c6015407b8853100e21f4307861500de12ac1578d0518ae0a5402e8ef322aa0b948738cc501da328c78b8d2d0302138c3b3834ca1cf028c3ff8dd1100e21f43f5818902ca4a941a581b904361d3c1b94ca381da328a1a4c06f19cd056621c84c6801334945dd92b5257602bc8a3804101462004455880310a61ffc6e8880710fa1fac1579291251e449c873860f0c2a0f9c69d8d1d0cb624fc0da829905a6098c16d82d71a0a059466281cb1eae34cc24291d1197a3b4443586751a5a175c26581590e72325c3f0818f00121e040a2834906890a6603b82410c8e0a6295dc09f01b14ae64768ea0a56b4a4414192b518ae0a7469d5147a4a2439a179ceb10f3505661798159228d05960c4834b220a003c0b2491b852a246a95bc13502b94ad60208489123e028a959c57d08d9) (ReplayFast.packedGroup 6 0xb5445085a51879228604c93810772060461c82d726fa0d4c16a83c9066a1c8490487cb04e631e485b937108fe38547809077040633242d18f850d6e02346c8860b0c72228406f829500f9228649f80c706e622846868d1719da1b0c913921d24d530f60369381077230f263cc06d27020ee40c08c3d9872249471b4c3985ae4e041dc937d06a601b4738833505f61c6c3eb82f702ba01340c092631c461bcc37a82d5012602342a68c3d1b5a24fc61c80dd0daa192c8df4c39866a0bec39282d502ba3b7417b818104e6034461c817b0ab231e46798d2318a6343c697848907ce0a1c32d8f9518ff002c7c74c799886358c9c38c4c9887064c6448c3b193232449c28c9498730cd40ae80d105ee09cc6218c7f18724e1c0c9818d18f14e1e6a08d671ad24e162ec935e988734046498185198530f60c082f721e20444101803308b6118c2e84c39987230f40c38c4298ff358c0c9818d18fd2d365a6859116a14e0e22884550ba14e0619a937f85ae0f8a9bec2d7066a4dee1db83e282730cd4664803305ee01340ae4111866a044409c537992e6086c4b841d180f612840e8537787e20fbc2235375866a41da120c33504814dce60592eb1a2532fe049815c8313062465f537188a6118c2d1536d891a2eca954c4950caa4aa20b9c17326d7329460f81911ac938d62df8e34a6771f4c2d2528b981633140c48d04a50f0cb478ac1330b7e22ea580caf71602162c57d4e379a0a33140c68d2c98fb33545fcc34b1ac92f9e5e98d1290eb21d4325491387720b623acc5cf1562359a37bc3ef0cff19fc316435387764a2a16cc11903a5090608a815c82eb06cc94381aa82e705cc0ba8be7031a2fba0bac18517f105ce0c78c7c82730bec37a80f4823338dc0bb406d866a0ed4036936b05f101d62c8858f149101b61da8913066a0f8c99d8f1502ea3c3c498831b02320094036807502e604e20f2c58b1b3505ce2f582e30fae14dc2e5849904ca036208cd36d12260cd41da835506360f8c99d8f1506a605cc37882fb023221d412087590dee24c40f28cc904520b6422d86b70c914dbe2f587d6a6db0cd41da82bf857e0f8a99dd36b1dad3c569b683b526763c541a9533b88ba118c99d4b11876a0d52558cab126de2c442df8b1ea6df16dc2da8b1495632acc55885b315794db619a83b505f64dae3788354a6d304cc19688baa6cf1a3c47153658ece064c2748b0ca6c714d4210852282730ed40f281db02720f8c03a80c9006601540ae4cc982323322986c221017e4c328e2c33f1d1602448e2516d90061fec3ff8dd322d94a3e92c928ea6c319b4236533b88aa4cea88bcdd310d602d42ac9116920b15ac4824ff780763fdc77a412980d2123c094535f8912375c88d535d802641b29adc489111a214c6e98899115a41ec8a885b50965180e3018032a6b33ac43ce53578d220ec43978e670f3946ce32d91b29da73b4c35b535588fa15ac3c2908b0b4e13840c08ea2a6a71b6c0ac535189d244529a7c6d121214d3611082aaa69710a40044df5813612a46fa4e3f80f238fa3d3c7a70786174285bc457216d4166383906703fb416449140838072020a0fbc1fd000a07da9a4cce717ab35441188bd483d7180c0f546fb8df61bdc2be5347869632fa9a2d2511a71480e0239202a5671bc437b86348c1300c40f586fb0dee18249595129a2521cba9a1c7490f31219e4338c4ca67f1a3499f53418d224cfe3cc86cb121e251299ec1f319cd4cee1a9835501da15ec818424f862a0c3c127483d83f220f46ee502587de42148124f6585262d7a43ecea3200a3d94400887d115643a299cc665094a3f8a7f6c4791449373e7f68dcf229949a69349196a66f119c7f553358932131a999c5230aa919ce2ad84930ce521f643e87fe9b7313f473442a1854236e2486c8ef121944a689486ca91130d8c1e788890a5d43960f9924e8ee30884872476f8ede1b943b84e0b864a087470543d3840e478a180c3d706020f4a998c31f1d7e4362997c49d098d4cb657182b316591fbe38387eea65736bc1ba532987de187c7f453278d8646da6f2c03904623792992c04f086e01c404b5323979a4b2e1188ce6a5470d9c965525f864e435a922c7372545490e362925ea1131b14921505b8d8a49125e9c1cf17a518861f49088849b125412641e78c42079a1b9c0c706e538a6076905a8af315e47145211865a4842857c135215d3dae2478f6a9e5b12ac796518b8c2a462a818c09d20614176233905ca64310fc7b0531f8ffe43fa98ec5f5223d4c6e40090c489cf139c47153198aee072c78350ab891201748559158a62f01a43d184a502531adc35882830c7204a28efc6bf23bd47361f491cca62b10e48bf4eef894a3bba460c4291181468e020842921393e6676291a308a23e620f3c1e725ef190c97b47fd896a1ff48034e859d0a0a8a989c4452621446632a91189f9f0a2c7e753118db617d4848530f88563faa984c057261141c624a9070935710fc4d5530d87860aaa872c3c321c9227e44f892aa6170fe46b95309887e140c7a853078ae206742d1524b8af6492a790c7851e414c162918550a213109c2a950b18326442207dc03701f51b9e27d90b10c4a187c6c886e68c03013c7bd84030e46180431746bb894a1e8c35d53038bfe3eb27e4c2871f914c060ad80daa5ff)))) (q (q (q (ReplayFast.packedGroup 6 0x93c16a815104b206dc17b8ab8836f0b540db8241161906de17b8aef165e1d0c12a858b036e250217bc72d197e24845788eb123fd09665988b0f15e62ccc396858b0e86248c0dbc8d70ed219bc13e415185aa169457c8ab10a6a096410d81510b6e2cc4587872d065a162c4908869036e330a0a8c2d5155e2ae4556858b0e5a0fe4494892311ce22d40a884eb01ee1bb417b81ed0c39096656885b7154d080e19a8b05163a1c3c101824f840e0942120cb0b04822b1a101cab316362b241208b1e83bb044419a9077015a01f490288a127020ee49be835305ae0b5438d91e305f616940ab854b0a6e174c2e78ab11aea2f5c6cb8b010856035c49f8d8482732b5c5548ad315c62b8456e8adb0e1e16dc8ff8cbf12862b7c45f82df0a6e2b62088c33520ee02b403e920511424e041dc839f26fa0d4c16b806d05aa1f543e9811102722b5c5548ae315be2b743878203157e07744908eb123fe16fc2988ad882730cd416a839f20ee044409c8b27160e2c845918ed9011e3d5209cc335073e41dc088870902722ca455b8b2d0482080c565424184360cb40ee89211d6221a48ff90df036e0a2465d4139866a0e7c83b81110e120e7c09c8b31157a080c568821b065a07744908869026614c458a4203840e024412741398cea1a4476c8943128a395c48786c70d9212ac15990f9159a0244070411195e22ccc5708b2516562cbc3a486910f324ae44a1408f8e0a1c2c597408d9d62413203ec0ad02220b5404c807d08fe02341cc8ed7022a090437a871b05ee17c4734902b08c6023c1018138811f01c40479292811b01f416a8259011a1f1c99d42598f961f542d2408d80fa4df4450808d05aa4e041cf835300da17c42d28ae9163e3a1c3a48758811b01f423f857f013222849c083b9073e4df41a982d700da0b5419a85d724c616942d1937101ee48242b690771d0e080c0f682730f8e1f2c66482f9011a09645618ac708a22b3212cc2590bb6227c5778b310e9208e244fc32d1ce5176e491892b116a237427685db06e63bf212ccad7161e2c2c5848b07065a1c0c9ab407d91424e041dc839f26fa0d4c16b806d05aa0cd403e8721073248240f682730f261f343e387cb0e7632b43ac816b04b22abc56b8b0f16162c24563825504360cb415991dd12851d6658f8adb160a2c6c58c8ac90e0a1a448f781dc84b301f43908399066a482413987930e761be43e587c70f9a4e040f68e7111420ee41cf937d06a60b5c036816b195a0be4228823995722cc456f8b29159a0954348821b0566250c9a08259108612ac057823900fe037a228c70504750be62d68ab10a46055c49f80df08ea056211dc72d124224a47588845209a2b8c568932d04364a7a0b5caab15e62bbc2db879b1286395c87c82c915d60834561407d8476055c19a82d704ae4e0419a82d5015a114461e88a107720e7c9be835305ae01b41e4937512be05ac2e785190a6a01f48228be715ce2c0463e407d88a20cd42e785350a320b5461e811100fa2f9c06f8ae71602056c5fc8ccc80fb0cd42e785370a3216b404c82d50956031c24c807d0ba2118c09c820305f2339c37f8d910eb22cbc5788abb16662c9487c8e6704a91d663ac91ff161e2b442c58bd48eb3250c4a38e5711ba1cb42ed858b161505ae19a82d508a230f41728af70eb214dc44f8ab1018e05ac6a94af9963a2aec2db8b328eb32be429a87591562365c6ce8767165e2aec5678b1326d22c3257ccd1307ce1f5c44f80c70daa310c67b8af91c2a359c66b8d971b3a31c46cf85610ece12549194af9961e2c0c1fc8b2682d7359c66b8c71050e05aa57bcc3d04e60be48f186f50fae1b6c06f893f2291257e2a385310bea1f4c06f893f17ce2bdc5818aff158a2ab49438af8913f344c379c15b01bd08ee056845111424df4088833502ba01fc17d871b0dfe0bdc0f680991d16080c046813912e626444b8821b0e5a0cb411d4451822a06ba056d381077201b416a80ad08ae119c0bd8399022a40ac6d440ada7020ee49be82d700da1bcc228845502f605fc08a8021018202b40d9847101b91bce16a86f3073204544af889f1b512bee2ec8cf092bf1bcc08a89258be236a244fc5710b411bce4af87d518720cd403693810772249417d87250e360b540bb80f302f615ec17b914b0ae239c487888a106a61bcc558852308163a2c0ae807f1972385458d8b05162e2bec44f8ac89c2b16dc5578aad156a2aec2c5930a99732cc45878b03164e2b4444fc3f9058a10c644f843098872c1458b8afb07f2344a379cc3900da4e041dc817b08ba05dc0108335124a0bec39286f305aa03cc2bd82f7229615c473890f118864d8c65c912b0c95364658d8ae9163e32fe3968e67209932e66b38d13196a365c9b28d9c995b0cd490d4c43866a0bec38d82d50a9930e6036938107720cd44928cbe92bf4df40369381077205ec22e8177066a249417d87250e360b54079857b05ee452c2b885591ce243c445083530d6e1a243eb85f51a2634b46828d3907ce4d946568cb912be32d2450d38107724df416b806d066a060445087d50f9a30e4492817702f643c417d802108ba115423385710e4a17d406086891a0a310c6964c7989021a2261cc8a10be238da450c18127020ee416b806d05aa30e449288a105e216943c2827c987b41dc20448a18302) (ReplayFast.packedGroup 6 0xf8a663c3a3079d2436198838b07c521de785835d1c850afe1db8393057d20be34782cd121a1b2a11ec21d0479109689f80a4832f48040cb882f10ed070680a842482630c8490740b1816204c40e04cc3820a04044a84cbf92e225d40f98988997732340c18c0286a70be413a837306a6343a65cd2670c7d32b6023910099473ad49124c7d8d62089c35b4c438cb6201c3ff87eb26ba21aa5a6c47908050896112864d07ea00ca284c19d194513e627c85091e692106238884091f33e341458495209d20f61438fc90cb60014000825d1b9a46aa411cce710461af447c80d1019608ac41e8b4d18b120f611586bd24a220f25a6cb4d181923e66aa822b0d7a494432d867711f220e46738c3d808e07e2411cc3d1aee08ac35e8ced19ba196c1438822987b032c632408d811a236241ec047107930e60278f5097f3148c8ba85d097ab10f432191bc96c3441c8624b518d4a1f6a3c7c0a31d96446a3becdd30caa21ac0068dec8307060c66244f3a41a1e3c279877c969f02bc10c4b4d850e380a599c313061e076a598c10505d92cbe2c592a2965b0c3c189816f03ad2cae6fb81209653421499c4b2786620ce410a47ef86461fba3c6c7730efe317a3bdc77b0f1a317a449c6c50912375c25a4819885e2062411c8230571206601d908e821b03942b084e91f8a22344498dd1103237e40864b2584da037a1bbc0410f220ddc3444b23843e1a5c6d14b21825e0cbc10d8871125a419a58fc13726c52c7610d82b1046d2c6e78789310fb52c5e1d190cc962b0a4c8284afb894a223499b8afa913f19542448293123a0014000889f20d92c4e6ef88f511fe374c4048ded0002028a587c19d0ae23bec71481da961b03b48354b0b84622bda584c42d1fad2c1e1499029228507163a181c4960b126425f846c960702fc728484786ce0d3c3b582eb0752211a580c1bb229a15947c44aff9d5e45320b3d14d03761594072816710192bee214888d10a6462445685d721d115ce24c857308d92be621f8fe09213179c9aa464780f6191c210484b8da21ada31dd15711c639da2d8c583223115a63068fcc896310a424386c3008e0f9c14491d50cc2242493b906110961fac424863b0c32214c458890307f612c434f84cb0b0216c43a3856895ef1b0484c4af38d8a02e23fac65b1e451d166f180a28cbb3ac43a287f50cba1e62101c58b0405052e07f814b1ca6419a578c58f10cb0dc4082886495df1c048f84aed8202433418490d295d7163c6bf90d891872b6402a91e28a2716cc84388c30a252ba6386836d05d50c0e181830707a12b9e1d3814b0f363ac440d4ae3825e053a570d1c515bf07b47214add872a36a256dc5bf076638d48ff88c39186251a0a3c327103a220c6e3814695b31c6c8f24ad782de2b4e05f81d495a305bc7644acf8e360cdc17e4141828244ea45cc12f02990e261c4908c90cb1c2c17688650fe622e449d84ef0dd61db2566d2e90d112b2e2158218959310ac8c14ac7819a0862561c655092a229a55fc1e10c2e196c42692031be622541b391b2957b0a4c55dc03f12392ae624c8f46956f1e8c7884ab58a7e14e43f04ab38c1a4a3a558ca690ffd2abe7c58dcd1f65247e48f8ef4955b160c8e64aab88724bca42ec03510ba028a554c28b092a473a42ecf4d252d02e624388f5118e23fc42e8dd3051609346f680b90576475c1d392c50b76019c3a39194954f47343ff495f85860f4246dc1ed04f122fe2c7876c9143377476191aa913f37348a1482390ae21247d047fd850e4b647da4759875e04b443446f980ba1224051916d1fbd1bb6312902480db0e2c03646e599ea2bec67946c787de0fd431943ff80823ab41ff4563808a158a30ec3f307de114c2d3850a8bb71d7462f408f811e1c0458644eba35a054226bd211065a398a228c7050e590be641182f9180d0d4e73f8c8c866b34e467386171a250be671e8be885ef034460542c981c24b9406e42598b1e2d8212ac4890ff9093e12a824f0b1e162c5634255969e2d442c68ace849f2d34564423b998a08ec6964241827603d426b854c8477062c60542399bfe028a036c33505ae01b418a83e284071cf42db83b3226107161d58eb682d716b40e241618b6e0ecc8ff415186d2152209cc72d11b61772088c98902c200ca056c97b12fa00ca03ec45b239501b6056807d240a22849c083b9073e4df41a982d700da0b5419a8111241207b43e687c702721b940a887cb040605ac11d8ab916622c8c2db820d047108ee16a82030dca05ac0a88705155e2c3c5838255041a250c5638e570591080e5828705163504e616b81110f9a39c439080ad00fa4814450938107720e7c9be835300da0b5409c87cb047616b4558815701c2035c29a893f093a331c848820284770cd490481ed02ae1cb44908eb104ae08ec5698af315da1a443ce42038a461be43c941dda7064cd20dbc69121d904e645080ad00fa481458d88a127020ee4056807d240a0d4c036937d02220e7c16b8aef15722cc42db8749066a48240f68e870f9608e2088c0ad00fa4814450938107720d4c03682d5066a41dc08881dd02722bac55a8b27160e2c8c58b85b7011e32fa09cc2d5114202b403e920503ba04e40a8c7030e1e2c2a09cc2d500da0b5c1a99381073e0ee445080ad00fa4814088937d066a41dc09c81dd0406)) (q (ReplayFast.packedGroup 6 0x1d443ba817d05e14ebe08b871f0b3d4eb638f91068b3f0fbc1f9859f0a1547768ee8984a7570fd41f893910c9119fe38e867ea7530ee409a82d89a974ea46a592431b254ea6844905b1aa9393e196821d1c9d4e9e2d685b32712297a9d2c5ad0b6e16cc4da938914c94e8e2c1844ea4df49bc5ec53a18b0621aa47ec8eb0d1a23f29cfca550cea29429cec11113254e6e232845320ee1a229ccc66f20b14ace36691290cde1a2c95987ac9c831c1c720530da61a273a7d9d0251f654e5e54389f906da289a9cac9cf0cea272a9c9c67514f14e46232801d0056009422d802f07e231f411286b0822300c400e8025005e044433a898ea57b0fd41f992bca71725544f78a2d14424e2c50f4b2d8b8a2cb29c6c931204b4cec812535d83da081c9c6867526b94e3e54a8a6112ca27f49c58a50a71b28ac54a924f13f947be1d6874923de419a363c20d0e4a1b1a81dc3f507e240ea8fdd1fb136945e61899178a717040c73c4e4186463904833538987e60fc409f8522a44b118c017922502fd4e1e1fa83ef0dfe1c04384862d15054e0654e85b314e14df6197872ea6eb0cbc1938a2ca6d71c3438089fe91b3288c50f858b061223642ee536794a6256419493668c7b18f443453698d2e43b29b3c7011cf94d96017846302fa00c400e8025269e02b407b82f8a6c72a6c85c8a86a6c30ca41ea88851cae1cbc3808703150d48fe1f983f1027e148c2f5923ea6bb2a1c5138a83249e27e29abc20b21314d563478da0a6a70e84444534f9482281c4f883670fdd4d062da8a66a6770db41b189eca6730c941d083631be54cde1d08363079d4c364dc836d13794a3e6038767180142661fa83ef213137261d0874e8087010c6e4516787764a3a74cc03b22cd02c61d780b096631c4c598457387e615ca58ec32516392c0e1678b0286430c8474c4aed86de2bb2047c72b011d4b262399352a42b0cbc90a41a78ad6069a5eac04107f90da62508bd4838b0da40e242478bc6091a916c49b269d2e862388ba09bc301449164c39858e4c32220c4411871191e2508646889311246f0483986ce4b223f3c8390fcd4c5e2479316a427115490944b98be212e28c5c655231540de2219036a0bb115c82e41a788e2069a996d2371b294c2e1fa83f11d214ba607080df04ea0dca901d20314914b660dd8cc4a59f0fc468c52c58b16040c65852b987de0fcc38c850a936300bc231817d14de27f450a898f14a2396c4d8529f8d024a4e1058630a51f119423183b50bb54a1e3408630a4d7370c462cc731189499e52a83f9150d498e1fa83ef0d02382292bca01150e00c400e89cf2497085499e5233948a2a2c1fc8a56a35b1a048d6521d87de0fc45f3521b93c60fe44ed520f935a0fe44d2520d87ea0fc451e8e91137d48161c28930995308448774c9d8b2232c261fc3f1195209d4137826919660dcc64e8c9f0ffa30fa901c3f914d547c653f83f914a147961f783f30e4e142a8eec9f5020a2922661ccc313e603fc4ac51cb94a204144fe51b38e2a441a8d8c02f0302118c0be8a191cd626d2567cacf04de2b6285ec65b217946be4ce810513493d061fa83ef1e8146b61fa83ef22eb1c5c316516d87ea0fbc316515b88c61c6430e50298062007438e90289e2f0edc78b513187ea0fc4898514b939e2a1c99e8a00a2931c7c28546a787ea0fc43538db0a27f24c450b513b926227b2846d08d148544ce232845307ea0fbc3448271213144c63528648a20f1d2c62f4ae9863e2ba2878c58b130942de1f783f1012a111a84cc7170c652b36232845307ea0fbc62f874b1599423e1f78d129ed700d42168ef510023daa846c08112d1421602082871fe941ae247883ca0c3007401781570336492c7fd8c5ea0a31ea4780504f94921304519497d930a13044be4f4788c63d1a2eac46308b61752822c6c323f140ee1118650a0531c8410a502593de0d9c502500ba076287a4f2c2a713c93f5e36191b090fb10a4247887d21fd3f26196823e9f6728bc500835f143104360c2804502193e2638e862c9f0b25e45028369145d3d6e253809b0aea4d82376c4790dd939e6097832f1cf21cba300c4570c013d4623b84fb22b53d3604e8571259d3d1e0178179070a05fa425c6650936212a79ac02f20113c4649788b322ad3c0663e8e330d61137e25286b088bb005c00c851709be117420f4ed79d12402a327cb2908f21012301c3f50c051816326864f0c0a1eac25286b69d97049459591e29d9318cc133862c9d870c543d2864a9d7f124c2ad8f949c031b04554828b0002380275bc5f910fd0c262d98eb11c2e47fc1849132917f1c0439e88be85570c3c18880bf16660aac2d6868b22f93abe08181309d5b39646634e87876e0b2c7854861865e21825b2c36f06d62d9273fcc8d031e300a05cc6c101724aba645cc8b26d62fa40c98c068f271d443c94b6386c20dac5b14e699a4a34e44498c569c9b1c04866872f0612395211fce4d047d398e1978e791ce5394e1be8f3e9ca33afc1804e3d825a0e944344e23865642e270ac21f26cd37fe16b8f0a85df03dc1774df78b161dba6f9c2b7079d0d6e0b7835a9bc704146584ddf817e03726ebc59110c937363428f5a9b231c9c2ab4d7f815609ea1dfc48724ad0e260b783bf071133361cb8e8695a30e145684cc9840e46ba168c33905a2) (ReplayFast.packedGroup 6 0x29043df8a3f08b604c422984c7077628dc23183f1028a14ac09b82c51466168403689bf0b1627c4159821b1a8a352443b81f309ae018c6f54237948607943dd8a410f7e28fc22d813108a6131c1dd83f507e208dc51e8db313b20f8416289bf0566086c26b807f05ae0aaa25cc931140d0f863dd8554846f07943dd81310f7e116c22984c7077608dc162855485e70d74018801d004a00bc486839113e2218405642c585ba0244155d2e91e1508de0f287bb0c7204c451b8a35077600c401282370b5a16d44d18555067604d48578e24846f07943dd89bf0262116c2318d330b9a1e842aa821d148607943dd8a41065a1c043df8a3f0e5a248c46b8e2d124221cc475813500da08dc37487430c7e281c34789d906f63a1a11bc9f1036a290c0f287bb14821c040988a3700620074012802f046e394c056858f06e21db211bc9f114821c04503934f2546209c42341e5948604c451b846308b6291439e8237137e07942e58a350b660b1451e82f314821f5c38082e30e5a24847589369279a47fc82689d913460e7c50382ab06f60f8a179ca3d148a28dc2d9846508b61f4451f86b10d1a367a162c1e5058a291451b8a350b66290c39e8a410fae0cb4353873313b224841d882f283cb290c522873d146e079451e82c514821f5c19686a70e66276449083b11d621e6c0b085ad2712268a162c7d1275507965228a43146e1194231845308b618e416287d10a5228fc25c86b114661a340f242c59486291439e8a3700620074012802f14821f5c38082e30e5a24844918eb111ae4da40b089d9134648ec9c482ab07c616b41ae904d117e281c1be80ac846f290c522873d026228dc11582dd067208dc51f87d1241a290438082c507c22484758936902c227643b889a287c3419c9be89f112ae04dc03642c594821c0451a85b31eaa1cf49b493cd22fa27644d1868b187108de098846508a6116c35e84c70fae4c2c9ab86b10d12352a098ccc9046e0b145208131148a0f84194832f064628744ab89f10f9a14f40368a43146604dc09a8a3515b6268a1f0ca41147e2914018801d004a00bc1f08a1d05ba1f3419c8a430e021cf43978921124621cc75888d71db227641db83e306ba1db4486837b0722281c9a780ad075a061c1a743e1948229141fa83f307921f643998921125a23ac71c90d90596281c3a883e1278227c21f0c2cb140e1d441ae8a4508ca00c400e802508b600bc1b580ad0b3a1acc6e686b713b228ec81d8b2314790b2e1af8ccd13e104c611b82c5148200c400e8025005e1ecc3e08a43143a1c04194872f1242248c49688731c5a38e416982cb06260c3c199833f13e2255c1b6813124be03fc4d180ad0b8a2cb40eb8a0702be1d0c1d0834e8597332451f82370f82287423283f508b60fc416580911d220f8451e82210d6a276415a86c78d1e355a165c2c51482332411b87c1143a0ca43d982cb1466290c3808a3f07ea0fbc3978921125223ac47386c714761c8c10586328d8f0fc41fa8e91147a19d41668dab13b207b487942cb92ae28745218a41147e119422981d9124638b486e89f10d8e28ec34486751a710b1616287b914890b1616287c514850b166648465046e1e5451f84530ebe4d5c51d86890cea4f3a11bccc9147e175c1f889bf058a29041658a430fa61ee450e8a45064a0adc39e83a727564e4451e868d043a4cfc86f8d8b21d2250c4a288ab1086243c44782371be21b22165c2c50f8a2902162c9bf19920b2c51d9211058a290a47ed24b13e10b1651f87b3058a29149d5892111fa28f2908ca3b199228fc23284530ebe484433a8689125a38e49e787c1143a439499c89f1140e0e0449853cf947e29149d59391147a1a346d050b58e3a441a165ccc9147e26fc85a8a1d0f9a1f045218a450e02484439e892112463ac446b8ed913b217d416553cd876616fc8ff42cb876e0b2c5218031003a009401793cd0ed619bc16480ab22da02b439190e114654f365218031003a0094017835d1e160f8c04b833101c227c41b880ab015942d64df832d199228fc1fa83f3056e42d4521871d0f6629141d38733125a38e41e7878d0dfa1dd49e68f4113e14f361ae871d06be281c3428792a16b0f24196872b147e0fd4018801d07e60094017875f24221f64491892d1c5a38e499c8a070eae388495e872313e228cc1b690b516620e9405689a3070a3cfa664c4c5199226fc3e78a41065a1f543e487bd143a290c52283a70e021cbc49089231d62235c84390df0d16124439e8a410e021af41f282db279a28f434986e30cde1da44518d24a79b1a2c1fa83f10c91332666487cf14813326115920d07e60fc43ea87c90f7a17ac50e8a43148a0ca4380873d074e1cbc4908923125a3ac47168e39210e1e649b4868b13b230e44d185bf146a14c4292852312ae28cc095925f21ba0d7486989f101ee33229e5c6811e814f269e28a52a78f26441b589fea78b29041fc8a82a787255c1fc89608def0fd437b53c18e421bf246dc31f06be237c17582af11b54d0e545934314214efe2d98a60a3ef358c8fb8300a77b0d7c46f8d6323ef35a444086bf23ed4eee1d383a114354ee61948f148b3f04742cf53b79406047452b410d821a34aa9d8c3f507e63bac9d886fca76b28842d98a30a7670074017897f024205ca7acc01d005e3d629d8c463005e))) (q (q (ReplayFast.packedGroup 6 0x28b410d90b5145e1c0439689231c5a235c1528e210e46287c2d0858b05b63542152ca2f27960a92165c7431b8a152450f857f0b1e479408e8978854b28143a189ef204a4e644f78a0507ea0fbc8128b2f212e287c0f68fa2843704c40568a2d144e0fe450f82a521f2248c46b82cb14460fe450f93ad21f224ac46e89231c5a28bc1558fb905b6086a165d3ad145e28b43818a2307ea0fcc3938e21140a0b6c16185491a82163c1ca8978858700bc1ae8f8505aa04740558175247e1552155c9ef140a40943a190970c2e4162154c75712620ef45818f46854b114c1f783f10dae447c74a4237878a483a098c0ad026229c41948237054a29243828731125a38e418083d506ba0e844988a0c854b29c419483f507e64eb43918a731c421c04506872f1cb24cda11bca71065229ac1fc870314924eb49b0872f060e0e941d189211352277c475923f0d4e29641548a6c82631ec4098832506524dd418f89cd1536259c4ff81e5142e1d0c1b183011106235c6e28a53040e3ef20f2c3f507e61d5c71092bd0e4e4f22098c7b102620c046da83d506ba0e8c1d081e513d2266c4ea836f0eae3cfc4b941e5815a1ec4098830107aa0e840f28733125623746da86ab059e086c7dc899f247e42bc2aa421b87de0fc42d68e930bbd07961ae913e826302b44428e570e66210c1f89131151e04c411e89cd05c233da098c42b1a3902b60988a3703ca287410d82ab046e290419482a50f62290c1618031003a00940179337060236d4503835d06de268c3ab8f3f01590a9650e8a37046e1f6c52283a714820ca41fa83f307aa221472b8e7314660a9477582db1a810a9617982ca846f28743db8a45074e0a941ae87c3148608dc1b6894913e238e41e989bf064a0f52155c21b03ca04c415587b70262079410d82ab143a290419487b114860cdc1cc8733125a38e418589a321ae0d741b682d513e10c2e0988a3703ca287410d82ab14821ec4521833707320ca41f887331256237449188d70e021af4231845307ca00c400e8025005e0c2c2d380ad0b1e0dbc3b685e10bba346439f8741090a42a48d0430b822e04d474589bf05620c2a1ccca41148628741948a371466162c739892b11ba0e621e2d23f0a990e6651b83f307e217741c4c5ad22d10cde2ab8a1d0f62290c1fa83f3066e0db41b189f1140e1c9c7104337948228743d88a43219e2c5c4d1830b96062762155ca1d146e29141d382ab14821f6c194895f146e29141558a410652118c1f9845b07e20b2c1798a331ce6248470b830b073227c41af8a07071217444d18dad1c6a28d2185c35d08c6114c018801d004a00bc05685a306d60d844f88a070e421a0c3c942f386ba00c400e8025005e4ebc16a80ad06d627c2165c3f5006200741f98025005e155c38f86fd0ea2281c1af836113e2167c05642ab80620074012802f0f86290c152835d06de0db41b180ad13e2281c56c811d1466080c56889a2854b1f0c5218237129238e44a088d70e7a371451990d9064e150c4ab4237a10e05842d685b313464e2451a421b83ca2874098846508b628fc10d87dd148a0e9c11b82b7056a26fc4ec930b054a1acc66686b1140e27c461c874905960c7c4d18eb30f3108de09881e5143a28fc10d87dd0fbe1c5452283a708b6114c26383f5006200741f98025005e1e3477586fd0e761d4450393bd13e20cdc9048ad903da03dc8fb82cb06c226fc05683250e9e47041ea830b1c4e255a10dc1e5026228dc50e846508a60fd4018801d07e60094017821b14861f8411b82ab0cde1a249ab8717137e388437e8325140e1cec1b193371106235c3b58df70ede1c34519857f0b1e27c495c811d01590aae0f2813104361f841fa83ef22ea08dc10d81e50262287451f87e114860fd4018801d07e60fc451d8675055626fc1928d5505e628f46d989d9074622245038e210e3623f2179ca3f08ca116c31c82c113b21ad49aa42ab8436290c51f8675046e4c2c51e8d55058e2764166868f11d6242c3644237843607940988a1d147e1f8422d8453098e11941fa83f3055e0adc15a89bf13b24d5c1e2868902b64d343cf8ee08437079450e81310f5e290422d8453098e0fd41f991070f1a3bac39089f10972419c4968e3906be237c6b48d630896390a0f2c1e50f6a07943e581e5148a28fc3e38a4108ca116c10d823713b21adc34882b3137e40ec6668a3d13e2087c833892111d63ac431f86e9036d08de0f282d7072608dc19c937a846f0794098845b08a6131c16b83f5003a0fcc01282aa84370794098845b08a6131c16b83f5003a0fcc012821b046e0aae3c68eeb02b63a1c04b80de854b0fd41f8868b0d1a36c451e423786720fd41f98eeb26f5086e0f28a45026228fc22d8453098e0b5c23289d90d6e1a446a6878d20b635620f2c2d7046e07943dd8a4108b60eec1fa83f3004a0fc410d89d91b660bcc15287a3163e0aaa152ca430262079422d84530f7e131c11b821b13b20bcc3dd8a3f07e20fd41dd846507e60a9418c85230f42352c37e868904ea1c941c8913506f64d92179c3f107760fcc1f183130622148c3d182a4843708dc0f287bf147e0eec232845b0506086c1f1833905e626fc51e86b505661b1a179c3f507e60fc418983110a461e8c328421b83ca1eec52083bb04360aae1798956843708dc52181e50f76) (ReplayFast.packedGroup 6 0x4e439789211c2e046c393811d05aa1bf417d87a1055504e61f78ca92579046e38080ad07e60fc490182370eae3cfc907811b07f2162c09c82df0b5a36b452e411b8eae3cfc157802508b602ac15489db01820ac44e082071b4e1b6c06e411587ea0fcc4ba89770eae388495e8727054903e6140821b0f621af408a936b01f207c419482bd130a27d408d807505e639142318e2d11ae2ba4176876b0c2e03dc53583018e461872179c3290e862834397892d1c720f4415483a313bd046e194906710ca248c71688d702350af610d80ad0502045407c81f10652118c22987b10b4e4dac35e83e507e21ccc4908923125623ac46b88dd057a25d42c790cd162e17843b6830713a610a425686e90e7e1d0435586411ec6360a15ec21b02620a0408a80f903e20ca4399892d1c72248c71684630f624dac1578ae905da07b407b82f30b1e162c4bf861d0e46262465f861720b21d0c4bb82a912e60e8c15e91c512950bce0f687331246235c9b587b10d7a0fd41f783f30eda1dbc39d873f0cde1bf416784e10c621ca20f8d36b0d7a29c44c889ff0b1e0c7c0f890d707a226cc1d18b0313cd07c618f88851106218c46b8b3102372ba43b6876f0e7e0b3a07cc281022a4dac10d8131055e0fd41f9811b01f227fc18f81f1142e38843918a8306060bcc18083d1110a218c57486170ede0e142bf8da886070f043ab821b074a0d6c4d941f187421d0c0f88a8305e60c043b585490c2e15fc57480ab10be21cc963834e860324e449d88631c722ba415e81ed03e6259c8e289cc85e70c7c07b811708d2259c7168883057907c61d083f507de0fcc39186fd21de07b45748e2d0fe6220c49d82bd0a92259c2bf81170a1503e6140811526d6086c194872f02360a0408a936b04360fd41f783f3124624b471688d71c7203e43918e210dfa1cec877876d03da15fc574850b13da045c1d082bd12a103e649188d70436046c2708281022a4dac0568131060a0c2c07c81f10ed61d0c18041f18afe24b471c892110e61d8405582f313da0e841a782bd02be3af44a840f98b0615fc49188d71c5a0ca457482ed008e03dc07c8f83112a48e43b58743066e284207cc9231c5a0ca417680f715d2011c46b83f507ca0fc4872861703e21dac39f8743066e26ec7488a130606103c20684111416229c29587ed01f2254a181c92d1c722484475830323350cde05592fc8617235c716818114d627d4574861701561dac3a18741141a42941c28c1e860b235c716936b0d7a1db43b785490e7e0b3c574830193da0bce1548b1713a50b3e83f889124510b2e05582c882c70c144ff411b84360a0408a811b02c61ec422984630b4234b20b1c58b09d229c43f789f482374dac3d883ef14a627cc194872f124638b446b8ae903da4a1c9b583f507e61ca452686fd0c2e1cec3b54115850202b410d813102c6046c08a920305e6294c19487010e5e248c49688d71c720b2c11b8757059d0bce05693c50e0a0ca43978923125a235c71c82cb1b8a08dc39d82cf87063cfc86b920e85970abc3a1876b0cde0b0e1ca9160846f28241fc8a10822b0fd41f98727023a388437e91e50e7615fc08a832915dd045608e91e50afe1c9c50b8a8307421c243b6893b1c720af408a89668237058c140821b0f62118c22985a7046e29c44c881e5142e4f14541858f0742294c3848549023624ec4b38e39057b4dd41e8423784361ec40b1828106521c04397892d1c7208dc6c883f507e6388437e873b057908de194846308a6169c056811b21ae08da152c97f07f226220b1c281015a086c3d886bd08c6114c89892bd0e761e843ab82a50b4e0af40b1411b8236479215ec2c3057a2832161c70106521ccc49188d70eda163c4bb82bd874243320b1c73b0c1a0f945388991142e163c1d082bd12ce4dd41e888811106221c43988d711ba0d3c3b785e102c612b484142bd951e0fcc012845b163e298c20792ce854b086c95e879f0eae1e8439d8725050204c415282bd022b04541ca8ed4857b285c1d08a71055e0fcc1f8896726ea0f4444188d71b8a294c08e91eb0aaa273429182b120c6279a152d2bd0e760ca4380872f1246235c3b5866f1e810a0610d87b102622a6c1948733124624b47168e3905020af416182a514310b0e3d882af07ea0fcc3ab8e21257a1bfc3918a0114aa1fbc19080f712d22b844e782b1055227a215ec7b106ba0af450c83c116350af61af93cb14010a0605687b115360ca4399892d1c7224841fa83f307e22a1c1fc8a55050228043938e210dfa28643d082a506ba0d8416a8993023a0bec155c31326650a961d083d085030ca43d8828107a20e8c1d089e905522862140c8eb07ea009422d83f106ba0dac1af899314321d5c1548f3f13d2030415889cf1d222a4410f8da30516315a10dc0ad043628bc9d690b52015086e51180ad145a04c43af87010436289c1fc90f9143e24844918e2d11ae0a0450282ab05860b2a140c8eb144e0fe450f87010d7a0fd41f283f307e21d5c71083c10e4e27bc15489d70502425c0f98617137a0af43b5876f1d22215c39f8a292746087c34c8da28437288c380875f07ea0fcc39689231c5a235c15287571c420f0495e872313de287c191858b15e225e410d828186ba0d5210dc2af212e1dbc0f6866f070a0a02098c46308a60fd41f981311446)) (q (ReplayFast.packedGroup 6 0x1b34365868f27262a42172d2370d7e45c216ac46508a61a241fa83f307e23a443268649042e1a2c3cf86fd0dfe44a421791711cca4e544e442c5a78625620b5c16b055702c408a87e10776116c22984c705aa0b1415580f908ca1a2405683ef07e22f4c8b9855500fe3a541728a9715362a1c4b4924321f20cbc3d1892b271247ea172c0f90162045423284530d12116c26380ad07e245cc3f083bb05aa0b1415582c905a2243413780ab06ba49440888a8312c20b7e43089f885ab03e423280b108a60454344845b098e0aac0ad87e1077602b4231801d004a00bc1f88bd322e6025c785815505920e441bd890d04de05f4489914b24a2044415ec9ad1cd62842155c0b1022a0b5c3f0416b82d6007401285f50a7a0aac169809685574874056416b8f8202b405880f9022a1194229868907e205ac2fa853d0a4a056c06f807f04360aa40f8917285532a6c5178a6512d243e4194812f1ca907c60888675152a28ac0f8896484372a1c5138a8312c226240f8c32906de39320b5c0b101f2045423284530d1217d416541158f66045407c80b1015a114c1fa83f308b6131c0b593ad1dd647c490184af1ac60d7c498823682d71d2c0b180f9015a27e41fc93ad13e5058e1fa83f32781045607c80ad275a1ed480540f9a16a02c423183f507de0fcc07c82e5022a1f040b1835d03e2086c54a8a2d1536294c18f87231c42285c1ce83a1015614f42cd89670bd620e4285925f02d64aac4d98ad313cd086e0f8816306ba03e408a83ef07e61fbc10d80f714aa1c8c2f8850a843703e40b1835d20ce390c3f7892303da235c1ae860d07de18c433782750ede3c3460541fd817e3a5a0f8c16306ba02c407c81150f821c4c0f881fd145a419c3f7892309d2041446b854912f20e1450241fd816203e408a87c102c607c4389835d063e07f454a9067124638b446b82ed166213a44c78549070a28520fec0f9063e02c408a87c102c607c41ae81fd0436419c4968e3907ad086e18f871306ba086c4b382a9110a220c43188d705da2cc427489910a920e1450b42a982d60f3c4f383a513661714857421b863e1c4c0818e5083fb02c407c81150f82058c0f882af056a0adc0fe89e7139a0884105828112ce086c71790dc850302448e4421b89c20d744b3925f136648fc2a941fd8e260d7483387ef124603dc2748103020a235c2a481fd15c2252c1c2895283fb25c41c289ba83e30d7454b8a9b145e11443f7892d01ee040c0828e3912d2264c0f882af056e2b844e741f1945e237c1c28a1882d70ad46634163815a03e408a87c102d628bc0b1835f126228620b5c7c102d5073e1f8860d07de00741f9802f1ac610a42178bcb0be2357c0e78a5307fe14f43918c1d0a1602ac08f41cf803a00bc1f884e109d23a04650416b85ca4e340b1c3f102a217d46b14151885233fa08ac0f90162118c22983ef08b600bc26387e1022a2a6c383832320ce248c716816306ba0bb407b839106f6264c2d3815102fa46c41a993a882c70eec172801d005e0b5c7858163023e046c2ab416385ae3c2c00e802502d5045605887e10776116c22984c701f202b400e8025022a29c41919067124638b40e782d71e1625740b1837102d626120b1c70d05ca18341f88d6305da3abc214816307fe02ac60e41cfa0ce248c71683230e1a0b941ae82ed0722058e07b811b23b9045607c870d01621f841728163152a0c8c39989231c5a04541ae82ed01ee0e444c7811b2395045605887e1022a02b41dd801d004a0fc416b8f0b05a2025c0e741638162116c22984c701f202b4257816303e2358c1b3913e83e312bc3f0846308a60e442d389910b1e348a0b1c0ad095e02c43f0811506f603e438680b1015a419c4918e2d064612bc08a835d05da03dc46b87e10722046c0b18a0912fe163c951416386462cc4597897682a303dc172811b198625fc190894a8237118c180411581621f841dd845b08a6131c07c801d004a358c1b8836705ae3c2c08a816b12ed04561fa83f31c421c8c2ab40f9816202b4229845b022a046c1dd87c1098e03e44fe936b13ea27fc257872d124624ac46b88dd02a2007401282d71e16058c4ba816b81560b4404b80e082c7163c2f0415187220dec4ba89ed0b1e054207cc0b102360e2c198872507ea0fbc07c411b823604e44f7411b827227fc09c8115023602c43f083290e021cbc1fa83ef003a00bc0b189b904160b4c3198f4b0e4602444f98951024a2bb4492897482c727f44968e39267244ea08dc0b1022a02b41f8835d027227f49b589ef13fe0ca4397892d1c72058c4dc82b71be6046c18389d309ae0b042158d4682c70ca4397892311ae22d41fa83f302c61d0c4f68e210e4627cc0f8820b02d507c61ae876f0b220e144ba41e58bea45ca0b5c9f30e8627b4375876109de0b4c1c280f712ea4714661416386ba0fd41f781310cde082c16986350e4627cc8708d7f12e904c6380832903fa1cba08dc70106523ab439741158272280207cd39b0c5902c63df87bd04360a0407c836d06c602c44ff81e5142d02c60568281043603e41b6836306de045409883cb079a0d743d886bd07ea0fbc1f8811b2676058c3ab83c11b763cfc154892102be26744e988eb10620ac4058930d1d2227ec10f816b1b464a7c9cb416b8d162aa40b587ac82371c041fa83f307e2) (ReplayFast.packedGroup 6 0x248c4968e2d1c7205444ba8977011e236a0a8c15106c22d920a8c3f102a10d3e1f9802f07e21f549d4811b0baa45a20e2c33701f20b24055826f038a0e7219bc0f91e8203e4340811486170fbc07c929f022904e64b88979056e263a08ac0f907ea0fbc09c871d0229073e9e381ce860f0c1c4e04303945a287c5108a3106062682183c9cd138627444cb8303967e3c52180c9c1143e0ac44ed4239934a25b42c889b483fb118c01781fd02f104e605887d905ae1f5c11c80f9015a1194231801d004a04e41798303012e3a1c78583b5060a459c3ae872306010c169c893ab153a2a5454789cd13ce1a341598d5686070ce4168820b1cbd0c0601784630fb20b5c00e8025012e3c2c1dc83b502fe114c8158e1f1b520b92179c3ef07e217d45f342e5a756438c71b898f132a262c4bb89750d1a47ba0e2c37b005e118c1c8817d07ea0fbc0e28634847302c411c87d907be0f6407c846508c60fd41f9802f072224341bd817d0eba1bf40e2c6ff0e46071400e802f024e118c22985a9153626444ff8a5305f20b560828591187d07161bd8391038a27cc50089ed12ea11442c884ea838b0e4400e802f024e118c22985a906f605f41ae83ef0fde419c1918921124621cc71688d705aa2cc46618353141229549d481c5235d0b564bb897f132613a42a4423981f20fd41f7871d0f0e18b20e6c71d07ea0fbc08ac6850c5903e608b845308b645ec11c8117022a034406580d501f202c41f884c50daa1b6c0e682d505e61b6c26280d101aa09f483091e523e60b9406880d504f50b96018801d05ca0852179c01d07e600941f8823b03aa05842958523012e0c4c18c825104fa0b960f683f507e60d7477587db040e0e444ba8e431321073636d84c501a2032c06a846307ea00741f9802508b6172c2e8852b027e025c0e681d307721f6c775827c839b03541f781cd249a208a11cc117022a03e4058845308b617cc11c84c685ab36146cf8d5318e230cc167c28b00823fd211cc0d501a217cc36d8c0b1a721384232846308a60fd4018801d07fe494427e8e890eea1f6c91591670eba2c9c1be83e2822b045c229845b0472461408b84c5047203e4058846508c6114c1fa83f307e21b8427f84fd1d121dd43ed922b22ce1d741be83e3022a0c4c2aa8bf902de02ac0d54239815a08e4156c42b177508e61f88bd1022e02b407c80b104720a9622d811708a645ea11cc6e10db60fc46a38d81098a1af401d84e11b121b546c58655059e339c11c8ff91e46467c47a8c291ba6031c7c68c6a84730fc41fa8031003a0fcc77587db07920e2c1378215185208ac11c42378ba2148a0b5c7031cf105460a88d6282c3058453a9341136d05860b089a90b66269a0b0c5b70b7e296208bc3f1015a34742148d24822b0cec7858117076a459c91284fd035d03e605680b1279248cc07c8115046e0a940b083f905b6499c380873d07ea0f941f886490dc64cb4527866f0d2e1a4c87c921b1242248c75888d70ed21dac1ae816b0bae1f54805908706de156c35c8f9082d705ac3ed416187f20b6c93383f507e21314901864921f2293c49088eb1d622c8c0b0921b241e02fc15342a5a79202b411b92670e0203e41f983f1149a0a9425584c52406162c2a6872d1b5a24ac2d69230854b4f240568a4d046e499c38080b124661cf408a83f507ca0fc4156866f0c924cb453c86950d261cb449188d70ed216142c8886b054a1ffc055914523a50ab607c811505570b6c371423781f20b6c9e480ad01f21f2c80587c924061d7c058923308c60fcc22d83f10f1a15346d685ad0ba206d41d3832907e20aac11b83d519de221c21491f485571e741568942846f34e435e927111ea23fc6e9880920e2451462b8373181507961fa83f31dd504560f293c9015a045452687050d1603e4058923307e60fc43e487cb20160ca41d3854d0e5e36b449085ad26b107969e48115149a1c147aa80f9016202b491992670e7a0454345879921da1e5c1d383b313c616b4513920f0faa42bc2ab41158d1603e40589233279202b41fc811524ce1cf487c892111d63ac43cc90ed060e276c6d186a7149d045605680f9016248cc9e481150f96402a08ac7030d160fcc1f88329074e1cbc49087c91d620e243ce40f9816248cc9e480ad08ca116c07c81e520160ca41d381150d161adc15590b912423ac43cc87490d6608da155c3a7149a11444908eb10d664d0a08ac0b103ca1f7c2fa80b1275602b48f8923307e2045499683f905a9079607c80b1246602b48f8845308b60fc43e684c703ca0fe415593ab265a0b563468a4e855702c49c841e581f202c491980ad23e21f3422d8453098e119408a86b7072605ae7438556822b02c405683f127564cb43468a7881f302c405691f108ca114c22d87d90fae1a2407c86b105ae17d46a540f9a75602c605680b101f204540b593c90556499c3e0900b03ca0ca48f883f507e236cc16a82b5243507961f8846508a61a248f881e507de116c17984ab0d8a0b9474a82c10d690bce8f883f108ca114c34481e50cea4e1c1948301125a38e4494890f07920fd41f9845b05e61a2c35a879f22520b0415b89c926ba088412883331e490bce1f8846508a61a240f282f30bea3652179d1f10cea1b0499b82f3046e278c3ab83bd1f7224c42e28f4686034d8c9c3872e85e7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x534185807d021a1f7c16b814d061601f408687df0f1a045c1f886f3072601fc04a8163036e0f8c486815106220c744ba899112e21c1c1ad8e4f1c66262a0dbc7df08c60fcc22d83f1062e0ee42e8852302c2354a0b1c14d061601f408687df0726045c3c686f3012a058c1db838904f240a462f87751c6e05ae4c78971056625ca0b1c1170f1a1bcc04a809300fe0534185807d021a1f7c1c9815b07c62434188831d02a2263c4c88975129625c483382b3125625cc3f881fd1cea328c4b64151829a0c2c03e810d0fbe0e4c1f18f5906261e340ad837f08c60fcc22d802f07e205f416c85d10a4605846b38cc5030a3252086c46307ea0fcc017837d1dd61d443ba817d1c6e04341be87510e760fcc1fa8eeb0f8e01f43c6830b132a263c4bc897727760b541578265277a478c4ba410d86fa1cec3e3871500fa1e3418582c92762054416082d3132a263c4bc81ed12e625c40db894310862c7203ec7c30f1a0534185811708c60fd400e83f3005e3bac9bb807f01264b9403e872102c61bdc3a8877502fa043407b81210a4e38dc0b5410d88c60fcc22d83f123ca39bc2a883131d6a08da03ec14d07ea01f49b887751d1101f6017801d022e024c08f83f307ea3bac0a6830b084e118c22d83f1039a0c5c1c4807d07861e9c2918161021901f60e68315061600bc00e878d005600941f8822500fa0aaa0e6c117029a0c2c85b802f0f1a4b941f983f51dd6118c22d82fb039a0c0c2e8851b2012074a181c031003a085408b8093005e047c3c692e5084e118c9c48179060604366b38cc5021a3252181c463005e05e4662934518ae06ec4d642fb822e024c0a6830b005e1e34972807f07e60fd477587cb216e118c22d85cb05f60c0c0b042fb88c6116c2e5802f1ace0bec181c1d502fa1d44707855085f700bc00e811f08c605e417d86ff0de21c7c9c5835706a50bee1f783f30f26142c1a9830285db1dd462f416b929626444c0816b13110b564c793911a950536231802f047e053408b83970e4214e42a3801d02420bec0b1875102fa1dd43e482ff0f1a0c3c188830b08ca116c16a837304ca0a8c35b8d4b1c6e263a16ac463005e08fc0a681170a8a0e5c39085390a8e007409081630ea205f43ba8ccd0f920bfc3c681ed0f9a4ec416493b3132225c409c82c10e0a4de48b1423f822e02ac3c682c9047b109c1f783f126e6111a0c6ca2d12aa28840978e62829b045c1f783f1088e045c04a807f031a151c18585450a7214b43e6814d13de27cc4ff89b912a22a8c382937d0f9224a49c793ab108a0adc11e89fa829b00bc00e812505aa2484491892b1c5a1fc40a682ed0e26040c4b38955129e0c8c3e481cd12ca258415b81f3047d0bb652b8959143e270452383a726ea04bc43487c9043a4eac527414d8b3a0c849ba814d05da04bc523432192ce253c82581f3039a2582176c71307320c8216ac02f003a04942ce834f0e260cec9ba810305aa207471682ed07330d746d4434fa0ce294a16ac2d5145a2554510832311710b5655182d511720cee833896685ab419c531418d822e151c3e682d5031a1d4429c897f12ea25e44a58713069e0c8471689230a8a419c4c8418d85aa0e6408b83ef003a00bc1f8811f0a72330c19d87770eea05cc0c680cf088d063663d8d41031a327a19dc117005e007408f85391986324408b802f003a047c29c8cc305aa1d441cc87cd06161f2419d86c50eee1dcc3ba8c851ad20634659433b99862a644fe8a2b06762944389933085ab0df408b83ef07e2317c38e84470f920c2c08b8093012a4eac017801d023e0e6408b84270ebe00c410a85f10a72339c65f8cc31c6e0b543c38cb68733118c017817d070e40221c4c4631e690df638a8c5e86cf27bc4dc82b113a50d861cd916086b732fc11f897086a70d3c4ba836113d90d3e1b5835f12ed0cee5b18a2a861700bc3a58163022e0fbc1f884470126007421390b723664eb40928c5f205242d43af8ce706764b941859251109a0b54526896113f2223431c8103113232ac2d58c40867742d43a5816318be40a4673802f003a4eb4092878b0ef636a419bccbf1986325a185c02f003a04941f892e51b12364c65b8c751986230465f80ab18690b56673804724a249845268a831392258453c86550bfa076410e8cb884ff38f440d41cf952e28bc15b89ce82a30fd41f9878d1dd609fa08ac01d005e049c1379251149a0b544fc40f988ca114c22d82f91e32322a058ca2f13de0dc44bc408f87ea0fbc07c811505b619fc08a80f90162118c22983f507de00c400e83f3004a116c01783f10616023c262931d26221f6c70486491e82155c2a6833b026e2fe41dc92531e160c6c093837b045202fc1a7408f822a03e434083370616007401282c90de6025c0478151076a0dec785415186160074012809701621f6c29e80ab039e28bc5168a1f13de05444bc41cf8616071419281cf060f27fc5298a9b1bae26420e7c30b038a0c9405887331246235c0e78a03140227cc4ba873d06de43820e7c3250e66248c71681cf14aa264c1b58b30839f0c9439989231c5a03e41f78ae903da18c20e2c9cd139e26e44e0897102a32cfc6eb408f866e1bcc185801d004a025c70f82c902b6071405880f9022a02b4231802f015605f41a787db0bd614f429881d5060e0c0c0e783250e66) (ReplayFast.packedGroup 6 0xeec04a82dd06720f8c1ae8e4303da094a0a5c32f029507ce03a853b0a72023a0e6c1f31c810416661894b020625d2075ccc320ee023408080c1a73e2932046c9650cea258203ec55101d64e2203ac07d0f7e0b5c08280c100fa0eec036846308a61eec78583e30f82023419883390b4236a413c81ed00ea47cc4bf8991129607344ba407580da01f4060810507760f8c198846308a61f042d0801d005e009401583f106220894785808d1b520c4c232845b06e624c415189130d6a26c40b5807503c909e623183f507de0fcc017863119ce1ca465f8e2102fa38da082c105003a00bc1c58391024d041603e87c1072201b4082811580ea29544c9858d14e5041603e80c10f7601b423184530b420fbc08a8a5513262a6c13c8f410c6228040f681051c8109e60368993150e47cc6cc826f24a1045603e80c10f761efc036846308a6168408a899104f204446cc427986ba0fbc7a0863115be25d208ac0c100da118c22985a107de00bc08a863104de0be41bd817c822b01f406083df00da118c22985a107763664486811523e501d603a90f112fd08fe6a886c11b3507966a88d9b0d823662060c2d7018105ae231802f02f2114c2d08a551326286453989b51cb62802060c07d00da03041dd846308a60074017890d0f8209d405585a11e1624c4093817d1c6e264c4ba894b12fe4b144c240c180fa1efc03e87bb011e109c1dd806d08ca118c229801d005e1a2448687c10b420304092812707223c2a060c60d047901f6036846508a60fbc1f8807d0fa61f5404784270982151c22390b70be217ac29681af02d61a2430681e501ba03041db808d047b47cc0a8d005181503063e9802508b603041dc808d121a47cc0a88237872236a20f2c46508a61a249c8846307de00bc061827504e602ac79c90ef054e05e495e82e5060906be1f783f10982111c067823c82d701f403687d3011e13041f783f1088e4b943ea93ab2722151c6a58a95152e05ac4f2408d803a00bc092808d1e3505ae54c8a5112ca2a3439e93691cce07620a8c99112e2252c4ca897512e626041d88b2080fb114c22d807d011e045c3e884c680fb0fbc1f8807d02a2024c223415180fa0fbc1f8844700da118c23281e502a201b423184530b4201f40b5823f03ca459c3eb82e3216e119422d83f11c920f8c62f831306221d740d78279018608dc0fe8f3b0dc61a0415542378fae0b8c23183f308b60fc46518236855700c400e8215066e339a13cc031003a322c1148cbf042a339a0d7c46307e6116c1f881af02de08da11fc7d705c6118c00e83f308b600bc1f88125011a0cc411f41e580da05ac0f2833107161f5c171846307e6116c1f8823f87c60c5c1dc82378ba24c120f2c6f100da118c03e816b0fae0b8c1f9845b005e0fc4394855103ca08a40618237029a2c440be8ca30ba2148c1898f26846f01b4340872884531a0416441e580da118c03e816b07e21f5c394855105c642dc1f9845b07ba079416480dd0d9e46ec11480bf0ba2418c29142298062009422d80c1045240e49c441e580da1ca434083ef04de18c20b5c73500da0b5c19e846508c6459c0a883e280fb01b426187d700fa1cd4036846508c605461bd85da811b00740178ef080fb01b426187d70a9601b423184530b42109c26187d7067a01f404681b3035e034c91283b507c5023619e801d005e049438d916726fd01f603687d7067a01f41dc937e80fb00bc00e8121011a01f44bf408d867a118c22985a11916034c1f1873522cd01f64b6897d132a080c4c9406d80fa023404784c30982054439091070fbe0cc41c782d702d60f8c23183f307e20c5c1dc806d17f215420b5c07d011a023c26084c302a21c8488387df0f1a079416b838f066239c49d584ab071a13fc70787930e7648941f182bf1c6e0e7c0b5898f13164cfc4ca41e582a201f4046808f0982130c39091070fbe111411b4151811a023c0a885410e3e01f4261878d09820fbc00e83f3005e441c3ef82d706c2047c176850a82a3023403e808f0f1a054422284c1006200740f28237042a339c1c982d706c24dc465f83891c6d08de1fa83f305ba0ce47418eeb07c5079603e808d011e130426187df220e0794115807d011a023c2228463003a00bc3c1878105a645e47418237018e02ac09390091d1638dc0e9896d1322252c4ba897f0206481a11bc07d011a023c22283f11a3a2eec42e8c0a83cb01f4046808f098613043ef878d084e0fd41f991071dd61e040f28cf701a62b1c60541e5803a118c01782af047e0d8409381391c6e05f4359830106ce16346f141cd820639020b1c2b5105d05461fa83ef1f1102363e381e502a21c543c6807d0956114c22d87af039a1f143e184c722da14fc299854b275608dc0468a311532286c5338a9312d64eec1af812f140633344e882b71c1502369c893ab04f202345068a4914d6296453683ad0e921324387868d1d6e250c3cc408d88c6116c2e5808d02c2058c3468d3a811b367c3468a13011a177a13cca6f142a29fc528896514c22a343a4870f0bf204bc2d988bc846f118c22d85cb272235a46a08d67046e1b046b5423f94de288c15b89c4846f29bc9df8a98839b01f406684530f8a116c3e184c7084e08640dbc0d31815058e9d38a6c82a31d441be414d85b60b2a03ec23f00f904369c08a6280fb)) (q (ReplayFast.packedGroup 6 0x421c86f868b0c92258c8ce850f0c79040e04783ef07e2130c036802b0be214b429c87bd0bae111c049807f084e1af41f29375020628bc52a8a9b14ca2a7c0888705099204bc73c83a71176248427485b90b7a363432e91c28207023c1f783f1098600ac2968539088e024c03f8103143e4d9c523410380564dd404784c3216e0fbc1f8844700fe024c3de85390a5a17c40868105145a2a74531811b024a22e407b810315ba27fa092c73d074e0fd41f8881b1d62437c345864905b602ac5478ddf26d2279a08dc01d005e04844c881011939041604783ef07e2130c2968539088e024c03f802b0222248c46b8105031a03dc2748101023625e2082c08f07de0fc42618447012614e408889211d6242dc03f87bd0a5a17c408683f515da04145338981074e1cf486f868b035e19240558a5f1bbe4da44ee4105811e0fbc1f884c3088e024c29c81111246235c4908e171d621c2c01585f10f7a175c03f84270d7a0f940978e791b8603dc274811b020a0e9c39e90df0b721da41df8d8c8237023c26185f1029a36a4337835d0edd0436030806d0056043408d89a5135a26844da89b3134e265c3828aed1cf243944b680f715ba267208dc02b26ea01b4096814f104a24b40888a5315362a7456d8a62822301b40ec807514a90436015895912ce25544b5895b27722532082ca31153a295c4ca8aed12d503e61b18130816300ac0368fb280c31834036802b08c6114c1fa83ef003a00bc1f88061213218cc318808f0dfe1c8c39280b10fc2175c26085470a5a42dc2238125205617ac03f938f27162a8c08680f904d6041207cc08f084e01b40158da906a6071407c8d631ace0adc02384851d9e35041368c00821b01b401587d91262023c036802b0fc2151c2318453205600bc00e8125084e09d411e4105805601b404787e10a5a151c1f783f10982111c03f938b271e118c229902b005e007409290b7084e08f4036802b015609d41a981c5056e3502058c06107de4a1a030c06d00560fcc086811100c20b6c26180b10bd61f6c3d187a123521b8a030c111021a109c036802b00c2118c229902b0c1a0fd41f7801d07e600bc1f887e10fb2151c2fa852d216e111c03f8211024a046c3168e21159a09c41398104823700bc00e8211024a07b401586ff0c4e4e2c9c78aa301f202ac6d48263059103e6036802b038a0adc7e48306816302c4055810d084e183408d80b1821a0fbc1f884c3088e024c16d8111084e018409c852d016208a4086809300fe0444030806d00560fd41f780c304de09cc7a0862d0dfe1bc49c580f903aa0d6411c835310cd03e6231802f202502c6036802b00c20434213811105b6130c1f783f1088e024c09c85d7005e007409086bd08c6114c815860d07ea03e40a5826f04e63d04680862d01621bc41a983551de60d620a5cc2b0ac62fba07cc60d013e401416480f90c4e317a09cc02f003a0484036802b08c6114c815860d0fb6045403e817902720be48028c068273118c017817900da0454015826f04e636f47a08d01204a05aa088d1ad0221046e0c081508223043408d90b70a8a152c036802b0e721cd48b6842700c2118c229902b0c1a0fd41f7801d07e600bc3ee91331c4241dc76482730221046e08685450a9601b4015873522da109c030846308a640ac30683f5003a0fcc01784c304ce1f749ab913304e608447108111824a04160d9802f003a0494015846302fa4ecc0b98105027240145f5410d87ea0fbc22d808f022e1cd4988862c80c30fbc1fa8e0900da00ac22d810d262217d436d8060821b0fbc1fa8e0900da00ac08b85390a7e1a043f0407580561c049be872f06522552015c02b0fa2023c03a810d09c2109c088410d83e6118c03684530b4e34b401587d1011e130c08d8d25029600ac3df81f30fa2023c03a83ef07e2130c293810d0e02111c03f8541084e1af427084850bb2440452c895d008a39e208dc1f300561f443df8075011e149c231845b0b9634ca015c07509c207cc0ba8427005604460c08ea30156302a015c07503e605d42a0806d07ea0fbc00e802f0056046c08f8f5907164e6c704402b80da114c23286891a7201b416b814b022201d40f981750a82023422984650d12118c2d381cd0fae0eec018801d0056009401783f1121a4dac08f91f306e608dc13c82d107c638dc79c821506220c740fe87a324a208944f18a7f1506272453c82b30d1e416c894427986ba09bc92882df150508de231806d08a6169c01781791c6e36f413792510579073629f8074829707cc03a806d02962a6c3e8853f02eb114c22d84c7022d052e03680750e56023c0a584c3216e15044e78969065a498c5438e2312561fc42a0896907de0fc4223852700fe2b8c532414b8e56023c0f9807500da118c22983f507e600bc1f887d70776149c2a08a6512d20cbc0978733125a052c2d384ff09fa0e347108a01143209e44e782d7072202ac1f181751d120c443d0879f0ca23ce454880bf043a27a41d48870829701b403a872b011e15044b4852714ca24a449587f1029628048f280f72429052e487806d0e56023c03a852714ca15044b4812f065e07cc3eb83bb152e109c53984e107de1c1c0a589931d4609e44e782d7046e02ac07b85051c8239e40e68c5f03da08c454387a1182e3fc4959427980da07cc395808f0fae) (ReplayFast.packedGroup 6 0x28207cc06d0056009403a80ad156a295450f8a091d460d8c60f408f80da00ac012802f003a3b2c3f0407d8b16366203ac025084e0a92012c06d08a60fd400e802507e201d43e7807d028a023c081853f0a5202b408b911f012e192408280f914b227147368a6c820b0074012809707e2273c8468a651c622a4207cc105021a01b4232846300ea1edc081871918be1d74047807d028a1f3c22983f5003a00941f8853f0a5202b408b911f012e1924088811b01f20e0c56c411b87e227445338e6d152504460818075020a0434270808f0f6e0184018801d023a085407c89d115164cf49db40f980c20fd41f880750f9e040c29f811708a6447c32484630f6e116c29485cb015a03e4018808f003a018410a86db2689043603a81030e32317c39d807d00da00ac3e787b722b625e44ca852901ee0c9c4c0812f0b662b9a082c07500da1f3c23184530302163c2d38d2c8207023c01580750f6e0184036873518be1cec082810d0206295c52689c114aa287c4bf8709064a0492081c02b00fa0414086802f028a0074090806d00ea1f3c08a8103022e1cd462f873b08c61edc22d85330b96114c2d0811b0e1604445108a6713020c9c092c36f15d5046e54f8993274a04046574111821a041403a802b0206045c1f783f10e6a317c39d844700fe14cc03e87cf0f6e044451893b511b104461938ae31036207418488d7132a0dbc6e2410d80da00ac03a87cf020a04541f783f10206045c223807f0a6601f45118a4914e629644c2870b09920dbc08084ef116a051a082c06d08ca118c03a87b70206045c1f783f10e6a317c3ae87cf08b614cc2e5844708a616840868105023629d45398a5915b626a2082c06d00560fd41f880750f6e1f3c03e846308a6168408183ef022e111c22d85330b96119439a8c5f0eba043408281110c9a085c87b808f1382287c523830113b60c9474f411b80da00ac1fa83f100ea1edc3e7807d08c6114c2d0810307de045c223845b0a66172c232873518be1d7408681050222192436b868b21ee058439d807f011e046c3cb8a31153e27444f5858b0562353a08dc943128e207c46e814909d21772088c9af15222a4c527820314d904360b781d501860e140d8410580da01d43e7846308a6168408681051a590436036846508c600ac03a87b70206045c1f783f10e6a317c3ae87cf08b614cc2e5844700fe023c53a8a23149229cc52c89c515b638ac4d48ad713bd0416015806d020a287c2c58a2e820b01d40368103022e1cd462f873b0a6601f43db8327020a162c2748a9f14ca4e940978ae6820b01f4193807500da040c08b873518be1cec3e784630f6e116c29985cb084e1af452b8a55148e04bc2d9851315ce363c209912c820701b403a87cf08c6114c2d0808f00fa05140308031003a009426186db015a025c93392031a5a04542c58a4d138202045ec926f24b64942047c3f11a3a023c0308103015a01d43e783f108a6045c1fa8e91020a1edc919911f05c208ac35e8411081a10ac5dd8d3b19ee032c62b8697239d04160308a4f07f229e2081c4c3216d023e03a87b70a5214fc05683f507e23a440478a931bb6299a047c0750a7e045c255871918be1cec29483f507e23a4401587cf011e28a45368a5f074e16cc49e879a811f01b403a87cf08c61edc22d85290b96119438c8c5f0eba114c29f8117263a02b417083f1011e058461c81031b161a5c4ee85b313bd040e20789dd0d2e34ea047c3f11b3e361434b842b081e2f5c4ee80cb200501f603a87cf0f6e118c1fa845b07e201f426186d5015a1924081854312ba25ac4b185290b96023c4ad410387ea0fc403e86d50c92130c05680750f9e1edc030846308b648cc16292030a6e172c07c83f9148e023c52740f987e2297453c808f881e16cc6c2407d80da01d43e787b708c6114c22d81170a9614cc29f896912ba25ac2e5895b205625642c585b31b2d01d6030806d00560fd41f783f307e2023c26190b7088e01fc04981030fb644c403e8105021a25644b3895512c2253c4b1832900ea43944948951108a1c9c87d8e2118be185c4a9873b01f1043604784c3216e0fbc1f8844700fe024c081802b00da1f6c898807d020a4dd40868a2d143e01d4293892b02362882086c08f098642dc08186bd005601b43ed913100564dd403e83ef07e2023c223807f00c201b4086923f0a4e26945268a53025a1c0c73d410d80564dd404783ef07e2111c03f809300fa041403687db021a044208dc7f115c50446015937507de0fc4047844700fe109c03089cd1506298c5478ae3103620844758845233a43ec2098cad1a49043603a8e4d12560d741b1836f0fe22b8c73a8a0b1302269c3ab8f3e820b023c030802b00da28bc52a89cf153625a45438527064a1c0c73e8a6480fb00ac03687db011e0fbc1f88447012601fc03084e10aa201f40828a2f139e2a6c4b48a871c460c94086892a820b023c1f783f1088e024c015806d0fb6138403e855100fe04149ba810d1256076451689cd13662a3c73a821d04fd043646e87f107e60fc40a78149025604b42748523135216b42ee4105811e0fbc1f88447012601b4270846308a640ac4ae858b1a59040e04783ef07e2130c2238093216e0184036802b07ea1ef4296810312ce25544b4896b12c2256c4a7832900ea0e9c49088eb1d62))) (q (q (ReplayFast.packedGroup 6 0x15843b285f9050a21e20a6c849192609bc83a8d01220a15641a3834b206633120a4cd1d219622ac241842d07d2338c6438ec10d8a224c32d87f520ea31244518cdb0ac205246724147a5020534345848307d246dc48b90a3115634b469c90750aba3b0483a8e191bba157c0a3414d87d2422448b88ab11523b044248dd31a5a34e469d892f24b249cc662814d04de34120a6cc4919b6067c81e90eb256a33920a4cef71989051e3b290ba827309bc67e41259a3a04e40928cf71612302a092ccf71a3a04e40928d2d08f2051c0a48035006e2ff494e8be88293199423c8d1d090610b46738c0b0c5228e47f091f91d9e3bd452d84e10d7a175c2ec880523e6149c3448d331bf23fbc7d44147827a00d4605413d890610b469d90451815049609c8d1d024a052467b866f028e199409e414999ee3474337813900c610b460581491a25051e031842d1a1e301c67991451fee2c240a3414b806a00ec6014149a28a3fdc0a3d0e70ffe3f7c893870f113208bc31d413d807210b404682310fee1fec8db8899115a1af473b8cbd0c7234cc3d184de827304e43328d1d026a34b467b807f007210b4255808d04621fdc3fd91b7113222b435e80df1cee32f4254863920e634ca09ccd1d026a00e467b812d17bd04d61398ce6824b34740928135026204b409c41318072345c0988cec827300e48d091b7115622a44568231111e22643fd8cfb0892188209ac0391a6233cc098c231264d04963378d1d1a5a049401d8d12824b344c092812d9a7604ae3618cf6824b120c21691a1236e3df488090a3115222b438784e90bf222643fd861b22063a64474812f065631ca090c1951ebd047e02e8489007246e412a84b5219208b411988ab11523b044248dd3016a04b41d787e503c2196c88286790cee1d0c384861111ca0fac00a84d120e904760da81cb1f4e331208dc55701d6155208bc4ab091a347208ac0c926da2efa088c01d01da015c019410f8e4e0ccc17e410d8f0a11f4750910b08ce15a2085cf9f1ef504160dd84930316403a081c09d0af63c7a07cc4d909b6400443a40eb8e46134a060ce11237e3aec2208daf0a564c92058c1a5013215c4056c01d01da014481981791c52076c5998135027a3fec76f811e8143195436088f88007043c001810a811f2ccc64081da811b10b46f2407d8b62447203ac46f087e4c72037cb510fc101b621b915c80c3125c2378433083e44bc20e404588724572018d2cb1a8500be42491d48057049c2a0811e804b19545798676803b423c012801d00560254152402b804a00ac05682f302e900ae00e802500da00ac232845b084e4c2c02287e126ee14fc29984ab00de01d401880610d6a162c0174061804a0184036802b145e2a5c5438a9102c627a2018c02500c200ac5268a51143e293c0b189da805f00bc036802b004a01143f0853f08c6114c8158d9a805f0074012806d005601143f08075084e4c2c9bb853f0a6601bc39a84ab0a96118c229902b00c201f4050858b011e023401882d3064e3b6c11f85e1042e298401788e1025e21c2050ca51149e1a3c4ed407d804a01b403e8a96811f01b40158025008a1f8429f846308a640ac23280610d12366203eca910d1e27a203ac2c7253501be1fa802b00da00943ee83f30fc21cd4710806114d629bc5118a7314da413c52c8a0d0e1219d42fc84c90e860d8c8164045803a130485b4031804a01840158a2b0cea289a017c3f507e60e9c1d08a991c42285200ec45308ca018403680250d1200ac1f783f100ea02b400e85f50a8e14b42a2844700fe4b940d780dd1a7202ac10d81f105510076036802b004a1f8439a87dd005e00743cf8c5e805f01b4015846308a6009403a80ad156a40ac23280610d12272c4e789c51392270433a807c803b0fd41f88649005601b401287dd07e61f8439a8e2100ea02b42a58061003a2a344b18a29152229e450982b706564d4a00ec02f00ea02b4012806d00561f842a5846308a62ad4815846500c21a2410e801d008a00c46cc80ab00de2b3c661406f804a0184036939c806301b4018404580da32c4018c0ab02290076017802b00da00943f0873500ea02b42318453156a40ac23280610d1200c400e8c5f0e76023c1ae91f3008a32dc6588bf100de045492d8ce6808b0114229846500c201b40128689186a30bc27480c0808b0114229846500c201b40128689200a3a8c7ea870f0bf213946cc918b001208fc4998ee2811f00ac03680250fba1f8439a845300ea02b455a802f18be1e841fa83f31c421ce42a5846500c21a2456c80b124ae32946b480eb020500be1fa802b00da00943ee83f30fc21cd47108075015a14cc2a5846308a62ad4815846500c21a24018801d005e0fc407b81210302317c39d87a10f3e192404781ed24b602ac07c8103014230d46178767145e273c0e78a91143208746e440a180ea010480280a10ffe1c3c036802b08c6114c0128075015a2ad4815846500c21a241f281051b4236746cc83790d71041638783f507e21924036802b08c6114c0128075015a2ad4815846500c21a24004860f020a07948138a60820b01b4012939500ea0024387802b07ca138c3b381cf152e2a4485d8d530ce21ae2081c3f100da00ac2318453004a01d40568ab52056119403086891ad2359c6b28d61183e35ac2ad8041154e) (ReplayFast.packedGroup 6 0x37f4424881110da215448190711bda3ff42b391d70d3e06e40339194822f022c08b81f30292051c09a8d150d8a01a4241847f1f6a24d49af8f95101a4d1c2eb85591d82068494285a6826b022c08b81f302924a0409a418d912633a20a4cd1304e6199467381350d7a07842b481c4826b08948d041178906023409a8117029242240b582871f6a24d4449880d102210a4760885b1a2e4a34957416ba11234f468a892f116646820a4c117029209cc0a141499f6a374c454880d111e21241438069160e3e8468b86530852011c8d0812507f9050e0a4842919b9045e0468483026a316c62784290286045c62c414398b6120c6278fd7115621248ea82731891022e67b808b04ea07cc68e848900d234b47da880d1d8234e4362935f1f2a160c70c408b99ee05ac0f1808b02864a0469681f31a7211ec449842710a23f6430687231a0a1d9c33e86a91162469427a801d203a34ca0a1c1d90286347494081f103b5051e67e81cf1ad1050e0468c51189a313c62c848308521b1425a88ab1d821fd2045d089011607cc0a18d2119fe067c68c414383e642240f2842710a234ec0c68d388117422404681470116050c6908cff033f067c68f4143811a022c0a1813503ee10a40f241f7a112345c0cf8d14811742240a18c51189a316c6278c591fae022c93941e382d6023425580df03c6347400e821b090240340468c570452109c7f088511fb234b46828d3319ce183427085030ab6176464b819305d2164c46788c91bf220ec6e988af03ee376415991a4845300740468481201a315c1148d2c84370074240900d043608dc68e423989d2164a11bc1f11a5a0074240900d045306bc112cfd11151086e0468c5118a6313c62a8429197a22ac4478fc5187609cc624804707f6085e270820382ae37820f1c1e31a3a07cc03481e5084e3f8469d81fd960e339a0f9c08d18ad078e0b581e31a3a07940f8c4291a2507967888d3a828f050c0a38d1883c7057c0468c5118b6313c13984b1189105ae0b58cf683b7120c8a08fb4839b19940e641d9811a34646878c531a5e073e214889282d7023468e8cc51a5a315c1438fb5101a20a44248d05069605aa0e6c6cf262d07162418429008e27dc7be83fd05663aaa0cfcaf324e50636306802482d74344007c00f04b505267888cea826b3134684813519f9051e6878c531a6204d649788b31fad04ce2ad85d90b29047e01b8bba822f0a2432a86c322ae3cb44558ec11092097c957408d806e030c5dd4085a46a07ea01bcd1d00c6120c2168037026a00e408b819f1a76023460590c523f23f7c76788070ffe200c35e822d04661fac6e988990ff6440c042812f023e315c0b5907b0f46063208fc2af015e0522046cd1d026a045c0cf8d3b0cde018c241842d07d2071462b811f0d7a02346898133028e34cc2f884fb0eb633140bac65b1c3504ce69d81ed090610b469681750266119c335866d096632f42eb8d331f5a1e8c7d484091fb218bc299871d0fad02360468df0838b031401b41af997a34ca0cfcd1d026a00dc255848d162a315a0b9c60d245d051e031856b1116179c7d481b50a1a02d474e9102822f34e40a38135007200dc68e8483085a045c60581730cca1b4c62b8ef51d9e1ffc6e988991fd641ec88184a5031b16d46994117828e00dc68e8117181634ec96686391cee3cbc44d41758d1610b46968133197a4c5c699417398ae2abc69d416f9fe2301a07dc039115622a4456888f0ff60ff41fd808703de03ea0b0c18502cd05365948d32828f051c69c41338072018c241842d07d222ac45488ad1ba622643fd8dd920f639dc8818087043e0ebc0998233102a21c441988f30c7e17f4227910f0ac2070a09ac0371a3a05840a6817302de11dc0b782af090610b41f48c0b026a00d4051865b23f23b3c7b587ff10d61af462b88990136440c28a85af1a6505be157848307d2302c6968035026a028c32d8f6b0ffe21ac5348c570ac234cc98c8cc4826b05bc09a417399ce47a401b4135885a04d4605416f8d7e34ea0b5c0631ba622648a18f331ced0586689814d006e05840b1cc0b258634e20b0c03704ce339a0a8c219181505360a68036829f119c783414d84ca339a0a3c26d006d023657d935b1a6500de67b808d250200da09ec56b216500de68e8bf31a3a04f401b8c0a827b10b409ac035213900de01b8d1d011a04d409e891711563b0469c8a811edd04f6673826f1a3a10b424189171152226488188ab10923b04851808d07d234e4682865b1c32377483a87090ec617e49244135826a344c255815b234222a46e9892f18ad04d6241842d07d204d468a90cb214622ac4548ec11092226432d8e191bba41d40f191030e821c242fc84ce826b10b4255815b1cd102360468cf682631b3c373408d811a347409a8231007200dc8db86bd0dcd023609a8d1d006e02343fd88ad0ff2223c41b82310072120c21691b709661af409e81310cca3f3430681f8827b175c1fe83fb0c1a13847a1413599ee347401b8135027a3dc4673413d885a052c09e8c0b1a26199484e8ff7024b1af42b44037806e01fc96e4037824a347401b814719ed05260f0865b09e2491a0a3c03904624a048db403799ee3474092848307d2051c00280371a721b1486590a311563b044248149029a1fd483a8e191bba41b4882855f0aba)) (q (ReplayFast.packedGroup 6 0x86e6fc821a844b47446a0421b8b321a22107c767089a3b92106cf6d172d082632d93a11c3107de2ad85d911ee46920f9c7f71d3107c63358e8883cb061455b41e380fe1bca0edcce713c231920ecc88d1f89073e2058014830b12940c241cd8aea04920c2c5750cda04920bfc1e12209053e5fa8efb17d505363328fca82930abc379411f8ad6129c092411d8f1636e208bc19901da38a40b54073894a37bc092401b8a06055c00d4015802a347201bc1b51115005600a8073006e047c08b811d08863f847b68c0b090634e4696814d0cb605244068dd920f60a0c0da814f1a661764534855b119204841318d04829f053c7774149900205247c38c96829b01cc08f811708863f8469c8015006e0474605889f1a7504760648c56822f00dc08f80c9002a01cc605811d18ae3db42418ce71a5a34e401f90c50ffe202403483e903c2196c3f18117114d047608f807308863db4027847920462d347bd84e10e4613d4039861f002a00dc08f811d0da619946058d2d192e1bf4730814d1a6611848284123830a331208ecc0b0192339c01f8c570146201c3f58ce71f1634ea08bc55901c60fa46e98dfd10d641ec1308561036a0d1c0bf8cc4806f00dc255801501b901f60c4857c806f33dc0e6807d022e01cc2418015006e12ac3628bbb1eda073c0918d2d192e426c8d387ff0bb23744699811d1e063c1c14185591885048e221806b0d8a055c2818e1f1dba083430681230302029440386a91bb9073e0398037022e01f40e68bbb08863db4035804f0cde026c2418d2d039e339c01f90c50f1e1ffc2eb85d91ba234cc64b811d0f464c642e7938302763dec301810a839f045c0398f6d1a5a110c33786010d8a01f424185031c3e3b741158e8f19ce00fc701878f0506176435d8d32839b00dc5dd8d3900e6110c7b6804f00fa12a404d811708f219947f08b4d1ef613d40e686bd1e021e7c82a41cd99ce431440088ab1a5a46940a6407d822e01f40e681cf1896227c67d41cf839a045c03e906b18ad073667b811700fa01cc01b8d3b1776110c62b8d39125e3f84406931b19cd007600e8f5a838b00745824141803a05020dcc01d1be9067e00e900c832f0074973418d803a3fa20c4c01d0e9905b600e90c682d700748184147803a40720a1c01d1bd104d600e86a2825b00741074125803a11b208ac01d041100ce00e803280fb33dc08a86c5022e00dc0398bbb07d23db4221807d19ce34ec32a8d2d024a3b9401e8d05192e055c281909f0ba62acc662407d89060fa401f90c50f1e201c3ff86a91a7601f469641258caa1b14241878f01463b9c55687fe822b045c0398037177604542218fe11a710456027809b1eda110c0968ce7218a20044558d391a5a469423c8b4d1a663dec27a84a70dd901ce0398117022a4d2c6894115806e00540398117022a049467681f10d8a0d7424183e9224a47e421288ab000a00f44248ec11c3242b483a906d220a16241428196822b04540f8848302864d2c0648cfd189e051c68b813502da1af40b5416d9002052473f80a482d701a4241880d113622ac83d8dd9082e105425985b5050618e46e08d10829342b45868cc4826b120c1f48134828f4d2c064889f189d050e24183e9024a33f467686c5026b449421288ab030206249488e7e824b19bc255815b23461b144608c4a822b120c5d88429269601045d686c523f103f61a3834b206a3312039c0370956045c07e8073022a3452039c0fd04d601ca07ecd39006e01cc08b8bbb03e203f43c88d130906468c8938ed122161af427085d7254d03f668980fd1a5a120c3f491271da2230436f8c570c1a13842ec804b02ae1e1c8958d331e0e4c6459581b52532331207ec12d00824272039cd1301fa005408b813500e504565de92e525a901ce69c92dd022a01cc33280410852427409287e880e701cc21486de80e719940208429213a45143f4912711821af4400860d09c222ac6968c57035e12a448a80730f46055c9268c7d24c904560208429090634ec8228cf681fb005401b811501fa050c6018bb119ba345467e8e7f17da32340648c11189e1ffc4008dd31132376414181f1090601a480782e7069a3b342d591510d7a345c2da86390cca4bfc6884115802a00dc07e81150286300c5d88cdd1a2a032401f8c4f00d2028c3ff8dd320f606d477d8cc51fa634440a38d170da6199425281f11fd5051e01b8bb10192313c0348b06828703f408b813588524bac08f411581fa005401b811518062ec466e8d1519fa343c0648195189e304440081f11156343c1a68cbd1a2e0734688411581fa045c01b8135022a2ef209ac42925d504562148483006e12ac5d78bb7032a3b4443e85d917322ee48f08114822f005460540fd802a09da046cdf924f9021632d8084801f0a1c0074015802a033c08f4015802a33da045d22b24261dd474485a2802b022c2bf808d0956037c08b826f04ea3db400a8d0b18a2337c68f86c51e09005609a81430d1600543fe8cdd0852063200ac06907d234546748429008e07841438fb5038a203440786190c2620dc424888f002a22747d083fb099a16ac8a88663217607d407e9026828704d40a187fd02d504d66278c4925b6316208bc08b011a12ac06f8f6d022e3472007c34b0aca06ec7fe880d10522124007816c80cf198414592830fd6) (ReplayFast.packedGroup 6 0xb480040398cca000c04c8481200215dc0af803f009201bc06c860d1e96036c3218fdd0e4a1c8c798806b015600c46ba848512de00e46328d43194e017404140db82be12841628647084e01ac0ed8d4280d72064965806b2691036603780030cca02642409001007e31e405ac0b50efe3f72035cc6100d6354a05ac4a10c86182c0f482c480df000c04c848120021994055806f0d0a00b63bf84a11fba2454321860b1e1e1ad401680bf02ed01be0018099090240040558665007e012463c860d1e96010c6b9860d008601bc7ee87250e46356c6a18f310462329c1748ac080df01dc8cc90110a4e14b4018824e808720649658cf6807f09b40014017886a11e42508665013a0afc7f18689080a100400b871f0842190c7ee402783163f8a001cd2519ce0124142800317a201240018b9501ea009c01f80d91e9a000c024826b00de010c024842717ae0b948f64027809202d401380da8087028c07487fe804f02d401f80d900060124369826b0432009c5eb826b1e9a028c3ff8131008503a65ce8ba922d62f32021cb9b174a45ac5e440278cca3d340cb856b01d20474013828323b6010c312861f04be1de4936404380862e9205ac0d9000611f402481b90ade15b405a8bcf20aa053205ac0d9009201bc001809b032e2f5c242803f08fa19948fc86bd06ee09da001cc0b002a036407a806f00063d34968826b016a109c77a88070ffe20ec3f58dd302e245346678ccb0a0e3d440fd8c8282e331946238c630a0e07841718c40816b4b443458485055e00e43378ef523f21ffc4018dd30ff61b2448580b51b0e448c8038999046608b43ac40b59d723192001c06f00064b4405a411d832e009c250866508fa424c35a87a90c86047412f40e9832e00a4013866508fa1a243c5877925ee097a05acef50ffe374c074848900ba02d40da824680074b441358d6702e2000c6ba41719e9a431440387eb007231c466b81e105c61be2037c4a10cca1b4c23e809b259a06e4321856d031a3d247ed871705ae17c403740d981b234b2021d2a51791000e23c8427007e0784810826b1dea32d46b3880710060ba4021883b102e07d430680810006100206cc17100920362074cc6501d231c20b8c17100922eea0b8c015181606f407a855b0bb212140b888d311aa20044578f8722b2325c8108d12837b03d48f08d32831711e415f857b1f7505c6369829d046e24fa07ac04901c103a64808435002e007c327406b885e0f9c01c805d0bb232f485588ab115a03ec0de81bf111e1fec8c783fd2246138c119822d03de03a2024cd2519ce0124061801520d205c46058049002a03d403580c90952026c8628807100a200441d8df9115610f41b48da50c8e145c28e8cc51a66062c696818d09fa17c411c81b503ae3aa41878c9704a20d2211cc06b01923c0c150829f20821cdc2ab418b8aca062c2ec8cbd0472429464b83f905ba0d2210bc427197907ae0648cf682e3005483481711a2606c67b68d2c82e3302c00a80f50afe33146898d330476158423c8a250bb2460207ac04905be12a4332801505fa41a400a806b0952344c6058d2d1a66156c2ec9351087a325c17091bc8093349462b82fb009203d404c866509023ddc1b480ab04a903ae21e8da4809312240d883f705f6199407a848101323ddc25080711a5a41a421e83691a6646f46d286470bb2143426c804905964b642be85c10312235434488af0d7a4692024c5d90ab2012413a8d0501d6469445588cb02e2064c1708c9682e308e410b859281d713642bd86fd19ce120404c86bd0efe1a24075872503d63cc40198c9702e20ba4274819315c9085e10b8c96836306c47b68d12836303d417d8d130cca120404c8f77009206c417884370c9d0bc6332848101323ddc02484a100e210dc6d2864725ae147415541b1a0ae3b1207acc5705f641a460582fb01ea3d346738d3303623314682928b05e10c062f8829685e345dc64d40f581ea315a025c04b058d0b8602582e081eb0bec83480f485c3412416340f581ea06c613580dc81eb339c17d80f51a5a12242508071087a46f46d290490a1a302c86287ff114a34cc2ec855b0b824d4464b804b058e4b6207ac2fb0942199407a82f105fa343c67e8195180503d617d84a1087a46f48248d1300e210f46d285170a3a128423c804f144a3ffc81b852b0a4a03d4992803301ba0b8421b84a10cca0bf40d8898d12f612bc4c142fd88f20afc76242fb850a0be600a8d7c83f718340fd42d18d9e19947bb84a105961a243b981d185a215f426c81d085e717642ad8f2923490bb6242848918d1000e270800285cf0db45c442e5803e065a171c34b22aa20aa16fc47d0ae206e216ec22b18790b6e01c808285b345146864083846246ac4c38083101d01ce0c28072846f12a40da80bf046e170a16ad2f51989020e3f38082859743bc16542d18afa182426e803285971bec2be86f50c650b1e04e80ed00650b1674286b4857f027482b8124857b4c8c6a042ab8c1200cc26e80f4855300ec44b83fc854b031c6054285839e349213fc80110921d1213cc7ff1ba64192130c4f50805097e76b86fc84b7199436786b0829b11f4367814c803300648a941cd8cd20732106cc31041a309212ac5f1242508fe3068bd4847b106c35a400385d2063c00142378f2a424a114d10f226d)))) (q (q (q (ReplayFast.packedGroup 6 0xf9c0bb8f8c801b00a4006801480530034699809302b6046c6c680931a66451400683e702b61ffc404865b0051024e00680251a6635bc6108d6d03920b62014c55b14d2024c453400d812e30bc04b800d02b600a469985d903e9025e00680291a661214020878f0bb2056c41e8c6e801b038401486c51a66009404b8c23234a22a4083800d17c1041e3628c23234a22a445288ab0bb21214424855b20ea004c8368283087a07ba04bc0291a6600940fd8d0e807308043be4029804a34cc6b8815b03a230b2012c029004a34940e78d88805300946998d2503ce00e40298a0f005206f48444029886e4b5c014847b144a3dec038807f00a6102c1fb81070c0e025c2ff816f06e9041e014847b144a1384083818105e634ba083c47b086e3dec512872304de08441058d69264a14f458c8b6b020e0dc43c98b8e8073079c21a8fd910a21c8c23d80990072037a0f3c1e71eda009461a802503ce2f6401a80a3100e20ec5078f5100b2183410681f919cd079e0128c35004a366469280e1004a34cc94080dd0bb212145b08ce903ce469c64c420da5962f62014c5d91b31009617d802900a6283c012416f8a4a14a45b58b83171a10c4833402582de00a46928d33090a009423d8ec50c1a4642012c47b1d8a183406186c50bb2314c0de80251a6105be692816f0029001e0038228840309342dd907082df037c01481c702de037a0f4c4a1005905be014847b03d100a66928201005201b60e78c28805309ec07082011a4a34cc03680dd009e283c242816f223622c4483843725e618e403f86c507ee00a4913820c80db03742ec84370d8a121497991a5116222a442d88a503de0a0c113843725e601b415c822b264a14ac2e980291c090806692801501c2013c5078d331a4a34b40fdc6c5090a17642ad91a50f1e22ac003907483eb4d7c5f241efa2ba49fc49f41e9813610d402c8405080618ac01c41e7886e4bcc0388e1f0052140c6d78edc801b156c32d8ebf001a108a0edceeb052d04860ca812083a3043c63641219bf6048208dcbe3184e01a46158ebf17c500e6251807722ba4bcc88685250a5617fc01c811a837b11ec51284f5086e4b5c762805301320da40de810a8393196c558410f892620f204bcfbd021e025a0e3c435037f21447ec92f30bfe3e720dec62300e21c8c6d28103025b01c4295813b025a4c920dcc3dd07b200fa041cf511c0e4bca014c0710886369428e8517005214042958f1d264a020c9264029888612843238a251dba115c0148083006106263628617004900e60c485250fae1d4c01c8124831b1b0432a828b092a2c4c7008ded049a24bc83891d70d3a08748ce806507660c320c5c61509c6196485d4179a0e205de4098ac282e300ec2178f7c829b000c69d414184fe240a09bc661045104c62178ed0823b19848ea884f0d3d044624a81e10cc20a4c7c7410796322dc41b28b6a81f345242ab40f596f60b9c5b440f1813a0492074c47d1e41036e36b883e81b3027408840b58bea4b22054c47d06ed025618a860481270bb46bd849318cd005e6b380171ac5000e14280031a3900e63aa86fd09b213542a94003807238740014019887a0c02001c6650006006423e8f770ade15b48d4814c80d73c5c0354091a5b2313a024c071087a191c7234029861e0c4422c843d005100660018271003100fe25081068063405483c831a8033000c13980190d0200fc00180190072199406e809b010600c43238029a08200a2018c43d007d00a6038804d012e369410081412499006600c80490072000c0f384a10cca1b3c04a80310efe1dcc76a80e1009a01c40488093042a46f46d286fd00521a1c07c40318d9e038403880930c8e369409b853100610256785891501b900c63ee87e10f4a0d0a00cc0190d0600c401c803f01ba01c404a8da5094246f4001824b0cca020c8884073827600ca00cc6cf003100c6001803f009a01c40184019807e01c4001804d009200e40d980dd00e6199400c80838942010c91e4073840e00c621e80968033000c344845508b212840f38019087a01c480f915d0276045200cc073126200b435b86b10de202fc018801901e236fa039c17b02fa071c926801880df072415040498d9e00fc03880390cca12840378043009101be001803f00e201bc121824b012a369428e831a80df0d2401f406b98fa0a8c35b404985420372021c3c707861ada01fc0e10073099c00140319fba05e200bc5d91a01000e692801519ce01245dd8003002e4b4c00180171a260534306826d0085005e673800304ea005c00a402d926247f41aa401780922eec016803114f6000c018803f002e1a047d54017800602642409001002e01dc029803909421d543328c7d0c120aac0a0843522b900fe8108030807312840e840318d9e000c00b8039015200c201cc0030132120425086650f46096c32180730efe31e438b936e806301dc04c848105a1005e3678017005b00fc02480de802f00fc001802d0c1a005c01c80310e4a1c8c798804300d500c60018077009200fc04c848120021284332802d04a6183400b803903023f742ff919920221ad435885270a6a14b428e85331bc20a7c17f83450f6a010c018824f1a1d00b6001803f002e00e433280990902400463c802d016901ae6ad8d730326329a016c665000631e40c080990902) (ReplayFast.packedGroup 6 0x31462b84ab0146000c69c80111a5a028c04b8265091200ec217925107fa436c44680151a66374c28c81a31b6d028e62b8011012e34b405184ab164a34e2051cd3b091200ec21783e70d7e29dc78491011156161476092ae812f00440a88c0b0146059c21784ab00060864961801500ee3f5414e803b07ee326469a90db030e0cd487f82d50532025c68341678956054400880031816073c9618d89095600440a88c0b014610bc0018219053a4b0c01d83f7127e06d40e58b4905aa40143ff8dd1198a0cd40b4826319b1028e96180a282a302140088c0b1a5a34ec217803b090e059c0a881af11560f9c44783fb0b0e3f920b3c01500ee464c2438cc50cc24bea0a8c42f090e0f9c87f8ea30ffe200445591590b023f9a042c011085e054202cc055058d004600880591a8500460b38059002101ce042807282cf016496e4011831a004402c8d508267059c09941bf88fe02640b681850bc619ac744875a82433d9c05b40a38956000c6cc402780a611ec21a80a3004e214202cc01500b200440908d1282cf06842bc847f093e14642f18e0d1c26417c82e413388fe026424f85190ad6091c04181251d6a0f1c0e081d306324afa090c053141e34b2081cc8702ce339202ccd1300b244f40088015020612ac0018435233234b423b84fb1ea23d842b8903f2055040e14e893f086a457428e8a7b03ae0c3c2548077084212ac0018d2d09f63d447ba8f6102ba3e0408140e188fa128c04d856b039a04943338e892115016602c8d128107178c8b74059802a44f404d8011094634b40708f75141e10d47a884fb010601649798f81127e381418892b7020717c42ab40e1941e10d47a884fb08ba18949944083886a020a06cd2d913310046008812101b200446a140d9802212ac06c809b00ee128c0998003086a457428e851701c24b7423d805310a23f640df86230c564434292810304820726102803281c310d425592d701c104ce2558133094601dc04d843501c2014c96b8072826729ec255813302e71b8c0c44133a5ba014c23d84a3086a028c042885081b3004477e407b8956015e35e8188806b1d940e4401180222eea013c6230c56040a003d1a51156200400340178cc22af2009cdd30526476481e401180f604cc0628d1300f604cc00a8011002e10d48ae850d25e629ec20581ef036a004c7f88c09232e008e74d8172802f09ac69c4011890e15fc25580270caa1afc21a8a7b25e607bc0118c8b0022465c7f88017006a467a008c8ab115220040084023886a457428e92f314f61a2c02b8503080e008c0eb83151c09008e21a84a300ee1a2c01180d883df18e435f893f0506477c48388b103cf46946994011836a15fc77f8011251e33140fb9222804f1a2c0f381ef1a7210d48ae851d25e629ec251809b0afe009c0eb83150c964afc37d8fe2804f10d47f084a308f2457428b92f300ee026c04284010a0244342958faf05fe009c3228f5705a60b5c1a2408588f2189404241ef858224fa0f3c43522ba14749798a7b0d16015c28184070bfe079c79b81d7062a192a0f3c43525e61a2c02b8503080e17fc87a893e8267315c89e826500ba07f2051c43504c1004e35f8655090e00d40518ee7100e1ffc40087650ec21aa448387eb115612dc8d2820900260fb41f5825d1f6221fc437828f128623c482686410d3502167f982be80f734ec689807b0266005404280c51815021653d8d33006a0a740c390c51f0e02146734133826612ac001915e82670a740998ef5030e29ec25580031b39061e2ec84850ffe200445288ab042e07ba099c1cf026505ce24285d90b8104ce25581f480f7344c03d913c810b10d464b82630a06196c0518d050ba6201c3b3817280f7021462b807b0266005203dc015030e039457f81e71a6e10d448088511f2e01ec70241e781ca061c57f80151a6610d47ec885108f602647cb81852605021604281e683eb000c6c441e79a7607462558193800634e20a3cc77000631d2042c0851989045e2bb8116810b07441328015010a04ce23d8fff192d021600a8193010a1d9c32d8132810b11ec3b3843510a23f64306850109ea02140a38cea826710d4428860d0cf623ec6fc81331a6507461348d0483931d8490083ed07d61bba04bc06f012d04e609c891a837b41f47df40a5832a029440388050d5237e40ca92792582083a0d1c1b5214d05de24281a28237028c40381770ffd01ce20f802300e5011e023811a8347122446840c385161254330827f123a2034061418d839e014c5078d4681d701c40754189801a33da003c65b000e028a090c1cf1a8d00962ad85d902410036012800d1a2505de42d89071ba606320b7c1a30ae205ba05cd24d0091003669c86f3001a056c62b400d9a66003469282c907ce05dc00a826f0be211fc36284851a0a02ac0458d3b0172019c3af8f4f198905de00a847f19ce062469d80ab011505be77d81399c523d4c84f411b8c2e497483f408b8be20da40454107914223d40059254801b003469c40c3800237b2006c025020e35cc0838d25004a003469980c30d8a46944558ec102721b143fa40c39a6634940838025001a1b1406182530c622f3c965833516a5030e2ad86c5090a4e14061863118ba29f484141079a5a3494699855b07ce121436292752349025e80d909e812742c44668fc48053)) (q (ReplayFast.packedGroup 6 0x222c09f81d30086006c2358457012d046e1a3817f0025045e2528116822315c404e84f9260d03ee07d8bb081c33234601803d01c100e64638038821b13845d0400599f2000624a8293255200140008120802f005c6734039892a00e2085c19b027102b60cc80ac802f125400b41079096000a081d22d00050296052819e82031b4400140ad813a02b2075c0c319dd03a622a84c681c3345408d8cec81b72abc67340c9836a3bec96c40c5a5b2009a05ccaaf177502962398002812b2d6c59e82b716ad02465d88d1516163372003c0072415022e0038d62810b001c694407b800e2e4a039c00717ed01b60038d2680cf001c6154065800e3432026c007192101260038d22804f001c6c74025800e3492011c007176900560038ce08027001c609400d800e30b2004ccf1000f12ac00480031a76001c009800d00da0052006c00d03d6001a009c00d2432001e62b80090956053400980070033030c67b4007800e099c0044013815e038425580dd001209cc003cce7000e122400484ab0006005c69d4007800e003460580cf02560062003c0c901c2302c0038013004600641f381371a59008e003801307ce12242558009000633d46958ce51a6e0a2c08e927720322c1c2b0855f0766019441a81c2800f001c01183e70912339c00c810319ed008e00383e7001209d424484ab000633d46728d371ace019c0888cc50ab2008a003c009015e12ac00180071a2e33746889019012215c4011c1a101d1004e25584890012000c0038d171a1e34448d2801311510066255814d001334e4006802709564b9462b8023091220f401180af013e12ac06e8023002a00640138009084e0034038809f015e12ac80b8249009a055444f8d3b09423694323804906d2108486a85310dae0f6c76187de803333dc00a8023004e0024213925119ce43143ff8dcb001a122469d80eb0c8e41a428e8d330dae0f6c00c8d2d004a156c4938034803303ac28b8369238e0062037ccc50aca05e2008c47f0ae20042011c0c9004e302c69984ab001a01cc9728cf718ae008c9c28d2c8047003425592e500e6315c67b80151a6601bc23f826f1a0a003c66281a100460622037c07300f612ac00692e519ce33dc7828c56809f003c6624027800e344a011c08b0dc5006e14d809501b500460d085a6800f004425580031a7212ac00680850022000c0278015086e01c46d2850d004e0404064807b000e0314052801b004606d428e923d0171006e04d8071086e36940278d670a3a02e4150806f036a33142b08ea71232038c64a803305ea006a003c4ab0022000c04280c900f604040628007218a200445581e6800f001c672402380464692080c00d2432009a064c00d20d20052013c00d010a00540648071086e00446d292e10132009c4288fd925ae04b2064c011001a12847748643086e12ac0428003009e042c23d80dc810b00440e880c904c6038400684ab0022000c00a8ce7218a201c3f5865b086e01c46d284a1009e1b5c04281008193038400a80c501923412080c6011da6339a064c00d004a4a22062c1b1001902163d2851d048a0122008c00d1eda004400a4073819e0032008cd2d001a013c08080731a760324095800d02020324255843708f23dec08380c5010a04343408685054e04c4008825916bd004614580108263312c3728f64821b04040068fed018a13841798d32820f003421b84791ef63fb4038853d0a4a4cac77640c99a76038400680c9018a05dc0808fc718ae005c6734101810a34e2070c00d019e302a042c0c501c234b40428d3a806b431440387eb0d521ffc32d81e11576441483e867b052200d2042c085018a041c08085d9113e3152083c00d018a021406781771fe2465c4548c0900262f72080c00d00e210dc934860d02020b4c776410180e210dc7cc40858cde003406480c5010a003406484ab0cde0622070c66f095602140c440c5a0d2003201ccdd30071028e14381071bb90036006801480db050406240118512051a006c0e10202028c029813100ee026c0368011021a04cc0068435004e4b5c428915d02760722006c2af09561b8c0064133826204040e380a28263040425580030146014c039c43522ba145c810847900ee128c04d80730809043653d810081c301b40708010820301b468940c5890e1b0c08092ee80db2eec06284ab029201b2081c28924ee04742dd90188203109c97892f2818b03145dd40a39df2028a07dc5fb173103861578efc818b0314255814c818b01b401d842f0cde0f9c24386c322ae05c488088ab1162241c42491d50e1e198406284cb089d0316144865f089e1a7c34e87470bf23eda04bc5e7027a222c36b87a30a42147c0e988ed012d028e0368bba812f0ee43ee408589561b8a036ccf7010a031404280970022028c0368c0b0956000c36e80e1090e121469b40e1885e04342eb813080db10bc48480e100d9028e0b18010810b315c042826d0146021404b801104d2099469c8103192e017423f803b085e0f9c0808ce70ae2068407d8617229e175c2d3875f0cb64982081c489007610bc1fb80b1026636dc406888f066a0ff2080c489007610bc6628133101636dc406888f07f62134080810282674b644338d35157e3392051c097010a11fc04c80a3037e00542f1856b1ee61ab471f8082814704cc00a4097812e) (ReplayFast.packedGroup 6 0x16e02d802480f311d479e819901da15dc0a1811702fa3c741c085051e61013e60580d30049010e2f4843902b2444c095845500f2074c746402d8aee17a479e84a50872146484a8f970b9649143218f2a8043002c05780210076013c00181010936302c088805104ea00b402184ff034a17bc8c382730b4a047421380e3010604cc67a4083998a01fc24992d916023e9407e82bc808709cc332800308e6126c04c812504ea014408082cb18f2010c07784f701560472036c2c1020d013e0108c0b009e34e46998cc500ba0f9c0ba404f801602bc058802501a634cc69c81631a59011e0b7811b2069008600580af0042000c02380d304ea0344027802d84ea0144139802c809f2ee45d6804f175d011e0108b95004f000c24d93128043053404180af001a008406f806d008e03141f38009004e3314249856500af196c1438f791f1e203405d404780da002c10184e102ae0f9c00480270092015c249855b008e022c3b390bc808f427c02380148107002c012809707ce020c06980d1177a2ee45d681271989020e05780250936020c36a810d01ad020e08c80248043033c011400b8016344a00dc0d11761002e0058083011a006c00184730936040433285e902b2008404e930f195502763ff8ef48043000c2f484730202056465586650006040401d84731572109c2f4849b0042043c094888d028a2fc404c81250b8e0fec1fe84e10c1a15443d786888037002c0468083003602940c190ff0cca000c24d81010ffe4c3c23985e9157205642138fd50152346200dc00b011a020c00185e908e604040ac807f09361994057801b01ae3b1c0a081250ab234740808003093604f4696401b800617a4239810102b2029424d80d30036301c6628c050ac204f200dc101014a02bc00d408d992e020c09a800b0262027c03f80af01ae04040018473020605642eb809d0306331487f8dcf100a0234695409d8cca000c24d8473013a04942ac80f11a59040e09d8d1b0206346209dc0af159504c60018473093604043328131052a04ec6c28dcf19a504d6041800b181604441f38cf704e6339c699805d09260b6a088c0d30005043e001849b020219940b340838106325a086c445230d040e2ad80f189d23f5488a85d7084e040a054c09f1cba109c0548ea303560432041c00b000611cc08080830bd22ae40ac84451766000c2398101157211142138021111a3f145db80030cca05044828b908107002c001847309360404332808301e2043c09a81030bae052469640f18106002c09d800301e2109c2228fd5176d03c609d800308e6126c08086650206175c07880d5022205262748f0d1f0e0644306821b10090446205811081e32edc9a8855901e22e9a09dc00308e6126c0808665230e04c421381831fd64c7a09ac44508722eca08cc0d51721043e14a9187088a2eca041c00b029a000a02dc0d117750086252813500b6119c087400b9a26002c69c401f894a10ac09d400b992e020c005801f0292027c03f80af02aa15fc7868fd524a2109c2158d1d01ae444c03c80210a3217a425286d91572115422b812b1d1a00fc2e58eb504c61ea40d981e90231055604f807f015e035c05781511a59020e005801f013e02bc71d401f829200942f4800b00fe02bc04181550872007c23a81b72241007e21c911300f2007c7cb86430a3217a40ac81850d4a1a842e78e0d0ae63ad437e815d0a9e1c642aa4155894a05a468e4083810617a42528d1d1a5a302c23881410132034c0aa81850cd633dc744893503524902041c0831a5905a62158fc5111a22644e3850d091e01741f3865b222d052664b81491a65059e98781f2829305240b386731a59059e01281490016302c69680d302c7017475f8cf6827b10ac09e81d88293002c0a4802500fe027c05780d702a3126c36c8219084e461a0a4c025001605440b18d33092611c424d805d0bde052466285651f29058e157807f015e035a0aac149198905460a8802519ee034c36c8295180905460a881b719ed0546005800d001210ac1328015157e09a4045414982621d6c33681f08017002c5dd41358bd2126c8c4842700b5043e2138fea80170094087800b01aa01f202dc5e909362ae422a845700b5043e17b802481671ce42ab405b80d2123c6e9889920f637640da82830479002e0a4815102aa002c5e78bd9087245143ff8dd3021e17a4889805b0daa02ca087c10f1789020e21c9113003e11c414a80830ad604d2005c1510292002c6bb8ced20d2023a005c15502a20524005415582a2052404f92de82a300940a6c2f71775052601280d51775051e0f0906e8283026423f816c824f196c1438126827b123c1f4886b0ca63faa059c0b3266904ee8c48467261d04e6238816c821f043c5eb413783c207e4681906e822333cc8428d18801734e467b807d228a20f421d88070ffe124c3f58dd31a6641bc0058110826727846724131813a15c4092408f821e344203ecd391a3a41ac67b404380fa0492016c665000611cc04e849b024a15ec052810101da066401692210086023a096c6d50bda0792095c7ab08ae115422c849b038a12f40219382824f124c2b28c7f1c35048642b82b8823b049c9569208822321ec059c4570daa17b43d189110166077204bc471093615c40ce80ed206a38a40b583510be6044200dc4a5027a))) (q (q (ReplayFast.packedGroup 6 0x3244cc8b0f033a3bec013880d02a604fc02a8849111e4bb40098047118644244264009802203dc01280d3007a004401280090192001c4cc881300c21564069801f00a2355a004c07d0049001e00d8007002a008c06780088037001c00a8011092600bc00f84752612034c00d81a50a1217bc27f80d1178e2e8c5e0865507ce386c85f8bc30d7a0a5200dc00701a600540158d50800f00ac0008c2f000e00540008b9100221424000930901ee16b4017801f015e075406a814f182a306c2b283e71586204c1498ffc802b00440158001055e0054984801b00ce3db403d401b8a064c240578f9b01bd005600b801b002200ac03280150192012200ac02f07ce004400f802b0092021400a8c1900dd006e00d801f0056010c6cd8039005e0f9c00892d9092601842ac8056808700bc1f384750022124c32a86c1009606942f784ff217d00e6008802b0a1203445db401180ea0014012804b0be6005c021802f0d8200443af80388087005c01280d1198a01a40478bad0926325c00b80250096159404781bb135600bc33780430caa2ec402683e704de022c5d740438086023e64b85650376005c012804b135601a4017866f13320584409800500a233b467e826f01210146028802e811b49c444883fa802b09bc1348015208e0022045ccc5024620b201cc02f24e200e447a40838aca00a203ec02b01a6354203cc02b003e34c2030c1a51081014e0158001185d012e0158d2c806b3a2401a402b803e009400b8475000a1254017806900fa00ac0258053080a100c030860d0a4a056435e80a319ed012e015807d00d200bc002804b177633dc68980a1005218e42ad8f971a6500ae025807900562eec68e842b1a2500ae00b8053004a11d403e84050c1a01a40178005092a00aa03cc07d00d200bc00284950096009400b847500f2014c202860d005700ac67b407d80d200bc002804b004a109c21f80799a26005c03c8bbb19ee3e344068ec104de4be4682407999ee392c673402f805e01d667b8069804a034c00b402f805e005c1398d38805f339c00280691f1a00bc406406980962eea026c495012242040148baa8097005c068802480571b040514019a0a63e3200bc0011815002e21583fc800f0004006400380ba0a2c31b40018016007c00c8085002e001c0018249003200041a4804c800f01d4034802b0096125400c8001009a33140ab8293213e022c0038fc1016d00ae0018249003200ac1a480790ac20be431090c080f30064024804b80323db42fd806480570064000804c80330354001c01900560fdc0018d3a8057027c05780dd000200f401593090186012a01ecc89261233b2015c001192d002e0058005092a0a4c48f400b8046002c1fb8005015e03ea005cbcf00024c245cf4005803e34ea000c01f000201e469d4001804a00040028d3b1a262be406080b919cd00162fd8d3a8003007c69d8001015e34740028d13159601f2002c025000a34b4000932101b5001600091b51f0d0006002801f177e002c0008bbc801700145d9800b007a03dc13591471baa007c8328bbe8017007c5df809f015e2eb4167892f1762203400588011f0e2eda002c025000a3aec0018d3b004a001475d802b00fb33dc68e82cf1a2501e60008d38806b11c42d0400580ea007c015807900fa183400f807901060094002808d059e33cc2f7803504f243fa046c025007a03dc04f8d0f19da17bc497880d1002029c65d818f23a233f2041cf0d1f0e345c7e78cec800b01e407b809f0106038416780048107007c03eccfb210a345a03ccf6d003e34b40c88f870ffe374c8328fc319f501d600f8d21004a0354075406d8cae1964861405187ce2b0a025c01f1af1010e00f8bda806b060c0c78224805b1b0415d90871ed100863608ee2803f000c03a802480173db406b40039a26002c001806d015e007c04f802d00420142016c43922421b6401680428043012c057801f013e035c036801f0082012c05781510042331401a805d1a5a0414699403580820f9c5db828d17722e9c24981bc804302bc00f806d02a21b6400184a100820f9c0058d2d1a66124c2ad80211a0a06540de40219a66156c249815f015e0d740109251006a339a038c7391e8901b600f80af2576012e036804b0006019405a8d1480db000c00f804b20d2019406a808f19d901ae0dc81da8097000c025819300a302d469c404b8006002c00f805100d601b402591450ffe41a46968cc5124e34ca025d145100e1fac038804b03be41ba036c05119ed01ae057809f01ba10f495040518006002c1698348809f1b540124027926e054c58740039a26007c013809f015e035c027801f0006126c9888427169d009e013804f803e01f400f802b1a2602bc10c82ad1a3900ae06a8024803f007c689402181da01540cd82f5213e44e4085802b0a7a03a200fc00b015e0084252804f0cca000c08080a508e617a402184c7084e11140358ec701ae065c028827504e601b402e803b19ee4b2c89187f90fee20a4447801f1b020aa41fd860d09c231e4055811d01c6334c8688cfe80db000c23984a5020217a42638445177501ae02780210f4601b2027c021009e302c02d806b19ee34e4965803b24a204dc673406b8132020c23a80af001601e4752826f094a1b543d1806b0259020e0f1805a80d7328c783846700d5) (ReplayFast.packedGroup 6 0x740168021003e00dc25e847108e611540028b8316f62d1c59d8325046200e45c4803d15fa011c00690d6808f0d74021400d910a218c574800d16d100f62c78d2c80732cec01186b315fa05ec7358b6e80471acc1cd90fc803b00b400e822100d60064002802d08e612fc23884bb097a007401b802304561f7c0108c0b0036344c357885d00b63472014c0190cea00a43f48d1280470a0c1158b8316f62cec1d280231712052c01082b910ae20044478ef5180649ec603402382960084141822b05721acc666885916de2da43fd835f063e021c97183d0803b12ec23884bf08e6115c0168005003200745bd8023002a07b46668b69063e1d7c5ad83a30456052c01c8b87007a011c77a88030ff6021c8b2892120cd011e6068c03180e303c7898c091c86024c720403d829600f46068c03180e02342748e40807b008477a880710061aa43fd88532232021c0448d2f1a2a017c7e290d3224d00e65ad822b00da1ebc023805b170a2e2c34b8d21181e217468b402396f62d6c1d18023170e01b45c2821f002a2e245bd81ed040e2da407a831f15d2217c71688691106371a011cb8916f600e40f68207249e2da200ec4bd097612fc239802d000a006400e8023007a1f82028c58b224d00f600e84bb00320014016847300462df45ab803d16f2088c6668b6700860d741cd8e430fde2bd40f680ff00ce2a9201ec68f043e33345b39067124223ac166863f16ee17dc105921e80472d5c0368b790d1e008c5bf87af170200f4166929316ed00f6478894521da1d24021838716d9008e0368b79002a07b4103820b16ce2ddc38886751c29007625f847308ae007401080470035007603b84bb005a01b45ae8329044612f423884bf08e600143f087df199a2d54383801d1d1e2d6485c89231c5a008c56a839b1b4e06cc0f682ee80470dac721886103da019c550401d805a01b411184bd097611c400c801d00aa014409f85c9078e075c01c803d03fe008c19f805901e603e203bc2b50041007e04a8077003e2dea03bc2b3056a2d0a036c22300d70d0401ec07f007900e603f80388023379c00840138d82004a026c04d00d5002623e8008806b1954036400f862a003a018c035006101d60038c0a80e700bc988406f805e4242023c0470d6900ce089803280032aac0004069a47a0002022c0450001003600682c280cf00341404065a65e0002030d0a10001017698c800080b74bcc0004057a2fe000202ad15d0001014e000800d02b5014649f8000809b4664000404b922a0002024c0bd0001011e25480008047008c08a4043801a09f201ec00d04ad00e600682528067008c0194037817e000201ac4a3000100be24e8000803b01dc00040198002031c00e8bbb181600d435e802f1a723bd440386a9003218346ee4035800210fc237849d22f500be000849d087e4c42010c00d19ed006e69d86c11a71003e1db83bb001e3c5a00cc001087e1274988800d087e3114542827a802b09ec006c00d0049003e335800e801b03340004003800216b42bf8003019a0032001c001004611c40018667094e07342b5801a801b000423885e5001a00640658bbb000a008400a84e1205e2e843c481aa804313fc010401580024c540178001262a302c000803b198a3bd44019127102e109c215932f1a42323c66086bd01ca00540408108805f2ffc6778c89030610ac7514021800211c40018653205e069c5d0875f1a1230046b48d4103020104010402d8002032c5dd402ba62a000200cc35d003100a60028c0a8033001413e400d800234b46998019054a008c000819706e6003200cc025004633140cb8019228a201c3ff87eb1ba234e4682803702c9007606580008033008c000856b0bca04e43358471003a13cc1cd8018804f21747bf8e988047026c000401f85622d1a009c6550025006e3c280198bde00d200ac2890029005e11a80e724d5005613f812080274ac47734011807610ac8f384191eba0fec1fe821d09cd003e326845e80134514750880308ce214c11f8688800f0094002c0c70001000e04d811e8003315c0158d2d002e000401289ab1a25000603a8005051600bc3608655092a001c2b585e30002009424c805b1f1a02840018af700322034408880f0f2a3b0442d8907113a172c33c850d005a271c4a188ef2339001e6998001801e01e400780110002001c004805d0b5a00bc01580af0caa004c1f380291c3615640568cd48027003c0088013261200ac687400f80220004009800700120abc07b85ad005e007c01580af034a13fc28485ef00c2032406c81d50b4a1564406875f1d82003c360828b16160284014867d0bf20a9c59b84ed0e1e2a2445b400f8022004c00380090a1203644068849261200bc00f800f002a051c69f40158002004400980610ab203240048493002a00ba007c0010022004c03085590a1203249848009092600bc137800f002b0f9c02b400f8012007c668800f1ab900060038009055e01fc017866f002a4c040038009005e0054008801f0002014c2848c3701062fea00ac011002a004e004802f055e16b400f866f02e500260008009001a00440048013002b00049848c028027002400f8001186e00bc1f3800700ba195470d800900560004617801300120044000850917f5004e0048007002216b4017802b000202bc033807309fe)) (q (ReplayFast.packedGroup 5 0x400a8c0b1dea007c69987ff100a0f9c2ad8df9242e34ec004804f004e00146828457001e06543b3800d1bfe01c42cb4011800e302c69c8019084e008400f8001228a1ffc40188990ff6214c5ea918d0e1e138c00980631bce21740088e99045e04bc01185111b86238c32f8a68804734e400c8427003e008400091451006214c3fd80131d32018c3ff8899002204bc42e82351faa2312009cd3900463472004c0090049001600280248007000c012400f8026003a013d31d0049008e05a8024803700ac012401980e6009200bc439004900562fa8024802700bc012400d809600fa004c0450a2e17d436a804c800b341469c8005181600040ca8ef50d16000c4028df90ece34cc8588a4b192e138400484270856019468e84570c8e012c80d80b30061002600280031a66302c77a88051bf21ffc7fb80091a3a00340ac4009913221742458ac914d206543b3818b14950006696800100320092000cd13000e00240298021181611c42bf8001263a109c00a8d388003002469c800900a600740108c0b228a201c48380031a6634ec00d8013092210ac68e92f10001004e0098016803f009400c8d128013009436d8008803b00b40124009801217bc01240098f0a009400c800500de344c60584270011005e04f8d33000600b2009c471228a1ffc2f78012802b00b404f8003228a200c3fd87ff1132449c3f4870f07ce34b469984710be6004c69d92a10872347403192970916105420b822f099200d494a90ba802701041f380130922410a001c5e91816000c00a80610a1a45143ff8899005634748f3805d1a750056215802b1a39000e00a8473000645144018853007600ac68e8d390856002c92880170dbd00560018cc5228a1ffc00e84c31a5a158400a802b0daa347469d91cd1a71005602b8d1d0856005436f401d80ca109c010800308721b7c00b92cb10ba347200bc0151fee183489384e1228a200c3fd8d1d004e0bd4021401581ee00848938cc5228a200c42987fb0ffe22646e885ad0cde08ec6968d1d0ac2018c74c8f5d002e0042007c00f077201a2006c4bd097611c425f8455000a0074010801f006e0034014801500662ce401186b315ea2db40bd8e6a80670adc59a80230d662b140bd8e6b168100a65a282b716e9005623984bb001a00b401084bf097a007400f8049006e11c422a8005003200a411a82b704622dfc3ee801515ea163c6878d2f180e19d47fb4015967248145b690fd0e860eac1ae839516ce1c34175885f0fe621cc49d92010a5e37140af8b7716e600540d68205042600ca014c4bb08e211cc0028019169600a46978c0d00a23452006c4bb097e) (q (ReplayFast.packedGroup 1 0x477a87ff1006214c002885d00163e4c11784e31a6610ac44c80110002122c534918b230500160028d1c8007001c0014005802219bc003801b002e) (ReplayFast.packedGroup 0 0x1d003e000c03a803b0042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30426 : (runProg 6 (evenMask 217) (s30426,get4 s30426 0) p30426).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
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
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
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
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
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
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h38 h52 h72 h80 h85 h86 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6333 u16 16) u52 52) u80 80) u116 116)
  have u89 := (R (R (R (R Z6334 u16 16) u52 52) u80 80) u116 116)
  have u59 := (R (R (R (R Z6335 u16 16) u52 52) u80 80) u116 116)
  have u123 := (R (R (R (R Z6336 u16 16) u52 52) u80 80) u116 116)
  have u21 := (R (R (R (R (R Z7419 u16 16) u52 52) u80 80) u85 85) u116 116)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s30426 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z913,Z4464,Z913,Z913⟩,⟨Z1759,(R (R Z6935 u16 16) u80 80),Z1759,Z1759⟩,(R u121 Z2519 121)⟩,⟨⟨Z161,Z3614,Z161,Z161⟩,⟨(R u86 Z1147 86),Z4682,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u101 Z1941 101),Z7182,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u86 Z2792 86)⟩,⟨⟨Z472,Z3818,Z472,Z472⟩,⟨(R u27 Z1363 27),Z5155,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2157 108),(R (R Z7438 u16 16) u80 80),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z2947 57)⟩,⟨⟨Z671,Z4160,Z671,Z671⟩,⟨(R u86 Z1531 86),Z5716,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2330,(R (R Z7783 u52 52) u116 116),Z2330,Z2330⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3436,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z967 91),Z4524,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1814,Z6993,Z1814,Z1814⟩,Z2574⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3661,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1194,Z4969,Z1194,Z1194⟩,⟨(R u101 Z1996 101),Z7239,(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2833⟩,⟨⟨Z507,Z3858,Z507,Z507⟩,⟨(R u27 Z1397 27),Z5179,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2214,(R (R Z7459 u16 16) u80 80),Z2214,Z2214⟩,(R u121 Z2979 121)⟩,⟨⟨Z706,Z4212,Z706,Z706⟩,⟨(R u27 Z1554 27),(R (R Z6764 u16 16) u80 80),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2376,(R (R Z7849 u52 52) u116 116),Z2376,Z2376⟩,(R u128 Z3240 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3509,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1016,Z4580,Z1016,Z1016⟩,⟨Z1857,(R (R Z7049 u52 52) u116 116),Z1857,Z1857⟩,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z352,Z3721,Z352,Z352⟩,⟨(R u86 (R u72 Z1230 72) 86),Z5075,(R u86 (R u72 Z1230 72) 86),(R u86 (R u72 Z1230 72) 86)⟩,⟨(R u72 Z2055 72),(R (R Z7298 u16 16) u80 80),(R u72 Z2055 72),(R u72 Z2055 72)⟩,Z2863⟩,⟨⟨(R u91 Z558 91),Z3882,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1429 91),Z5353,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2264 108),(R (R Z7639 u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u57 Z3111 57)⟩,⟨⟨(R Z745 u16 16),Z4280,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u91 Z1592 91),Z6819,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2404,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3564,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4636,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u101 Z1897 101),(R (R Z7114 u52 52) u116 116),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z3764,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨(R u72 Z1246 72),Z5113,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2117,(R (R Z7403 u16 16) u80 80),Z2117,Z2117⟩,(R u128 Z2905 128)⟩,⟨⟨Z621,Z4100,Z621,Z621⟩,⟨Z1503,Z5582,Z1503,Z1503⟩,⟨(R u37 Z2285 37),(R (R Z7701 u52 52) u116 116),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3166⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4398,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u128 Z1650 128),Z6891,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),(R u128 Z3316 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3380,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z921 86),Z4480,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1763,(R (R Z6941 u16 16) u80 80),Z1763,Z1763⟩,(R u121 Z2532 121)⟩,⟨⟨(R Z166 u8 8),Z3619,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u21 Z1152 21),Z4690,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1962 37),(R (R Z7190 u16 16) u80 80),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2800⟩,⟨⟨Z481,Z3825,Z481,Z481⟩,⟨(R u27 Z1372 27),Z5161,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2162,(R (R Z7442 u16 16) u80 80),Z2162,Z2162⟩,(R u57 Z2951 57)⟩,⟨⟨Z679,Z4168,Z679,Z679⟩,⟨Z1536,Z5784,Z1536,Z1536⟩,⟨Z2339,(R (R Z7791 u52 52) u116 116),Z2339,Z2339⟩,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3443,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z985,Z4536,Z985,Z985⟩,⟨Z1819,(R (R Z7005 u52 52) u116 116),Z1819,Z1819⟩,Z2586⟩,⟨⟨(R u86 (R u72 Z285 72) 86),Z3689,(R u86 (R u72 Z285 72) 86),(R u86 (R u72 Z285 72) 86)⟩,⟨(R Z1198 u85 85),Z5059,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2000 101),Z7259,(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2840⟩,⟨⟨Z511,Z3862,Z511,Z511⟩,⟨(R u27 Z1401 27),Z5187,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2252 108),(R (R Z7466 u16 16) u80 80),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z2998⟩,⟨⟨Z717,Z4228,Z717,Z717⟩,⟨(R u27 Z1564 27),(R (R Z6775 u52 52) u116 116),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2380,Z3251⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3519,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1027,Z4596,Z1027,Z1027⟩,⟨(R u37 Z1879 37),(R (R Z7068 u16 16) u80 80),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u72 Z385 72),Z3742,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1234,Z5081,Z1234,Z1234⟩,⟨(R u57 Z2067 57),(R (R Z7339 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3886,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u21 Z1449 21),Z5379,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u108 Z2268 108),Z7661,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z764,Z4292,Z764,Z764⟩,⟨Z1606,Z6829,Z1606,Z1606⟩,Z2427,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3572,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u86 Z1135 86),Z4650,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u101 Z1902 101),Z7140,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u101 Z2734 101)⟩,⟨⟨(R Z429 u25 25),Z3783,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨Z1324,Z5131,Z1324,Z1324⟩,⟨Z2135,(R (R Z7408 u16 16) u80 80),Z2135,Z2135⟩,(R u57 Z2923 57)⟩,⟨⟨(R Z642 u5 5),Z4116,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1510,Z5613,Z1510,Z1510⟩,⟨Z2299,(R (R Z7727 u52 52) u116 116),Z2299,Z2299⟩,(R Z3179 u64 64)⟩,⟨⟨(R u65 Z872 65),Z4416,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6902 u16 16) u80 80),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u108 Z2466 108),Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3388,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u86 Z927 86),Z4492,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1775,Z6949,Z1775,Z1775⟩,Z2548⟩,⟨⟨(R u72 Z184 72),Z3635,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u21 Z1162 21),Z4704,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z1972 37),(R (R Z7194 u16 16) u80 80),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2815⟩,⟨⟨Z488,Z3830,Z488,Z488⟩,⟨(R u91 Z1380 91),Z5165,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7448 u16 16) u80 80),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u57 Z2955 57)⟩,⟨⟨Z689,Z4180,Z689,Z689⟩,⟨(R u86 Z1540 86),(R (R Z6716 u16 16) u80 80),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2348,Z7810,Z2348,Z2348⟩,Z3204⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3460,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1001,Z4552,Z1001,Z1001⟩,⟨(R (R Z1842 u44 44) u52 52),Z7025,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R Z2590 u116 116)⟩,⟨⟨Z317,Z3694,Z317,Z317⟩,⟨Z1206,Z5065,Z1206,Z1206⟩,⟨(R Z2032 u38 38),(R (R Z7279 u52 52) u116 116),(R Z2032 u38 38),(R Z2032 u38 38)⟩,Z2853⟩,⟨⟨(R u27 Z529 27),Z3868,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u91 Z1421 91),Z5191,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2256 108),(R (R Z7477 u16 16) u80 80),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨(R Z721 u80 80),Z4240,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u27 Z1571 27),(R (R Z6783 u16 16) u80 80),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2385,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3539,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1037 u116 116),Z4608,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1889 101),(R (R Z7073 u16 16) u80 80),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R Z2646 u123 123)⟩,⟨⟨(R u72 Z392 72),Z3750,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u86 Z1238 86),Z5087,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u57 Z2083 57),Z7360,(R u57 Z2083 57),(R u57 Z2083 57)⟩,Z2888⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4072,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1483,Z5401,Z1483,Z1483⟩,⟨(R u108 Z2272 108),(R (R Z7674 u52 52) u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z770,Z4312,Z770,Z770⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6852 u52 52) u116 116),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2432,(R u128 Z3308 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3579,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1139 86),Z4664,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R u101 Z1933 101),(R (R Z7163 u52 52) u116 116),(R u101 Z1933 101),(R u101 Z1933 101)⟩,Z2754⟩,⟨⟨(R u65 Z443 65),Z3789,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1332 u25 25),Z5136,(R Z1332 u25 25),(R Z1332 u25 25)⟩,⟨(R Z2143 u44 44),(R (R Z7426 u16 16) u80 80),(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u121 Z2931 121)⟩,⟨⟨Z651,Z4128,Z651,Z651⟩,⟨Z1519,Z5689,Z1519,Z1519⟩,⟨(R u101 Z2311 101),(R (R Z7744 u52 52) u116 116),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3184 u64 64)⟩,⟨⟨Z892,Z4432,Z892,Z892⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6913 u52 52) u116 116),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u128 (R u108 Z2473 108) 128),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z938 27),Z4508,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1789,(R (R Z6978 u52 52) u116 116),Z1789,Z1789⟩,Z2561⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3642,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1180,Z4720,Z1180,Z1180⟩,⟨(R u101 Z1986 101),(R (R Z7199 u16 16) u80 80),(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z2825⟩,⟨⟨Z499,Z3839,Z499,Z499⟩,⟨(R u91 Z1390 91),Z5174,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2201 108),(R (R Z7455 u16 16) u80 80),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z2975 121)⟩,⟨⟨Z702,Z4198,Z702,Z702⟩,⟨Z1545,(R (R Z6733 u16 16) u80 80),Z1545,Z1545⟩,⟨(R Z2355 u38 38),(R (R Z7837 u52 52) u116 116),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3491,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1012 u52 52),Z4566,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u108 Z1849 108),Z7037,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2594⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3713,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1224 u8 8) u22 22),Z5070,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z7288 u52 52) u116 116),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,Z2857⟩,⟨⟨(R u91 Z550 91),Z3876,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1425 91),Z5258,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2260 108),(R (R (R (R Z7483 u16 16) u52 52) u80 80) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u128 (R u108 Z3097 108) 128)⟩,⟨⟨Z738,Z4264,Z738,Z738⟩,⟨(R u91 Z1585 91),(R (R Z6788 u16 16) u80 80),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2394,(R u128 Z3296 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3547,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1041 u116 116),Z4624,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z1893 101),(R (R Z7079 u16 16) u80 80),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u37 Z2708 37)⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3758,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u86 Z1242 86),Z5107,(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u121 Z2102 121),(R (R Z7392 u52 52) u116 116),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2895⟩,⟨⟨(R u108 Z607 108),Z4088,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R Z1498 u85 85) u89 89),Z5545,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2276,Z7685,Z2276,Z2276⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z774 u80 80),Z4384,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u128 Z1636 128),(R (R Z6878 u52 52) u116 116),(R u128 Z1636 128),(R u128 Z1636 128)⟩,Z2437,(R u128 Z3312 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3596,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 (R Z1143 u85 85) 86),Z4676,(R u86 (R Z1143 u85 85) 86),(R u86 (R Z1143 u85 85) 86)⟩,⟨(R u101 Z1937 101),(R (R Z7173 u16 16) u80 80),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R (R Z2777 u22 22) u38 38)⟩,⟨⟨Z462,Z3813,Z462,Z462⟩,⟨(R Z1355 u89 89),Z5149,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2150,(R (R Z7431 u16 16) u80 80),Z2150,Z2150⟩,(R u121 Z2940 121)⟩,⟨⟨Z666,Z4148,Z666,Z666⟩,⟨(R Z1526 u22 22),Z5712,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u101 Z2320 101),(R (R Z7764 u52 52) u116 116),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3192⟩,⟨⟨(R Z906 u22 22),Z4448,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1726,Z6926,Z1726,Z1726⟩,(R u57 Z2490 57),Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z914 86),Z4468,(R u86 Z914 86),(R u86 Z914 86)⟩,⟨Z1760,(R (R Z6936 u16 16) u80 80),Z1760,Z1760⟩,(R u121 Z2523 121)⟩,⟨⟨(R Z162 u8 8),Z3615,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1148,Z4684,Z1148,Z1148⟩,⟨(R u37 Z1959 37),(R (R Z7184 u52 52) u116 116),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u86 Z2794 86)⟩,⟨⟨Z475,Z3820,Z475,Z475⟩,⟨(R u27 Z1364 27),Z5156,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2158 108),(R (R Z7439 u16 16) u80 80),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u57 Z2948 57)⟩,⟨⟨Z676,Z4162,Z676,Z676⟩,⟨Z1532,Z5770,Z1532,Z1532⟩,⟨Z2332,Z7785,Z2332,Z2332⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3437,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z971 91),Z4528,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1815,Z6995,Z1815,Z1815⟩,Z2577⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3663,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1195 u85 85),Z4988,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1997 101),Z7242,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2834⟩,⟨⟨Z508,Z3859,Z508,Z508⟩,⟨(R u27 Z1398 27),Z5180,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2222 u123 123),(R (R Z7462 u16 16) u80 80),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u121 Z2980 121)⟩,⟨⟨Z707,Z4216,Z707,Z707⟩,⟨(R u27 Z1558 27),Z6767,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2377,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3510,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1018,Z4584,Z1018,Z1018⟩,⟨(R u108 Z1859 108),Z7057,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2632⟩,⟨⟨(R u72 Z380 72),Z3722,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u86 Z1231 86),Z5076,(R u86 Z1231 86),(R u86 Z1231 86)⟩,⟨(R u72 Z2056 72),(R (R Z7301 u16 16) u80 80),(R u72 Z2056 72),(R u72 Z2056 72)⟩,Z2869⟩,⟨⟨Z560,Z3883,Z560,Z560⟩,⟨(R u91 Z1430 91),Z5363,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2265 108),(R (R Z7648 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z747 u16 16),Z4284,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1596 91),Z6820,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2406,(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3566,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1132 86),Z4640,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u101 Z1898 101),(R (R Z7124 u52 52) u116 116),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z406,Z3775,Z406,Z406⟩,⟨(R u72 Z1247 72),Z5114,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2122,(R (R Z7405 u16 16) u80 80),Z2122,Z2122⟩,(R Z2908 u116 116)⟩,⟨⟨Z628,Z4104,Z628,Z628⟩,⟨Z1504,Z5594,Z1504,Z1504⟩,⟨(R u37 Z2290 37),(R (R Z7708 u52 52) u116 116),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3167⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4400,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1653 u80 80),Z6893,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u108 Z2462 108),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3382,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u86 Z922 86),Z4484,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1765,(R (R (R (R Z6942 u16 16) u52 52) u80 80) u116 116),Z1765,Z1765⟩,Z2537⟩,⟨⟨(R Z167 u8 8),Z3620,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1158,Z4692,Z1158,Z1158⟩,⟨(R u37 Z1969 37),(R (R Z7191 u16 16) u80 80),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2806⟩,⟨⟨Z482,Z3826,Z482,Z482⟩,⟨(R u27 Z1374 27),Z5162,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2168,(R (R Z7444 u16 16) u80 80),Z2168,Z2168⟩,(R u57 Z2952 57)⟩,⟨⟨Z680,Z4172,Z680,Z680⟩,⟨(R u86 Z1537 86),Z5785,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2341,(R (R Z7792 u52 52) u116 116),Z2341,Z2341⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3446,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z989,Z4540,Z989,Z989⟩,⟨Z1822,Z7010,Z1822,Z1822⟩,Z2587⟩,⟨⟨(R u86 (R u72 Z287 72) 86),Z3690,(R u86 (R u72 Z287 72) 86),(R u86 (R u72 Z287 72) 86)⟩,⟨Z1199,Z5061,Z1199,Z1199⟩,⟨Z2011,(R (R Z7261 u52 52) u116 116),Z2011,Z2011⟩,Z2841⟩,⟨⟨Z512,Z3863,Z512,Z512⟩,⟨(R u27 Z1402 27),Z5188,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2253 108),(R (R Z7474 u16 16) u80 80),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3052⟩,⟨⟨(R Z718 u80 80),Z4230,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u27 Z1565 27),(R (R Z6779 u16 16) u80 80),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2381,Z3257⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3521,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1029,Z4598,Z1029,Z1029⟩,⟨(R u37 Z1880 37),(R (R Z7070 u16 16) u80 80),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u72 Z386 72),Z3743,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u72 Z1235 72),Z5084,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u57 Z2070 57),(R (R Z7349 u52 52) u116 116),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4052,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u21 Z1455 21),Z5380,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u108 Z2269 108),(R (R Z7663 u52 52) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z765,Z4300,Z765,Z765⟩,⟨Z1608,Z6830,Z1608,Z1608⟩,Z2429,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3574,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1136 86),Z4652,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R u101 Z1903 101),(R (R Z7141 u52 52) u116 116),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u101 Z2738 101)⟩,⟨⟨(R u65 Z434 65),Z3784,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1329 u25 25),Z5132,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2138 u44 44),(R (R Z7409 u16 16) u80 80),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u57 Z2924 57)⟩,⟨⟨(R Z643 u5 5),Z4120,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1512,Z5634,Z1512,Z1512⟩,⟨(R u101 Z2304 101),(R (R Z7728 u52 52) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4420,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6905,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u128 (R u108 Z2467 108) 128),Z3326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3390,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u86 Z928 86),Z4496,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z1782,Z6951,Z1782,Z1782⟩,Z2551⟩,⟨⟨(R u72 Z185 72),Z3637,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u21 Z1164 21),Z4708,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1973 37),(R (R Z7196 u16 16) u80 80),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2817⟩,⟨⟨Z492,Z3833,Z492,Z492⟩,⟨(R u91 Z1381 91),Z5170,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R (R (R Z7449 u16 16) u52 52) u80 80) u116 116),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,(R u57 Z2956 57)⟩,⟨⟨Z690,Z4184,Z690,Z690⟩,⟨(R u86 Z1541 86),Z6723,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2351 u38 38),(R (R Z7812 u52 52) u116 116),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3463,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1003,Z4556,Z1003,Z1003⟩,⟨Z1845,(R (R Z7027 u52 52) u116 116),Z1845,Z1845⟩,(R Z2591 u116 116)⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3696,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1208,Z5066,Z1208,Z1208⟩,⟨(R (R Z2033 u8 8) u38 38),Z7280,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z2854⟩,⟨⟨(R u27 Z531 27),Z3873,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1422 91),Z5192,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2257 108),(R (R (R (R Z7479 u16 16) u52 52) u80 80) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R Z723 u80 80),Z4244,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u27 Z1572 27),(R (R Z6784 u16 16) u80 80),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2388,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3540,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1038 u116 116),Z4612,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1890 101),(R (R Z7076 u16 16) u80 80),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2700⟩,⟨⟨(R u72 Z395 72),Z3752,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u86 (R u72 Z1239 72) 86),Z5103,(R u86 (R u72 Z1239 72) 86),(R u86 (R u72 Z1239 72) 86)⟩,⟨(R u121 Z2093 121),(R (R Z7366 u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2889⟩,⟨⟨(R u108 Z595 108),Z4076,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R Z1494 u85 85) u89 89),Z5404,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u108 Z2273 108),(R (R Z7678 u52 52) u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z771 u80 80),Z4372,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z6859 u52 52) u116 116),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,Z2433,(R u128 Z3309 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3589,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u86 Z1140 86),Z4668,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u101 Z1934 101),Z7165,(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2758⟩,⟨⟨(R u65 Z450 65),Z3792,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1347,Z5137,Z1347,Z1347⟩,⟨(R u108 Z2144 108),(R (R Z7428 u16 16) u80 80),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2932 121)⟩,⟨⟨Z656,Z4136,Z656,Z656⟩,⟨(R Z1521 u22 22),Z5708,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u101 Z2313 101),(R (R Z7755 u52 52) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u128 Z3186 128)⟩,⟨⟨Z898,Z4436,Z898,Z898⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6917 u16 16) u80 80),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u128 Z2475 128),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3432,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z941 27),Z4512,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1791,Z6980,Z1791,Z1791⟩,(R Z2563 u52 52)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3644,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1183,Z4724,Z1183,Z1183⟩,⟨(R u101 Z1987 101),Z7205,(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z2827⟩,⟨⟨Z501,Z3840,Z501,Z501⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5175,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2203 108),(R (R Z7456 u16 16) u80 80),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z2976 121)⟩,⟨⟨Z703,Z4200,Z703,Z703⟩,⟨(R u86 Z1546 86),Z6738,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2368,(R (R Z7838 u52 52) u116 116),Z2368,Z2368⟩,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1013 u52 52),Z4568,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1851,(R (R Z7038 u16 16) u80 80),Z1851,Z1851⟩,Z2606⟩,⟨⟨(R Z326 u5 5),Z3716,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R (R Z1225 u8 8) u22 22),Z5071,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u72 Z2050 72),(R (R Z7295 u16 16) u80 80),(R u72 Z2050 72),(R u72 Z2050 72)⟩,Z2858⟩,⟨⟨(R u91 Z554 91),Z3879,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1426 91),Z5273,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2261 108),(R (R (R (R Z7484 u16 16) u52 52) u80 80) u116 116),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3105⟩,⟨⟨Z739,Z4268,Z739,Z739⟩,⟨(R u91 Z1586 91),(R (R (R (R Z6789 u16 16) u52 52) u80 80) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2398,(R u128 Z3297 128)⟩⟩,⟨⟨⟨Z88,Z3550,Z88,Z88⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4626,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u101 Z1894 101),(R (R Z7080 u16 16) u80 80),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u72 Z402 72),Z3760,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u86 (R u72 Z1243 72) 86),Z5108,(R u86 (R u72 Z1243 72) 86),(R u86 (R u72 Z1243 72) 86)⟩,⟨(R u121 Z2106 121),(R (R Z7400 u16 16) u80 80),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u128 Z2899 128)⟩,⟨⟨(R u108 Z611 108),Z4092,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R Z1499 u85 85) u89 89),Z5547,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R u37 Z2278 37),(R (R Z7693 u52 52) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z775 u80 80),Z4388,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u128 Z1641 128),(R (R Z6879 u52 52) u116 116),(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R (R Z2456 u44 44) u64 64),(R u128 Z3313 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3598,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 (R Z1144 u85 85) 86),Z4678,(R u86 (R Z1144 u85 85) 86),(R u86 (R Z1144 u85 85) 86)⟩,⟨(R u101 Z1938 101),Z7176,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R (R Z2778 u22 22) u38 38)⟩,⟨⟨Z463,Z3814,Z463,Z463⟩,⟨(R Z1356 u89 89),Z5150,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u108 Z2154 108),(R (R Z7432 u16 16) u80 80),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z2942 121)⟩,⟨⟨Z668,Z4150,Z668,Z668⟩,⟨(R u86 Z1528 86),Z5713,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u101 Z2322 101),Z7771,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3193⟩,⟨⟨(R Z908 u22 22),Z4452,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1734 u38 38),(R (R Z6928 u52 52) u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u57 Z2497 57),Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3376,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u86 Z916 86),Z4472,(R u86 Z916 86),(R u86 Z916 86)⟩,⟨Z1761,(R (R Z6937 u16 16) u80 80),Z1761,Z1761⟩,(R u121 Z2525 121)⟩,⟨⟨(R Z163 u8 8),Z3616,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 Z1150 21),Z4686,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z1960 37),Z7185,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u86 Z2797 86)⟩,⟨⟨Z478,Z3823,Z478,Z478⟩,⟨(R u27 Z1365 27),Z5158,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2159 108),(R (R (R (R Z7440 u16 16) u52 52) u80 80) u116 116),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u57 Z2949 57)⟩,⟨⟨Z677,Z4164,Z677,Z677⟩,⟨(R u86 Z1534 86),Z5779,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2335,(R (R Z7787 u52 52) u116 116),Z2335,Z2335⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3439,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z977 91),Z4530,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1817,Z6999,Z1817,Z1817⟩,Z2584⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3668,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1196 u85 85),Z5002,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1998 101),(R (R Z7244 u52 52) u116 116),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2837⟩,⟨⟨Z509,Z3860,Z509,Z509⟩,⟨(R u27 Z1399 27),Z5181,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2250 108),(R (R (R (R Z7464 u16 16) u52 52) u80 80) u116 116),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z2981 121)⟩,⟨⟨Z715,Z4220,Z715,Z715⟩,⟨(R u27 Z1559 27),Z6769,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2378,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3512,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1021,Z4588,Z1021,Z1021⟩,⟨(R u108 Z1862 108),Z7062,(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z2636⟩,⟨⟨(R u72 Z382 72),Z3724,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1232,Z5078,Z1232,Z1232⟩,⟨(R u72 Z2057 72),(R (R (R (R Z7303 u16 16) u52 52) u80 80) u116 116),(R u72 Z2057 72),(R u72 Z2057 72)⟩,Z2875⟩,⟨⟨Z565,Z3884,Z565,Z565⟩,⟨Z1446,Z5375,Z1446,Z1446⟩,⟨(R u108 Z2266 108),Z7654,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u57 Z3116 57)⟩,⟨⟨(R Z748 u16 16),Z4288,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u91 Z1597 91),(R (R Z6825 u52 52) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2418,(R u128 Z3302 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3569,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u86 Z1133 86),Z4644,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u101 Z1899 101),(R (R Z7133 u52 52) u116 116),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u101 Z2729 101)⟩,⟨⟨(R u1 Z411 1),Z3776,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1307,Z5118,Z1307,Z1307⟩,⟨Z2126,(R (R Z7406 u16 16) u80 80),Z2126,Z2126⟩,(R u57 Z2915 57)⟩,⟨⟨(R Z639 u5 5),Z4108,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1506,Z5596,Z1506,Z1506⟩,⟨(R u37 Z2291 37),(R (R Z7719 u52 52) u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3175⟩,⟨⟨(R u65 Z859 65),Z4408,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1659,(R (R Z6897 u52 52) u116 116),Z1659,Z1659⟩,Z2463,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3384,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z924,Z4488,Z924,Z924⟩,⟨Z1771,(R (R Z6943 u16 16) u80 80),Z1771,Z1771⟩,Z2541⟩,⟨⟨(R u72 Z172 72),Z3632,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u21 Z1160 21),Z4696,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1970 37),(R (R Z7192 u16 16) u80 80),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2811⟩,⟨⟨Z484,Z3828,Z484,Z484⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5163,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2170,(R (R Z7445 u16 16) u80 80),Z2170,Z2170⟩,(R u57 Z2953 57)⟩,⟨⟨Z681,Z4174,Z681,Z681⟩,⟨Z1538,Z5847,Z1538,Z1538⟩,⟨Z2342,(R (R Z7804 u52 52) u116 116),Z2342,Z2342⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3449,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z992,Z4544,Z992,Z992⟩,⟨Z1825,(R (R Z7012 u52 52) u116 116),Z1825,Z1825⟩,(R Z2588 u116 116)⟩,⟨⟨(R u72 Z288 72),Z3691,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R Z1200 u85 85),Z5063,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2016,(R (R Z7268 u52 52) u116 116),Z2016,Z2016⟩,Z2843⟩,⟨⟨(R u27 Z518 27),Z3864,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1403 27),Z5189,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2254 108),(R (R (R (R Z7475 u16 16) u52 52) u80 80) u116 116),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R Z719 u80 80),Z4232,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u27 Z1566 27),(R (R Z6781 u16 16) u80 80),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2382,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3524,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1032,Z4600,Z1032,Z1032⟩,⟨(R u37 Z1885 37),(R (R Z7071 u16 16) u80 80),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u72 Z389 72),Z3746,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1236,Z5085,Z1236,Z1236⟩,⟨(R u57 Z2074 57),Z7356,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z589 u44 44),Z4056,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u21 Z1456 21),Z5383,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u108 Z2270 108),Z7665,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z766,Z4304,Z766,Z766⟩,⟨Z1617,(R (R Z6835 u52 52) u116 116),Z1617,Z1617⟩,Z2430,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1137 86),Z4656,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u101 Z1904 101),(R (R Z7148 u52 52) u116 116),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u101 Z2740 101)⟩,⟨⟨(R u65 Z437 65),Z3786,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1330 u25 25),Z5134,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R Z2139 u44 44),(R (R Z7424 u16 16) u80 80),(R Z2139 u44 44),(R Z2139 u44 44)⟩,(R u57 Z2926 57)⟩,⟨⟨(R Z644 u5 5),Z4124,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1513,Z5653,Z1513,Z1513⟩,⟨(R u101 Z2307 101),Z7733,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3181 u64 64)⟩,⟨⟨Z883,Z4424,Z883,Z883⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6907,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u128 Z2469 128),Z3327⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3403,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z933,Z4500,Z933,Z933⟩,⟨Z1787,Z6972,Z1787,Z1787⟩,Z2558⟩,⟨⟨(R u72 Z186 72),Z3639,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1167,Z4712,Z1167,Z1167⟩,⟨(R u37 Z1974 37),(R (R Z7197 u16 16) u80 80),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2823⟩,⟨⟨Z497,Z3835,Z497,Z497⟩,⟨(R u91 Z1387 91),Z5171,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2197 108),(R (R Z7450 u16 16) u80 80),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z691,Z4188,Z691,Z691⟩,⟨(R u86 Z1543 86),(R (R Z6727 u52 52) u116 116),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R Z2353 u38 38),(R (R Z7813 u52 52) u116 116),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3465,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1006,Z4560,Z1006,Z1006⟩,⟨(R u108 Z1846 108),(R (R Z7031 u52 52) u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2592⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3708,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1210,Z5067,Z1210,Z1210⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z7283 u52 52) u116 116),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,Z2855⟩,⟨⟨(R u91 Z544 91),Z3874,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1423 91),Z5198,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2258 108),(R (R Z7480 u16 16) u80 80),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u128 (R u108 Z3090 108) 128)⟩,⟨⟨Z724,Z4248,Z724,Z724⟩,⟨(R u91 Z1580 91),(R (R Z6785 u16 16) u80 80),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2389,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3545,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1039 u116 116),Z4616,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1891 101),(R (R Z7077 u16 16) u80 80),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u37 Z2703 37)⟩,⟨⟨(R u72 Z398 72),Z3754,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u86 Z1240 86),Z5105,(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u121 Z2096 121),(R (R Z7384 u52 52) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u128 Z2893 128)⟩,⟨⟨(R u108 Z600 108),Z4080,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1495 u85 85) u89 89),Z5511,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u108 Z2274 108),(R (R Z7682 u52 52) u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z772 u80 80),Z4376,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z6870 u52 52) u116 116),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,Z2434,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3591,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1141 86),Z4672,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u101 Z1935 101),(R (R Z7167 u52 52) u116 116),(R u101 Z1935 101),(R u101 Z1935 101)⟩,Z2764⟩,⟨⟨(R Z455 u89 89),Z3810,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1350,Z5138,Z1350,Z1350⟩,⟨(R u108 Z2145 108),(R (R Z7429 u16 16) u80 80),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2933 121)⟩,⟨⟨Z660,Z4140,Z660,Z660⟩,⟨(R Z1524 u22 22),Z5710,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u101 Z2316 101),(R (R Z7759 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u128 Z3187 128)⟩,⟨⟨(R Z904 u22 22),Z4444,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6920,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u128 (R u108 Z2478 108) 128),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3433,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z945 27),Z4516,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1812,Z6983,Z1812,Z1812⟩,(R Z2565 u52 52)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3645,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1184,Z4728,Z1184,Z1184⟩,⟨(R u101 Z1988 101),Z7209,(R u101 Z1988 101),(R u101 Z1988 101)⟩,Z2829⟩,⟨⟨Z504,Z3841,Z504,Z504⟩,⟨Z1394,Z5176,Z1394,Z1394⟩,⟨(R u108 Z2205 108),(R (R (R (R Z7457 u16 16) u52 52) u80 80) u116 116),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z2977 121)⟩,⟨⟨Z704,Z4204,Z704,Z704⟩,⟨Z1549,(R (R Z6744 u52 52) u116 116),Z1549,Z1549⟩,⟨Z2371,(R (R Z7843 u52 52) u116 116),Z2371,Z2371⟩,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1014 u52 52),Z4572,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u108 Z1853 108),Z7042,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2613⟩,⟨⟨(R u72 Z332 72),Z3718,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R (R Z1227 u8 8) u22 22),Z5072,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u72 Z2052 72),(R (R Z7296 u16 16) u80 80),(R u72 Z2052 72),(R u72 Z2052 72)⟩,Z2859⟩,⟨⟨(R u91 Z555 91),Z3880,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1427 91),Z5330,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2262 108),(R (R Z7486 u16 16) u80 80),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u57 Z3106 57)⟩,⟨⟨Z742,Z4272,Z742,Z742⟩,⟨(R u91 Z1590 91),(R (R Z6790 u16 16) u80 80),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2399,(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3551,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4628,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u101 Z1895 101),(R (R Z7091 u52 52) u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u37 Z2712 37)⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3762,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R u72 Z1244 72),Z5109,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u121 Z2109 121),(R (R Z7401 u16 16) u80 80),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u128 Z2900 128)⟩,⟨⟨(R Z612 u80 80),Z4096,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1500,Z5548,Z1500,Z1500⟩,⟨(R u37 Z2281 37),Z7695,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3155⟩,⟨⟨Z776,Z4392,Z776,Z776⟩,⟨(R u128 Z1645 128),(R (R Z6886 u16 16) u80 80),(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),(R u128 Z3314 128)⟩⟩,⟨⟨⟨Z139,Z3603,Z139,Z139⟩,⟨(R u86 (R Z1145 u85 85) 86),Z4679,(R u86 (R Z1145 u85 85) 86),(R u86 (R Z1145 u85 85) 86)⟩,⟨(R u101 Z1939 101),Z7177,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R (R Z2779 u22 22) u38 38)⟩,⟨⟨Z469,Z3816,Z469,Z469⟩,⟨(R Z1357 u89 89),Z5153,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u108 Z2155 108),(R (R Z7434 u16 16) u80 80),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z669,Z4152,Z669,Z669⟩,⟨Z1529,Z5714,Z1529,Z1529⟩,⟨Z2325,(R (R Z7772 u52 52) u116 116),Z2325,Z2325⟩,Z3194⟩,⟨⟨(R Z909 u22 22),Z4456,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R Z1735 u38 38),(R (R Z6932 u16 16) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u57 Z2499 57),Z3359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3378,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u86 Z920 86),Z4476,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1762,(R (R Z6940 u16 16) u80 80),Z1762,Z1762⟩,(R u121 Z2529 121)⟩,⟨⟨(R Z164 u8 8),Z3618,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u21 Z1151 21),Z4688,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1961 37),(R (R Z7188 u16 16) u80 80),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u86 Z2799 86)⟩,⟨⟨Z480,Z3824,Z480,Z480⟩,⟨(R u27 Z1371 27),Z5159,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2161,(R (R Z7441 u16 16) u80 80),Z2161,Z2161⟩,(R u57 Z2950 57)⟩,⟨⟨Z678,Z4166,Z678,Z678⟩,⟨(R u86 Z1535 86),Z5783,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2336,Z7789,Z2336,Z2336⟩,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3441,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z980 91),Z4532,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1818,Z7001,Z1818,Z1818⟩,Z2585⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3670,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R Z1197 u85 85),Z5057,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1999 101),(R (R Z7253 u52 52) u116 116),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2839⟩,⟨⟨Z510,Z3861,Z510,Z510⟩,⟨(R u27 Z1400 27),Z5182,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2251 108),(R (R Z7465 u16 16) u80 80),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z2982 121)⟩,⟨⟨Z716,Z4224,Z716,Z716⟩,⟨(R u27 Z1560 27),Z6774,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2379,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3517,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1026,Z4592,Z1026,Z1026⟩,⟨(R Z1867 u116 116),(R (R Z7064 u52 52) u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z2639⟩,⟨⟨(R u72 Z383 72),Z3739,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u72 Z1233 72),Z5079,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2058,(R (R Z7304 u16 16) u80 80),Z2058,Z2058⟩,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z586 u16 16),Z3885,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1447,Z5378,Z1447,Z1447⟩,⟨(R u108 Z2267 108),(R (R Z7656 u52 52) u116 116),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u57 Z3117 57)⟩,⟨⟨Z761,Z4290,Z761,Z761⟩,⟨(R u91 Z1598 91),Z6827,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2420,(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3570,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1134 86),Z4648,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u101 Z1901 101),Z7137,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u101 Z2732 101)⟩,⟨⟨(R u1 Z417 1),Z3780,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1319,Z5128,Z1319,Z1319⟩,⟨Z2134,(R (R (R (R Z7407 u16 16) u52 52) u80 80) u116 116),Z2134,Z2134⟩,(R u57 Z2917 57)⟩,⟨⟨(R Z640 u5 5),Z4112,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1507,Z5598,Z1507,Z1507⟩,⟨(R u37 Z2296 37),(R (R Z7723 u52 52) u116 116),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3178⟩,⟨⟨(R u65 Z866 65),Z4412,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6901,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u128 Z2464 128),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3385,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z925,Z4490,Z925,Z925⟩,⟨Z1773,(R (R Z6944 u16 16) u80 80),Z1773,Z1773⟩,Z2547⟩,⟨⟨Z176,Z3633,Z176,Z176⟩,⟨(R u21 Z1161 21),Z4700,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u37 Z1971 37),(R (R Z7193 u16 16) u80 80),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2813⟩,⟨⟨Z485,Z3829,Z485,Z485⟩,⟨(R u91 Z1379 91),Z5164,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2188,(R (R Z7447 u16 16) u80 80),Z2188,Z2188⟩,(R u57 Z2954 57)⟩,⟨⟨Z688,Z4176,Z688,Z688⟩,⟨Z1539,Z5848,Z1539,Z1539⟩,⟨Z2345,(R (R Z7808 u52 52) u116 116),Z2345,Z2345⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3456,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z995,Z4548,Z995,Z995⟩,⟨Z1831,(R (R Z7023 u52 52) u116 116),Z1831,Z1831⟩,(R Z2589 u116 116)⟩,⟨⟨Z300,Z3692,Z300,Z300⟩,⟨Z1201,Z5064,Z1201,Z1201⟩,⟨Z2028,Z7278,Z2028,Z2028⟩,Z2850⟩,⟨⟨(R u27 Z522 27),Z3866,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1404 27),Z5190,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2255 108),(R (R Z7476 u16 16) u80 80),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R (R (R Z3074 u52 52) u59 59) u64 64)⟩,⟨⟨(R Z720 u80 80),Z4236,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u27 Z1570 27),(R (R Z6782 u16 16) u80 80),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2383,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3525,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1036,Z4604,Z1036,Z1036⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7072 u16 16) u80 80),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u72 Z391 72),Z3747,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u72 Z1237 72),Z5086,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u57 Z2076 57),(R (R Z7358 u52 52) u116 116),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u128 Z2887 128)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4060,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1470 u25 25),Z5388,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u108 Z2271 108),Z7673,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z768,Z4308,Z768,Z768⟩,⟨(R Z1628 u64 64),(R (R Z6844 u52 52) u116 116),(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2431,(R u128 Z3307 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3577,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1138 86),Z4660,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u101 Z1932 101),(R (R Z7159 u52 52) u116 116),(R u101 Z1932 101),(R u101 Z1932 101)⟩,Z2753⟩,⟨⟨(R u65 Z441 65),Z3787,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1331 u25 25),Z5135,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R Z2140 u44 44),(R (R Z7425 u16 16) u80 80),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨Z647,Z4127,Z647,Z647⟩,⟨Z1516,Z5668,Z1516,Z1516⟩,⟨(R u101 Z2310 101),Z7742,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3182 u64 64)⟩,⟨⟨Z887,Z4428,Z887,Z887⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6911,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u108 Z2472 108),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3415,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,Z4504,Z936,Z936⟩,⟨Z1788,Z6976,Z1788,Z1788⟩,Z2560⟩,⟨⟨Z191,Z3641,Z191,Z191⟩,⟨Z1173,Z4716,Z1173,Z1173⟩,⟨(R u101 Z1985 101),(R (R (R (R Z7198 u16 16) u52 52) u80 80) u116 116),(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z2824⟩,⟨⟨Z498,Z3837,Z498,Z498⟩,⟨(R u91 Z1388 91),Z5172,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2198 108),(R (R Z7451 u16 16) u80 80),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z694 u16 16),Z4192,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u86 Z1544 86),Z6729,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R Z2354 u38 38),(R (R Z7833 u52 52) u116 116),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1011 u52 52),Z4564,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1848,(R (R Z7032 u52 52) u116 116),Z1848,Z1848⟩,(R Z2593 u116 116)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3712,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1219,Z5069,Z1219,Z1219⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7287 u52 52) u116 116),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z2856⟩,⟨⟨(R u91 Z548 91),Z3875,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1424 91),Z5226,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2259 108),(R (R Z7481 u16 16) u80 80),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u108 Z3094 108)⟩,⟨⟨Z737,Z4252,Z737,Z737⟩,⟨(R u91 Z1584 91),(R (R Z6787 u16 16) u80 80),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2392,(R u128 Z3295 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3546,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1040 u116 116),Z4620,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1892 101),(R (R (R (R Z7078 u16 16) u52 52) u80 80) u116 116),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u37 Z2706 37)⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3756,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R u86 (R u72 Z1241 72) 86),Z5106,(R u86 (R u72 Z1241 72) 86),(R u86 (R u72 Z1241 72) 86)⟩,⟨(R u121 Z2100 121),(R (R Z7388 u52 52) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u128 Z2894 128)⟩,⟨⟨(R u108 Z606 108),Z4084,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1496 u89 89),Z5532,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u108 Z2275 108),(R (R Z7683 u52 52) u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z773 u80 80),Z4380,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z6874 u52 52) u116 116),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,Z2435,(R u128 Z3311 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 (R Z1142 u85 85) 86),Z4674,(R u86 (R Z1142 u85 85) 86),(R u86 (R Z1142 u85 85) 86)⟩,⟨(R u101 Z1936 101),(R (R Z7168 u52 52) u116 116),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R (R Z2776 u22 22) u38 38)⟩,⟨⟨Z459,Z3811,Z459,Z459⟩,⟨(R Z1354 u89 89),Z5148,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u108 Z2147 108),(R (R (R (R Z7430 u16 16) u52 52) u80 80) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 Z2939 121)⟩,⟨⟨Z665,Z4144,Z665,Z665⟩,⟨(R Z1525 u22 22),Z5711,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u101 Z2317 101),(R (R Z7763 u52 52) u116 116),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u128 Z3188 128)⟩,⟨⟨(R Z905 u22 22),Z4446,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1712,Z6924,Z1712,Z1712⟩,Z2488,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3434,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z954 27),Z4520,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1813,(R (R Z6988 u52 52) u116 116),Z1813,Z1813⟩,Z2573⟩,⟨⟨Z247,Z3658,Z247,Z247⟩,⟨Z1193,Z4732,Z1193,Z1193⟩,⟨(R u101 Z1995 101),Z7232,(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2830⟩,⟨⟨Z506,Z3854,Z506,Z506⟩,⟨(R u27 Z1395 27),Z5177,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2207,(R (R Z7458 u16 16) u80 80),Z2207,Z2207⟩,(R u121 Z2978 121)⟩,⟨⟨Z705,Z4208,Z705,Z705⟩,⟨Z1553,(R (R Z6749 u16 16) u80 80),Z1553,Z1553⟩,⟨Z2374,(R (R Z7844 u52 52) u116 116),Z2374,Z2374⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3508,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1015 u52 52),Z4576,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u108 Z1855 108),Z7047,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u72 Z334 72),Z3719,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u86 Z1229 86),Z5074,(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R u72 Z2053 72),(R (R Z7297 u16 16) u80 80),(R u72 Z2053 72),(R u72 Z2053 72)⟩,Z2862⟩,⟨⟨(R u91 Z557 91),Z3881,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1428 91),Z5341,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2263 108),Z7529,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u57 Z3110 57)⟩,⟨⟨Z744,Z4276,Z744,Z744⟩,⟨(R u91 Z1591 91),(R (R Z6791 u16 16) u80 80),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2401,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3563,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4632,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z1896 101),Z7112,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u37 Z2714 37)⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3763,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1245,Z5112,Z1245,Z1245⟩,⟨Z2112,(R (R Z7402 u16 16) u80 80),Z2112,Z2112⟩,Z2901⟩,⟨⟨Z618,Z4098,Z618,Z618⟩,⟨Z1501,Z5568,Z1501,Z1501⟩,⟨(R u37 Z2284 37),Z7699,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3158⟩,⟨⟨Z830,Z4396,Z830,Z830⟩,⟨(R u128 Z1647 128),Z6889,(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),(R u128 Z3315 128)⟩⟩,⟨⟨⟨Z141,Z3613,Z141,Z141⟩,⟨(R u86 (R Z1146 u85 85) 86),Z4680,(R u86 (R Z1146 u85 85) 86),(R u86 (R Z1146 u85 85) 86)⟩,⟨(R u101 Z1940 101),Z7180,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2790⟩,⟨⟨Z471,Z3817,Z471,Z471⟩,⟨(R Z1358 u89 89),Z5154,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u108 Z2156 108),(R (R Z7435 u16 16) u80 80),(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z2946⟩,⟨⟨Z670,Z4156,Z670,Z670⟩,⟨Z1530,Z5715,Z1530,Z1530⟩,⟨Z2329,Z7774,Z2329,Z2329⟩,(R u128 Z3195 128)⟩,⟨⟨(R u86 Z910 86),Z4460,(R u86 Z910 86),(R u86 Z910 86)⟩,⟨(R Z1737 u38 38),(R (R Z6934 u16 16) u80 80),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2516 121),Z3372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30426 ok30426)

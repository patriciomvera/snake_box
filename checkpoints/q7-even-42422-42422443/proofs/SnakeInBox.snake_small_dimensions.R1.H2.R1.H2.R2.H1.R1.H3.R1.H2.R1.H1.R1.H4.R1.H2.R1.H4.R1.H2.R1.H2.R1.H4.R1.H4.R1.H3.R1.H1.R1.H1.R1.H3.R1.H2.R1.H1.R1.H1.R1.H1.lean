import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s30791 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522857) (lf 57349) (lf 57349)) (node (lf 123705863938201) (lf 1135043458626453624) (lf 123705863938201) (lf 123705863938201)) (node (lf 125907840344261) (lf 1144024268192858158) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608430249) (lf 8117288049742616723476) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7379454317793767399556) (lf 3195245) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128105521225897) (lf 116561655496788) (lf 128105521225897) (lf 128105521225897)) (node (lf 2752590) (lf 1144046261780856928) (lf 2752590) (lf 2752590)) (node (lf 132507191861423) (lf 8117450194722365145136) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1237015) (lf 1135014318682636312) (lf 1237015) (lf 1237015)) (node (lf 7084346957107568115856) (lf 7084324429206577840156) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 68725987057755) (lf 130851279847436) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410180968632) (lf 9445732885811436437596) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 2214830101) (lf 1008913530995081268) (lf 2214830101) (lf 2214830101)) (node (lf 8389140525) (lf 8264916051025648255006) (lf 8389140525) (lf 8389140525)) (node (lf 123709958095008) (lf 140747421515796) (lf 123709958095008) (lf 123709958095008)) (lf 70927023611969))) (node (node (node (lf 1409359877) (lf 3195197) (lf 1409359877) (lf 1409359877)) (node (lf 11611218053) (lf 963856091828633628) (lf 11611218053) (lf 11611218053)) (node (lf 8486430125394151096454) (lf 9298276004821570879540) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 120956211920916) (lf 1925227) (lf 1925227))) (node (node (lf 88520417976457) (lf 3449251) (lf 88520417976457) (lf 88520417976457)) (node (lf 1450157) (lf 1135030261064368224) (lf 1450157) (lf 1450157)) (node (lf 12544308438262509879316) (lf 84671522357256) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507057856689) (lf 8781650074967428808752) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 18143619751945) (lf 1135014318951071772) (lf 18143619751945) (lf 18143619751945)) (node (lf 1396149973103722518) (lf 7084387479601361141788) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 139103322218709) (lf 8559982881516640485388) (lf 139103322218709) (lf 139103322218709)) (lf 16846250171)) (node (node (lf 121506840682645) (lf 1135014320964337722) (lf 121506840682645) (lf 121506840682645)) (node (lf 8523341871) (lf 8264979106917989695528) (lf 8523341871) (lf 8523341871)) (node (lf 130307497681093) (lf 107763951239216) (lf 130307497681093) (lf 130307497681093)) (lf 141304224751841))) (node (node (node (lf 1543577607) (lf 3195211) (lf 1543577607) (lf 1543577607)) (node (lf 6912548903) (lf 837761899331797032) (lf 6912548903) (lf 6912548903)) (node (lf 876635) (lf 1080987068756918336) (lf 876635) (lf 876635)) (node (lf 68726792429613) (lf 8117450182627737239578) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14161207443) (lf 107212585435160) (lf 14161207443) (lf 14161207443)) (node (lf 131403519221927) (lf 6862999526919656341528) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232641470535) (lf 84671522357256) (lf 52232641470535) (lf 52232641470535)) (node (lf 137455329886418) (lf 8707863109667572662340) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 828750302635278484) (lf 878307491728326696) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8120639513) (lf 1035937875927810076) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701855) (lf 9445615748240659480588) (lf 69825498701855) (lf 69825498701855)) (lf 139104664527069)) (node (node (lf 122608365609119) (lf 126457260564582) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362543137) (lf 1135039058768003112) (lf 4362543137) (lf 4362543137)) (node (lf 57731273252903) (lf 1622086) (lf 57731273252903) (lf 57731273252903)) (lf 3252619))) (node (node (node (lf 1188972293469052932) (lf 3375457) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 10920940892388331929608) (lf 131953476108340) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 15906611405) (lf 1144037464077221984) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368016167116) (lf 8191147090228696973344) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 99516339626131) (lf 126456924602470) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783081) (lf 1080950782456741916) (lf 106114751783081) (lf 106114751783081)) (node (lf 8255168603) (lf 9445624753240890982408) (lf 8255168603) (lf 8255168603)) (node (lf 16980549845) (lf 9445732873716808532038) (lf 16980549845) (lf 16980549845))) (node (node (lf 981871590655615122) (lf 1116999921515298860) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16845856923) (lf 9371954881531346681884) (lf 16845856923) (lf 16845856923)) (node (lf 9371950412022486253726) (lf 8560289126291302236172) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304358887615)) (node (node (lf 53330676293661) (lf 1026943873429831776) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620231053472) (lf 131954818514988) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1071983720075411622) (lf 130856648556636) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3277077)))) (node (node (node (node (lf 155655) (lf 3309873) (lf 155655) (lf 155655)) (node (lf 106113677861009) (lf 864774701003046936) (lf 106113677861009) (lf 106113677861009)) (node (lf 8412634141899923931268) (lf 1080966177230372916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835899593) (lf 8560081965106489327636) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1206980094170578948) (lf 3285391) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12550791341) (lf 16107765904) (lf 12550791341) (lf 12550791341)) (node (lf 6107603027) (lf 1080990369707769956) (lf 6107603027) (lf 6107603027)) (node (lf 9372026984762366017742) (lf 108863462883376) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10268893331) (lf 878300893853155356) (lf 10268893331) (lf 10268893331)) (node (lf 8855301943827363070096) (lf 8486276978811053899804) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 53332555767837) (lf 81373255860236) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056315) (lf 9445795937305731367006) (lf 2056315) (lf 2056315))) (node (node (lf 6241394717) (lf 1116999922052169780) (lf 6241394717) (lf 6241394717)) (node (lf 8389042205) (lf 1080962877219045406) (lf 8389042205) (lf 8389042205)) (node (lf 6913040483) (lf 122056126218266) (lf 6913040483) (lf 6913040483)) (lf 70926620958785))) (node (node (node (lf 4630683653) (lf 3440961) (lf 4630683653) (lf 4630683653)) (node (lf 15369314437) (lf 131951865495580) (lf 15369314437) (lf 15369314437)) (node (lf 110514274869385) (lf 131954818629690) (lf 110514274869385) (lf 110514274869385)) (node (lf 13355992209000642732130) (lf 140747421515796) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 792721505079361672) (lf 3187075) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1941677) (lf 136355549151352) (lf 1941677) (lf 1941677)) (node (lf 117112149942421) (lf 120955406614536) (lf 117112149942421) (lf 117112149942421)) (node (lf 1085498367919587504) (lf 8781541999571487998020) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10330428896601853558792) (lf 878300893987373086) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564839) (lf 8486340029205837201436) (lf 1564839) (lf 1564839)) (node (lf 139103053717661) (lf 87970325725196) (lf 139103053717661) (lf 139103053717661)) (lf 8389615725)) (node (node (lf 990879889489084564) (lf 963877535526600768) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12953575583) (lf 9150449844055423057960) (lf 12953575583) (lf 12953575583)) (node (lf 15906709733) (lf 122057602613296) (lf 15906709733) (lf 15906709733)) (lf 141304224555201))) (node (node (node (lf 4765048839) (lf 3293521) (lf 4765048839) (lf 4765048839)) (node (lf 11342766215) (lf 810742500590780460) (lf 11342766215) (lf 11342766215)) (node (lf 1794253) (lf 1117024661869101120) (lf 1794253) (lf 1794253)) (node (lf 1639378441399468076) (lf 108861986488346) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 29138736029715) (lf 107213927612460) (lf 29138736029715) (lf 29138736029715)) (node (lf 1071961176731410598) (lf 9371756720948718764056) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122609976631447) (lf 8781370829800298774536) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121131093) (lf 9445795923012080205892) (lf 8121131093) (lf 8121131093))) (node (node (lf 1269787) (lf 1035935127954047016) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 1144024266984898588) (lf 16711622837) (lf 16711622837)) (node (lf 123710025162911) (lf 9445624755439914237964) (lf 123710025162911) (lf 123710025162911)) (lf 1139548161054703836)) (node (node (lf 999887088878043286) (lf 139651400097918) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 70922862469153) (lf 7084360466799689891884) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407277777123) (lf 129755660517446) (lf 131407277777123) (lf 131407277777123)) (lf 3383707))) (node (node (node (lf 110511187370119) (lf 3375461) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879653543) (lf 954865385248292922) (lf 11879653543) (lf 11879653543)) (node (lf 1695823) (lf 1144039663100477540) (lf 1695823) (lf 1695823)) (node (lf 9298226494919463764140) (lf 120957017227296) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516339658901) (lf 136352529252472) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607919) (lf 6346436651858344083484) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967087323) (lf 130851011411976) (lf 14967087323) (lf 14967087323)) (node (lf 16443416757) (lf 127558113624156) (lf 16443416757) (lf 16443416757))) (node (node (lf 1286173) (lf 878307492130979886) (lf 1286173) (lf 1286173)) (node (lf 4362559517) (lf 9298185919634883772444) (lf 4362559517) (lf 4362559517)) (node (lf 53332690051105) (lf 9445777877827245113356) (lf 53332690051105) (lf 53332690051105)) (lf 140203773386943)) (node (node (lf 10625756967207516209176) (lf 1135030264486920288) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 565315) (lf 1080981569856520236) (lf 565315) (lf 565315)) (node (lf 66527500754985) (lf 130856782774366) (lf 66527500754985) (lf 66527500754985)) (lf 3522841)))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1204357) (lf 1204357)) (node (lf 7084274890716363292816) (lf 756690508969213980) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12027664488512300269574) (lf 1080969475765305396) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136905372803241) (lf 8560172037099036901396) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 95117487743109) (lf 3391859) (lf 95117487743109) (lf 95117487743109)) (node (lf 128655344124076) (lf 131955623592020) (lf 128655344124076) (lf 128655344124076)) (node (lf 14430134419) (lf 1135043461646352504) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762097385646) (lf 8707755012281399296048) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10671546515) (lf 878307490923020316) (lf 10671546515) (lf 10671546515)) (node (lf 16443187381) (lf 1080959578549895196) (lf 16443187381) (lf 16443187381)) (node (lf 12839366271999406669852) (lf 8781316788803793485836) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8523833403)) (node (node (lf 6241361933) (lf 109964250529850) (lf 6241361933) (lf 6241361933)) (node (lf 1564735) (lf 9297996769550045495326) (lf 1564735) (lf 1564735)) (node (lf 1053968771944571074) (lf 140747824168986) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 141304359002337))) (node (node (node (lf 13221568645) (lf 3195205) (lf 13221568645) (lf 13221568645)) (node (lf 15369412741) (lf 837756401773658142) (lf 15369412741) (lf 15369412741)) (node (lf 110514207752328) (lf 9150620990736868098106) (lf 110514207752328) (lf 110514207752328)) (node (lf 1941739) (lf 9445732846229017837588) (lf 1941739) (lf 1941739))) (node (node (lf 96767761850504) (lf 3359103) (lf 96767761850504) (lf 96767761850504)) (node (lf 130304007577741) (lf 1144050654458658936) (lf 130304007577741) (lf 130304007577741)) (node (lf 134704470204565) (lf 130851011411976) (lf 134704470204565) (lf 134704470204565)) (node (lf 958547) (lf 127556503011396) (lf 958547) (lf 958547))) (node (node (lf 84122774184073) (lf 954870333990141982) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515577) (lf 9371783744745506291740) (lf 1515577) (lf 1515577)) (node (lf 9298167940976811278492) (lf 7305703363693911605260) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 8389501021)) (node (node (lf 1302559) (lf 131954483134528) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 131954818482216) (lf 17114325179) (lf 17114325179)) (node (lf 134706081079493) (lf 108864805060676) (lf 134706081079493) (lf 134706081079493)) (lf 141303419248833))) (node (node (node (lf 13355901063) (lf 3359063) (lf 13355901063) (lf 13355901063)) (node (lf 15503515783) (lf 1008900884195442732) (lf 15503515783) (lf 15503515783)) (node (lf 1925327) (lf 9372062987713613070400) (lf 1925327) (lf 1925327)) (node (lf 132507057823949) (lf 140747824168986) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 46732801155093) (lf 107215269789760) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416622121) (lf 1144024266716463128) (lf 35737416622121) (lf 35737416622121)) (node (lf 122060220809366) (lf 8707655911099364409352) (lf 122060220809366) (lf 122060220809366)) (node (lf 7852564565) (lf 129755660517446) (lf 7852564565) (lf 7852564565))) (node (node (lf 85232590957988797898440714) (lf 878300894926897196) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416524441) (lf 9298113862040845713436) (lf 12416524441) (lf 12416524441)) (node (lf 140202699612375) (lf 129751768203276) (lf 140202699612375) (lf 140202699612375)) (lf 14093889002893577404510)) (node (node (lf 999903581552459926) (lf 131955624009812) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197744801) (lf 7084387488397454164012) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407143526599) (lf 1818718) (lf 131407143526599) (lf 131407143526599)) (lf 3326217))) (node (node (node (lf 110511187435657) (lf 3359079) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104447402121) (lf 1135009370343440442) (lf 128104447402121) (lf 128104447402121)) (node (lf 7449731143) (lf 136355549610104) (lf 7449731143) (lf 7449731143)) (node (lf 13503584176538450182222) (lf 8191345248612301635616) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 117110136316053) (lf 878300893584719896) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030833321) (lf 8264898035527627112476) (lf 132503030833321) (lf 132503030833321)) (node (lf 14967070931) (lf 96766418878476) (lf 14967070931) (lf 14967070931)) (node (lf 13872528070710125199416) (lf 129757271130206) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 51129505521691) (lf 1026927929101942830) (lf 51129505521691) (lf 51129505521691)) (node (lf 8389091381) (lf 9298194926834138529820) (lf 8389091381) (lf 8389091381)) (node (lf 6510321697) (lf 107762072190996) (lf 6510321697) (lf 6510321697)) (lf 1153061708313116862)) (node (node (lf 88521357598865) (lf 1135032463510175844) (lf 88521357598865) (lf 88521357598865)) (node (lf 1728707) (lf 9371954890327439704108) (lf 1728707) (lf 1728707)) (node (lf 1621361843598295080) (lf 130857722298476) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3178785)))) (node (node (node (node (lf 1597587) (lf 3359035) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624741008) (lf 837755302262030364) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 127007083520135) (lf 9298167918430513791028) (lf 127007083520135) (lf 127007083520135)) (node (lf 9150666052579048063144) (lf 108861583835156) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 918820095555379332) (lf 3252619) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3288702989) (lf 1144031962760986710) (lf 3288702989) (lf 3288702989)) (node (lf 51132995625029) (lf 8117197971152999383048) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192107185) (lf 129754184122416) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14429642887) (lf 1008913529384468508) (lf 14429642887) (lf 14429642887)) (node (lf 466983) (lf 8412526031313100505116) (lf 466983) (lf 466983)) (node (lf 139103322218715) (lf 7305604284502109274124) (lf 139103322218715) (lf 139103322218715)) (lf 16980598971)) (node (node (lf 86322065875085) (lf 1026927929907249210) (lf 86322065875085) (lf 86322065875085)) (node (lf 8523358271) (lf 6641611585233067819048) (lf 8523358271) (lf 8523358271)) (node (lf 64328745918533) (lf 122056528871456) (lf 64328745918533) (lf 64328745918533)) (lf 141304358904033))) (node (node (node (lf 1220741) (lf 3342661) (lf 1220741) (lf 1220741)) (node (lf 125356406538372) (lf 131951999713310) (lf 125356406538372) (lf 125356406538372)) (node (lf 127556839309448) (lf 131954818678848) (lf 127556839309448) (lf 127556839309448)) (node (lf 1925347) (lf 8560009910810986151962) (lf 1925347) (lf 1925347))) (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (node (lf 1360147564766552102) (lf 900805697581842456) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 1098995421161226388) (lf 7305577260705321746440) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007251) (lf 8560280149878373056580) (lf 2007251) (lf 2007251))) (node (node (lf 101715094446217) (lf 1035935127282958366) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543129) (lf 9371810766343270563868) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701915) (lf 8117450174931155845132) (lf 69825498701915) (lf 69825498701915)) (lf 139105067180253)) (node (node (lf 88521357615255) (lf 116561655914580) (lf 88521357615255) (lf 88521357615255)) (node (lf 9371810785588751483038) (lf 9298167911833444024360) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9003074085041039229124) (lf 127556503011396) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 9482770506746634698944))) (node (node (node (lf 22541666164743) (lf 3195229) (lf 22541666164743) (lf 22541666164743)) (node (lf 57727112241161) (lf 131953073455150) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053962173398220994) (lf 1144031966519083094) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 132507057627309) (lf 9445723842328297963546) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 83418980840616371454885892) (lf 123154966773771) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1369129474381430828) (lf 7084261378811794538524) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6376104027) (lf 8560172030501967134728) (lf 6376104027) (lf 6376104027)) (node (lf 16712114405) (lf 9445723866517553774662) (lf 16712114405) (lf 16712114405))) (node (node (lf 120409073885339) (lf 954870334929666092) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341787) (lf 8412724189696705167388) (lf 4228341787) (lf 4228341787)) (node (lf 8265145767599913156766) (lf 8560280119092047478796) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 14093889002892771967038)) (node (node (lf 53328528793625) (lf 1008923977362178134) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197630113) (lf 9150449846254446313516) (lf 141300197630113) (lf 141300197630113)) (node (lf 1071984270166999238) (lf 2097280) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3260685))) (node (node (node (lf 7379382255801213173892) (lf 3539303) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416524425) (lf 131954281414720) (lf 12416524425) (lf 12416524425)) (node (lf 16040845519) (lf 1144052857240010876) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735783) (lf 9445723845626832846880) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7822230220957885309074) (lf 954870333587488792) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106114751733905) (lf 9150341751067296202780) (lf 106114751733905) (lf 106114751733905)) (node (lf 16846119067) (lf 120955675049996) (lf 16846119067) (lf 16846119067)) (node (lf 141303956283625) (lf 140753058660456) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1946378253) (lf 878304193998700596) (lf 1946378253) (lf 1946378253)) (node (lf 4362510381) (lf 9298275991627431346204) (lf 4362510381) (lf 4362510381)) (node (lf 123710025212065) (lf 122055723565076) (lf 123710025212065) (lf 123710025212065)) (lf 70927023841377)) (node (node (lf 123705863954577) (lf 1135033563021803622) (lf 123705863954577) (lf 123705863954577)) (node (lf 1459221260487139394) (lf 9298276000423524368428) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 132506789404873) (lf 7231817312605183361044) (lf 132506789404873) (lf 132506789404873)) (lf 3375401))))) (node (node (node (node (node (lf 90117) (lf 3440943) (lf 90117) (lf 90117)) (node (lf 106113677893777) (lf 1144050657881211000) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377215173) (lf 7084387492795500675124) (lf 125908377215173) (lf 125908377215173)) (node (lf 136905372803301) (lf 8560009907512451268628) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 106507) (lf 3260781) (lf 106507) (lf 106507)) (node (lf 128104984289417) (lf 123158725263456) (lf 128104984289417) (lf 128104984289417)) (node (lf 22549364814) (lf 9298276029010826690656) (lf 22549364814) (lf 22549364814)) (node (lf 140203773485231) (lf 8191237171017337569328) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2080579607) (lf 878288799225069596) (lf 2080579607) (lf 2080579607)) (node (lf 8855301943827497320616) (lf 900814493943431196) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 68725718605909) (lf 140746884644876) (lf 68725718605909) (lf 68725718605909)) (node (lf 140754200461496) (lf 9445777921807710224476) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 51129505521685) (lf 1026927929504596020) (lf 51129505521685) (lf 51129505521685)) (node (lf 8389140509) (lf 9371720695450234617886) (lf 8389140509) (lf 8389140509)) (node (lf 1153045214564941984) (lf 107762474844186) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70926889590881))) (node (node (node (lf 4630585349) (lf 3277117) (lf 4630585349) (lf 4630585349)) (node (lf 15369347241) (lf 1008892088102420508) (lf 15369347241) (lf 15369347241)) (node (lf 8486466154191170060422) (lf 1080969476167958586) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 122055723565076) (lf 7449976939) (lf 7449976939))) (node (node (lf 97316510998665) (lf 3473785) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879686285) (lf 1144037460319125600) (lf 11879686285) (lf 11879686285)) (node (lf 12544308434414017740820) (lf 96766150443016) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141303419347121) (lf 8707908134668730171440) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 31338296188937) (lf 1144021518205829148) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564857) (lf 900822190524940316) (lf 1564857) (lf 1564857)) (node (lf 123709890928797) (lf 8707556834106585333772) (lf 123709890928797) (lf 123709890928797)) (lf 16846119099)) (node (node (lf 121506840682637) (lf 1144021520219095098) (lf 121506840682637) (lf 121506840682637)) (node (lf 8523341855) (lf 1080966176425066536) (lf 8523341855) (lf 8523341855)) (node (lf 15906676963) (lf 108863462883376) (lf 15906676963) (lf 15906676963)) (lf 141304224751809))) (node (node (node (lf 2617319431) (lf 3178833) (lf 2617319431) (lf 2617319431)) (node (lf 6912532515) (lf 109962438246440) (lf 6912532515) (lf 6912532515)) (node (lf 12175328519692063621130) (lf 9150593972437638709312) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1639378441399517284) (lf 8191237158922709663770) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 14161240211) (lf 107212853870620) (lf 14161240211) (lf 14161240211)) (node (lf 131404458762415) (lf 900818891721572376) (lf 131404458762415) (lf 131404458762415)) (node (lf 1540282755446358038) (lf 8117261021547782684680) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 2007157) (lf 8781650085962545086532) (lf 2007157) (lf 2007157))) (node (node (lf 828746454143238280) (lf 109964250382376) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526453) (lf 131954818383900) (lf 12953526453) (lf 12953526453)) (node (lf 69825364418591) (lf 108861046964236) (lf 69825364418591) (lf 69825364418591)) (lf 1153060609606975724)) (node (node (lf 122606218076311) (lf 16107765955) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362477601) (lf 9298275998224501112872) (lf 4362477601) (lf 4362477601)) (node (lf 13208364209916567371846) (lf 120959567364166) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3318163))) (node (node (node (lf 84122371432583) (lf 3490145) (lf 84122371432583) (lf 84122371432583)) (node (lf 10920940896786378440712) (lf 1135006071808557108) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14832738445) (lf 1035953272043389028) (lf 14832738445) (lf 14832738445)) (node (lf 9298240007368016167084) (lf 8707655924293503942688) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117108525670547) (lf 16107307019) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318524493969) (lf 9150296715071022415900) (lf 97318524493969) (lf 97318524493969)) (node (lf 6376087579) (lf 120955406614536) (lf 6376087579) (lf 6376087579)) (node (lf 16980549813) (lf 8781695123058330501190) (lf 16980549813) (lf 16980549813))) (node (node (lf 981886983952629915) (lf 1135014320024813612) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 137451705688218) (lf 8486529180390187106332) (lf 137451705688218) (lf 137451705688218)) (node (lf 1843297) (lf 8707863078881247084556) (lf 1843297) (lf 1843297)) (lf 141304358756543)) (node (node (lf 53330676293657) (lf 1035951072684589152) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933327044768) (lf 1144024268058640428) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1908841) (lf 140752253354076) (lf 1908841) (lf 1908841)) (lf 3375385)))) (node (node (node (node (lf 548871) (lf 3391797) (lf 548871) (lf 548871)) (node (lf 123705863905425) (lf 109961364504600) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412670170696942895236) (lf 9150422829054728552500) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835899561) (lf 8707655917696434176020) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1206988890263601156) (lf 3309935) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 15772115117) (lf 136352864796792) (lf 15772115117) (lf 15772115117)) (node (lf 14430150867) (lf 1117024664285020260) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762366017710) (lf 8117459201921619902512) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10671562903) (lf 837755296490422283) (lf 10671562903) (lf 10671562903)) (node (lf 1482805) (lf 1080958479038251036) (lf 1482805) (lf 1482805)) (node (lf 68725987057693) (lf 8117234002149041668108) (lf 68725987057693) (lf 68725987057693)) (lf 8523849851)) (node (node (lf 1946329101) (lf 1135014320561684532) (lf 1946329101) (lf 1946329101)) (node (lf 8388976669) (lf 9297969747952281223198) (lf 8388976669) (lf 8388976669)) (node (lf 6913024035) (lf 127553684439066) (lf 6913024035) (lf 6913024035)) (lf 14167680482238421270592))) (node (node (node (lf 9463472261) (lf 3522881) (lf 9463472261) (lf 9463472261)) (node (lf 12148121733) (lf 1116978479159509020) (lf 12148121733) (lf 12148121733)) (node (lf 128106595147913) (lf 1144024268998164538) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 8560280123490093989908) (lf 16040960235) (lf 16040960235))) (node (node (lf 87970662154376) (lf 3219847) (lf 87970662154376) (lf 87970662154376)) (node (lf 15906218125) (lf 138554572406908) (lf 15906218125) (lf 15906218125)) (node (lf 134705007206597) (lf 122054918258696) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153054011731837104) (lf 9445624786226239815748) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10330428900450345598984) (lf 878304192522305566) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564823) (lf 1080966175619760156) (lf 1564823) (lf 1564823)) (node (lf 9298167940976811344076) (lf 8117288045344570212364) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70926889492573)) (node (node (lf 990879889489084556) (lf 1008913531800387648) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 17114341567) (lf 9371810772940340330536) (lf 17114341567) (lf 17114341567)) (node (lf 134705812644037) (lf 127555160834096) (lf 134705812644037) (lf 134705812644037)) (lf 141303956250849))) (node (node (node (lf 10134560903) (lf 3342673) (lf 10134560903) (lf 10134560903)) (node (lf 15503532199) (lf 837764098355052588) (lf 15503532199) (lf 15503532199)) (node (lf 1925325) (lf 1135039060378615872) (lf 1925325) (lf 1925325)) (node (lf 139104396091627) (lf 120956614574106) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 29139004497941) (lf 107214061830190) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 8264979098121896673304) (lf 1450033) (lf 1450033)) (node (lf 118211661586583) (lf 7231916385199915925512) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131061) (lf 120959567364166) (lf 8121131061) (lf 8121131061))) (node (node (lf 32437673631771) (lf 131954482937896) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526441) (lf 8412670146501176623132) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862863) (lf 120955675049996) (lf 140202833862863) (lf 140202833862863)) (lf 1153060609204256988)) (node (node (lf 8191210140627843104918) (lf 1008922877850550356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96718788228421268019740704) (lf 8264952087519248678956) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407277777095) (lf 130855172161606) (lf 131407277777095) (lf 131407277777095)) (lf 3178761))) (node (node (node (lf 110512261111943) (lf 3391845) (lf 110512261111943) (lf 110512261111943)) (node (lf 11342766217) (lf 1008908580776837178) (lf 11342766217) (lf 11342766217)) (node (lf 647239) (lf 131956832010342) (lf 647239) (lf 647239)) (node (lf 9298240007367613317292) (lf 122056528871456) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117108525703317) (lf 138551552508028) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030849681) (lf 6420223628153316507676) (lf 132503030849681) (lf 132503030849681)) (node (lf 14832853203) (lf 140746616209416) (lf 14832853203) (lf 14832853203)) (node (lf 9298276040562678857908) (lf 129757136912476) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 18143888236565) (lf 109964250431534) (lf 18143888236565) (lf 18143888236565)) (node (lf 8389140539) (lf 9371972895929856196636) (lf 8389140539) (lf 8389140539)) (node (lf 8657838175) (lf 9445795892225754628108) (lf 8657838175) (lf 8657838175)) (lf 1153061709118554334)) (node (node (lf 88521357631641) (lf 1144037463741677664) (lf 88521357631641) (lf 88521357631641)) (node (lf 581699) (lf 9371909854331165917228) (lf 581699) (lf 581699)) (node (lf 66527500738601) (lf 129757942218856) (lf 66527500738601) (lf 66527500738601)) (lf 3162395)))) (node (node (node (node (lf 1597573) (lf 3473719) (lf 1597573) (lf 1597573)) (node (lf 8264866511433774596240) (lf 774704907478728732) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12027736546106338197510) (lf 9298023803242437673012) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132506789159081) (lf 8707745989688981749780) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 95118293082253) (lf 3424627) (lf 95118293082253) (lf 95118293082253)) (node (lf 15704998060) (lf 1135023663994601556) (lf 15704998060) (lf 15704998060)) (node (lf 14698569875) (lf 1144050660901109880) (lf 14698569875) (lf 14698569875)) (node (lf 9372022478413690945710) (lf 120958090969136) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14429642899) (lf 109964250284060) (lf 14429642899) (lf 14429642899)) (node (lf 16443154581) (lf 6862999529118679597084) (lf 16443154581) (lf 16443154581)) (node (lf 12839492374438441861148) (lf 9445399575458545303564) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 17114833147)) (node (node (lf 88521223397525) (lf 954870335869190202) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362592315) (lf 131954818400286) (lf 4362592315) (lf 4362592315)) (node (lf 1876069) (lf 96767761055776) (lf 1876069) (lf 1876069)) (lf 141304359002305))) (node (node (node (lf 10000375941) (lf 3227973) (lf 10000375941) (lf 10000375941)) (node (lf 98967590600836) (lf 954849992085504030) (lf 98967590600836) (lf 98967590600836)) (node (lf 1044945627757707400) (lf 1135039059975962682) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943843) (lf 9445777882225291624468) (lf 16040943843) (lf 16040943843))) (node (node (lf 792721505079361672) (lf 3383707) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 15906218125) (lf 1144052853481914492) (lf 15906218125) (lf 15906218125)) (node (lf 1098999269653364932) (lf 140746616209416) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1666398940121808978) (lf 129755526299716) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 88520954929289) (lf 963877533244899358) (lf 88520954929289) (lf 88520954929289)) (node (lf 3825639449) (lf 900825489059872796) (lf 3825639449) (lf 3825639449)) (node (lf 9298154428528259072156) (lf 96766418878476) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 114852675792889672658419804)) (node (node (lf 52229017165851) (lf 1116999922857476160) (lf 52229017165851) (lf 52229017165851)) (node (lf 12819226783) (lf 1117002670025932840) (lf 12819226783) (lf 12819226783)) (node (lf 16443613413) (lf 1605700) (lf 16443613413) (lf 16443613413)) (lf 9482770506747171700960))) (node (node (node (lf 13356032135) (lf 3408215) (lf 13356032135) (lf 13356032135)) (node (lf 1035923583082487942) (lf 131952939237420) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1794243) (lf 9372081002112122585152) (lf 1794243) (lf 1794243)) (node (lf 132507057823917) (lf 8191345245313766752282) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46732801187861) (lf 13423370384) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416605737) (lf 6346391615862070296604) (lf 35737416605737) (lf 35737416605737)) (node (lf 118211594469526) (lf 107761266884616) (lf 118211594469526) (lf 118211594469526)) (node (lf 7852564533) (lf 130855172161606) (lf 7852564533) (lf 7852564533))) (node (node (lf 102815008792731) (lf 878304193461829676) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622825) (lf 8265105201110486532124) (lf 16711622825) (lf 16711622825)) (node (lf 140202699579599) (lf 130851279847436) (lf 140202699579599) (lf 140202699579599)) (lf 14093889002893577404478)) (node (node (lf 1318945) (lf 1117009268907638868) (lf 1318945) (lf 1318945)) (node (lf 106115288670369) (lf 1080966176693501996) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526567) (lf 1900648) (lf 131407143526567) (lf 131407143526567)) (lf 3178765))) (node (node (node (lf 110512261177481) (lf 3408231) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416589993) (lf 1144016569598197818) (lf 12416589993) (lf 12416589993)) (node (lf 7449862223) (lf 138554572865660) (lf 7449862223) (lf 7449862223)) (node (lf 13503516619794991923246) (lf 8560280130087163756576) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117110136348821) (lf 878304192119652376) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751766673) (lf 8412471988117571960860) (lf 106114751766673) (lf 106114751766673)) (node (lf 16846151899) (lf 107761535320076) (lf 16846151899) (lf 16846151899)) (node (lf 1693423836756607032) (lf 130856782774366) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 15944730714125) (lf 131954482987054) (lf 15944730714125) (lf 15944730714125)) (node (lf 3959791645) (lf 1117024659453181980) (lf 3959791645) (lf 3959791645)) (node (lf 8657838113) (lf 108861583835156) (lf 8657838113) (lf 8657838113)) (lf 1148555359906676926)) (node (node (lf 106113677910169) (lf 1144039662764933220) (lf 106113677910169) (lf 106113677910169)) (node (lf 1859779) (lf 1080990365949673516) (lf 1859779) (lf 1859779)) (node (lf 132506789404901) (lf 140753327095916) (lf 132506789404901) (lf 132506789404901)) (lf 3326241)))) (node (node (node (node (lf 106662426886276) (lf 3391803) (lf 106662426886276) (lf 106662426886276)) (node (lf 8265006124671490523280) (lf 864776900026302492) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 127008023109831) (lf 1080989266974900276) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855486620552901755048) (lf 8560181044298291658772) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 918828891648401540) (lf 3375481) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7315267629) (lf 1035951069262037088) (lf 7315267629) (lf 7315267629)) (node (lf 46734814781461) (lf 8559919828922833928200) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419363561) (lf 130853695766576) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7895918115861830975622) (lf 1035935127148740636) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 466967) (lf 8486313007608072929308) (lf 466967) (lf 466967)) (node (lf 139103053766869) (lf 84671790792716) (lf 139103053766869) (lf 139103053766869)) (lf 17114816747)) (node (node (lf 121506572230805) (lf 1035935129162006586) (lf 121506572230805) (lf 121506572230805)) (node (lf 4228341791) (lf 6862999535715749363752) (lf 4228341791) (lf 4228341791)) (node (lf 13134604257418583777378) (lf 129753110380576) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 141304358904001))) (node (node (node (lf 13221666949) (lf 3162439) (lf 13221666949) (lf 13221666949)) (node (lf 125356406571140) (lf 1116979578671136798) (lf 125356406571140) (lf 125356406571140)) (node (lf 745551) (lf 1117002671636545600) (lf 745551) (lf 745551)) (node (lf 2056427) (lf 8707583863400931000346) (lf 2056427) (lf 2056427))) (node (node (lf 10403094675) (lf 3539327) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 9150287705672744402968) (lf 11879702695) (lf 11879702695)) (node (lf 9003002017000365523092) (lf 81372987424776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056419) (lf 8781641078763290329156) (lf 2056419) (lf 2056419))) (node (node (lf 101715631349897) (lf 1116999920575774750) (lf 101715631349897) (lf 101715631349897)) (node (lf 8120705081) (lf 954873082634993692) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701911) (lf 8191237151226128269324) (lf 69825498701911) (lf 69825498701911)) (lf 141304224719085)) (node (node (lf 105014166282395) (lf 117661167542358) (lf 105014166282395) (lf 105014166282395)) (node (lf 1581121) (lf 1080989266169593896) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 129755526299716) (lf 1892455) (lf 1892455)) (lf 9482770504547611443392))) (node (node (node (lf 1188963496369373188) (lf 3277149) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 31339370061833) (lf 837768496401563700) (lf 31339370061833) (lf 31339370061833)) (node (lf 14832738501) (lf 131956429357152) (lf 14832738501) (lf 14832738501)) (node (lf 139104127590605) (lf 7231916398394055458848) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 86321931657363) (lf 123154966773827) (lf 86321931657363) (lf 86321931657363)) (node (lf 1369129474381414440) (lf 7895918118056491204636) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 6241869907) (lf 8707745983091911983112) (lf 6241869907) (lf 6241869907)) (node (lf 16712114389) (lf 8560289158177139441734) (lf 16712114389) (lf 16712114389))) (node (node (lf 120407194820755) (lf 963877534184423468) (lf 120407194820755) (lf 120407194820755)) (node (lf 1414197357364863002) (lf 1080987066340999196) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 9371954918371161194654) (lf 8707854071681992327180) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304358985967)) (node (node (lf 53330676293663) (lf 131955758227542) (lf 53330676293663) (lf 53330676293663)) (node (lf 869299194036617376) (lf 9298023798844391161900) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1071984270166999206) (lf 122060555403356) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3293453))) (node (node (node (lf 7379454313395251101828) (lf 3309929) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15637881001) (lf 1116998270368809024) (lf 15637881001) (lf 15637881001)) (node (lf 130856783569094) (lf 1135039061720793172) (lf 130856783569094) (lf 130856783569094)) (node (lf 132507192058031) (lf 9445732852826087604256) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7822230218758660702340) (lf 1008913529116033048) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132504104607913) (lf 9297915703657241051164) (lf 132504104607913) (lf 132504104607913)) (node (lf 9224371956933029675162) (lf 122055186694156) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283577) (lf 130857722298476) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 51129237069837) (lf 878307492533633076) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362510365) (lf 9372062967922403770396) (lf 4362510365) (lf 4362510365)) (node (lf 141302345490593) (lf 127553281785876) (lf 141302345490593) (lf 141302345490593)) (lf 70927023841345)) (node (node (lf 123708011454623) (lf 136355549569144) (lf 123708011454623) (lf 123708011454623)) (node (lf 1459212463387459588) (lf 9372062976718496792620) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 132506789404841) (lf 84672327663636) (lf 132506789404841) (lf 132506789404841)) (lf 3408169))))) (node (node (node (node (node (lf 155653) (lf 3522863) (lf 155653) (lf 155653)) (node (lf 123705863938193) (lf 1144052856904466556) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377182341) (lf 8264979113515059462196) (lf 125908377182341) (lf 125908377182341)) (node (lf 132506789388489) (lf 7231916391796985692180) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 221195) (lf 3309933) (lf 221195) (lf 221195)) (node (lf 128105521160329) (lf 125357748519012) (lf 128105521160329) (lf 128105521160329)) (node (lf 2752608) (lf 9372063005305799114848) (lf 2752608) (lf 2752608)) (node (lf 140203773452463) (lf 8560172052492199690288) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5838675991) (lf 878294296783290396) (lf 5838675991) (lf 5838675991)) (node (lf 8855234388183685070992) (lf 7822194192156302082076) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 51133398294557) (lf 5682263784414951669772) (lf 51133398294557) (lf 51133398294557)) (node (lf 136905574121656) (lf 9445777922907221852254) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 2214830093) (lf 1035935128759353396) (lf 2214830093) (lf 2214830093)) (node (lf 3557138461) (lf 6862999530218191224862) (lf 3557138461) (lf 3557138461)) (node (lf 140752589668512) (lf 1261594) (lf 140752589668512) (lf 140752589668512)) (lf 70926889590849))) (node (node (node (lf 1409392645) (lf 3350935) (lf 1409392645) (lf 1409392645)) (node (lf 12148088965) (lf 1026906486611935260) (lf 12148088965) (lf 12148088965)) (node (lf 8486466157489704943750) (lf 9298023806540972556346) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960547) (lf 129752305074196) (lf 7449960547) (lf 7449960547))) (node (node (lf 97317584773261) (lf 3506553) (lf 97317584773261) (lf 97317584773261)) (node (lf 15906250925) (lf 131956697333860) (lf 15906250925) (lf 15906250925)) (node (lf 121510330785989) (lf 107761266884616) (lf 121510330785989) (lf 121510330785989)) (node (lf 141303419314353) (lf 108864805060676) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10330320810210796666888) (lf 878296495940796446) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1515687) (lf 8264979100320919928860) (lf 1515687) (lf 1515687)) (node (lf 139103322218701) (lf 9445426597056309575692) (lf 139103322218701) (lf 139103322218701)) (lf 9372081034554964132026)) (node (node (lf 121506572181645) (lf 109964250579008) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575611) (lf 9297996775047603634216) (lf 12953575611) (lf 12953575611)) (node (lf 15369789637) (lf 1441840) (lf 15369789637) (lf 15369789637)) (lf 141304224686305))) (node (node (node (lf 4764803079) (lf 3211601) (lf 4764803079) (lf 4764803079)) (node (lf 6912598055) (lf 1008898685172187176) (lf 6912598055) (lf 6912598055)) (node (lf 1695949) (lf 9298167925027583557696) (lf 1695949) (lf 1695949)) (node (lf 1639370194860933164) (lf 8707745992987516633114) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 945840594210685075) (lf 107212988088350) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 16040452263) (lf 8486313005409049673752) (lf 16040452263) (lf 16040452263)) (node (lf 1540278906820018198) (lf 8191047997842755108872) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 8389599349) (lf 9445732872617296904260) (lf 8389599349) (lf 8389599349))) (node (node (lf 828750302635278472) (lf 954870334661230632) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622761) (lf 1117002669220626460) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862875) (lf 8560181039900245147660) (lf 140202833862875) (lf 140202833862875)) (lf 1153060609606975708)) (node (node (lf 122608365592731) (lf 136352865214584) (lf 122608365592731) (lf 122608365592731)) (node (lf 8657575985) (lf 9372080988917983051816) (lf 8657575985) (lf 8657575985)) (node (lf 13208364209916567371814) (lf 122059079008326) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3514795))) (node (node (node (lf 92918464454791) (lf 3514795) (lf 92918464454791) (lf 92918464454791)) (node (lf 89464347826477860678582280) (lf 864793392700719162) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15906480269) (lf 131956697792612) (lf 15906480269) (lf 15906480269)) (node (lf 8855504637150434525356) (lf 107762877497376) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117110136283283) (lf 16107307075) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030849705) (lf 9297870667660967264284) (lf 132503030849705) (lf 132503030849705)) (node (lf 6107586587) (lf 122054918258696) (lf 6107586587) (lf 6107586587)) (node (lf 16443547861) (lf 9445777909713082318918) (lf 16443547861) (lf 16443547861))) (node (node (lf 981886983818403986) (lf 1144021519279570988) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362559541) (lf 1080989265364287516) (lf 4362559541) (lf 4362559541)) (node (lf 6510338141) (lf 9445732841830971326476) (lf 6510338141) (lf 6510338141)) (lf 140204578824415)) (node (node (lf 10625756950164884652056) (lf 131956429316192) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1153027619828400288) (lf 1080980470344876076) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 66527500755045) (lf 127558247841886) (lf 66527500755045) (lf 66527500755045)) (lf 3408153)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454617) (lf 131951597060120) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670172895966150788) (lf 9297996781644673400884) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474212521) (lf 107762072190996) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1206988891270258698) (lf 3482023) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12483674284) (lf 138551888052348) (lf 12483674284) (lf 12483674284)) (node (lf 14295916691) (lf 1135039062794535012) (lf 14295916691) (lf 14295916691)) (node (lf 8855513644349823500462) (lf 8191246178216592326704) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10268893319) (lf 837755297094647836) (lf 10268893319) (lf 10268893319)) (node (lf 1387172460663054356) (lf 9150359765465805717532) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 68725718556701) (lf 8559955859918876213260) (lf 68725718556701) (lf 68725718556701)) (lf 8389615723)) (node (node (lf 51129237020685) (lf 1144021519816441908) (lf 51129237020685) (lf 51129237020685)) (node (lf 11658630516849915559964) (lf 8486340030305348829214) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 15504023779) (lf 129752707727386) (lf 15504023779) (lf 15504023779)) (lf 141304359002361))) (node (node (node (lf 10000343173) (lf 3547567) (lf 10000343173) (lf 10000343173)) (node (lf 15369412781) (lf 1134992877669023772) (lf 15369412781) (lf 15369412781)) (node (lf 128106595131529) (lf 1080987068354265146) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726115) (lf 9445723839029763080212) (lf 15906726115) (lf 15906726115))) (node (node (lf 96766755176584) (lf 3391869) (lf 96766755176584) (lf 96766755176584)) (node (lf 11879686285) (lf 139654084034686) (lf 11879686285) (lf 11879686285)) (node (lf 121510330671253) (lf 127552476479496) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153054011731804336) (lf 120959433146436) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10330428900450345582600) (lf 878307491057238046) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1368215) (lf 9150422815860589019164) (lf 1368215) (lf 1368215)) (node (lf 8265136760400524181660) (lf 8560009903114404757516) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 8658067565)) (node (node (lf 990878240020267148) (lf 1026927930309902400) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819325103) (lf 1026930677478359080) (lf 12819325103) (lf 12819325103)) (node (lf 16443580645) (lf 129754184122416) (lf 16443580645) (lf 16443580645)) (lf 141303956250817))) (node (node (node (lf 11208302727) (lf 3391829) (lf 11208302727) (lf 11208302727)) (node (lf 11745419399) (lf 864785696119324716) (lf 11745419399) (lf 11745419399)) (node (lf 1695939) (lf 1144046259633373248) (lf 1695939) (lf 1695939)) (node (lf 139104127639781) (lf 127553684439066) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 46731190542357) (lf 107214464483380) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941189365801) (lf 8486340027006813945880) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976533143) (lf 96766150443016) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566565) (lf 122059079008326) (lf 8389566565) (lf 8389566565))) (node (node (lf 85232590831888008332066826) (lf 1116999921246863400) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526425) (lf 1080980469271134236) (lf 12953526425) (lf 12953526425)) (node (lf 123710025097375) (lf 122055186694156) (lf 123710025097375) (lf 123710025097375)) (lf 2089087)) (node (node (lf 999903581619609754) (lf 1026937276360065108) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 106115691323553) (lf 1080962878158569516) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777063) (lf 140750776959046) (lf 131407277777063) (lf 131407277777063)) (lf 3211529))) (node (node (node (lf 92919001325701) (lf 3457381) (lf 92919001325701) (lf 92919001325701)) (node (lf 15637749927) (lf 131953878761530) (lf 15637749927) (lf 15637749927)) (node (lf 778319) (lf 1117019164847833190) (lf 778319) (lf 778319)) (node (lf 1957999) (lf 127554087092256) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190661) (lf 139651064135806) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751766697) (lf 6862945485923151052828) (lf 106114751766697) (lf 106114751766697)) (node (lf 16846135515) (lf 81373255860236) (lf 16846135515) (lf 16846135515)) (node (lf 2039929) (lf 130856648556636) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236557) (lf 954870335063883822) (lf 18143888236557) (lf 18143888236557)) (node (lf 3959857197) (lf 1080990364875931676) (lf 3959857197) (lf 3959857197)) (node (lf 6510338081) (lf 84672327663636) (lf 6510338081) (lf 6510338081)) (lf 1153061709118554302)) (node (node (lf 88521357631633) (lf 131956697751652) (lf 88521357631633) (lf 88521357631633)) (node (lf 1614019) (lf 1080987067414741036) (lf 1614019) (lf 1614019)) (node (lf 1621361843598311524) (lf 130857453863016) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3195163)))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 1204359) (lf 1204359)) (node (lf 8265006124671624773784) (lf 783712106733486108) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 127008023060679) (lf 1144024268595511348) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835670185) (lf 8781532965983954173972) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 112711552868493) (lf 3473779) (lf 112711552868493) (lf 112711552868493)) (node (lf 15704998062) (lf 1008923973939626070) (lf 15704998062) (lf 15704998062)) (node (lf 8043744303020015894674) (lf 1144052859924365436) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192107241) (lf 122057602613296) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671546503) (lf 954870333855924252) (lf 10671546503) (lf 10671546503)) (node (lf 134152768102548) (lf 7084360458003596869660) (lf 134152768102548) (lf 134152768102548)) (node (lf 12839492372788973043740) (lf 5903651734897633214476) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 16980599019)) (node (node (lf 88521223397517) (lf 963877535123947578) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592303) (lf 1144024267119116318) (lf 4362592303) (lf 4362592303)) (node (lf 59930162520133) (lf 1310752) (lf 59930162520133) (lf 59930162520133)) (lf 141304358969585))) (node (node (node (lf 1155205) (lf 3260741) (lf 1155205) (lf 1155205)) (node (lf 125356406571176) (lf 963857191340261406) (lf 125356406571176) (lf 125356406571176)) (node (lf 1044945627757707400) (lf 9298276008120105762874) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16846282987) (lf 87971265249306) (lf 16846282987) (lf 16846282987))) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 6641530511643681980440) (lf 1433647) (lf 1433647)) (node (lf 990909030104334484) (lf 5682263782215928414216) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056437) (lf 130855037943876) (lf 2056437) (lf 2056437))) (node (node (lf 88520954912905) (lf 1008913529518686238) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120639541) (lf 7822284264148849655836) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976408625308) (lf 7305793435686459179020) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304224768237)) (node (node (lf 52228882915351) (lf 1135014321366990912) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325167) (lf 1144024267790204968) (lf 17114325167) (lf 17114325167)) (node (lf 15906676933) (lf 120959433146436) (lf 15906676933) (lf 15906676933)) (lf 9482770506747171700928))) (node (node (node (lf 891803995751907463) (lf 3473751) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 1384489) (lf 1135001673762045996) (lf 1384489) (lf 1384489)) (node (lf 1925315) (lf 131955624050772) (lf 1925315) (lf 1925315)) (node (lf 139104396091597) (lf 8560280126788628873242) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 83417800140907063963435012) (lf 116561319952468) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11215908654132681343016) (lf 6641539521041959993372) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 122060220711062) (lf 8117450172732132589576) (lf 122060220711062) (lf 122060220711062)) (node (lf 7852433461) (lf 140750776959046) (lf 7852433461) (lf 7852433461))) (node (node (lf 102814874558611) (lf 878307491996762156) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622809) (lf 1080981568782778396) (lf 16711622809) (lf 16711622809)) (node (lf 140202699579551) (lf 140746884644876) (lf 140202699579551) (lf 140202699579551)) (lf 14093889002893577273406)) (node (node (lf 18144022470681) (lf 1135023667417153620) (lf 18144022470681) (lf 18144022470681)) (node (lf 141300197695665) (lf 9297996777246626889772) (lf 141300197695665) (lf 141300197695665)) (node (lf 127008828350631) (lf 1933420) (lf 127008828350631) (lf 127008828350631)) (lf 3195149))) (node (node (node (lf 110512261243017) (lf 3424615) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879653513) (lf 109964048859200) (lf 11879653513) (lf 11879653513)) (node (lf 14966972615) (lf 139654084493438) (lf 14966972615) (lf 14966972615)) (node (lf 13503584176538449985582) (lf 8707854082677108604960) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 6641530511650192507012) (lf 878307490654584856) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607917) (lf 8486258964412544385052) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967070875) (lf 108861046964236) (lf 14967070875) (lf 14967070875)) (node (lf 1693419988130267192) (lf 140752387571806) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 1946378261) (lf 1116999921649516590) (lf 1946378261) (lf 1946378261)) (node (lf 8389091373) (lf 1135039057962696732) (lf 8389091373) (lf 8389091373)) (node (lf 12987084341976450695200) (lf 1212436) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2105473)) (node (node (lf 123705863954585) (lf 131956831969382) (lf 123705863954585) (lf 123705863954585)) (node (lf 1613893) (lf 1117024660526923820) (lf 1613893) (lf 1613893)) (node (lf 128108608659657) (lf 140753461313646) (lf 128108608659657) (lf 128108608659657)) (lf 3457315)))) (node (node (node (node (lf 1089541) (lf 3440955) (lf 1089541) (lf 1089541)) (node (lf 159435763007523) (lf 109961632940060) (lf 159435763007523) (lf 159435763007523)) (node (lf 8486466157489772093634) (lf 9150620987438333214772) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9150666052579047833768) (lf 8707754996888236507156) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 918828892453732493) (lf 3408249) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 59926672416781) (lf 131956428898400) (lf 59926672416781) (lf 59926672416781)) (node (lf 64327672045637) (lf 9445363544462503018504) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303419363505) (lf 140749300564016) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1253401) (lf 131954482839580) (lf 1253401) (lf 1253401)) (node (lf 516119) (lf 1080962877084827676) (lf 516119) (lf 516119)) (node (lf 121510733455517) (lf 8117261023746805940236) (lf 121510733455517) (lf 121510733455517)) (lf 17114816731)) (node (node (lf 121506572230797) (lf 131954483085370) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523341883) (lf 7084360464600666636328) (lf 8523341883) (lf 8523341883)) (node (lf 128108474425541) (lf 130852622024736) (lf 128108474425541) (lf 128108474425541)) (lf 141304358772929))) (node (node (node (lf 1613957) (lf 3227975) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 1134993977180651550) (lf 1368103) (lf 1368103)) (node (lf 876623) (lf 1135017070146060352) (lf 876623) (lf 876623)) (node (lf 1941613) (lf 96767358402586) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 3309953) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 9297861658262689251352) (lf 12819243183) (lf 12819243183)) (node (lf 1098999269653250196) (lf 8117233999950018412552) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056403) (lf 9445723865418042146884) (lf 2056403) (lf 2056403))) (node (node (lf 6789122479188201341064) (lf 1135014319085289502) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3825541145) (lf 1008916278163537948) (lf 3825541145) (lf 3825541145)) (node (lf 53332690001951) (lf 8560172032700990390284) (lf 53332690001951) (lf 53332690001951)) (lf 141304224719069)) (node (node (lf 122606352326811) (lf 123158725681248) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592305) (lf 1080990365681238056) (lf 4362592305) (lf 4362592305)) (node (lf 57731273482311) (lf 130855037943876) (lf 57731273482311) (lf 57731273482311)) (lf 9482761497348356702400))) (node (node (node (lf 1188972292462395396) (lf 3342685) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 57727649128457) (lf 864790094165835828) (lf 57727649128457) (lf 57727649128457)) (node (lf 15906480325) (lf 1117015866312949856) (lf 15906480325) (lf 15906480325)) (node (lf 139104127590573) (lf 96767761055776) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516071190675) (lf 123158389719136) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783085) (lf 8264852999531353325596) (lf 106114751783085) (lf 106114751783085)) (node (lf 8255152219) (lf 108860778528776) (lf 8255152219) (lf 8255152219)) (node (lf 16712114357) (lf 8707863110767084290118) (lf 16712114357) (lf 16712114357))) (node (node (lf 120409073901723) (lf 1008913530458210348) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325083) (lf 9150593952646429409308) (lf 12819325083) (lf 12819325083)) (node (lf 9371954918371161129118) (lf 8781641047976964751372) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358985951)) (node (node (lf 35736342732825) (lf 1135024766928781398) (lf 35736342732825) (lf 35736342732825)) (node (lf 1153027620231119024) (lf 9371810775139363586092) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1044962122311188646) (lf 127558113624156) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3326221))) (node (node (node (lf 7379454317793297612932) (lf 3441003) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15637749897) (lf 1135012668878323776) (lf 15637749897) (lf 15637749897)) (node (lf 22549364814) (lf 1117024664016584800) (lf 22549364814) (lf 22549364814)) (node (lf 140203907735759) (lf 7305793455477668479024) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7822230220957683957892) (lf 1026927927625547800) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030800529) (lf 6641602571436743295004) (lf 132503030800529) (lf 132503030800529)) (node (lf 1810525) (lf 127552744914956) (lf 1810525) (lf 1810525)) (node (lf 141303956185273) (lf 140753327095916) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6241361947) (lf 109964250480692) (lf 6241361947) (lf 6241361947)) (node (lf 8389140533) (lf 9372080982320913285148) (lf 8389140533) (lf 8389140533)) (node (lf 141302345474209) (lf 129752305074196) (lf 141302345474209) (lf 141302345474209)) (lf 70927023808609)) (node (node (lf 88521223381137) (lf 138554572824700) (lf 88521223381137) (lf 88521223381137)) (node (lf 1459221259480481796) (lf 9372080991117006307372) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136904835915977) (lf 8117261028144852451348) (lf 136904835915977) (lf 136904835915977)) (lf 3424553))))) (node (node (node (node (node (lf 90119) (lf 3211569) (lf 90119) (lf 90119)) (node (lf 123708011454621) (lf 702645114417414168) (lf 123708011454621) (lf 123708011454621)) (node (lf 7822338331541218279556) (lf 8486340042399976734772) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132506789388457) (lf 96766955749396) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1155085) (lf 3342701) (lf 1155085) (lf 1155085)) (node (lf 8560118009301034123400) (lf 126457260146790) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5839167571) (lf 9372081019704308629600) (lf 5839167571) (lf 5839167571)) (node (lf 140203773255855) (lf 8707746005082144538672) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 5838725143) (lf 878297595318222876) (lf 5838725143) (lf 5838725143)) (node (lf 8855301943827497287824) (lf 7895981168451274506268) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 68725987057749) (lf 5903624713299868942348) (lf 68725987057749) (lf 68725987057749)) (node (lf 140754200363192) (lf 8781713150650979549278) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 51129505521677) (lf 131954483036212) (lf 51129505521677) (lf 51129505521677)) (node (lf 8389042221) (lf 8486313008707584557086) (lf 8389042221) (lf 8389042221)) (node (lf 140752589652128) (lf 120956614574106) (lf 140752589652128) (lf 140752589652128)) (lf 70926889394241))) (node (node (node (lf 4630618117) (lf 3375425) (lf 4630618117) (lf 4630618117)) (node (lf 15369412777) (lf 1035913685866692636) (lf 15369412777) (lf 15369412777)) (node (lf 128106595147973) (lf 1008916280176803898) (lf 128106595147973) (lf 128106595147973)) (node (lf 8255299691) (lf 130851816718356) (lf 8255299691) (lf 8255299691))) (node (node (lf 97317584773257) (lf 3539321) (lf 97317584773257) (lf 97317584773257)) (node (lf 1417357) (lf 131956831551590) (lf 1417357) (lf 1417357)) (node (lf 121510330785941) (lf 1114120) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153054011731837160) (lf 8560181070686570725444) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10330428900450345598996) (lf 878297595452440606) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515671) (lf 8412553052910864777244) (lf 1515671) (lf 1515671)) (node (lf 139103322218653) (lf 6493974566855176880140) (lf 139103322218653) (lf 139103322218653)) (lf 2072701)) (node (node (lf 720662262378037388) (lf 954870336271843392) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953575599) (lf 8265006128515753967656) (lf 12953575599) (lf 12953575599)) (node (lf 130307766132933) (lf 120958090969136) (lf 130307766132933) (lf 130307766132933)) (lf 141304224686273))) (node (node (node (lf 4764917767) (lf 3244369) (lf 4764917767) (lf 4764917767)) (node (lf 11745435815) (lf 131952670801960) (lf 11745435815) (lf 11745435815)) (node (lf 1679555) (lf 9371954901322555981888) (lf 1679555) (lf 1679555)) (node (lf 1639378441399517228) (lf 8781532969282489057306) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1220629) (lf 107213659177000) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 9297969744653746339864) (lf 16040583343) (lf 16040583343)) (node (lf 122609976631495) (lf 87970057289736) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131109) (lf 9445777908613570691140) (lf 8121131109) (lf 8121131109))) (node (node (lf 828750302635262088) (lf 1026927928699289640) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416622745) (lf 1135017067730141212) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862871) (lf 8707754992490189996044) (lf 140202833862871) (lf 140202833862871)) (lf 1153060609606910172)) (node (node (lf 855771900802187414) (lf 138551888470140) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8657575969) (lf 6862999537914772619308) (lf 8657575969) (lf 8657575969)) (node (lf 13208337187768711561254) (lf 127556637229126) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3547567))) (node (node (node (lf 92919001325703) (lf 3539297) (lf 92919001325703) (lf 92919001325703)) (node (lf 10920940896786848227336) (lf 109963646206010) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1062970472097415308) (lf 1117018065336205412) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298240007368015970476) (lf 8560181050895361425440) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 86321931657349) (lf 16107724944) (lf 86321931657349) (lf 86321931657349)) (node (lf 106114751783057) (lf 9371657643955939688476) (lf 106114751783057) (lf 106114751783057)) (node (lf 8255135771) (lf 129751499767816) (lf 8255135771) (lf 8255135771)) (node (lf 16443547829) (lf 122060555403356) (lf 16443547829) (lf 16443547829))) (node (node (lf 981886983952621714) (lf 878300895061114926) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362559533) (lf 9150611967044938924060) (lf 4362559533) (lf 4362559533)) (node (lf 70925010329693) (lf 8781695091172493295628) (lf 70925010329693) (lf 70925010329693)) (lf 140204578824383)) (node (node (lf 10625756967207516225564) (lf 1117015865977405536) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1597507) (lf 8265105209906579554348) (lf 1597507) (lf 1597507)) (node (lf 57731273498665) (lf 129757271130206) (lf 57731273498665) (lf 57731273498665)) (lf 3490073)))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 1106053) (lf 1106053)) (node (lf 123708011454609) (lf 711654512695427100) (lf 123708011454609) (lf 123708011454609)) (node (lf 1630279) (lf 8265006135112823734324) (lf 1630279) (lf 1630279)) (node (lf 136905372803273) (lf 8117450179329202356244) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9887652997285959254020) (lf 3359091) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15704899756) (lf 139651399680126) (lf 15704899756) (lf 15704899756)) (node (lf 14698602707) (lf 1117024664419237990) (lf 14698602707) (lf 14698602707)) (node (lf 9372026984762365821102) (lf 8560181059691454447664) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14429659287) (lf 878304192388087836) (lf 14429659287) (lf 14429659287)) (node (lf 12416622741) (lf 9371720694350722990108) (lf 12416622741) (lf 12416622741)) (node (lf 12839492374438441861204) (lf 8707529812508821061644) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8389615675)) (node (node (lf 6241361941) (lf 878307492936286266) (lf 6241361941) (lf 6241361941)) (node (lf 11658900736126495391772) (lf 1080966175753977886) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 15772459235) (lf 130852219371546) (lf 15772459235) (lf 15772459235)) (lf 141304359002353))) (node (node (node (lf 1122437) (lf 3178821) (lf 1122437) (lf 1122437)) (node (lf 15369347205) (lf 1144000076923781148) (lf 15369347205) (lf 15369347205)) (node (lf 127556839325892) (lf 1080989267377553466) (lf 127556839325892) (lf 127556839325892)) (node (lf 16846266603) (lf 8560289130689348747284) (lf 16846266603) (lf 16846266603))) (node (node (lf 96767761850508) (lf 3416479) (lf 96767761850508) (lf 96767761850508)) (node (lf 15906250925) (lf 1135043455203901560) (lf 15906250925) (lf 15906250925)) (node (lf 134705007206549) (lf 129751499767816) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153054011597586608) (lf 122058944790596) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 88520954929301) (lf 109964250300446) (lf 88520954929301) (lf 88520954929301)) (node (lf 104465954029718) (lf 9297996768450533867548) (lf 104465954029718) (lf 104465954029718)) (node (lf 9298167940976811344028) (lf 8707583855704349605900) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 8658067549)) (node (node (lf 990879889489035404) (lf 1035935129564659776) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12819325087) (lf 1035937876733116456) (lf 12819325087) (lf 12819325087)) (node (lf 15638241477) (lf 130853695766576) (lf 15638241477) (lf 15638241477)) (lf 141303956119745))) (node (node (node (lf 13355786375) (lf 3490133) (lf 13355786375) (lf 13355786375)) (node (lf 15503581351) (lf 109962706681900) (lf 15503581351) (lf 15503581351)) (node (lf 1794255) (lf 9298276011418640646208) (lf 1794255) (lf 1794255)) (node (lf 139104396091621) (lf 129752707727386) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 29138736029701) (lf 107214867136570) (lf 29138736029701) (lf 29138736029701)) (node (lf 35737416622125) (lf 9297996766251510611992) (lf 35737416622125) (lf 35737416622125)) (node (lf 122060220809414) (lf 8117360100739585015816) (lf 122060220809414) (lf 122060220809414)) (node (lf 8389566549) (lf 127556637229126) (lf 8389566549) (lf 8389566549))) (node (node (lf 85232590957989897477251082) (lf 1135014319756378152) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711688377) (lf 9150539909450900865052) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862815) (lf 127552744914956) (lf 140202833862815) (lf 140202833862815)) (lf 70927023726687)) (node (node (lf 999903581619609750) (lf 1035944475614822484) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 141300197744817) (lf 9297969755648862617644) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608413863) (lf 1802332) (lf 128108608413863) (lf 128108608413863)) (lf 3227913))) (node (node (node (lf 92919001391241) (lf 3539301) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121824393) (lf 1116994971833925690) (lf 97318121824393) (lf 97318121824393)) (node (lf 909391) (lf 1144040762612105318) (lf 909391) (lf 909391)) (node (lf 69826438291503) (lf 129753110380576) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117108257235077) (lf 878287699444989976) (lf 117108257235077) (lf 117108257235077)) (node (lf 97318390276241) (lf 900812294920142876) (lf 97318390276241) (lf 97318390276241)) (node (lf 14832853147) (lf 87970325725196) (lf 14832853147) (lf 14832853147)) (node (lf 1693423836756607080) (lf 140752253354076) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 2214830107) (lf 1008913530592428078) (lf 2214830107) (lf 2214830107)) (node (lf 3959857181) (lf 9150620974244193681436) (lf 3959857181) (lf 3959857181)) (node (lf 8657838173) (lf 96766955749396) (lf 8657838173) (lf 8657838173)) (lf 1153061709118423230)) (node (node (lf 106113677910173) (lf 1117018065000661092) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630403) (lf 9298167914032467279916) (lf 1630403) (lf 1630403)) (node (lf 1621353597059760168) (lf 140753058660456) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3440927)))) (node (node (node (node (lf 1597575) (lf 3522871) (lf 1597575) (lf 1597575)) (node (lf 8265006124671624773776) (lf 810733704497758236) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 118210990497927) (lf 1080987067951611956) (lf 118210990497927) (lf 118210990497927)) (node (lf 9150666052579048063176) (lf 9445615752638705991700) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 774704907479523460) (lf 3506547) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1417261) (lf 131955757809750) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 76974940848136) (lf 1744981) (lf 1744981)) (node (lf 141303419363565) (lf 127555160834096) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14429708439) (lf 963877533110681628) (lf 14429708439) (lf 14429708439)) (node (lf 516153) (lf 900818891990007836) (lf 516153) (lf 516153)) (node (lf 12839492374438441811996) (lf 7231817308207136849932) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 16980599003)) (node (node (lf 121506840682651) (lf 1008913531397734458) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362592287) (lf 1135039058096914462) (lf 4362592287) (lf 4362592287)) (node (lf 59930430971973) (lf 120957017227296) (lf 59930430971973) (lf 59930430971973)) (lf 141304358969537))) (node (node (node (lf 13221601413) (lf 3293509) (lf 13221601413) (lf 13221601413)) (node (lf 125355869667460) (lf 1008893187614048286) (lf 125355869667460) (lf 125355869667460)) (node (lf 127556839325832) (lf 1008916280579457088) (lf 127556839325832) (lf 127556839325832)) (node (lf 1958123) (lf 8117288053041151606810) (lf 1958123) (lf 1958123))) (node (node (lf 1812111379) (lf 3441023) (lf 1812111379) (lf 1812111379)) (node (lf 1360121175547961382) (lf 6862891440528599253016) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 1098999269653364884) (lf 5903624711100845686792) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007267) (lf 140750642741316) (lf 2007267) (lf 2007267))) (node (node (lf 101715631349909) (lf 1026927928028200990) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362543145) (lf 7896071240443822080028) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 107761535320076) (lf 1826911) (lf 1826911)) (lf 141304224768221)) (node (node (lf 86441664369572614550798358) (lf 1144021520621748288) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325151) (lf 1080987067146305576) (lf 17114325151) (lf 17114325151)) (node (lf 16443547845) (lf 122058944790596) (lf 16443547845) (lf 16443547845)) (lf 9482770506747171569856))) (node (node (node (lf 1122313) (lf 3490135) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 109962840899630) (lf 26940786663433) (lf 26940786663433)) (node (lf 1925339) (lf 1144030867007455316) (lf 1925339) (lf 1925339)) (node (lf 139104396091565) (lf 8781641055673546145818) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 83418980732527781374738436) (lf 117660831580246) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1369121227842879528) (lf 6862900449926877265948) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 999917328870719638) (lf 8191237149027105013768) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980582645) (lf 8560280150977884684358) (lf 16980582645) (lf 16980582645))) (node (node (lf 120407060603027) (lf 109964250415148) (lf 120407060603027) (lf 120407060603027)) (node (lf 1531963) (lf 9371909845535072895004) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161194702) (lf 8191345237617185357836) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 115457138711704186097745982)) (node (node (lf 35736342749209) (lf 1144030866671910996) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197695649) (lf 8265006130714777223212) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407143297191) (lf 1949806) (lf 131407143297191) (lf 131407143297191)) (lf 3244301))) (node (node (node (lf 6198790635083801870468) (lf 3457383) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15637815465) (lf 1008911879311720512) (lf 15637815465) (lf 15637815465)) (node (lf 16040714439) (lf 1144050658216755320) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735787) (lf 8781641058972081029152) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7822122132367603810436) (lf 109964250251288) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030833297) (lf 1080956280014962716) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569883) (lf 1146892) (lf 14698569883) (lf 14698569883)) (node (lf 1693423836756508728) (lf 130857453863016) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 51129237069845) (lf 1135014320159031342) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389091357) (lf 1144046257217454108) (lf 8389091357) (lf 8389091357)) (node (lf 141302345490653) (lf 120956211920916) (lf 141302345490653) (lf 141302345490653)) (lf 70927023841401)) (node (node (lf 106113677910161) (lf 1117019164512288870) (lf 106113677910161) (lf 106113677910161)) (node (lf 55531042021381) (lf 1135039059036438572) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108608659625) (lf 6493947549655459119124) (lf 128108608659625) (lf 128108608659625)) (lf 3522851)))) (node (node (node (node (lf 872488965) (lf 3178813) (lf 872488965) (lf 872488965)) (node (lf 12148121769) (lf 954848892573876252) (lf 12148121769) (lf 12148121769)) (node (lf 7896134315035445444742) (lf 1135039059573309492) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150666052578913616040) (lf 9445624759837960749076) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 918828892453707908) (lf 3424633) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7315234829) (lf 1117015862554853472) (lf 7315234829) (lf 7315234829)) (node (lf 51132995510293) (lf 81372987424776) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303419347177) (lf 8191345257408394657840) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13745439023113) (lf 1116999920441557020) (lf 13745439023113) (lf 13745439023113)) (node (lf 319511) (lf 9150395794262824747036) (lf 319511) (lf 319511)) (node (lf 139103053766813) (lf 8191048000041778364428) (lf 139103053766813) (lf 139103053766813)) (lf 17114816699)) (node (node (lf 88521223348365) (lf 1116999922454822970) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228243487) (lf 8486313014205142695976) (lf 4228243487) (lf 4228243487)) (node (lf 15638241507) (lf 140748226822176) (lf 15638241507) (lf 15638241507)) (lf 141304224751857))) (node (node (node (lf 1105927) (lf 3162443) (lf 1105927) (lf 1105927)) (node (lf 3154452519) (lf 1144001176435408926) (lf 3154452519) (lf 3154452519)) (node (lf 647179) (lf 1144024269400817728) (lf 647179) (lf 647179)) (node (lf 68726792478765) (lf 107762474844186) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10403111059) (lf 107214463729675) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 1080958478769815576) (lf 16040468655) (lf 16040468655)) (node (lf 1761367) (lf 7231817306008113594376) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 8560289157077627813956) (lf 1859795) (lf 1859795))) (node (node (lf 720660063086346376) (lf 1144021518340046878) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8120639529) (lf 1026930676673052700) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701903) (lf 8781532961585907662860) (lf 69825498701903) (lf 69825498701903)) (lf 141304224653533)) (node (node (lf 122606352326807) (lf 125357748936804) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362543153) (lf 1117024660258488360) (lf 4362543153) (lf 4362543153)) (node (lf 61029942616135) (lf 140750642741316) (lf 61029942616135) (lf 61029942616135)) (lf 3195139))) (node (node (node (lf 1188972293469052934) (lf 3318163) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 10920940896786848227366) (lf 109963243552820) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 13758931085) (lf 1135030264822464608) (lf 13758931085) (lf 13758931085)) (node (lf 130307497500845) (lf 8117360113933724549152) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117108257235091) (lf 125357412974692) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318524526737) (lf 8412426952121298173980) (lf 97318524526737) (lf 97318524526737)) (node (lf 6241869851) (lf 8560181037701221892104) (lf 6241869851) (lf 6241869851)) (node (lf 16980549861) (lf 8781650087062056714310) (lf 16980549861) (lf 16980549861))) (node (node (lf 837756402579759250) (lf 131954482970668) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 138001528610971) (lf 9298167905236374257692) (lf 138001528610971) (lf 138001528610971)) (node (lf 9371954918370892693662) (lf 9445723834631716569100) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304358887647)) (node (node (lf 53328528777241) (lf 1144031966183538774) (lf 53328528777241) (lf 53328528777241)) (node (lf 1153027620231119008) (lf 1008916279237279788) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1071984270166769830) (lf 129757136912476) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3195157))) (node (node (node (lf 7379454317793767399558) (lf 3178861) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 101716705222793) (lf 1144019868133081152) (lf 101716705222793) (lf 101716705222793)) (node (lf 22549364814) (lf 1135039062526099552) (lf 22549364814) (lf 22549364814)) (node (lf 140203907735727) (lf 107763951239216) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7822230220957885309060) (lf 131954482806808) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132504104607889) (lf 6862963500321660567580) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332555817045) (lf 129751768203276) (lf 53332555817045) (lf 53332555817045)) (node (lf 140754200461544) (lf 8560289170271767347292) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 18143888187405) (lf 954870335466537012) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362444829) (lf 7895981169550786134046) (lf 4362444829) (lf 4362444829)) (node (lf 140752589668572) (lf 130851816718356) (lf 140752589668572) (lf 140752589668572)) (lf 70927023808577)) (node (node (lf 106113677893785) (lf 139654084452478) (lf 106113677893785) (lf 106113677893785)) (node (lf 11953940565910645915652) (lf 8486313017503677579310) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136904835915945) (lf 87970862596116) (lf 136904835915945) (lf 136904835915945)) (lf 3457321))))))
set_option maxRecDepth 524288 in
private def p30791 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f7641287dca0af0a9c04f48599156216243ac875114222da441c8831e8a144a82ac63708b1414e1538232a09f13a43af904ea0a313a4827c5770ab9413631b828ea09706242895049908a1212822c3ed08be00dc82250478ae61212822c5af081140f605d874aa073007c43d50358c6e0a52819c4f502c140c60d18098a043007c0454885a03e212243dc43d2061201613c807c8eaf21ec1fe414fa072053c2b78dd88e53007c02e414f829e0d662358dc0829f409c22484450ac6053c2ab875f06b241120a7cdb308b6053c21fc5711b9d053e6d99027208a4084237843f087a10ec2b1814f206a40cc3988efa86b3408423788052069053e22d8563089211143af855d100a0d640bc814e86b3365c0de8d86829f10ec21f84450892158c3af855d036222140a4845b08da11bc21e88051bbe0a7c323808d0e521f6c3e9885f115220243f5814f06b21d5a402c43f087a40bc6ea47578ebe116c04387751bbe0a7c323836b0eae365c3af845b1b4e40f41ec869d082a30e23abc44b088a0b6416d82b5047e1a4c15c8415100a20b445d8757187e2d240f781aaa08b33dc22f8db2a08715c473250418ebe157281fc03100f940f681b8ddd089611143498689056a1a746d3829d1ea632a481dc04f0852108281ccdcf08b636ca81bc44b088a1a6c2e58688a06b36f422d8de0a067112c22484451bae1d7c2ae81b11b2a37540de8d8502f622143238297053a36947f5c2bf051d221643f88851152217c3f587db1fd540c6815808aa05f1cc414f81910c8e3ca4046502d87a20f5c197502b9e52191a814cee70ae239aa813c46d1ba14096236846f1de53d4e00f825d1ea5408e3de867f0f6d408622e8db2a03f217c4044fe7804e3f9a80ec0112037119404f501987de3c94210842308ea006c24884d0a02f00ec22d84ad080d3d0e2308f42a02b01ec03c83510281404e1208f0ca02315c4242500f90be2212806c45f013d157e01e840a8ab7157c227855aa01719f433b8458a013044c2684fad87623eb2803c353050d40160749003868e0c52800c327064607427ffc83110893ff6013808b1ff711fc7fcc7dd104a212a7e7c3ab07b91f3e44c87ce91633f3c4584ff7915622027fac3ab0f360f8a7f9c3270646071a459c8b311613fc610383e09fdf080c1f04fed9fca022a7f5c089000a0532418c8ab10613f9e7f380889fd318547b74fe787f63f963ee882510712036450880c903322cc40c4fe38bf63f8612585dc9f530d4c7d44fdf8c161c020dbc39b02960d0408181b69fbb0d4c36b86110e013f6e1da868c9f771b7c7dd485186960eac17d83dc90231b2479386f50fdf3f3c42841b7836e0c8440887ee9fb3063c68e4fd78e261daa7eacfc702513f4e1a18fd18dc60c52407c3210dea203c7e7c8b311353f0e19f8fc28fff22343ff4fcd8cae1d1a44fc8a1113d3f2e36f87449f9304ac7e3c7c511493f1630286ae9f8709947e0c6f51f7f1ffc44688a29f7b0d0c18a4fbb8c9e1d0a0e6c80b113907260e4832b03993ee617b86ae9f6f1b8c3a2482b8dc61c4c3a247c78f8e20aa7dac58d0b7121de44688769f671b741a48700911f22bc3f247c98f92223c3594fb19f421f8a7d7c58d0bb9202e457880a9f5b1c7c3b74fab8f92203c19047fd905222843fe4871916621c2799c3211e661f8a7d4c6d70e011f9e38986c08f8b1f143f34fa78e3e1b027d2c87111661f8a7d1c87111661fe27d0c8b310a13e7e389876c9f3b18c41474f9b8342086a3f0c8890fc11d2e27781608e8f1d2c35a8746973b0cec19a8b9c9f33043c7cbc48b09a12eae36c8f5e97531b843a443e5872a0f2c1908f33104d051e35a86bd096d04fe0a38327027d0f861f2832307c12e9e5d58ba70efa2ea27cac3530db61c12648cc4919221dec6494f93834212b42964f91837a3e3e05d81609f1b068c7c5c03701313e2637285b89f0f0eac3b74f8586a20a1a7c1c19f1f0300cc04c4f7f869a07cc0a243d587aa0f3c197487b906e17bc3e1c7c310f53df61598465006a026a419c89910653dee1a582871ef30ca41ee4f7788c600cc0d280989eeb0d3c3834f1f806e3c7a7b9c3211007200c408c8a1102110861f784209ee300dc22f809a9edf0d4c3834f639ec60cac3b84f6d8cee116424785510e3a12f6268832b0edd12d625a86b909793dae35a86bd09653da6156809a9ecf043c0a24f6582223c927b1c4d10d7a1daa7b0c24b0bbd3d7e1a987049ebb0d543834f5b86aa1c127acc24f1eaf16342ed4f558db21bfa7a9c08b05ae3d463ea88ab100d3d3e15f868c9e9b0fa42cb802307f91f0604587d70f8220cc1fe4f4b8b2e19127a4c34307bd3d1e3ec8f459112216a7a1c63108b13d0615586649e7f13c43604f3d89ea1162045c08301153cee022805c9e731b5c3814f37850601ea79ac34d07c5214e26186b310a622bc448483b915220ea799c8b3101d3cc613a807a9e5f09f403d40e7876e1c4c0734f2d82660cba795c8a90fd53ca6442885f0fb5218e43288629e4f121c26140e78a9e1e443b740db81b6039c00d4f2584960cba791c3b10e3e0d8a790c22900353c7e22f84089e3b0d340ff81409e370e5c0ed83ca9e330d3410481449e2f1a1478ac24f0bc1323e6478bbf8bce2efa789c24b0bb53c4608784d09e1f01442124f0d8b121712785c2210035) (ReplayFast.packedGroup 6 0xd1418a5153868a1ba418a5151814a0ac47b8514f807a16d4206514d87621c7c3b948138b3621b4409514b8f1a1d128a4c44508a219928a3c7270a294516315913d8d32199289dc62b0d2a199286bc03d08ba16d42068631227a08ec11b83452275054626f815096ab00bc34c80a704ea0c1486b830905822d54796c13b1e59450e3ee8088a28320ec417513f875a0d8a89ec45d0b6219a4370840ca27703cc18a51398dc21d1289bc83b0f9544d622e86a10b4e1992899c75f206d44c601a910ea25f09f403b510b8852013c03c48918d3622443af910aa25b1d7c2ab512b8e463472894c32f224f044408a801aa24b12e429951238e561922890c01500f1447e1518feaa23b172c20e4f3d88f23cf288dc497081944667cc841e8f9b1f341fe5117806a444288ac0a52219444e8688076a2230a9c04b510f8546025a7c5c45f1f1544361518f70a217115c344510983263e3a883c6bd09a544160c68025011d440e01d840ca203191c2208512915b064c45650ff8b4a16dc36050fd89ea224287dc49f07fd43e63af87b8a1ef04cc13750f1807243c286ec031009e10a403d509389be02dc0a8507f8b7e104a827c02f04ea01da820c3cd21b940e600f80889fcf18141844e37826a38da7b6c45b007612b42064bbf8b961a325aad0dd00ed04de14e9020825f04bc09b832e917b11dc20f48af8b3e17242c848ad817603da455c4eb09da169436045cd8b9a094a454cb5b0a7a2d5213fc5cb084109be137827f065d228622d90089133013c1f790e28eaf0fa43ab467d8cfa3db244bc0831fcd1f0601387c0904b11ac412489588d61202449c3e92125075614e9038836f07540db489188f24102447c47920fd0fee1f483fa87ff0fa41ff43f987d20fe21fec3e907f90546042815088270fac209488d8bca2efa43ec5e518e10536042814c88230fac208408981060222046c0830119023e041808e90cb11ac447482d88f2413a3dfc82d0f7d200641688008fd320b43f4481591422052221c8ab08850036455800c90af219442b484f90ca213a10ec88d043921b6446886c90d722bc448485f915e22b2420c8af10d5206e457881a907f217c45e483d913220f23fbc8a90fed1ace44b86b2902b224c3594813912a1aca314c87d0c51110e42084428fef20fc2214321902a0c823fac813064108763fa821c8f7f1fdc10e400d8f7e0032804c03108113f7e248900886a70d4c7ef455f87da157a428c79b10a12e7619f8b9c884b0fbc212441d87de1072787c3ef1e1d12561f88494880f0fb4203442387de108a20fc3ef083d16461f98590881b0fb4206440b87da102a204c3ed0811439e1f690e6a02f0fb480b4fdd8f3e3f727cec2a91f392eae3058baa9e3f0fb478f50f5892e14b2879c2a1051d43c61978137061e03d23e6c8310f9943be1508236a1db08cc3738fbca1d7164c874c277046d439e01e845b095616dc20650e588ee116285fc4ed217d438e017801a91171114227852c8b57217c445459d8b3a16ac36050e188b6437e1f68437081119d63a78674a19b04d486650dd87a6434286dc039046d436638c8292a1a3012c86850d7879a0b0c18350d5805e434e13a8236904b020c41250cb8142432a868c04d065d433686680f6a19f0294818c463206117b62df85ec9f1b116c0528f8ca19b005403b4fa39f46097a865c4630346431e0158098904b007c86347d1904a1f42863d0c7090143260cb874aa18f21143ea808881030a0c03fc07f001e0202862c6df0e853fae31b8feaa1871cc42894729808a1ca2860c27b065d42fe27586c0a17b42243444285850a0cba40bc321105a205a83ac7b920ea1eea3f6c8ab0fd942ee31c82948fab22ac3ea50b987e2116285bc3ed007a102285ac68f21673c8c14a4889935626dc3be89b290b7216c4448834a163127c6ba50af8cfe40d2729c72d2071347e7298d5702fa347a729c1790322394a856c71d0edd2f1639886469787007c12e808b1ea20b6a5dccbc317721df45e250ab9ea20b62854c0fb035938de01680769013217c15a880905b134761d7836283970f6c19381ca9a2b34540c2816f0312347268ace37032205f468a4e379a5605e471b50a78536220a852c72f1dd5220e21e843b0e62220a851c3b3075e40d231ac6bb0c6a17743494a7794fe29dc3be8a7aa1431cb43988de2a13f0f0c16c509d8c761b0284dc2a71ee142661538292a12f122c36048839106191a448c8910d65200e0198199017603f215cc32110060ae284ad08d0d81424e01385970f814246288908f90b22112440c881115621123efc7cd00c322ac3ef405f80c2000402f4f7f82163dfa846c3f30c7211623f8c3f300351fae3f588a90fe11fce41287f2a1171164844c6350c661b020f3c3c303cd1bf6816832f0dfa1ef276fc34307b5223e237846d1dbd2136447884ca10f06f4819508584ba0172841c11d01ed420627a8162a08315ec820507f8ed2157283ec02f027609e4040507b8d6e1aec3a450798ebe1a3a83bc90303ee244283ac6d70e913e4e22d8f92a0af00d482b507387e61b02838c2d920df0ad4835506d89d24152835c63720d30a9c147482191562082833c34d07b541962b38512a0c70d2c1ee5061826a01e282fc3bb05b1417622b8294a0b709541859053806a414a411c8891045416614d82991a8d)) (q (ReplayFast.packedGroup 6 0x112485f832f0b9216349538293081a0a5c2178dd51ba6224c71f817916854abe82b80aca55b434403e42d5842a1e8c28d83bb07b213bc2768c6d0e7a1e9c22b844f0f261a2434782b5254a0b141e883d708924ab416a829705254ab622492ad20ae353a956c5c9217d4aae13e80ac85ab178c7d7832f05264a9c20692ab21a210bc03e821f05a94aae2f18435050e4aa65d88c650bd631c216ad1a7047209546a18d3305aa407c4248894a54f0044007811aa54b13ac27490bf0ba2133a951c4ef09d2045c0e8912b076642ec85f52a18c4611bc3fb529f853a191a94ec18d25123d1c288529ba45a21144189156a533137c289529789b211b422145358fae1f54419884507f611fc24b85630a5f14bc2248534a52b04540858078a5271c640a9523b804e48ea8f7c02b23dd40ae815808ea52313d40de8558a2bf3cb48af40d9a12603641b88514a51f18c4149528d87f6216e42d8510a51711947c0515f814e457a944c025031a0222943c04508214a167ff83faa50705ec940c0270111099619b8264a3df11948f7527f8482179c131527d846608dc3018fb2a4f71ad438152798c2a3d7a335c6c70ddd198e331844b0cd549de12785da90cf0cb42ee47fd8fd2219a132c2650ffa0f2a93ac10303b204aa38ac7150e2e1162939c1f1039d49c61d08752a4df1794786526d801e08ea13fc42b009e09fa935c3ed08b611627cacbab1f2a102a934c7bb0f721b5c7af47c187d21f02933c63721e5347636586f498db0e941b14c678f1e0ed433f8f9e98c71b240938fc70de52ece38c8363075a3e7225ec6b50d72151c25e4baf8cf21dc20a9c1531a392eb66318bb3175e17945d64c6398ce17ac2f48c6298cf31b42f38c66a4cb18ac33352638e261dba832c4d920c94986052809ca4bf13a492ec47908b143a601e85af21d1438601e90e0a4b711bc2405259808a495e929907ea4ab44ac81a5253907a2252928c2a108ae13bc276828f05260af41b14773876e1dca927c56f08f94936393852aa4971884393866690ff1fdc43f8646a49300d47b444db808a136426d51f1a3e23e3a3fdc25f0ff6166a923c4570cc949160cb84ef0a591fee42087faa487115c296512d8aee44b291ac033034a027a8d7c021235d169e35080370562169c91a524189ea48fe0cc8f8ea47b3fe4916523b830e022291cd22b08fd48de0d191a0a46b027c20685290cd548ce2778164a25b11e48964f9183263e428b4c5a922d1463e33586650e2a463a918c62f0c5a12ac25286c0a45f02947c1522d8ae211fa915c7d110953cee79d8412a4531cfc29550e18b6a438241ec83d108d489e7fc8088a44b423c28b5223a01e48864248480a43f007c90ec89524373fe4045521989be110a90bc02501153cee2f38f3aa42b0fbc2c6801b0846108423a8fde900b04e440252138aee14c2845c3ef2115484623a8420a41f005403e520d89ea073a905c0a322614826315868ea40f02e41975205884e4112901c4371e3d48063938668a3ff1c641b1481588ca20528fec01b01c208ea8fdc7d100b945068a083fca3cf13cc8f351f989e613c48f45083902e229a26ec02307f6420c02d44db89ba136c011841100b604148fc5083892e420a8fcc3fb07fa1044209849d0b12214a8cdc42d2335422e23b908aa3bf00ac8ef51f78a6214b437087150d8147d605b91caa3e71c7c1d8876ca3e30ebc0b251578052455a8f7c0a323db0ac404d51eb836207928f4c5a10b621b0289bc045004241fc89b91aea3cf18ec22c51e588be415a8f1c2a3013d478601b845f23bf028c7b451dd8852405a8edc4610cc90a16311864484e309c414251d989d23d0a8ebc4730fed475624884d2a3a7066c8e8c0bb02c9473e05e91cd898e12528e5c1b309c605328dbc45d236d472601e844909f213dc8e3d0ff081941fe238907ea38b213c35951c3a32211623f5c7eb03c9470609c90d0a2ef0fbc8bb51bf805e01e403e8275015d46f6098832ea377014c19740d7816e035a8dcc62b1e7946de2da913ca36b16d47b651b3885200ec25680f701fa042c8d8c3470289464e8c98088a35f048402d51ad8c6e3cf28d5c28f052646a612383ad059109fe23b827e8acf159c28751a388ca468a8d3c02b014202628d2c465056600d404f51a38556027a8d0c465014a0ac404e519f9fca43ea8cec7e10fb145ee36e917aa33711742d390088103029c040512f805e44ba8ccc0f50dd203da8cbc7191a39465624684b697e716fc5f951939fca0ff28c8c62f231f18b4360518588c246128c6c233046e16cc18a518b8e7e199a869c0310b6a0abc8695189a17e1b043178458a30f0fb422e8458a30b1994334873f0d59460e7d7868ca30313e41b08164a2ff095402e517d854a19928bac45d22e92efe31584770d2a2efa8bdc3490e0545e605e8494a2ef18ac87251758b6a42da07fd0db062903e607f801101f145ce1548236a2e313b42778362a2df18c4152828ea2db0a5c045516b89ee1b02439c8731082166a85cc7410e7242fc85c86c0a2d30abc13b90daa27b18ac157913ca2cf063424f8896a2cb18c41529134a2c70aa4332516188ca00ac05088158556026a314c8150c51435e15490d6a21700c4885515f84de01da8aec73b0d81456e230873f0cc1456622e84290b6a40228abc49f07f52d561578b54a2ab) (ReplayFast.packedGroup 6 0x4440b4928524aa382414e808d0fb6407c08a844f08ae13bc276851f056a0b14163836325460a4c048905f2045024614e808d0faa21143ed901f05961be437d86dd0db20cbc16c82d70776095411c8b89001e024421c8219022e107c1ac8480a547439c08a4e099c123752942c111034633da871c45321c549569288da4a4430a5c8c9c28f047608d4162802f050d428e7918c6d0f6d401e1ec869d0f79382608a81110a3e16cc9554bad8b2e0ff22e4c69724c90b560a98c6d0431045622b82d5022a0ebe1548292822b0b5481a82bf0222068c22b8293075e164c14b84ed034205a42758115015a172487f8e0917593d7e01391929c1302341ac8c8d8faa30be4228480975b33cc67a8895108e33b4014883307f92e5e22b822e822b115c08a822f915e42fa08ac45709da04440d182d5052640d41d7822f022a08641118297058e0b1427590ff07ae164c229844f0b7216348168b9722262eb402884251853044c00d4bad88662e4c6dc87c11a9d2e4e5438a430bd22a2a1d7c2d5206a044422b851f034222341d78b93047200f485f88af0b221a1433d85d10f72080c2198a889727115c85f82bf058a22bc2c8900725490ebe16a90350222147c0d0888d075e2e260178238911b3ef418a83492045172627584ef089e22640628113172642fa1d7c27d08ae044416a90350a3e42fc2c88f5f25490b5627784ed0222147c791836318da1ee43db83230d361c12088c4ef05aa44ac95b84ef05aa44ac08a822105aa13bc274845302220ebc08882d5022b13bc2748453171e04521d7c3af022b449c0e8411189de0b5422b811122560a4a088c2d509de044415f9254822308bc2e4829705aa13a427790a303a2045c0888457089e44ac4469035056a1a147878591217e1cf429786db0f7a186408a45c9852e0b5427484ef2146074408b811108ae113c446868f0d120ad415f8b890e7a42fc2e48b930122086c08ac3bb02292e2622b844f0d1213a427790010a5e1ecc36d8b89217d09961ca82d1047e0992446c69b0d3a0a5c08882d509de13a4227912b012240d410d82b5058e19ec1dd81d11e1e045660d8e96822313a427782d52002115c229844f111a14bc39e912b25462e3c0e88115022242fc81a8b93057e006c1498221175a178c614486191662182614c437006210ba5d6c5e308ae113c048870504361e4c3d386890b1a4aa2048c091005e02b25c7c3b32069223616a84ef09d2223485181d0911b0b542f1888d171e2eb410d851b09d213bc6178c2887cb0b4411f83e4985f114c0888115003613ac34e84b9005a00cc0564bad8a3613a4277900109d6115c2298bad18521c143db87610cf240d40e88fa7022a04442c88405003530a63de87b90e0a1d8419381d0975b0b1c0e883270e0a408a5c7c88d05aa13bc274845307a2074408a8111003600f42758b8e972717447874b8f807212e2446c51b05aa13bc274844f09561b9436d912b111a07dc1eb83d107b2074481a92a5022e0cb42f18f0f085e2eb4143802f25292da62249056911b13bc89584af8f6e42bc3de42d585aa14bc5c984af09561b9437492ab111a1a6c6ba82151ba62e3c27784ed18da36cc0ba8dd50b2e2da458c8371164d2f0614d8f4a97473ffc2404b8f89de3612454c48100524a12446c2d50a5e2e4c36d821509de13b463687b3111a1a1481a488d8892415c22b844f0d1a0b1415a82d50a5e2e4c37286e90db612ac2578497042a13bc2768c6d07b20f441eb83bb04260a4c14b92af171e48844548287047200745d18e09111a2d945e08c2e974732341fd8c29106d2e3e10a83d905aa2e4c29786e50db6084c91092af042a13bc2768c6d08ae0f5c1ec82d5172614bc37286e92556113c34682c5042637ac5c792bb050e2e8c12e8caea57700bc95cc07304712e3e2778b8f1b194abe10a84ef09da31b422b83d905aa2e4c29784ab05260a5c24b8cf11c863682446c88d191e17ac5de48a988ae113c34682c5065e114c868802f003608e40898073115138267048d0d1c220a7472152ab88ae112434b866096db17a45b64bc186ee0dbc60f4ba397822bdc1bb8ba29c87009c7f683fa97270b5410a821308ae114c2278b931c861e6c34982c525564abc01692b90036012c81652b9817240b2957c3d9255d4aae955852ea56f115c14952b582f20232959d2b305b236aa959c8070faa33f490b8d7aa55f112495752ab89d613b422b90bf25561642958c05108414aae87f84b89c8708545c982d509de13b46368457089e1a3416282931c86164485f5221a5561862855c03901e9390e10a83d707a213b4275822f045a0cbc87f8e43017203d2721c52f09d612e2646ccf32156485a614d01f05b1306e16c8359203e48825cbc457089e1e5c3d68688972708541eb84ef09da31b416a90bf206a4a945c4c5c90e092b565728ad506e22b5a454c4ef11522e225c7cc291686052c5c94b899af62e246c548a989de13a422b88a9256235c45c4c175168522a65c78b89172e165c72190991152062c68b4b97991a30bc1b88c1a971f4ac46fc4b89972e2e241b88b8ea563165c63252a58d0a19ec3d942d5842a115c227873d0f261e9c34482d50ba242fa16ac21507ae0f4428d87a708ae113c3c986890d1e0b1439f82d509de13b4636873d254a4ac2903c039240e03da958c4ef08ae))) (q (q (ReplayFast.packedGroup 6 0x4b3623592cca1ef4dd403c90f700f54dd6026804b1e5a09bc03f5061805a4182798c02f1e614dce017827d26e316a411b536f9fca44129b6c3550e053cde018842d1e6d4dae3189184a6d300b4866536788ea11629b2c4610a594d8e06e801aa6a3146422c51db8c62476a8fdc46d26a1224e14e8892a0e70fc48394f4d84ba47ec7a6536188c60a9c91a51f582d647d2561c0d3158513760cc80bb09b94806289862124014d7e1598668a6bb10ec23f40d782d6035a9adc6db0dfd4d6683782d6a6af153c3b750df8076437a9aac0f304693e4627a8f90a29f11748a7512b806210a4203415d82ba44aa9a9d157024d4d462b6847ea3f747ec41c51d789b2475a9a7c1f321c51a4623a84790bb11a2e34884510d154d3605d815ea6970fbc029801aa4cf02947be4687821e0502341c6830d0e116215fc2bf24cd4d2629e812ca68f1ba40789002a68b1b1c2f59343867e1bc29a0c34114394c9e1ce9326a67f0414093533d8db649e299dc6111edd3ce63d1834f1e714ce62938586a66f03a40d352c18d964b0299ac6d70dfd4cce1da8770a6631dec997c70b0ea94cb63888754845f1a64117532b912a3fe404653298b263d7a993c7110a821d52991c6dd26454c961a48314a6470d24382482390461f62990c6e901e63ef298fcd950366374298ec3ef07e2428a98dc8dd00353f3e1a787971f9d4c660ce81c89ea30b6c7a8808ca62f1b6c7ad53158ec607042ae44d186561342989c18701194c461ae9080a61f067404f530d85320644046530b80f2184c03b53099e46156a983c89d0de93e060cc8f80a0db0fbc836530588aa1a4a977c04525de2252981c297051d20160178804a603013c03d52ff86ae4262847d08f0a254bf636e9004a5f702ec88484f70e964be68cc84b301ed30ee3c08c3aa5ef003c11b52f5805e43ba979c04f08414bc62c685d8a5df48ac02e4729912a48ac39452ed817e06e40b052eb84d608ca974c275014e0c22973c5b30b461b02972cffb25114b8e2b2846d0905053e240814f09093b0e237846d1d85491e2249246a5c300c420552df866a0c32815c7310c4640aa40bc39b102d171e12085890b8d3cee01188451086211c418883b0f9e3cec1fe52dd88de120a96dcf7d040a4692409c6230c4e204a96ccba317594b5e2d48465056644ea861c3c305b515a60c4856909b2430a96ac02307f54b4e01383faa5a310b480452cf88c2115c3258532a59b011420952cb8e4e190a964c29d01154b1e2d085b1217e14aa87ac16921e94b1614e887aa58716a433152298be63d628a1c10f20292176289914310b942de274857724510c6e21390b6825b041c7934125825a0c6c09247518e161d42960c3350de546ee02891baa57f117c20352bd804a022495dcff911294ade037835102794ace44785e0a55f00dc2065239a472016a955c47108214a967e0825ea54700e411d5255890e12828b6c7d522d948867fd8088a42318dc872c3ef21c9471e2f58257101d447623b911ca1c70d341ef50a3821e134a841c32b06460512811c41f08ea1612420c8411139401e00782389e1f07341864bd588b610325e8c2f307c12f1e1c9908294bb0d9c52e4b8f806210325b4c18b01112c0601a8aff854e026a57ec4630346027250ec6c90de522362a783b70ee103be269921109a1037e07780df00351f3603a8613086d174e229802f009a006a28fca6114f20d94536451d807a103228dc37f070a0dcc6014115822a101457e83651601101608a836906de2f22117c2af24c9045657f8bc706f62f42088c11117b62f3c1b28bd4822304445e88371179104461b5837d178d024622b81110e7a08bc088873d0a3e101404884ed09de115c227851b04120f5c1e887930f4e31b4344868f217e174c2e88115025e10cc18a8a1d14be0dbc533451b8122044428d87cd0a3a147c27584ef042e2234056451b89de13a48958b8f0a35223609a813300c6031487147cd89de115c22782bf0d3a42d228ec1110a3e2da228dc10b03a112be01187cd20bd044622492a30a3a415c048811109de13b485184af0412113c27492a31f32101481a82c5254a223428d8115205a3c3c5c9c4311511223607886e91119146e34d811109de13b48519007206a4a9404884af04120f441dd92a30a36101481a82c51e5a40d41628f8508722e4c81a82c509d6115c09784b90dca40d415a92212565146e088809109da13bc1a692b6880b471c81184050222146c25584ed09de115c85f8591254a4aba811d1c7095a146c92a811101224aec81183d72556050a95dd1c70222146c27684ef255d4ade81192afa14640d2955c453021b0434084801aa38f13ac2768449007a471a92ac09109d613bc2248135026600c40629255080e01a487152a38222024427684ef0a5e428c0ff84aea4ab146c92a5285a1a2006a92ac111012213b427790a3022a40d28c9cfff08fd417e011805a9c13009c0454b978c1208e237dc2c5058e0cba16ac2a90b710446088809106aa2e5c382411181220d5439e86db0df21b7436c852f255605a40d190e724a2115c0884115858a0b1c7964111a3260a5c67b8dd51b6602343eb8833004e2eb46e94091822a1adc227845709de13b408881a10346147c27592550596024481a8f2306c60b54851869306560ca405686f90bba031402790e28123) (ReplayFast.packedGroup 6 0x3ffc1fe5497a8ae3752a4ac63117660a4aa49c59325e94a161508275005e4bd411993db0dce16e41f986bb0b1e44fc14780bb057a4a128e0c02d00f6470403f5491a2f61c0c36c8238a4770a8415e8304860f0cbc91d8307291f0eac347523b858248ea7a7c6371e9d48ee161832e9ff33fe491d50db8b26436aa46c17f1c4d522e4598754a913164c9cb54878f4245eaa42c74d14ee1dfc3c08a9ea90710bc03f50f1832643c2952c33f254950163959404a9033ecc11c50038dce400aa3fc277014e00bc9804423809e108a97ac27525e951f68dd84cd08494106820904ea8f7188c3215479832238aaa3bc18b1c6551d626c850ea7bf4f7c92d4e2d8316064471650f1817643c2a39c2a1052543360d090cca8e3498c347546f861e46eaa36c2bf1afd51ae15f8dd6a8d30ff4a33c59321dd4e8e27792ed034200e4277910901764e8aa32c5cf0c313cc60278f30a8c7013c2175461a6960cbaa2fc37d149151769d78166a60310ac9804f9b826a3e6aa2dcf2d222540ae0c8902aa8af0afc14f9456a8b316b43718234a8af009ca278dd6a07b1f54418903ca177093400d4fe5804e14ac298849702d23f9284ec29521764272a2ad25b1ff240e2a29c46d27895146013921ca89f11bc90d544d84fa00bc215889901ba01f2a25c29924355126899852aa7a7188c7a54861832e4f4a3fbc1a10a5d0876121821c8c4f0d0437a44e18c4e13843fb416d82da472a409c75510c215d2312c625102518ee31d828ea88f0d0c19754458bf61aa2783c46d1e0d45b60139397112a164c422916d046d3cbe0178f2e89c711cc2715443817a12caa20c57909d2223a97fd2ff02ed50fe33f86850c3150f67b58362a8770c3c07c543989a61582a1bc88108f950d614d94338e6219222f7c5bf0bdd4d4e398817d0a253e968098fa526a550c60828f26a85f1e4c7cf542d8dce0c52a15d347062a1b8c297542987e2123400d5427805e04ec9d8542591021922a11c3a707b9508637284b2a83f500c1fe52ff8c424bfaa0ec62308e2110a429c49d0932214aa0dc7b107c150661d58770a82f11bc74d4fa380464b62091d0130482048c7d154158bae1092a09c49f1cd150062c994009ecf3f7c07e80f7068e3d9aa08c44b20d1503e14d90c2a81b16ec210540b8242500402f540984ae21ca9f9c08527e5484e2749212a38b121c8e29254a80f0a6c39894058c46191aa01c59327fd500612a93ff806a0a9c11b510185361cc40c49100a7fb118c0d28532a7f7179c43951d183324742439c58910e617129fcd34527ef21dc45153f588722a22855c87111361bd209cc13921554fce26f92a0817f02fc00d4fbf9f7e1bc29f8c46b08da3a329f7c5711d3d4fb601492d8910b120444282d6a7d700b409880b901ed4fa613c826b065d42ae18790aaa13f0a6c84f53e7826202e408d41e78366079a9f2d19307f14f8e2b69028a7b700bc13c93da978b00a49c541e782de079a43fc29b178905c626f81708a23188c43f417182e21442987c463261d4f8604284df245a4f7e9508842a18309b486053dd817e059a9edc30f04654f660ce9056a7af02ec0cc80f6a7ab06749e9c4ef02c5138e04284e2a3ef47dc22c53d187520f6a9c6c4632719474e27791d2a79f08c400d53cd802208da9cfc273061e08d28bfc03f22fe4bda7a3c1af273e06aa047cf47011d4f2e1f7843311a54f2622484570ccd395e0bc81911cad4b3e2308663259e19a2700c1910316380242dc49f10b6455a9e3c48b09653f960478fe507f50a061e9828106114dbe9b79156a78b009c90dd21b090145f6318917c9cf715942b78e7a9c0739cc0c68e02a78710bc03d518988c246229e0c4610cc2115c2955391888a4e429dfc471250d4ef60228f3aa7174e2c8fd44e389c61fda9ddc25500bd4ee635092c2a0ff011483f53b78ada15cc78053b5a0e6006a9d9c08f10460e329d8c27900ed4ebe27c916aa27f0a4c89f828ea75b2ecc33453ab88a6006a9d4c3fb1fff3ffc24253a788924e9622b8668a74706ec9a590f0a743004c119539f8176059a9cec44508a219a29cdc117065d19d62398674a7331d3c5565397804e4e2c44a539587fa4bee7ff92e2a1ef029c87b51b383264bea815c29f20550f9619b83e48a3746cc80b44058a3610129c9c46b2459318e1a08c62a71311bc927489188f22242817c083205d4d3e1579388a62b15ec98a4b6980522da295ac29f256902462be80908b4f11942d35273876649ca8b3c3e922cd43ee01490faa6630ea49a752eb805e4baa996c39926614b7e1ce932c8b8f179c2e350fd8d964b7a874c2a121d1347619a8d1ca12706f487e417782ee424a809c5e7202548d62319234875f18c41d752bf806e4afa957c45f255d18e631c8590915f1b8c80246338c6622ba1a9c6d906a54e46228866694ff2ac453f878515654e3e9c5848081ff03fc11a537385524dca9c6c4ef21c94e2e7ff83fca7130a0c0179370a70f11d41f791d8a70b0e9c164538387fa3ffc92d53818c62199a9bfc27d00fd4df624b8ba397460fea9bdc84525c54de6016813511593f6e7ed868880f3434403c53778b1a17dc78952d389d2467e2bc852ca1eb009c8cf9288a07b4b4c87a9280912f0fa444b500d806e403206ac12101a9066e0cd903ca6eb10a4804519da33a035282fc04520bd)) (q (ReplayFast.packedGroup 6 0x15dc38a90c4a92b4de4a4a55418c620aa41d786650cce16cc2d194a90e3241cc36084f708b154fe37f8f550dae1982a7bc2a729ed42de23084e90e7e42dc298849702d2225a94ec49f25393dce12382c8856f3dcc15b52258ae2489491654af9e520232921c44b24854c7e98f8d84a3f318c41484c898e4644fa21ac3ef07da10d25dec6bf0d6e12ca5ddcc89177617945de4c898bd617a46444f4d80463d328e1c3ed23f2470aa20c46b295d41b623a906ca73706fc0e093e8a47300ec8f48408a14b02842184c0387520f725e7c19520ad2c5ea5f92dc9587011491c4ab9957203345614ab99572034458b4bc9979e2f241c5838518252f265e78bdb07122f225e7c37f07060dec5e74bf1847e0b3412f4beb848e4e6a5f3c72d21492e0e1c3837518052e0610783da96ff2dfc5f38b810a862fc25bfcbeb16fe14ec5c14beb8a7a15045f54c9586ce0e041bc8c0c992351046488c95189954f602784290062442c03d8f9926ee108aa94cf7d2a524692a9dc0370556468ca9ccf712a53068c058519988b64662a92c0310852013c03e416b836605aaa20c74d2a514f8e3bf952483df07bc9e851f183a64f8a73dc5711cf518b62d1862c8dab02ec8f841318daa04c28e7c4f1239d4f9e0e09440843b162c10e527380964f9a8eac10b24e5152608b85488227044c8ea5019a37640628fec03923f954de3718238aa631b9425b4f37814e3cda456c4ef007612b40cd8f9303ea22b23f5c0a52a6119ce03f8673043e03d20b5d1f50ada05ac09087eaa0931f5482451198852013c13e85af207e4dd4970844522313cbe0278f2ea08b10b4822462d8ba218b2a9ac4632a67068c82b5531833e44c2958c2b520d148e623592388a2f05a428b529f8c464a7a914c6bf0d6e12da890c67b2451107620e8f97a5623e5a2a4c5491f2d140e2cb862307d23fdc41884430a0651ea339c011224111c62df862308e219caa97c67f076a1db2a96c011002a01eaa94cc91192a54a2a95c3b3059132563bf8c94aa531ddc6254c958f0a32529cdc3b32735549e3bc8c42aa4b1ddc3be8c44aa473bbc75b849f1c515486170834b2845547e23291a68a3702ec28d51a7832a469aa8ec593255d07a61e381e8aa374abc806865d0a654d9e27a83ef26cd546601991a2aa2f00cca8ac19f2345544e23a93b5809e10849bb807aa33312b483250f98af643e2880c571245a211442c8ff7220143360bd9038a16f118485b4b21895a433258ac19f01423e2a199c34f0db21ebc3814139841a438c1f083a7210601c418241318666034418640f1896a02ec09c8f6b005e434458a80f102624fa411c801b0dca41ca58ac4b501763dac8cc93b4880b2ddc5b9877d16b5045608a840516422c4c1b38b1496430de41b68b20aa2315ac2b28eee94fb1ddc53e4f3ba90a2a8a77acef50ade3b9a316c62d0b21380e1968325028534b6022846b1e7612020bfc17f1c0634b20bfd5111ab205fc71555118306061c686454b8a96151422c550f8b6a00f411b550d805e08dc1a293e921a202faa85c4610e7e1722a84c19f234d541e0cf80b0aa0b124408980c4aa0700d48f155018db61c0a929d253259953fe24b855e9e6310a479854fd88be3e0a92fc62b08c2497aa7dc84511294a6e0368067003514d60138f5f011605a429a528d8ae200a494d849f08764a32a7cc46b253553de04d844b213153d616580b0a9e70084a78c25d25dd53be058909aa9db0df41b58c088a2b110428a54eb803e486aa74c2a10519539e23191dea9cb0b9c14654e388c245daa70c0252441537e2248166a9bb018c0a2518f88c2463c3a08662a77309dc15785a9277208d430f874126493ca679482848017001c00592a0a9b7164c24b840aa98b0624a6254d9884e535e2d794d0a283450494353f3a7e6210aa6acf6125e208daa69c44f0a654dee80b8f6d0b5e10da94bd29726f548ae0228895245646baa15c3472855534601e845b0811532e35194caa99f211442387d510621f3c81c92d5019a417a926c45b21ce00f45ea85930b4a190c85f924ca99b1cfc9e052cb8b264b2aa02d38911025012a65c73f0cc547b623291eca9931caca3d54c7867e097aa62c7310a2d530e35e8742a983043c26a54bf91020a12281c50307f152f60b78d2c9bfb05e40c88dfca59f009c3ea883101120ff41fd8169259d504ea098dfe9ff33fe49c953b78ae24edaa5dc49f1c3152e60b381aca96f06140c58cb6894f129c05e80f6976331c463585e917615276318949d21e538ee0bc81851c754e8e0d093a2a41b48340b250ed84ea00bc87692f4a96b127c77554b383163892a58c27304d20cba513ca110bce289a73ac185032239d2a57c027191a0222a56c49711154b3e2c98497259d45a68b48dd2a95711ac23f549b803609341975169a92e45a48b38dcf08c21a840c5949aa653118433193c9265214c28b4d1691ae945f623085a922f952a686c913ea94f0df458b54a5854a198a8cfc2a50ccd419627481a1233d023e0138191011e4192a51c7e9024d41963979064a943115c29942f185e20b941475041826a4102866c02d014e4332a4fc84d024d0e3e1d7863106ae199c119872706160e3a8b4d1691ba55276230823705ca45f28b4d169292d4ca60b49328a9374ca48be54998856107aa31c135005a01fca3180769fff) (ReplayFast.packedGroup 6 0xbcc876813c9a5f0d1c78e942b154708341c643cf84de0ebc1a383cf04120c541ec917b152a0f3406e80ed15460b741709447049a08dc3f88d63279d2a8e13794e8952b09dc30f861d045a322c1824a3795462a542a18a368bbf177ca5e8d208bbf05e40c28e38879f0f3c2ef4b4196762d1c2838b3c82df05bc71c817d1ce5177e2ef90e3074e09bc5a0923a8bbf438c1d3826f0bbd0f3e1a383cf04ea05121e7c347079e0c5413791b11a5e47020b7c18902de39525abd13116ad0c1e2f19323060d2d5e5ab8d149ac70fb42dc4b23968e2c8c1ba8b029ab703b42f1934725522ec42c685b907da101c31c844508962a9434785da860f09bc1838d2f85ce2d06179828c954f175c3158477154a1a3a0e3c3a9038d0c1e1378aa7060e0bd41464aef95de17a45a04b7f80d22dfa2c3c5330b0d348e24a87250d812a961d5944690fb07cc7014307954e21f41828307045a2a92662c0dd0fe24d8c1f785dc95bb01a420c8054954f2b7443e82e91916291c2f48aa699170e9c127944695bb2b741748aa8838f2d5c0e34c6b8b1a18e420c85dc95bb09bc56e828c88031944200846696ff08340a24add860e08b417a8c8a944f07fc074813c90fb089c17c82fb154a0c1e137830705c2177e176828c8b9b21f463543078b26178c9a383470b9a2dfc6888cc507da00f428e84450896348c513823705ea050431c83070bbd289e2e693470b263314957803d17aa34bc56e82f5144d34be07481ae9a4710a40a24a278b9a4d1c2c98b7f1a223314957803d17aa09bc28e8449279a05945134d1180e23c62662cb7f0b26178c66282f515ba2b9c688936300d210642194ae795ce27ea688c5cd1a0b0d1c0a04cc58b9a519c01c8e029777348c0b78d2e944f34545134b7f8b264aa417f8d1095f72bec5bf8d0502fa342a5bfc1751fb12bee0c58dfc8b9b09bc2e6844b28e517362c983470b9a0bd46628bba95d32dfc5768afb06ea2ba25bfc55b1a3e2dfc1c583731749344654585eb1485343e57785eb168933160768236977743540a145cd83fe07cc10483cd0b2609bc1a38add288e093c128830504561734226844f0c72006c0b18b51862a1ae406245cd8412164c56e83cd288e093c18282af04560a5c12881f325524d1c28e81ff22620f6410685e3068e2dbc2e683151fa650ac35c86b50d6e1db42ec934b082a03149488bbb15b610147628f091e022d447184bbb97763314a4b8cd78322062c7074cc5991e356c2cb8d38991f063c68894051a1d2eee7168d131abe35ac5a88d408b9b175c2e6843296df04d421c4b6d96de179c57c4b31964a2cb43be8b3096af48340af4b5388aa0a52573c5eb12952b765dd8c8f1915208e1a383ef23764d8a40fc50d0a16272a31cc25126c50a2e6ac94971d7109be1a383a504de0f6c150828b065e0aec31d45d395ee2db45b9428b868e0e9413783db0542380c18985d3051641cc9b190d11efd174e1a3900501d21b9c1c6d2f502790a2e5a98347074a09bc1ed82a10576380c31d838d18d909be1d2820d03e607fc2e980ed01ba0c4c145881f15ba09bc31c8adb288e4d1c10681f3104607fc104838d18da1c6488b8d5715ce5534aa24ae792322d7c9b18731049a3e746b1481f874a207c9a594468c730e94a23828b268e08340f985d3104604d407681ff04120e346368719222e2b9c31d8247049a08dc9b183ed1a9618e42d493ca95cf445c1548d4b0c7305f4aa38d22871b0c4c7c784530e4613dc5ab93630d8208b4128863885174d1c10681f30ba6208c06e80ed03fe021c5738b532696207c1c6819102f2347c7c7845316ae0a2c9b1481f9f22207c8838c6c871b174c9a3820d03e6208c573838d1dcd207e7c89308871b4d1c0f981ff0ba604d4573835707760c2c826838d2766207c0028027003e3cac66b8151198a47247c7504d841207cc0ff85d316a60a5c5ab8f8f18da18ec12688c326c52d5e229845726c609341474b53874a511a573d347041a07cc2e98823062607fc10483a50a6e2b74137944715b605e40c8831315ce0934aa4828b16fe0e2c5508a3d0a822aca145c313045a0a2a573d36308a62b9a145c25105161c8c573cf8f1c950a2e6368f8f0c7245aa137c3a51f5a3c8c38f879b04de511c83982890516550c9b14add8ba607fc0f983a5209a511a56dcadb15ba2d4c2a18b6095bb150429e8b5695b72b7456d853b15cd552638c8f9d0e91208e0cd87f70e3231b22e9c1ff041208341ab934707760c2ca158fd3222e174c14b82a92a92208c0c8954b831635da411c38d10460232aa4d5492a96356c0c7954faa8a288caa6c507143d552eaa38cf8aa93342c68795478e6255165168a930a122a82aa1c01504a2058422784f50d1a4532a9ec623205d173612985cd0bae4f0a51cca3915212a5e44d88a51f42218c0968a37141e14242ba4a39948e28e454b8aa9020e0cfc40845d3874a0d1c18a86b518da1b9c2e980192a1a050a2e9c1f303fe0d1c18a83a5288e1ad463681610ba6050a5a8c731031e127c5a8504d81da03749a584d70d7a123c7c78c6c9c070d1c18a813d0dce4352137c343229a1bec8264249868e0cbc1378e0304924d8e0769362aa57092400d551b848e54aaa89c18d10494a7626c8565253952fea89953ca7fb52fc92d50c589d20fb423181a51eda12b4a8d852d27fa)))) (q (q (q (ReplayFast.packedGroup 6 0x142c22b816303fe03a40a04a99a7fe087c95b809a947f0834a0d4a0f9446283c2a08a2e94771bbc51ac8b125bd246e6878b3e8b9b2d745ac85eb15e1142e27c826f052905bea2383a909f209bc0b4891b02dd0a462e68c6482df142c09c820d07c21ea40b484f904de4d1c1ea8a3505221154225816f013e003c09e429184de13e4148816fa68e09bc09c84f90a1608341f087a9146a511c51d8347045a4d1c1378139154a142c10683e10f621ea43d7821f02de2dfc519814094770d1c9a3816908c614cc841814108a6431c0319362946b05a468a8d2f052921f622294d28a1705a4a2383a909f209bc9a3850b10fa4d3451a85df1a2928de8f88e68946b05a4137887d09f20a9c0768d57013d28ce18980dd01da4d8c3f8845308aa4c74691416fa552187c0b7487d9a0a142e0b49447075213e413782090a1621f448dd05d02c521f60b4942b15f61dbe01a94f68c2b330c0bc8c988a1709bc55284f9288e0ea410483d10c2a45ec0b4934d268e21f42ad931d142a246c3b7850b02963edc35e871508ea134a0a5c16914e255140a58e4a8a17142c1bb8a6f0f063bba48dca6b144e15742798fb71235289e2288294942b1114224855c90fb05a49a6887d1a3e4a2c3a38307142921f62c88f110d721af43a2887d142b29ac48dc377154121f63b7854114e60ddc559476f946628ec51f85090efa3bba2c8ca370b2228fc29d8a348c2b05a49a385dfa4860a522c8c53d0a822a6227cc3a7288d04f61a39363003600bc09e43d9874e0934a2343d5868e03745a84307aa223bd2145c77d16f9094e5ae8b5f04931ddc5b041c780a611dca0a41a79b7e45a4681413984a61bb40e380dd01da069c09c828b060e0b2c9a3834707b208b411383d5003601a40a28f19079a285406e80ed05d209221eac905122a0f543648c8b254a090448d43d984a6071c07681a702720a2c1839347068e0f6427c90ef04ee01d421a936289f301a497b8145079a52c21ecc6ed01ba03b4165834705da0b7417a83d5003601a40a283d9079a511a1ecc0dd01da4d2c31c8619086d0f5648389051c1e2452129c1c7062603b4145834709f24c8c30486150e0617f41ec83d5028a08dc03482dd04a513e60d38139051613e41048a2a89f30d1c0a280711455071e1a38143068e0c5437392f4834f071c14581ff01d206a420281a708c601c492441c7851609bc0e384f900e201d4905900501d21b9c156924910fa4f34a6f44f9838e09bc1a384052a0611248e8816303e604f2202c347144d071e13781c701ba03a470141c7868e071c0a043cf99fa45a46dc41c7868e0c5437386dd0d6a1ae409c826f268e08341e681f303fe0f6443094b12102058c3b78b571e22472414b82f515b610147808d651c624dbc7624139860e09bc1a3816909f204e41e781c70b220c5443e8c8f02fe1b9c1e694b116ad16462c883ce838f0f3c0b4828b04de0d1c898820900e204f406e81c726990f3e09c816905160c1c1a385df22620824038816f079e04f22efc13909f20a2c18385df041a0f341048d2101da037409a84351aba0926a23824921760c126aec4f904de37f26abc44b052134860b4942b15f5323e1a3942b041a05025abd3cd02bd04e6137813905d213e41464823888e114c2964139868e09dc64786e7062a167c27c816905164d1c41190bf16ae0c141d39447049a4d8c22390730a5a14cc39b8138977738ec5dd482384ee0d1c64786e7062a16bc4118b5784de13e4a72482381ba13e40b4828b04de0c141d3882316ae04d42184c8f89f20d1c647861919af1b7407f4c8f89f20a2c6458d11060913e60b4828b268e0bcc17682f509f208341e6822d2262323ca15852f1eda2dbc09a8f3908625194a234c8f845a09bc183828b05e60b7417a84f9079a07cc1ec8c8f05da2bec09a917b19ae34840be8d5d1ab134861a38d211aae0cba6aed4471aaf186431c85cf07da10c266bc19109f209bc18382f305ba0bd41e681f307b2323c0bc8d86991f0a5c0b4934710c2058c9a69081089e112422b90ad22621a3c11682af0a3a335c647818f1aba355c9cc8d5e991f342c6478d1299af45a466b44f982d209bc1a384f9089239540b280dd0281395672a82a31a29395627c844702d20a2c1a38e5528564d8c03481449cab0a2c1a38e7289f30bcc0b4934709f239548988d150a66114c27c816905164d1c1a3852f1ce72dfc9b181409cab0d1c0a0859182d209bc06e8e0289f305a413786e31fa60abc06e859123a6059427c87488b2305a417991311caa0abc1168fd30dc64d1c68a852d2486114c38b90bf0e86164431c83d49cab3f4c145834716fe1ea49b1933121c61134229931d075615842c24e39847e4a9250aca11143e28545158e0f847e531c19f86c91f8137f6174828c851737f41454e03a69a07cc0e34dfd85d20bd46b5c26f0519358e59e8b450f062d1a697c44b29412a8e5098a1906ea28b254aca9514e20dcc52a4a9587160ddc525412d8a8604b21e7cf7705e648d21c6c44508410a2e1e786e7068e0c4c55183cf0dce0c4c6b18347071a0f34a58828b2a5a050a145c347268e0c1c1e786e30dba1b9c1898d2f1ac62a541c683cd288e52c478e855f1ad60aec898830504560abc00d828b1226207c4e34d6b868e09bc1e786e706260e341e69447049a53a26b1c3470412) (ReplayFast.packedGroup 6 0xd1c031832907b608240f981ff041a4d1c297813d269a052a09ec26f02720d1c031832907b608240f981ff041a4d1c297813d222e348209ec50902be058c00884490132552c67c4069868e04e4031832907b608249a38a9300ce0d1c09c806306520f6c137934700d103a644f86f280d30824034406d8a820e8c997406986ee29a2033c3470272018c19483db03fe08249a38a1f068e04e4031832907b607fc106806d00d2019c1ee81f3041209bc074879b145103a65118a2b0e4e1014185406d80d2019c09c806304de0d1c19483db041207cc1ee81ff041a4d1c51687931446186c56d4069868e04e4031832907ba0f6c0ff82090f5a28a2033c5e32646019c1a3813900c60ca41ed81ff04122842033c5e3068e04e4031832907ba0f6c0ff826f268e1b9c118831501ba04d4991934b00ce1e6c3d38a3304a210dc51240678bc64c8c5a185d3086a18e2031c13d0bc64c8c09e850b00c603a41ea816f0272019c034844700da4f3c1e8406d82de142c1ea806301d204f409c806700da051456e891a80db0d1c9a3826f02de142c1ea806301d204f40da813900ce01a427c86e7045a0c545918b7f0a5e100412440678bc63e14036806700ea105e489801a80d304f4285806301d205bc09c806907a3246c50880710b9905160a28b6d16cd05160a28af30bca2bd20a2c5e90bd62d8a034c50b00c603a40da934702720f4451f852f027a178c1ea816f288e0ea4552826f045a051420c870300d2015420b881915d217a45948b7106ea2c22381c3470dce0c549a38a328d7f113498245cd841202ca20ccfaf07de10649e74145868e1b9c18a8231045a04e41e88a3f036a04f42f1850b00c603a40b79347080e28947da8f570b920f8409a8d6302890f4609e850b00c603a40b784f9268e0d1c1e886e704920c521e8c16f0a16018c074813d2552174c2f19447075213e45529347068e147435f8315191e1adc2ed85dd08ee105434784570ac2050410683d1060e173235fc1b5027a178c552813904de4d1c1a386bf16fe28ca35fc7b316de0f820dad34709f205bc285806301d204f43718fd3027206d412486bf01da178c7c2806700ea331414846bfa68e13e40b7850b00c603a409e86e31fa606d412492a91a2228a2124c0ed0bc62a9411385d31f5e16342ed8aa71f6a0fbc23b868f198a112c6358406836b04e47e9813d0bc6142c03180e902de1e9c1f081b50c9e1aba0dad3470bc60d1c09a8287123610e435f86ae827b142c03180e902de04e41a3813d0dc609240da8703205a4d1c057861a8e070d1c09c813d0dc609240da850b00c603a40b7934707c2082430dca1f0d9228aa124c7a30e0506d609c813d0492142c03180e902de511c1d48aa504de06d4387902d015e186a387c139027a09240da850b00c603a40b7944707522a9413783e10412186e511830b941e186c50c4249841a1ea41f041b582de142c03180e916ba05bca2383a90a16018c0748aa504de13e409e8b2d051a2b8c5bd8541144e08245e887a716e504f69a3826f154a511c1d4816f0a16018c0748a99045a06d409e8249164e2b7c5b58b4b16ce2d642a084051475092609e81b50a16018c074816f288e0ea4552826f268e2b841858b310e1e2bbc1248b5c95c31b1c3688b4e95b728645078a279456186e51d8a2e861709bc55284f9288e142c0da83d5028a186c185470f944e2df2185c50b00c603a49a381b50a5e2a6414b816f288e0d1c08e830b02820f443874a2795ca2d7c51d8b788e1f39446aa8e291dde02dc012919d22090516285806301d24d1c297816f288e0d1c0a28f1907a2553c777461ba68e28cc0278313268e186c14a909d08ae125235fc45d2205186e1d490a32982123c513855c827b06d41a38a99045a142c03180e907aa05bca2383a9154a09bc9a386dd062a087c381902d0f5a4c8c0a2813d0c36530456d870e8c370ea42ad8a33214601a435f848f2566186a387c52f1dce28cc0348b40827b0fbc027813c836b2a64285806301d205bca2383a909f22a9409c826f041a28fc1f087750f5e2c441168b6507222dd43668b7316562b845bb81b5043e2bda0dac70f036928ee3be8a3a953313e46b54819965a2de41ba8b0c880b1b243678b7881d307fc99b40639032118c03181ff200a03a420286e7005e2a625a9c33f17e12d461668e3880c72064031820d04123ddca154063903204e49a383e100c61e9c51f852e80c70d1c40c816f0a160f54231813907c234147bb8b51268e2d6c3d481450a66018c229813c96a320649a383470ac650ac4118f77041253749b14af1867e287240cc16f268e206445791a50e8e1e9c5a688190dc622bc8d287490d7a1d1c3d387a30f52511c81687751fa605bc1d48aa5027209bc5788b2b16a22d5c6328b730d922d4a632c5371e222b6a5abc4f91a22356a5a9c6ef113622cc96f8b7696a301bc0584af1915e28a240cc16f154a04e440c83e103fe08249a38a1f07c207fc104820d145a45ec51185071dde2bbe3c1877916f52066285902d15662bc40768aef222106d611f833f2686226c40c88b31f560d6c0da932e95df142c577826f09f20f54037806316a64f3c9ff4b3f843e0a32577d02d23612b965af8ae50a822df2512caef168928465128a2b0bd62842578d02d1a092ace07481a88a17511c1d4826f068e)) (q (ReplayFast.packedGroup 6 0x1ffc13182d900b2201c10e800c8da71b4c5678ac08da7040c3698b9b181a17a436287830dea22943e2812702ea3942369c0cb14822b5c3c185e917490e6e6058b2d071230d20dbc30d0cee0bfc1d5879b17ba21447f78bd1041207dc04a83dd06623f3c0db839b215e50621cdc7130eca1aac356863d0ca6178c1cd8af915c62d9c58f8abb04821624369871b10de166a1cdc37706de30820dbc30d05fe0eac3cd885117ba0f7419286770e263fbc5e8820903ee025419890af283214dc04a81d30d561ab416486530bc606dc1cd837706de2b1a1cdcabd06e22ad20dbc1b715aa0e6c08187e51f56226c37a8d1d0d8e2c623f2c241048a2baa38dc103102d06de38d81b706de2b1238dc31f0482091458d8b98861b0bfc1d5879b10a22f747f78bd1041207dc04a90af05fe0eac3cd8bdd1f9e21447f78bd103a608240fb83dd0662025419286770d761c7438d8b85061a1c4ca0c853705922dc45c387e5173d2e1633c8baf0bc20fbc23a84590cb21aaa5b8c36f06e22dc2594cfc90de92b3e1c48ace9637032c56bcd1d1f8e049a566cb8515ae0e245c8467785fe1e6c1d58bdd10a23fbc5e882092a5e1db40fb80950cee0a52562c37717151f965ff8c1d16362b1411f81b6861b2e346038acd18622ca408186cb0196049c3f2880b0619025638f8fad1e461db481984f50022005400c809520152e3649c8b8d0e3e3eb4791876d206646b40088015012b025432c82390d5e02b4302807c97bb0d0c1ee4bdb8c0a10ba5eccff327a12f56344824f0d1d2ee622e85b50cc92e9e8f390949727013c03d929520312dfe22e92388fe31fc42ee4b7d8c561a543444b57878606147a84b4f96ae2d3a5bdc56f286e448a455cf6d1f26439c4554b7798fa31fc3c28c4096e711bc6c74b6f91263932276c45b225612942559375009e10a401884ed242a1b025b6cf5526b62f525b5cffb25912d9685f91f696c732146438785188d2d8635e86b50e4644920b9c173031a392a5afc3270646073a5aec20126712d66364853b14752d5e5ab8bdb0eee2f625abc77f0ef62fe25a7cbfd17ba1e145fd4ab3854e2acc9ff4b4b874a0e9c81a48359f6e08ea3f0c7350e7641ca321c4410c85159e26c872b0acd036605b84df093e455c41788351e561f847a280d89683119401981991f022cfc058482786520c8c143450b848a19bc786425f847e0b4412f425784ae3eac413889b0796096612e86f684af095c12c850b0795143e41a88331e8a211c9ae850e88872164221924b0a252cfe158901a836b09d40da807f04661b9c8024b3182c22bea593c2e722dd2c468249312961b15949724b09809e10ac03e4af7806252fa57ac46d09012bce12a90da95d352a43334ae58c62119422c47978f2e1db22ebc2470bae0a1a570c11924e52b7e263842495bb123c9734adb95b62dec3c08b5c95b71dfc3c48b609567455411d4aa78aee42da552c631075e3e7423285a9075a47fc3344aa18c6211741d785b52759175e19182c880a7014c2eb84209533424423e45018a024a7a142d40305092a5e2c9915a95271a7c8c5440581461012539c10d028129c621694d694df4bdc11a8ab3209d29ae13b93fe880b06a47c540ed88ba00ec07691cf080929a623c869720f1057e28381d90ef2057a520c0cb024e3f1c96045258a4a4d4251ec78d24c51fbe364812d0fde1bca51cc34f0e0128ce1a787af2a0128c61d590ac90d71b24243886a944f0ecc8944a258692335a511c6db26d92866082812a94230814507c093035d22e62a183a3025a4cbc42b88b892371b74992422183fa4adc110810c823304646144819821a018a409cf5d1eb61b5c3dc470f820a04a2262c105090e03442628fb1025103be24580ee8e07469423185b5229e48c4294935e8c730a0c980461b892e54722efc46f1a01173629084b28b2313642b2885c8aa31d7c83a453f886e2a2229ccba717721dec3c28787190914be79490208a1720a444f86f689f314e429f8510886b23b43bf88e888330e7c0818faa880b16c48e144018aa242b21e8ce610aca397a185c0271fda0ffa137c72520e5093636486c518f5092638e8f3e829700bc0a541f38056025a0dac275027905be23a8432829709ac11b41458056406a09ec02f25ee01ea09cc49f1bf503b622e840c81bb4e7450a93a50ab9019e10687b107c5018e137806300ce091c59f4069888e54aa033c3470272018c137934700ce01a43718fd301da037419483db026a07cc0ff83dd0f4e1e8c3c98775041208340e9813d11ce006c8dd8251028a052c2ad8a1509a6419435e8749229e2e4a0a5c135269a53040a594fd08622ec451c414b8bbe347a0a2c5372982164209ec24d00364c7446a88e9118e235c2c88a9715e101a603383470272018c19483db04120f7413780690f5a04f41bb8a6c80d30d1c09c806306520f6c104826f00d2051453883470272018c19483db041209bc5378067068e04e4031832907b60824137814b1481057e38585410746204a0a5c3470272018c19483db041208341378a6b04de04e41a3806306520f741ed81d3041207cc2868a310eea2bc445288630aea15041a3813900c60ca41ee83db041209bc539879b14d905160338377027b0d1c09c806306520f6c104820d15420d1c09c806306520f6c0f98209147a019c034826f0272) (ReplayFast.packedGroup 6 0x315209cc3ff0272315220dcead1c1a12d46698d37031a544c2c88ea51d5e4d9c0d68834801f00e42da8249096a08a43278bb118aa106c7068ead005e00d4009801d001e168c2da85a90c9a196c3938cd31a6e0634a8985911d4a3abc34884590fca107a20dc02f049200e401a8013003a193432d859307fa20e441987dd108e106c09c8e2088d313cc97341399a1232ec866925b02724b8c7138f3d1c45106e24f8593003a0ff441c87dd049200d45b48d4a87ff127c62a42498b46193c11484f7049211a45d885a90c9a004c32d86df0a3242fc22c86910e721cfc01c841b0e1e2d0c1ff84eb09aa062c71444eb8316388a1ffc7390e7e193c11484f7049211a45d885a30dbe16d401a865b0b52146485f864d00261164348841b0e1e0ffc69d8d4109ab15ac62d43ff8c9e08a427b824908d22ec428c802f006a00742d185a90c9a196c36f8593217e14b424b83ff105e20ec26a90e509d513562dd8c97259a350a234c2490a3213dc39c873f02de00e401780350026007400885b50b52193432d859309aa13a422c846908ea4b9c2a9870f0fd2153469e818b1c21154e296849502d212fc3418f5f19b2209475344eba4ee3e7226ac2490a3213dc39c873f02de004c2da85a90c9a196c2c984d508b213ac97344d5807200bc01a846909aa153667e91691ebe02b4a3b8a83151e1df454544d59a7a3afc2a98ec6883700442d185a908361254973441b8836219c26a45198a4e004c32685250022197428c854d0e9652a228cc64d0cba1464a54483583162ae459d45198a4e146427b8231002219740b0884d03f607e441a484d8cba193428c8527051e05941d681610a4221340e781170929213639c92e68fd32d1459e8b490efa3be23b9c2991d391a0e6a28c9b228234f22a9ce110ad6062ca7044f78b5216d4227c02f0871092639f85a90c9a196c327953e82df13dc118802f0026168c2da85a90c9a196c32e86df0c9e05bc1248553089e55022a9d0e5086509263898039006a0044341416f849205bc22c44f78cb6154c38982310452168c326865d0dbe193c27b92e68aa71c4c2d1864d0cb61b7c2a987690ebe1fa22a9c231005e08a401a865d0c9e154c7cf83ab076a0c0c05688348aa71cfc32d80390022168c2da86df0c9e1dcc7d382492a82154c25a8494906b293c52f837914e91dce32e928e89ef1c4c01c8035002213dc341cfd70ee6453439f879328ba06b408a44f7807200bc01a8013106a1cfc3c9884d0d0613dc0d68f2302292136aa48303015a297c533836d149d20d638987e91f0e0ed41818817815a2a22403c00f08ee107c24791768fd3498c009876d049249723f2c71715b9167636c859d0e091f8e213911c8e3b195c3cf87468e1f14a489c46f786960bec7fa46b18bd62d4a33bc7a706860ba4a1146738412419a251ce011a0e063c69544198e321d221f2c0a1284d0ef61918325064e457a1cdc9770f0a25d21b3c279005e01fc1a38232863f3efc13340bf809602fa12fc3f1136a4b9c41a410b821e042c2b042598d921bd212bc4870e1e213425142218d8a1e0c37941278a4e1e947e640a998ee30fc19d8221182a0d9c45187ff0152049c5f1822d18d2095c63c836b1856087c5da85eb04be0e6a12bc22d18d20cec457821f16922ed41b485eb0d61049e0548221182a30fc1c0837f18f222bc5a440a998ee088460a8367114e1f1c61f8c610f120cec0938bb501522f8c16984191e362e52054c127176a318461f8ad103c631dc1108c1506ce229c3e388a50f8a228c3ff8789067602a41e58395072619da054c33b05960ef412c8c01151e0a2461583691692024c1168c690bd602a412b812a81530c7c0818263172a015c0f680a8824f318461f8ad103c631dc1108c1506ce22943e28345043e2f8c19d8381083231e45ca86e30206049c18a4367987e31843c4833b143a315c38e8ad103c61bcc3638c6906ce089c5da436786761bcc3638c690d8a31e437b86e90bd231d463791210b1a30041f2822d020a2f8c62c848b06ce19cc360471d987e0cec6308789143a4d1c62b422198ee30fc6308789067627241bc837b06fa0d945f18b4918f230ac1448719252630045ca92c1113a229c40587c71e360b445478bb518ea195c87e80c704422b440988c570e3714a45d444198702106463c4127818e049a0a1c351021a4a6c0a146738e3230aa20cc36706fe30ac9498b48872300b433942d986960bb41ee4259867e0b2c16682d117c62a3c61f822d18d217ac363825917ba0f841c883a903a608245ca8ad10206471c5944259859a2f8c1688c3f068608b46348c75151e0b6463082cb0eea10641ed832b04b2018c56844198eea4d1444d82d1187e2a3c11f833f041207dc56884191729096619e83a7075230045ca823f08321f8c44d825924e91b4e1a582ed07b51ac612f867798560e6e1448c00866313a4298430d991a023216cc20f0f622f420dbc105267e1f8c3f48fa1114e130c35886f281a746ec21240cf81a6033447840c9819a388204ac2091e69016617f83ab0f362f7414b83bb17a20f747e788511fde074c107820903ee0cc404a86770e3a1c4c0b1830d036e0e6c5668059180a2c945d08acb019617a40818ad680b31b4c5898b2f156e242c576890d0d961e0c08182410bd23a743788ad71136228c06780c90832))) (q (q (ReplayFast.packedGroup 6 0x4f0c9e54ad195a22b544f5877713d12b563be878314092b465008a030ef2279a567c3ed07de10c2566c5a90cc10c6602b843084cf0fcc1f7867b1e290986133831904c12b2e1208fc2958f269456386090fd12b1e3028603100d2ad655a8a010f1227a2562c0130b5208e2560cfa70525173637085cc957b280c3bd8a009577195c3278236957301dc2184ab7840a23a255ac7850f0e279a520c3af13ef1c647db49af8cf217624bac3251ef125a62a384ce92a71c4c83946bfaa42214435f4839907226fa4a8c013046d25362f489c49283141c48c490d8cfe3e72485c3ed07de01cc21948a9938a271c3bb89c887370e6c4b4482f905e253a2c8c591118d219e009927c909b0bac8b748398bca271241acfb306a608ca409c81313f120be4a087851299204e4fb8785135d201e4d289c50f0a271a3fec9ff13f61dfc4d847e993fa27ec3c289b08fa31f444f247e588a600640f594b88fa327f43c189fa8edb115415282928e9727fc3bd89fc834f0fbc76a81a71aaa0fb475b874b030a51022f3c4cf11ad16462f488e88a33114c226931d0ac112be4bd83c186e2263a0d3c3ed1b7e069c74e84af056247bc1f7874b1b9a32cc0118045078220e441987d1108e46bc9c98d81246a378a1e0c1a71d3a12bc8f782b1002647b43a583ef0c7a115422383f307da0ff41fd85930da2451433286a105fa0bfc2ec8433134a250c4e083c1048216242f387fa895f0fb46df81a71d3a111ca8181690e960fbc2578de3251a15c40b48df31b9a36048509393033221146c88859253112be0d38e9d088e492405182ad2a061d2c00983ef034a37cc6e68cb31b0211ac02281211f4612bc8758dee84bf097c4a8898b06ea25e212fc25f12a60e1c4d0425f86da0dc44b141a7834e367c2c885190596097c35786ab0cda0b2c0d383c307c226947e286130bf2183c4d68941135e26cc9fc901284bf004c8d187e50eda11ac28c8481108620ec4228831034e0b2c1f083c3134a234422a84470126255412f89b50cd21fa41c385930c0a031c4bd938f07f23ecc37390050002008c36789b311ea0ec4208425f91a2024c22a872704be0664a54425f834e115400981a905260d8412f47e58eda14640d382cb07c20f0c46884550fca024c0ce81a529521fa64aa846b0902210c41d89a508aa111c4da8669070e164c302897b271e3ecc1138001005226cc4a084130bd238ca3f2c01323451db61f78dcc8a3314643a5c1a71b3d146616581a707c20f0c4d841a78a32069c1f785911b9a0284659802308d61a469779401271d069e0d38d028b1f164c9c741a7810e14641f683ef0b1e029c15f8cb3034e373492c8df48b1f16441f787731c121f5442288951b9914662c885190b1e3a741f68013002e0fbc2dd8275278514662f1858f1d3a45a4009851923da355228cc58f1d3a111c0098f690b1e3a741f685188b1f111c1f680130d2240c47c1858e8d231a446aa4717893e22a2387c3ed07de10c4469469187de3b542c8868385325142326c8d30bab0fbc1f6842e8b770fb49e5459d936a262c1b289a082eb1b2437740d982ea00a406c458f896a163a2c8c3ed1d6d163ea9188d48ab70fb400983f1003204d497c45539222263c1bb89b48a9b00b40518199012d146675b94971aa908ae115801a876304141a08fd50de507d60279498827700c422484f1201254c42034113826a044c2bc820103ea154c2c8844b08921114988950507621582089c135026600c409d844508ea402420385910226123406281bd10c2156c38f90fe827704d4099803107da04ec80484070b2212ac24684e924d603142c7819716c904ee225813b038228541d8c3b10a3104ee22e8449002a04d409d80311e5a43dc2dd854d03fa07c4104855902265414248842100a6173c84085d50d521c7c7d3876d0b3a102c98b86e10f7916762ce86df0f79153600a8133006215322ddc449027628542ab81f11726044a2c8c0312012101c37291948aa704cc0188015041615369f4807a8a330ed414a450f89d20fb425584a5174d13de35c94c2824b15d43fe812489d715e47cd44d586c20eba251c52b01e614c2227c0f9288603d220dc02327290ffe20f84771ead092606192e682ff0c9418a92ea82e706e49ee400f8b5216d4227864f045205cc00782490f4205fc5d8424f894606140c481811a1509260b982290b52193432d864f02fe54fc5d8417f82fe3e72118cbd51f5e1a220bfc5a30b5249dc12782311f5d05ce0078563049200e401a801d0b6a16a4393859302e60ffc75c8eff07fa11b48c94173849200e401a80110b6a16a42c98172801f003c1248039006a007400885b50b52164c20d81739a9e05cc75890f528f23d7a0b9ceb91ab238ac7af816902fe421c0b9441b8e4e0ffc75c8d591c56062c7af43ff87fe343469e8d61093e43ec2b2850e87ff106c75f83ff1c21106e87a83fd25f638ba1ffc18d0b2108c6326865b100e439438b92e682df35cc83f8d7e82731e8c51c400f8c9e19342d4865b001e05bc79c8813007216d412484b5046200bc01a8013003a1c9c2c9841b07fa20e441987dd108e04e4710864f0cb619340098035005e00e4118816f0b6a092425a800f1e7216a4393801d1026106c2c983fd10721f74419884702720ffc55c81691a9640e467143ff849216d401c84b50c9e) (ReplayFast.packedGroup 6 0xbd47fa80670752146216ec35507360b741f787cd07da2f6c4a8439b85ba0d5409580c907da004c00b83ef07361bdc1f082ff15710e6e1aa812b0192018c1f082ff11d90d5603189ff025603241d583df025603241a18987070e257c5e888e686431154179828e85bb270c16e82ed825603241f042dd95da04aa067c12b069e032403180cf13fe0eac1ef40cf819e04ae3a5823d0256069c4d98783135603242c2412b847a069c4d98783135604ac4bd833500c626dc29b85470a9e26a449683c1020e08f44d981a70fd2018c4db83f307e21c7c7d391f32a5e19b433c839b10260e7c12287f5064221dc42b926f1e4e26b437289a68257018c11e89b7034e0fcc1f8917b13661b143c189ab02560b747d3855285bb08f4064917b13661b140d38783135604ac22984470dd2161a095c23d034e018c4db83ed07de042c4d3880712d226a409586b50dce2e7c4d6892d020e10bc11e89b3034e1fa403189b70bc6184c417833f0dea204444d853710e22ebc3b5412b9366201c4b489a90fd241cc38485d50bc62b1c30985f9135a20bc4098589067e21ac983410b87da0fc4079852312fd032611e812b021626c40648fb30c1e2692064c23d021604ac06489ab13620d5417682dc86ab0d544d2860f0e0d0b764bd89b10026006447a82dd134e03ec28380d11c410bb611e812b021603244d88453088e14ac16ec9131349032611e812b140604ac11e810b1446269c2298447122214cc2868b991222269c009801911ea03dc064412b8216018c09583ab074a09bc4d186dd06e22632095c12b02160d3c1ee412b80c62bb44ff83cd02160d3c095927b0f2d04ae22a8feb05ba0a540318aed13fe042c22983ed0026005c226801907de3c8c7d691f3037a3d3c7f5816105e60bb40ff8077138617f4219410b834e042c3c181d300c608f43a687e9136e26ac454871f1f5a47cc589952f0a8e19e4496839b1352204c1cf8107048a2ad40958b9911e904ae1a08f3302552ad61f683ef00ae2e42454c23d0e9a069c0858783135622a4501c20511a122a611e85528e9b069c085878300c6004c00b801907c61d3456887d1263601641c5895c8e9b069c3c183e302d2114c00c81fb041e058447683771e46233a1f1c3e3040e083c46143e38026005c00c891904064c6a199c3a517b9042e031823d1366280c1d5833306860f7411e89b3034e042c45487d08667262411e89b30712247c10188e880c708f40d3874d06662b445a280630eee26cc1f188a9841e23a2433c34b04650f8e0d3877707c2042e17f88e880c7069c199874d15a208f42298447002600644da886707c6018c085820f03f6081c04c81610a662484446c0f715f5042e0d383330e9a2d14568823d136a042c4468ff08217069c199874d15a20f8c22984470b0d018e229844d041a018c085858487c70ccc11e89b5034e1d345a283e3111b0bfc47543e38e9a069c199823d136a219c374826f15a20d0c44683e284df115422983a504dd223610788ea90cf069c199874d168a0fb41f78867138e184c2174867834e0ccc3a68b4507da0fbc4b08bdb11510cce8bd81a710ce22343a580130666270c7f48238911b27f43bc89e490cf1d2c067c34f0026033a3a5c23d13622d9c4d2423d834e08f43a6877b157a1d2c5b389c6847b0eec0d38867140a2d4c3f48a01170a27c411e85e30bca26bc409423d90ce28140d38b530776280419d8b8513e21b1c11e90ab175d08f64338a05034e2d4c55a83bb14020cec5c289f1100e25a44ee86c7111a24f41cb8107101e069c3f483f307de08f45d285e1105e204c30982450d5a0b941cd4baf8fd219b433f86790736204c1228f0c970b069c1dd8b53170a201a5d2c7e9048208fc409826707352e165a981a707761fa41f683ef17b52d4e4338b530c0627f25a9c867170a27f2511c3ed00260fc400c8a230db654045a9834916912e164338b85171b183c4e34b8590ce3ecc4e38fe912c3004c11c49138c1e4d6a433c38312c2069c3c38913170a4cec5d28b8d13c2180e3018866974b069c5c2860f13792e362c980132901244e1c18b8d0702244a433c35310cd2e364b0917b1719244e1c1896116ce244c1c1896116ce2e944ab8ba111a5180e329860296a70fb41f8852316a52e961c1896116ce08144694ab787e60fbc4e08fe3128525860d387850776247c3f48ab5157a0dac4cf871f2a5e2e944b08ab7174223a25d2c45526052e8617b8093015d2e7e1db935692ff1ba425d40cfa6765242065c0cf12fe032c47c4b7196e226c25cdc6d712a52e164fe878713c922265c28888957b2af43c2877f14092e6610588d0972b1b841f683f109652e4e1bd8988972310c4403460387e60fb436c86030b712e361be8986971727943c489fa970f0b4471c4b85970a27ac3bf89e6970b1e243c08a0296e327fc3c089e496cf0fb41f7860f085d2d968bd823892d30fc41f7896896a71b6c259460b87e60fb42dc860b27412d2607a84b8968b27ec4ff877713f92cf619a8ad781a22b5a59dc77d13f52cbe00986df2a6d2cb61d3948e964b111c009809905e6027a58fc20900f92c6e1a18232963311541474b138a9e3eb257cc01304752bb617a845505d20a3a4d7c3f307de26ba575c59111c127b64f6864113f92b9e57389ec95c70b9c8794add87da004c00b83ef15ab)) (q (ReplayFast.packedGroup 6 0x142c144896e8263032410f83f307de3f8c35f8657052e24a41ad81a70f1e1e7c0a481cd02621c640a9841905122ea410c86c311d211341f884530aba3c4419d86f3113622cc46b88ed06760e6429d82fb0eb2273c337896c85f714ec3f78759127219bc493413185f604c44c1836513310bee4c48365133d04c6098898506ca266a098c6c706761c9c2f2858911d6226c451889d116621b4405859b07ce25e487e80c705f61f944c9813111e50f9e1f3839306ca22fc4c6871125be13e43a9435b839a0d6c468887511b90e765c589b086b7032436b81aa829320440a481ab911a23720a4c1a702920324473879f11d1052640886bf039a032422a86ed1196069c30889530f7606ac0d7895f073a0524063895d135627ac32b833b073210643a489970e120a541ad8267103a278c406889f21fa23ac4c0822d13c10e7640888cb034e1844064895f11921afc0d781ab0292204446581a70c22073437680c912a61eec1ce84530cae10643a48f470e121c3c40d88cf07260d6a387c33b116a227450e870f13460e643aa85370a76201c4ca470f916a0d94387859d25bd1c3e4c680f313ad0e760648953034e073422989b7035605244af89550cae10643a48f47131e1c241ce835b103622d496f8537100e1c3a4afc95f1a4e1f8414f8e6292bf1f8414d8e6e91971bb4465461181921afc0e68611115e237446880c903b62334462929306ca233a408c0c90dae204447488dd034e07343c488d090231afc40880c90dc62332408c0c9035e1b5c47480c70eea1b0c408459187e60fc42c84929839a2342475c6c70bca1bc2465c1cd0192254c444488d839a2344064878112a623b243ac78911d11afe0e680190d7e460446888c310ea0dec4664875819220061f983f10dc61b0235fc6bf039a032410b9197119e23441b488c28e1f26a429d89b68d7f345446145bb8026006444689148b23164436041cd819216ec0e6459188a6006438c873702ca34520e6c0c9039a1b844a988ed0e1e164446e46b196762792313c0c90b9b0fb41f885cc8b2303241f683f10b9a073226dc0eb05f507360e688d485f71b8417ac3ed07e214a425d42599f423c9a0e6c2fb0192073426d825911cd0ba636b88e884b319b4064871304aa0fcc1f886790d82238436f86d70dc6164446f88e9119a404c9fb8d1c839b23b447380c907e60fb40e686df0c9e16e430288d2839b1afc38788dd10d623a417d83ed07de237c46985eb039a232c12c850b11d6238212cc1cd119621ac47482fb11be17ac43c88711002226c35882591192230417a8a3e839b1afc43588e905f6237c2f586c901920ba41d3867710ea23344608131039a189a435cb6711a51c3e0d380c90efa23a447381390c1e234a35fc0c90b771e9c473459d925221aa17dc8c70b3a239c06482fb0f4e234c30986ac8b3b231c06483f307de239c7f187a70d7d032606488e70b76004c00b870f00f6167430788e891d717e4217487787da0fbc34f842e819316ec00980170e1e01ec47383ed07de2f6c21785e30bf221dc064877511d61b149a188a30ffe0cfc387805711be49fc47049298a6e14ec40388d692270fb41f886e9096522a622a84470cc208b433348778b76231a43ac20d1e691b2e36588108b3b16ec56e44af895e1672435c5411189204e03d870e8db323d44bd89b31352204c4d344af8db212ba42bc9fb13b623fc4c3881313a116ee2dd88e68d433ccc3504841864e0cb4143482f88a60fc422683ef099e134c08b855c902703441d84811866a3c3c960480787e20fbc08b84d68fd3114c00c816703de05923e6c3410de519ae1d683ae8c9b19bc9384641848e4e12308c013002e006430845bb8b761932308c8d12636078c46045bb8c8223ac2dd80670f3623b22ddc64111d6019c34d87750c220e9430385e307e60fbc7f185bb0e163dcc47088df1196142c337887524e11846320834b0c0e18442f183f307de3f8c06487750f621e6c47687cd13f228044f889a113d219ac44d88711166142c96f932712ee14ec49e8beb13b91f362f186110c0e19041a580c90f621e6c47687750e160fcc1f78fe30026005c00c88e111d2237c467931b073a19ac44d88711166142c3aa806d119614ec4628beb11ad1906320821f11a223ac1be88cc8c83181c30885e307e60fbc7f1823d0eea23ac47088e911be234446486c5067619042c486f11082166a11ec23d00ce26d2031c06700c6281234ec9ed12bd16ee34e85bb05061c3a2ddc5bb04ea1a72178c45505e11a761f68013002e0fbc475806711ce1a9456a45d98dda231c16583f307de1a742ec85bb11c22bac02b8aca8f2f0fcc1f7823f0482232c78b88e08e9b24ac1b889288e9714f44ef46d986fa0dac4bc426f875609ba305c6d90c151c1e1538aa48def11949af46a186824cfa2c3c3811705154e01383fc80db1de403642598682096218dc5af0635153e1548aa087ab04241ea451980664f5a270c2e32a3504e636b813880a711dc02944db875650ba033c72700cd0f0621d84da871f0aa41c7439f8d424ee21cdc0a720810d56193947c8307060c94640d5804203521a6c2a121d90bb6154949c85bb11cc270412b809e5132067c3eb2839032647580678256069c06780670fa20bb417f8013002e006447487832635019e09580c906aa0e6c1a6858505ba) (q (ReplayFast.packedGroup 6 0x250c19b83ca825b270c07380c9025a0bd417ec795173608f217ac0c901ce270c09689a5137a27143c481a70f1e271c17a82fd06fa4d1c4be42fd938a271c4d2833b137a1e242298447137214ac2838a1d113622947d08863078626e44de809907e20fbc2ba8537099e26ec9a48e6903e224ba17ac9c5134a26f43c481a70f1e271c362809908a6111c00983f1002e00641f788f703c61f34452886305ea26e42958507070615d473484170a6e07b4267892f0a7a26ea17ac9a5137a27143c481a70f1e271c1f983f106fa0dac4be89910dd23e9a096c9a5137a27243c081a705ea1edc4de89c905ea271419d878108a60fc422683ef078606dc17d89b9143a226c7d082fd115e25f41b289912526157449784cf025a26ea17ec453088e004c00b8019082e14b41bd837f06d225f44ab89910dc6195c20c42fb8026005c00c84db268e105c1bd897c836f271419d89bd13921e0447b82fb0dc227244de83ed07e220bc25c89bb018e14ec0db42fb91ee27144e489bd13724d04417889b13763e8429d943085eb1e040d3879f138e0e041be836b12ae25f44c8821f12860b44144896a80db4cb403685370a7624bc40389ba85e3004c00b801903c2078c20b92fd11ed039e07382f113860264009805912a61b7c371823a85e3039c06489bd1392270c3d381a70efa3ce44e24267813e02ba085c09905ce042a073c9c700ce039c3cd89c282170c8404c40e7938e019c3ba80c90132114c0098017089a2724385810b128620bc2ab89bb04ce270417889c50f66253436282ff0dde226c459864d01ce25ac49781f723aa01f40584267905e271c033826705e31eb44e14267939226f44dd853b138e1c2c0338775138a1ecc19f8267044225ac44d83a12915042e4e389c900ce03244de825513861eb455b882f138a1b140338775137614ec08588b7113e1bbc9608839044e25f2085c70b00ce1dd404c864d01ce1d444b5892f0cda1382064c0c9138503a617190f281cf0e8c2a1932e819303244a18ab705f6271407387750f621e943cc89a5138e272419d870b01d21934178896a81cf03244a182fb138a2adc0d38067138e0bd408589bf10722694363833b0efe27240738c6712a624bc4b584bd072e09144dd8107101d0bee3d5933a81d3019c3ba86c501d222da178c3990e16019c3ba809907e20fbc99687530a6e19b426784e11376150c497410b8f4a026417e82f08193026406489c502160b2c17d835b138e1e940d383e705e226921f3c77f05a22724633896a86b703244e289bf0d8e0fc41f780670eea1ec43cc9345134a272444d82d10e1621c4459896b265a099c29b89c1099e16242e389bb09821f2217dc2f5138e019c3d889a505a60bea085c0c9138a042c17a89c700ce1ec44d2838105f70df44ab822d12f90bd604c87a50dbe069c4a989c90efe0bd44d2410b85f6042c2e689c68217004c00b801900ce1ec44d2837d12fa042c1c1841685f703244e289bf0bd61b1c19f80990026005c00c89b907ee1bd444d88b305f6271c03387750f621e644d289c907021c2c996839912ae1d4c17b84730706486c20b80931a650bee06489c5137226fc2f587a5034e0bec4d2877f1392319c707896a85f71e9404c82f585fe0bc610783e08193095400987ab0c062d9204cc8e710d6026406488d28133189c04c40c991ce0fb41f7842f0862015c30985e3125223a446a82f1118e1b24064879705a23f0a0e6cb93123d032606488e712a61b8c6338099039a0fb41f7842f0026005c218930b16ba24a44b3837b120d0bc649481cd086a069a174c64f0c0a16e20e6c0c901321e944734099839a2344009801700324c6c04c80c9111a1e2417440998132069a0d5c98106f6246204cc0c901321cdc39e907282631c4c36b914a8133032400984470262026c04c845307e2005c226801907de4c6c47386570e3a3f3447487750f1e06ac466850b25821c64949889b0e3623142ae8fa111aa4d242f341ab8262239c06484470026026404d8fcd0f1e23b40e688d10e3a23a43ba86570032005c98d86e3115e0bd43a488c111aa1c2417d93408263032409882f10dae06ac0d3879f11cd0bc600c8013002e4c6c0e688d1059603241f983ed11d21e240d3835b119a1b8c4a987bb0d461a942dc88df05e21b1c2ec435b839a2344474833b0f12032496088a70f8e3c6c1b288c5119e4a4c1bd88c285ab106414941318262239a10cc60b0475052636f823a82630d6c0d381490d7e03241f983ef0f3e1e3c49481311fc60f9c0e680c908a60fc4226850b252608642ae84db1e2223a447688c511aa0b5446b450b8026005c00c931b11d223b4467859d119a28d496043e7839a03244578219044e4a4c1f344f987320e4c4d143e78026005c00c931b11d223b4467859d11be238436385e5147504c609880c902921afc0e6845507ce22bc10c929305250f9e09893a085ab0cec3f7413181920fcc1f68013002e04c436f82d504461814409413181921afc32b892906b6069c3c7879f08aa004c0988b2f047210643a482950e12099c17a88e90676237427c83e705f623b227cc9f3128e273417d8af085eb03cc17a43e7a68a23ac4a442fb8732226c459859d0ea904c6064892906b6069c3c7879f07e60fbc7f1821f0262279c4f589e11302278c19d85e511d6226c1b28871132e) (ReplayFast.packedGroup 6 0x2d64499414981320fb41f784330d4a02c2093c01700da02641f6801307e2006403880f5024e208c39e84b8824f01b404c8071002e0bbc3d381270292114c226882f0aae47c2093c12702ea01b404c80710032004c07a809f1c6a37fc06c8e6882eb114c00c835d02c9049e00b82ef105e049a0a4c91911f607744d5412780da0264038801705de006400980f50192015c3d3877505d2027c22983ed089a0fbc2ab812703b607240e78165065a1c6420c8ba90d8610bc2f1869b0d4a073416482fb282647c418f8918824f114c22685570032049c0e481650e3210645d486c30db23b9c73585710355049e00c801301ea114c0b081270d861ad437086d906c60da2093c3ed07e2106425d836905f90326036801301920ba455d40c9813e005c17780c90fc2069c1e58b708193005c17781e30fc2069a04fc06d01320fb41f790a5002e01b41f6801307e2006404f88230dc2142c06484b901ea200439b917a8193026404f801710461434053806d0dc20bbc06481a70e6e41ca064c8891046142c370845507da004c1f8844d00321dd40f180c90d5e1aac2fc8693097219dc07a40c988aa111c1f9844d2171027e036809907da0fbc26d801705de027c036845307da11341f784310ab62e544178557060e272c48c88fb019a35d204fc06d01920ba459780c900da02640938071013d049e04c83ed07de049c219409f802e0bbc229801900da032443b841902ca0ba40e983ed00260fbc5ca80f715f6027c21841278d4a02b2064c01705de01b4093853d0191049e04c8453003205940b0871903ee13040f040c980da0bbc00b81d3013202b406480fd8ab62bea064c09900e201cc04fc05711de241419e891912462e544178915122e14ec0828a191f623c9a00bc2ef00da114c1f983ed0026005c00c83ef0a1603f437185cd290e027c10f80c90eea1e9409380f7062a0c94116880115ce1c2438c873702ca0884218854107ca17840a485bb15f619b427c8175123d0886093844720ae049c07e86e301921e942c8891c824f026407e9487013e024c102821f002608b487780ae819303f40369487013e173428582ef0132004c00c81a701923f4407b8205024e2f443fe40c9834e03f40369487013e0a5c2e6850b05de026422a8453088e004c226801907de0d0c40087fd0e32049c25e82f70cae059407b82210bf21aac34982b520ae03241e28c1a819333c40bc818b1bed027e03682ef01fa032416a80190a16004c2e680f71fa6111c04f84530ffa069c40087190e6e05942a142d580261b8c16a823705d30264309890a85ab0fcc1f682e88293006428580130b9a03dc7e986e307e20fbc3d089b3029226a426983270629052647a810512221dd404c89a70d92033463183b103a6015c05540c9819203f4371852708aa1f8416a40fd80da0fb41f7843101fa149c04c806d0a16004c00c8073172a03ec50893a081fb11cc07e81490e3224242968910829303f438c847306d225ec1b7898e81fb01b41f683ef086201b404c807308e60bbc26080fd034e1ff47dd896081fb05240368099002600643d290730dc21cf407e8acf00e2247457d80cb063e02846ff454395f624722a0c09907da0fbc217843100e6186229ec09907da0fbc05384308293006404c845302c207e40b28149051215041cec39d0a79150622a90f28293114c00c81650e32004c0a490728a7b02bc04c44c18dae41ca239c09908aa083c3d48bd1051e0b9c1f042ef85de11cc389880100da004c260860d04751306177871310024e8221ac2ff1fdd0bbe38980990982024c29e80ad05de10d229ec09900da01cc4a987131002004c29e44c18a821c4c400806d01320fb400983ef09821b7c95c8430863f032c0c48e20839b015c009801901fa02640e68b9d063e032c70394970146342218fc31f12090da6296890906d225e2296c37b06ca243a0e6c1cd136513063c884c10e2620040368453088e0fb400983f100321d24296850b16911506260806d0132143403987131002004c3a1853d8dbe08e2260c06d01320fb41f784c100e610c2286cacf00d9142e04c84e187da0fbc26dc071086113063898801158a11ca25ec6571f7111ce389806d0132242c21acb2f20e5105e9c2909c87cf115456042df8132115438c80af05be0a521e5c6d707e60fc436087190eda0f821d1d053015d0e762239056872f4c642c0435b92ca258c4ad89251172256219bc45521b10c8622983f1089a0fbca1c417582ea226c459875313fd0bf64d989a7135226dc4968b9d0fdd0bee4a289a705a225b217ac9311206143449e42f1864a0ca45c042219246247c3bf891083c71ac44ff41e1873a1eec0d341db83b627ac3a5893e83b7076c49a853b1265076e2a0854313b1076607a84b4836f20bc2ab415393de23f44f0893706820764594412d87da0fc4a1040e78f3a019c4fe40c98132081499c406d819226f407389a5138604b403689c50f120cec0d381b70f1e271c0a98829113e08820a9c013002e00641b58f1b13220e0c497871f02a6105a0dbc9a5137a01b44e28789034e004c00b80190f6e06dc0f081db03c6105c49788f7115e4a4c4be8365132106de4e48399137a27143c4833b079620a444f8a1d13720bec0db406d934a0bf44e487810732069c3cf89c700da0e041be88bb12ae25f43e3821f05e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16400b801301a2280436d834f00da4cf438280cd172d034602c806d01960ba4068812d12262582068c01700c60164376806d01960ba44a78453088e14c4990898b01a24b0468e8ad10bc617a44d789f881a3005c03680cb05d2253c19f83ed07de228c3ff842f086217e4302805713f249fc4f840cd88a6111c99085311225018e0318099041e0bfca0d406380b228cc4fd801700b201b404c850b07da0fbc21785e301ce018c3ba843100e6015c06586c50dde226c45288b30f8a0334068801700b201b41f683ef085e178c07380cb00c61dd436286ef113a217c2b1849708aa1134374891309fa15dc07d85f50d1221942c993e481f709bc1a180630eea026483987090e661a741798b8081a30fb400983f1003203d425c86e50471033603187750132083c1f693210a4612d42c080c70a6e033418b8341066a4cbc56440cd8d962634478932f063a04a2065c01713f9016604c80ff02160164107879d07c1016608581a700b2057c2f180ff0756005c22987d1024e05d40b281b701960d0c06689d513a6272c47c89150d8a1bbc0ef88a510c60ddc2ba89930a6e1c7c8a6836307b64bb437d40cd81fe0164085801708a6111c2958175075603ec0b281b71c42247406688fe8197059407f83ab021605d407d801708a6111c29580d11cd2388418f80cb122903461d580fb08a6111c2958099003207dc0b08f23039e3884065c0cb11de034448441658216005c04c8203088e114c29580ff075605d407d8a0f07b60d0c1a593a081f70264009801902ca03ea0bac10b01fe0eac3398098824f042c0368099024e082403880b0824f2c6400b805908a6111c295810b01fe0eac04c81db01f63b7c507801708a6111c295812703ba05d44f4890103be24820eece21019624720edc4530132115400c81da82072754500893d1202248408180cd18c5076e10181f702c242ca0e7c9d5122a0ddc4c941a781fe026422a8ae31f9d01660af80ff002e02643cd805905fe019c5c680670bc6005c22a844700da280430986050cd21aac33f81a6839b091c34641b782ea2754490850913d105d640f89411229057e2ea806c81ff0fb41f7806d085e03fc04c801700c601b43d8820f02ea042c05880af00e6057c0e780990a16018c3d887af08aa11340db869d0bea1a24178938482bf03fc036809902be083c08580b100e602bc0ba850b0026076c1d381cd0126032207dc01300323b7c07d41cd802e114c2238013003203dc29981cd1229076e00b806301fe0264107810b015e05d43d88b19039f024c48e41cda96a38920dbc5e300c61dd434e89fb0bea069c4b989ff13a223fc4fa870b0c9a22c49a041a7929e27544bb89630d922d420bac0ff0132005c036850b041e114c2238013003205a407b853302ea2c94127417588a6005c22381690a6603fc04c820f0b0205d476f832b07520c820bac0ff00da026410780b100e60e8a0afc0ff002e018c3d88455088e2b3207fc06d013213841f78453013203fc00b84470a560fb400c8013040603dc0af843081ff005c22984470a5603fc0e6817504de026403187b305fe0ba422680191f7a0f6c19381cf034e05840db8b5e834f026403187b305fe114c223852b07e211341f78bd90aba135c0d341cf8132004c0d780930465073604c80630f660bfc22984470a561dd400983f1089a00641f780fb01ee0d0c0f783db0aba0cac1d284d70fd23d1c049931f06b624f41ba892a82eb005c22984470a5603fc0ba83430132018c3d982ff08a6111c29583f1089a00641f783db06560ea41d2855d02ce135c0d481a783b64c7c17a8ee682eb005c22984470a5603fc1f683ef00c61ecc5ed86ea81ff005c03183ed002600641f78acf01fe03ec0af81750df210ba0bac01700c61eb407f8175069e09bc1ed4175802e026422a844700260bcc333821882bf0eec04c84530032028410181f702c22bec2dd83e320ee057c47740ff80c61eb404c80130032246c07b8203069e0264009801901f61b7445481cd04de0f6c17c82f301fd057e491815f1241059610180f6824f006400980fb282637fc0658914813f01cc17c8286802f004c03682ef002e049c04f81a711122dc47ee860f0c06520204fc7e100da0fb41f7842f00da0bbc00b8175024e078404c809f159e01cc00986d7039a08dc0498cf7002e114c177844d024e05d40f0882f0aae178c04c806d159e01cc36b81cd22d205920e6c3f307da18242dc41ab832a52a20bac06d002e0ba4177845307da11341f7842f105e1814352855702cb05940ed8dd082cb027c04c801303da02bc0498236824f027c04c8165024e1e9c21a4165813e0264101806d00e60be405841278132027c1018127059602bc04993a1066e2002093c09f0132080c00b82ef0026042c1f087a3015e024c0b280c996360f6a04fc01705de026422a80c9024e0784571809e82cb078422983f1089a0fbc19583a90aba135c0ed8e94813f027c1ce4127888e415c09384c1013e0b7a093c3370981032606482ef00da026422683ef024e1b5c307879f09821c0435386af064a0bac31a4127813e005c1778099088e004c09381a711122f4417f8266824f027c00b82ef00da0fb41f78149024e200438c8737085e0264038845300320594009844d0bc62e5441780f70aae3f44800931f126224d449d893f1256) (ReplayFast.packedGroup 6 0xb7e1e28a4c85bb39ec73c42d585aa0a5ca2842d5a59e53ea168c01324bd09be15191ef04cb1534132426784ea29ba132c0130056445c153876f01364f6c225828f227e0eb435a86bb21a247f406d912f0b71098e9f9925a84c3164c535425f82fe0b2212cc881280d08f639882218b2e5094240409397c2024c5a1421980263e749ed82c50df6289c57041efa7121cbc2b7908e83c7004c7ce83af27b60eb4164832d25d60384a4d41e199120a4a0efc49325cd07763188ae883b710dc95f41a5806606948f141d99b3215ac6cf41d7853e487a0e7c75f0461042e011810a83970ac491a8431073d06de235938f17462254696925325de1624368884704821f3c3fd833d20bd06ce01a82b104ee4dc2096c0230259069e274912c82eb16bc7b68ab282cb0b748e2415fa71e2e8c368887282a73e949c7414980461a4209dc299243904b62358895277a11ac44a92ef271e2e8c9298843108e1b4424f858910761f3c2cd928720be21bc082833d294504a62358895271e2e8c9298843108e1b442c4824110761f3c2cd8873277e417c434810504b1049e3988647110650da08bc6b909f5042ea01938e820702c47be40ff8c424ac201dc013017600ec00d40fd849617dc7d740fb8ac61a8c39f85a10b62118485f852b2462467a07bc73f08c24ca414b8fe50a6a115c54b40f58dca425a074c77b0efe2aba073c4ef26c903461c4838514a9033600982510035026600983b5293501c65d88f59255101b607490ee80cf4aa47d78bb080c7020c28092a080b313a409d401380260fb46d94019855219a200bc185053e0232009c09900261434039806c8027004c00b844708aa018c00c86611ba9004e009850b00d9004e06680630032005c34e815f00b208f403386f90bc6026422a845307da0fc422683ef00e2133c269811720e61c243ae90510e4a12cc0368acf00ae0a2400982cb28ae028c6a580d10b3216544e8826109321f243fc40d180c6005c02c823d0eea26b447e8971126e075c13240138132018c00c80170d3a0fc41f7815f00b208f4033807109a61be483984cf0eba11343dc806d159e0fb408b9051096615ec00980af01264fac48d8238819b00644a540718032005c0af8059047a019c37c88ff129626c44ed80cd00e209044fa85fd00d903361f983f107320e4c4ff8fa7133901c6082833d02be178c3fa87ff00e2098a033c15f0bc60064031801700b208f41f983ef0f6a186478b8067135a27c44f7894712e20b44362823f00e23f0a033c3ef07e6006400b8059047a1ed40af80630c323c5c2f180670d9a252c4d88973170e27ea065c46b295620f4209407187de01b41f6831880cf032c00cc15f0032183c036401987da0fbc036842f0132005c02c823d0eea114c22383f107de1a9403380d100e21e642678019015e1604299819d01260e5c1ad931f002e0164496838112790066036850b002e016411e87750132074c102857d03f2040c066801700b208f43ba81d30206006448a89171172240a00cc3ed00da0fbc21884530032058404c80a101f903364db8383124501c600b8059047a1a6c03680d100ce1a7c2fc82e900b2005c11e87b7229a0fbc036809907da0fc421884cf00e203346ea801708a6111c29587311b9d034602c8017047a1a946d2806d01320fb41f780d100b2005c11e80e70f6e1d74218807100ae1a6c352806708a6111c2958dcf00c6113483986eb0d861d8c2f182e907e203d414b8ba1012607b41ac85590626134c080832d02a60b2417d849f07ee486c68440f580c62542073c0d1013201b41748063002608145d0823681a314dc033801700b208f404c806d0bc6114c2238013003214cc073814900e203dc06887991b9e42c4031801700b208f43ba89d5134e27344e989d70d9a0cec37888b1265903462298017088e14cc06840e788a6005c223853300b208f42bd80d1836e373a033c06d05d2018c0098067122608e2033c06d0132005c02c823d0d4a0ba403387b70afa02bc03193fe80cf0fb404c801700b208f435282e908a6111c1f887990a62019c25c86e900c62582033c1a1034a02ba031c15f00c61814036406382be0fb41f880630dca12e406880c700ce005c4fe8059047a1dd41f683ef00da1ef44fd850b12d210c436288ff13b6015c1d840d182be005c02c823d0f6a019e304806c80c7018c1168066819b005c02c823d0eea26d44ea8901129e28044ee89f913420cec36487cd020a09045e3406787e6005c02c823d02be01b430487b507e2018c37383e680c7005c02c823d02be01b430487bd0f6a142c4b4806307e60fc47d386c30eea0fb41f7843100ae215a031c059002e12ba02cc3ed07de019c0368bdb00b201b42858063002e034422984470a620fb40098019019a0762068c06700da01641748013264208e2033c01701a2019c03180e70f660eac02c809908a6111c1f680130032033407d86e501fe14c425a80f515f20bcc33940ff802e016407d86e500c60334068806701ce1ecc1d58af90132080c00986d3047103ee00b805900c60334068806701ce1ecc1d584970132114c22383f307da0fc47d384b30972474c29881a502d2080c44b90730eba34a46a68d1b04be06cc17981cb0e99039e0318059002e026422a8453088e0fb41f886db069e09bc259853104062b8c1ed40d180c6)) (q (ReplayFast.packedGroup 6 0xc043812303c7067c25c41cf8006469415991ef0066054e10c81e281970afc6584003810e000c0918d95019611ac0e78571245a211442c8ff702a611562cb847282a711ac04381231b2a073c91693bd195d000e00181cf03ca3774001c153019611ac696819f195e12042cb92d9108a000c418850307f232c41fdc49720d60b14163812f07db50ec90341538fd6074c06583f503ca37ac6568dab07f6054a065c0872a2e048c06581cf9a5a32a2083c479039d032e04395170246365401980c708d648b49de8107167e05a406583ec820f545c08140cb88d648b4421883b108a20c43f688590ae20fac26f817107461154289870d0b260ff40008005019610448e5814d0b7a041a1c8c5651ba1079604385e30246067c25c8391223e36940f28ca688b34bb487841e5810e178c09181d3072219b40f2815308b236ca0a9c46b0902210c41d928724a6211c3e788451062008c82f92ef020a096c0a941e588b207921f3c4f305e10e4604385e302460f9c1c8950908ca37521f3c39109320f9c6574391810e178c09184990722067c25c8cb08723021c2f18123033e00cc24e8499098212f20f9c39103e5130604385e30246067c12c84b9194512f624c80870bc6048c0cf8ca90973028488b4499810e178c091819f006612742f1849908b20fec44a8845106212e225dd41120ad12e66de802307fa0a9c57992ee87f7031c043812303a60fec6d2825984b2496a1fdc46b24b6210c41d9287108e1f3c42288311b4e36d401183fb07fa417c97786d124aa041412d949e89330f9c22c80870bc6048c0e98498893b029488744999b7604b46ef4459810e178c091819f23c90f9e01980870bc654540914175806a0f9c873817481af0114010812101ae46ba1f3c3e708c600d4156930f246a492413b90ef20a616b42cf891b062a0c9c192832300aa178400d80c50d7a0d8ca7482eb086218721f3c03508c60f660588afe8367336c7098e4502d63b02091c1b319ee0afc09143cb80960f6411941239b2a0f2c09183e708d653bc822845887cf0f2c0918d9507ce12646dc846b220212e21f3c3cb1b2a048c1f3849c897300d4a7c8d6f054e41ac9ed82c50df60e5c08c927287cf09f41f34419883236821f3c46b245a21147fb88590ae20f9a24ec3cb1b2a048c24cc46b245a211c3e788431076211441888590931041e08388528797048c6ca82bf1b4e2254424901f20d60ad484f41e59b6a11ac0a48ca8824711ac6ca81e5024612746f5862b234a16d48a783cb0ded048e6ca81e5006a19b424e8deb1b720acca7c81231af60864656449da5ae3752091d393108e1f3c421883b108a20c42b880450246008c96a92cd07fa017424e940883cb377c96b8ddc81af1f7c06b41b38366079467b42658ae2524c23941e59b2a0794132846b1bba12be2b8922d108a21647fb83c188e6186ca62426588d637746dc94f9272635ec4228843108e2164418883b0f9e0f04656826508b344046d541e59b2a07942d7845f0a3a125c2358d951b9e15c422c922c87df00a42c741e59b9e0fbc0f2827d095d099605182ad0c7a0992257c57125ba21147fb885907cf500c23941e588d615c496e884b0fe6211c3e7884310762114418885907d64f8424c83e7194a360c02291af03ca35c21f3c27708d615c496e884b0fe6211c3e7884310762114418885907d64f8401a94f907ce327c011946887cf15c41e08ca103cb0664a818449247e06c40c494c507ce07921e0c57107820fda24cc57108d644041fb8da10782328a1f7c57108d636f4a7c9393108a21641f78cb1220236bc90584af09be0fda1f7d393108e1f3c421883b108a20c42b8846b2202048a0d9ccf71b2a06cc1f784991bd611ac8d285b5229e05a424b92250e4e18c437b4499a08a43a4a7743ef83663ba477590451efa459405841b3893206cc6f58d950ae23df48d284b900ae4e4c05888451b7253e41f744b99b2a32b46dc94f923de4694159803503c635ea0d9c1b31ba912be6bf81991b1d12666ee8eeb03674dcc7be81b301610906011938a82bf008c23592ef0482057a239c7310c860fda22cc84510b2531222ac859234a05a41d184df0c42144c39386f688a704846ba444d88c613a418e44479b6e05ac6c14129804604a497743c787860f1c74e441988d644021f1c47905fe0f8a209c3f102c10fde398904a87e744046654123808a008c56192cd00ba048c1fe43e7823a0f9a1f8c011241d0f2e0b4849707950fbe0b48465056211ac1f58ded1af62d046c5808509be07bc22186a31bdd0fb664f8b4119410f961fe859307c90f9e24b851887cb11943188f4087c711e479f82f087971c9c91243b182422b0a1d1c08524310a0e23c82fe845710b414180310b5e4b849a382388027004c11540bf802602fa1cfc013174d050e0098142873b004c29243998026449a1cbc013144d0e4e009949a8713004c40c4119802604621c1c01314e50dde0098ae4821b004c086436980264d8a1adc01323710cf6009854a8677004ca86433780264f3a190c0132311037e00980de863f004c8ec431d8026415218cc0130e290c5e00991fc85ff004c8f342fd80263cf217dc0131e850bde009900a85eb004c33e42f380263c82178c01308b1036e00980da85df004c785401b8026006a09dd257000204ea174c7670e49) (ReplayFast.packedGroup 6 0x16e22f8bcf02a1012626c8565211e4b8a023c195014a3e2a010cdad195e53cc6be400d9b0a003406b8021043a48ac02b81d30006103c15f8d7f24b205d46bd4021843a035c0e9802100b60034231800308d6103c92480a3193e032c15f862324b621242d587c30366178c9f692570b7e11c46528049008e19c490183a10b260adc2f6833f0bdd06ce207835681af0034a9a8d9480430034231821d23be0a0412f81cb0042035c65791371be1035e00680210396097c14085e3000611ac2078caf008a46bc06b8d2d0f961f3c24b883b108e4a1c82384bf03b63b240d381b285030efc12fc21d001a103c12f8281043a072c010828507ca34b489b8dbc87cb47bc6534285856247bc006846305a245142c982851a5a111a142cca5178a32aa140c21d001a103c12f821d23de072c010800d00060a0464f92591afd0a0615891ef08c60b448a28d71193e35e42c98240843b016c6d241cb80420034231840f006a072c10e910d0146097c1df8caf1bd6035c2d7911a84bf443405185a721c108760e58021006a016c006846300061c0c7058ea3208a16bc673840d092e035a0e5c00d043a3754231840f2492028c0e58dd2843b016c001846b1b5a0a046b740219b2a00340108f8d00b63a647c690cb2a7500866ca800d0346432c02d84630006540c8d28cd11c163a1c01081b680b7361412f821d1b2a0f94142846b090221143f691f5080a18f4165829b0bc600dc2078dd1054e016ca6a86a917e6375a202c405208a374a202cd952456329a1f7c25d281d0a16235825f090208746ca884507ca3fdc424901f1062503c84f8255056a0a6c1f7906b050a36f21f7c029283d0f9612f846b0902212480f821d1b2a427c15a940f04aa0a6c4228ff7000641ac1428d7e86af05d465642eba9ea3df212fcdd5001a0874165846300063df415980b1075e07743188f9d03c20eb489f825f05f50a0615386310e0e52a46dc83ef0ded097e34086b504bd090e0d191a4843b54d4006405b854e117c08f400d801a016c22f800309a5003602d84b9001905be02d800d02a202847b882ab1dd5003602d91150019033e1418550801b05447258151019e12646548da70042011405b808508d60fac00640cf819e0544775411f88f20c7431b81e0819f153c02dc3e502a236d2006c89529e22114421884724a6003441d87cf250e016c08f858b048602141f5821d0f7e215443c85c50c46033c27184e509850546001808702a205bc1408d9502461014175800306ae0ec46504357996a4964a3642eb800605440b7828108d6103c6ca922d108a216404381230bc615c42028454850305bc88a815082df05bc1f282811b2a360c235922d108a21642b884df07ee36ea140c15102de000c2078177814a49242259131055a00d4879913f05761af435a86bb156616e413b9053200a0c541938281018a181400d937f00a905be0a883e5000605bc0bb91511b2a0bac1d88d6c85d747bc6504177a3de000c6fc8cbf0762499c6ca416f82a20ac48f784650006021c23583eb081e021426f84db22a23dc48068d95024605a42b8922d108a210c3f6844310761a64175816f02ee0d5c8fc416f82de327a26dc15123de0f9400192671b2a35c4260c3b1194905460a88d8508d60fac61787ed25fe0e8a1d8c0210ae20ec20a8c15107ca000c6b680031ae22254422885907d611ac00184b91b2a137c1d1862109823fdc0e78d7c8973028484d4151800635bc0018d6d09720f940a884bc89a706a482b4151912a21141f5846b0746188422f87ed0006415c84c816906ae054464f800529e113068d2914f0b6a05a424b91470ded12e60018d6d07ca000c1f584b90982098c6be44c187ca000c25e846b07d6120442283a30c42117c6bd8d7f0b5e41ac84c851d058e051c1b144bd800635c225cc54f1ae112660018d76890f000c64f4411993e47bc6be43e59b9e11ac38b80031ae90efe0018d7c8207119408142d78e2e327a0f2c49f174505c62198a4280074d84001415390620f92081c2ab03b9000e0f28003020610440a98171014644346da417183ca040c001841102a632a492c82bf1bc1054e0a980a3221a47bc942415385ae054c22f922f1b2a540c0b4819908d648b4422884310763fdc42c857107d6073c6578d8d24b24a1c96684df074605c42de85130e1a1b3c243862882a7103c0a942d7994a496415f8dbc820b41bc6f041039b9e000c0f2840f0822040c0a9810508be36b444a884510b23fdc82b819f1b2a073e2b883c0820b07940018411020622544228ff710b2103c0a98105162a36542b883c11ba90416207815308be437c2c9810503a653ba082c895108e1f3c421883b10921f0c80f80c708d636540cf900d09320a5c657825d24a64a1c16d82d700be17c42e08395077e0414350415388be073a081cda10206054c2358dbb03c612768808d9482a7040c6dd8ca504ba49646de88951092407c14d9358820700cc8d282b3033e054c0814499912a21147fb900d052e50ca22ac171092e076a208c00303ca021c091819f23ca36e20e7d1a51efa0acc2da9175229e437c039935480070794235800308aa073c6ef8ddd112a4b6442180011076495c2088de1097e00cc83582a7058e0b149ed832f072e49ca22ac499000611ac0f18d950ae248b442288591fee11540e78dd48933))) (q (q (ReplayFast.packedGroup 6 0x100c97a4001881a05d4000818b1af500060ba8147000611ac44a88450faa0a7c90d92170002495ca364017a47a005a208c4110006051c31e9284882305d4001814728ae10446b84147828e3692206c17500060a7c99542d585aa36520a3c40d028e05a422a813502ea000c14e8895108a3fdc20c847b08b63db425688ad0b2603e43228649045a188439381e10a6511ee0018175053a51446d944198832051a22ac147090e05d2206c40d02ea062c7038175000611ac6ba8443804a035a206d2bb028e05d404480251add0b56001889502ea076e42287d5002d051e001817508d601aa09dc18b1c1901ae14e830c8007375403582af04ea000c0178f9d25ea0af415d823327b6434419780b9066d01ae9b9813b02d2000c03591b508c2051c336802f02ea496c422884910621f0c7ce83af055218c41d691850b26154c8b88db924ae17bc01f8255003608cc05d80e5295214ca09dd37300d6000c8da849880d7000c09d803ba2ea0aa42a7950f00d600ea09dd37302ea076c16a813b03223a0209dc1471b7204ec0ba42d582ea009c0a3866d005e11ac90d9397056f0a5c2c98f9d075e46a411b41db828e05d4235844307ce076c7424003828e0b5415b90d302ea062c00143cf88f60bea15bc40f05aa4dcc1e7840d056e35c2001c44300050b561e782d508aa05d4012919b0b6a051c336846b0979115616a919b0b6a0f3c0a3866d02ea11ac22a9257000212f690d829726d511568cd8d7a85ab115416a818b02e90b569b983cf028e05d423582d51c0a384492b800128950b56336817505aa1cfc3568175004e11ac90d9397052e164c8ed4499828e0f9c2218eb0879f12640ba818b093235dc0c8817480074dcc00183ce8933051c0ba845523364af42218d7a88ab051c22183e726e636e2221c17524ae496c000922687cf51040ba4147828e0f9c77d82bf028d0f9e15782752a1e09d40ba840f08864d3c1f38454890f06146ca445588aa110c15f8dbd269e0abc13a802f02ea103c16a8741291a365405393c325ee08cc32784719f7a4ba222ad37308860afc22a827502ea103c1f3c18507ce365222ac175081a3aec0c68e14881b09d42064443857e05d4a208dbc87cf029c09a9482828f110c1f3814702ea11542388179030a36544568e4e88e352cc0ba445588860f9c0a3817503223baa221c3e7028e110c74c444783223a4a0a3c147236a36940ba8443031635d2221c17508d6076a0a3cda502ea11ac0a38299061a06446f04147828e10662238174828f16d422e846b02ea110c19f914f0dc218ac0a387450d2e10645dc44438c5605d42358443088f06446e744438cd2106614b830c881b00bc20643e787ce3acc1f384191ae20cfc6de441982ea10460c592bc881b45b40ba43e787ce10342028dac881b05d416a802708d61014a28944117460a5c0c2818b092e3654a4a8d6e87cf0f9c6de817508d60fcc6d743e787ce36b46dd84058d0605d21f9c29927890f9e0ba83e71b6a225442287d525120cfc6b843e782ea2254a289397108a164c3ea83e70532369a1f3c2972506459c0178f9d058e0864017823b067635b21f2c25f086d0f0e01783bf8176006a1d8c62b0d2e1a221d0c33b04750e6e536820518590e3e154913a86ef11741ad854e86af1594a3a433f805e0aa410c422b89be4d4a040c42d04560202188c0ad0a7d0b16252914e856f434c87042858e320eba140c0110471099631783e684bf45d401e85a9055218c411b86131771087606687f0839f029c0e741db85320c320e7c39b09d5072e1be8a5e83671cd43da41818e6214548174177a5c6373a0bac00319ed05be2358151803e035a0a4c62b14d1048e162902c81af0a7490d400d854e00ac13e823720a616b418a817f06460b2431d83630519000e001846327b20032052cf9d075e05541ae805b803601341644021814a065489840039b9e000c02d802100ae035c90591ef02a2048c0ca8d951d66060c20841238042035c9058151032a3654235922d108a3fdc42c826481af048c010800308d605440a480d71b2a48b40c18845104235f46b783c3234a05a423280351f3a0ebc05f816e82930544091802100b6000c0a48d9508d648b44228821006a02fc6dd8d711b4206041e191a508ca3e741d7816f875a05540ac93e900360ddc1c7804d0d020b220a4d51f1d65048e02d8003010e11ac06b8d950246225442288591fee10640c1814881af00840508151032a445a010c05b0006021c235802101ae05bc6ca81230ae211fc0ba8183277a10420b7c0a5226206540b740d78042016c043846b01ae048c0bb93ed1f46121a0bbc0d71b2a05d626084bc81af18f4001840f014a44c40ca81768043000c04380d702ea0084091417583a6035c02d8151032a46946dd812d195d035e02d808708d6035c6ca812302ea0ec49f683f282eb36549c988451fee2164001846b029315c488084730b2e381206bc05b08d6052406b93ed1b4253cc652414980b605440ca800320ae12ec2259099075a05247b982c920a64ffc192942c8293065482b844b21320d8422492ed0976035c01a846b081e0b1402a801b01861c5c25d9057089642641d68db9218218cc37d86c10622414a06bc00308d6327c0a48d7080b7016c6ea90d7234900860588f7d0041016e02d8d95112a211442c8ff7039d) (ReplayFast.packedGroup 6 0x1a42da93f482bb209c1a581cc82b71ddc640410982ce05cc0dd93e880d301a4027802f05de150c28682bf038e0574084815b035a006c0aa83ae82b7013c0c983150d6a18ac2a0913f009e064c7e893a712360cec48682f506660ea40b14109809e064c017862b0cb2087c009917700ee0e241ea810902b6157417e821702810bd60748350849f013c23b867905ea10920e3c069009e150c286815d03263f4429e4193805e09e41a3807682bb14fc034c0690a1a162432a917702ba0e6c0d6415d8b120afc0c988270a1a150c034865522ee0bbc32b847706323edc93684011ede3dec1bc815d15f6286c515877f145d0576286854305de0afc0c98f7b00d2162432b84770caa0c647db8379104e45dc93684010e8a1ae47b7862b05fa057412782111f0a3c440e3424f849e160c56d8a1a82bb05741d74379831e286c50b837914250df61bc8a6082b329e4554877f155901a629e82bf05de064c7b78f7b0a1a150c315837d035a0ebc0ac890d02aa4394074865907020d141128069050d0e061c087731a050e06526945f14a90df629e82bf05de064c7b78f7b0a1a150c1a8890d01d10d460c78351143628b410f837d142d0d460c78a1b145a0e04509419388ee0bbc1a8862b03260aa433492f708ba10e4296842086a314f417782a9148208d2177c50d0a261454027858706a209ac03a88bd021e1a1c81685150a261434017858706a201d402788bd0d0e15d434b866321f23f7c17745878a821452289c5430a1a144c28a802f009e15dc03b45158a86161a20cc5150831161e34b85868b13150c2c3c2ed27e906be12781af1451144e34b853c86e3144c6118c1106e2312a2a8c3b31ec90e6e0ac83ae86cb0e6c6208365182d150e2a185510a1a14ec017857784f215d67e8850a8327195c32a81930469157631586590026055c872455baa0a006a2a9c333075d154629e84770a76150c2a7c0730a9714b497945438a76150601791728a7f00bc285453d8552198a29dc2bf015914d65a394a71665091612288728a5b19ec7ce40e994fe03a453e8a7a89b7084c601821a8517136c2798b4f07160dfc61e425384a62bbc1458b78880311dc33c84010849149e5458777151d085e2bf82168a1b0cfc286452596c64f8c641877b18851436286830f057e148c14382471f39148e01c9172836706cc8ae87b48a2b14541b68a5c8a2b296c1bc8a648a2753b460f836518650ede3de875b22b9073642081cd050d0ece1db83b30d1d143601c850b855208ea0e6cf25039913ce28584f31abd142e0c881791cb1142637087e68a0702ac1844501a75e058227dc20518b513e66408c7d0efe3102279c17d1a4913be34c82c324121d8441544c38872107a0c7ce2d1a26063c6af4111898604442c38c1306da3092271c4e31ebe3b1475e8e1708da2c32272c4eb09ca174a275cd6922d23b1a272ce2d09c735946a08d5f08363272270c4e107022cd459b8b3911722b62270cb07161e2c1445c8ad289b72d1c58183811665134e26984db18320de462244db870e0e0460744d397962fbc1be8bd689870eec64a811085bb4edc16e435786ae4b8a260c0b10b02126454141178d2e045a25fce9d0ade3a4a25ec03308ca406ca83809a893340a42b28a36890f3dc48068195016111ee0198199203511561db9262888f4ebc8bb44199492292c1b28a4c882309fc74b440f8ad63b32206cfaf0d150d5e422885906ad101686880c10035064e18c8fb681e300bc09a9379032646cc0dd80f0820711941558103032a0272190c03505664c3c232862b20d2077489f86810d7a1ad435d832087d70aa4a54866287cf1d6c3d943cf8c560aa47ce86810cc907060e0888e8743119491742ed88ba18ac2da914f075e0aa433286690e321a5c89c42d5816206540ee42c58d02078417841d79f6608ca0dbcb4f05a6313ca938c5082f702f405d84fa82eb3eb41d7416f8f22498a0b2c0310b6a153c15483af06ba0e8208bc319022e1d120a3c49f1a1104ee1948faf1fb500060ba814703ae0002096c29f243500060ba8147003e000423587292436095414b950f1ba9018e03192dc82530a7c90b40e7832232f2040d0e721c20b14157919122690116660817b0c29000695d81750002011414f9020808b4aec022800102ea40e40738dbb008a02040ba840f025206146ca81791b0613bc7c882bf079d04a60ba80450275039e0228da1000205d414c9020808b05d40229457000205bc6d240458002020427e80448003000409640838b260bb2000c175000211ac0739497004e020c65740e7810204a40ba800102ca009c235840f28822e8c0b48497030a05e46ca8cc109de039c2bc83ce82cb05d42309489227904a60008405194502066d98081059605d40139457036e04a40008ca8825302040ba94570252051e0008ca6810300040ba846b0102051c7408cd502bf0a64a75414782ea06440ba8825010204b60008cd2810305d4235802707ce020406b844681030204022812982ea3fe4096408181020f9a041c0d7194502060ba800103221a0c6674045808a05d4013808308d60fac2408ba3272e494c6968843299e1b440af8589107604a40b292aa8007434419b40018002051c001808105a9000e0ba8003028e515c6d94001800210340b48411028e09d40ba81851b2a029c09a936900fe)) (q (ReplayFast.packedGroup 6 0xe6635a802f27d202fc89f43798afe0c1c292408f82ea0004028808f0b6a3d546e6842f07010dd61998232811f05d40474351805e2c6c956408f80a216d4217808e835f1c8c24986c0811f014415f80011eaa06bc2da82970ca6088c17b808f06a232420d7c2bf015e014411f8f550b6616d42c9802f000206bc113806f06f2080c1078307089e0dd41cc4379867e2f241bc82050a6906be0008051057e02bc11f8f550b66168c17e81af040607dc107820906660fc4a2e8b23067e347c2b58374835f000402882bf015e08fc7aa85b30b460cfc0d78379275e07e4102820b08250cfe6a48773067d0e6676c8d491d5643d470f433589220cd2166cd451dae3a9c87a8e1a851718ac2228651046108fe315823f057e54a414582cc85ef352475594531dc10a2e2d985a300a208fc870843308c20afc000828b217e0bdc40b428b815a0d3c7d98a39039508fe028823f05da10ca11fc175051608fc0288001069f0e046e64345860e0dd2047cd451dae3b6c0478ea6838f0d140e3433f9db2352419f8ee0850f15fc18384d2847f014421b828b22ea0a1c02882bf0c7a19b41cc834f14721b0c35b8f7b12ea508c2ee8a8502e2295c11f93fb150d0e661458fb303950cfe0c8846d06190a2e15f862b050e1bdc0564287857e0a1c7be91a50516080c058428b850e0e1c159800100a2164c2da837d067e10cc1bc8fad05150e1e96d858286f302a41ba93e318750a1e00080510b2616d41be833f08660de4328853b050e0e0451882f68703149c546428780a216d421982bf07023eb414343818a76000402885930b6a0df419f80e886eb318462f877718b90a2e1838c5f184e0dd45ef41af851608140d7437d9db23384755841b1dc10de6028836b857e0d7e2da83558866205a1a8c97500cd0cfe7d9835320a60afc2d98a391f6601442da8433015a072e54681cb14e90cee51c835306110cd608c84d6864f35148b48ea682df009c9ca405180a20c9c23b85cb16fa1c4c34a862b1fb616a4316816f06aa1d7c860861922f61b5c8038adf0d8105be34a84770c56172c7ed8b7d0b522efc316926302de28f43c9943f076e09ec86084cb01a50c9e02882f58d2a0ba615492c285bb080c1078530859b118400c424fa84e00bc71b918c80a3093c1548050850f02b45338a7506d62a32028c0510c5611843168477217219a2127c5b300a218b485f94e300a108be7d9850a842f06dc16e407d809e014c796807c82b731f40ad8c7e842331045f682d3176d0836278846883bf3ecc7b78234839b29dca428f3b0f122ac20e4ca8d15061e1c53a41b78ae639ec2b58e70835f2d3c2928539035e06dc16993e30f06314a0e3c82710820a1c79282470d2506be2b7856b1d3d059e5238a53059a29620b1c3d10ada4fba034c0691539055e5548aad0eee2aaa0aac30718b5045e6408c7f0ef63102034caad0ef22aaa028c62d00d211947be91a5056645dc02880a1022e0d6c278828303524b9c36083132545045e0348f7d00a202848d2846522ee045c0d481571131045e7be80a1009e11948bb82b3234a11dc315847b1912072408b815524ca172412784350b06058c03980e1060e0cdc269416388ee013c9798053100a19ec1dc91bd05dd055623b831903bd045e15984650c561bdc08b866480a318ac03482b308ca45dc8d28051032a322484c405180d23df405881550b6601a48d284650c5a11dc1178319088e1b047e581a9017a0144187833709de46ea028c5b308ca11dc11783190c5a1b048bb848f0b6a130c23b8699006a0acc7be8051046652c41718761241105560348465006a0acc23b862b0dee199418c869702873edc2854069857e01a42d98167005e071c0b18155028616cc02781af284e0c543168651088e06b4329869708ee0bf40e680750a95073626d811f0afd06be31685b30ca2111c0d6864f0ca61a5c23b83e1035e400c17e807525e619e417a41af809e00bc03b822701a1050e23b80690b66059c017816302aa071c02782bf0c56050c7de8b2d042e509c1ee81af041a00bc2d981551e5a0c9c97541af809e00bc2d98fbd0b6a000403b93e9017e06b457d84b500ae046450b8a2b140e287c51083350989050e034816702c6071c0a181ae82ab3d6c0278bab00ed050e0aa8133005e013c0e68075117a050c248833f018907362d9804f284e0c5401781cc82ab013ca13802f08ee16cc316862b00ee09ac10881ad088e02fc9d782f30cb60cbc124815505d10846017821107660e649f441af82c6071c0d743278cbe19741f381df809e00bc00d81df22ed058e0e3816700d2058c02785b3062a0c9c116862b066e0cec19fc4d504910cee06286bd227d07b606182490eb606ca0b1c167005e01a40b181ed08ee153a0f6c6530465058e0b3802f02c601bc0e6c2a90465058e0b381cd038e013c01780690b6618b40b181ad03da081422384490cbe08cc03982f3117a0bbc4478fde82c711dc027862b05520bf413c807305e64bcc45e82ef092215447ef950525ce13d41af816285fb00bc11942ef809e00bc03e88bd02324fa210bc02f07b6419c9d841cd857e02ba0e3c33f02cd06ee54a8aa282cf01a40b386510ca616cc316862b088e07848bb40e181c205ca0c9c37d14f103460c980d114c60e2c5244193942e284c1c38a2c82e7004411941678a76) (q (ReplayFast.packedGroup 6 0x2b453a8dcd06aa195c32a814b027a3ea4545413d8f121dfc541833d151d03a602a82af21aa014421982af0d3201540008019064e023c7d4829101bb3f8435b86bb0e89023e11a8fb3255101be03780550c56046c11f805500de006401a815480df014400c808f00aa01bc01e80dd21c23db42bb40dd80de00040288019229e125c3938ecb06ae3b32037c05501ba118489e800100a20064047813d052e195c17b835500de158c0e380e880df0a5c17b821f1f5201bc05781cd1f5a147a037c29705ee087c0378345038f0f1453c8073187101be17b8fa909f201bc7d68364827b015406e84610c5608fc33240dd81ba00040288019011e015409e815d805e05561d789f70a1504f67d48433104e02b49318a8b14ea2a3c3bf8dcc80df13e454e845500de085206ec051011e09d421986990afe0552047c055027a01549ff80550002014400c80dd0cae023c2a0814b886602b452182d314e9037631580550236052c047805101b9052e02a813d807a45ca08dc4651e8103762a08354811f015402880190c561a648db82af227a0c0c8a48235279a4bdc23282c31f66498c04786890a0600bc10e4055803218ac2d185b30cb60f8c02a408f80a200041818b55058210cc08d405580a2023c07e801900aa193c06e873901520ebc7d683ad0d1502a61cd92e6811f014400080190c9e0afc007865d0b66075c047813d0642193c2da859302ea02bc0ac8eab1d3a02a46a4413d8e8a160c10b871309f2047a09dc0af1539047e1088e9c811f01442da842f011d03762d980c1850a1d12047c0510002006432e800f0c9e0afc0eb808f0652019c060408f80a2000400c865d001e193c15f81d700aa16cc04780c19dca3a3c1e28c3881530a643e0408f80ce0c941b3817e80ab014400c864f057e1974315808f104e210407e92630d16091c02a83af05e61c64124913e811f16d402884330032193c15f808f01622a22047c0510002006432e800f057e075c2da864f0b2605d421988171efa469496d81a301520df427d8781187101e666f8edb1d4e0904733401980a218ac0478479038e18ac03c8019027601e622e8051085e03040ae81c907c2057408f8051011e0304017853d0cb2052c1178001027a09e406e8ed507021da4796807881bb07dc107885101b904f601792f7163e04f20aec45d023e030404780510516197c3b4876525ce0e6c17e839b005e0e242178350823f18ac0ae811f0031072634c94a482bb047c2328051086e03047ba808f08f2000431e866d02ba205c0568a8b150a0d3c363867f0cf2295c1228a8682bb45d434c832702ba4aa208fc2bf00a2023c2d185b50b6610cc08f81c9102d0576315815d055e0b8413491830cc50306047847900a218ac06081c78d2e1d7c118853c818318ac0608019041a03040f881c70cb209e4315802f1f3a142c163839904320c52117c02f045d08360608541038d07c629e80c180a216d4217811f018104ee04784790c560e1a060c5b30b46071c047847900a218ac118813b0eca4b9c0e4839b01810726315846507c50306060808f08f20144315813b038e072405782a900f5072602885b500020abc18182c11eaa046e03383268183023c23c862b00a208c43b292e70276071c06091610391030613c826b27d24e6c8688f2d0992030408d41c9800201440e3808f08f218ac10681c90cbe0bc20e4c4790c5608c43b292e7041a04ec2da859324ca0bf403d84611f660724192830f00ce0b320e4c02f21a24ab419b820b03e212442ac41c780a2071c21990e105d9071e31581c906b61a6408f86f7015a071c1548a4e838f023c5468a750d3211e431581cb1f66071c545867f0f0a295c1678e9c823f047c0474387841a0bc21adc62b06b61bdc1d3435b8392088c1c341c9a2ea01440478479000218ac1ad86f7074e1a64056817114ea2a3416986591b9a0bc40e4877b0a8a2a3a169ca85046a293c7d982d3151617ac74743a78cc60abc40b435b811e0e9c08fc65106b6194c08f43a78b66168c047862b070e197c1f14387a4ca119415f881686cf04d495640c986520eac1d3840c811f0aa4047869700a218ac33185c927220a2c09d875b25ce0afc1c3802f07360d9c064828b0eb64b9c1cd85b307ae0bf48688fbd017a0cda1b3c08f0d2e198c2e4862b2722014409d828b0eb64b9c1c3839b17720ea421783668753023c34b86630b9218ac9c8805102760a2c3ad92e7070e0e6c23285931772542c00083a905fa000c3de842f005e01ec033820b064a4ab21d4cd451dae3b6c0b78ea6873700bc13c840527d10d9e1c382bf011e1a5c31593910cc601442e4813b08ca02bc03dc02f00f60d9c8684387811e0afc02886970c562ee421985c908ca205a1a4c0bd2319000e48d8349017a000a1bcc43301562a22047c2a9011d0d162b58e8c811f023c2309265047f118431583af1f3a0b1c340917105e1023e11f82bf00a200040478f7d014237341f0808f047e3df405082170c561bdc2da82b3070e01441a2842f18be30dc3c28c5c868b00bc41a433f9a62064474540e99a6239f49f88ffc811f023c11f82bf068a05d407442458bca0912074c02f01d2154c28540e980020144017833f045e03a21a2c1750002014415f823f011e02bc19f802f06f2083c8b980730a163ecc1a24379847e00bc047822f06f1) (ReplayFast.packedGroup 6 0x506405381f7041e080c4ba8f5725e610940398fdf0a0201a427985d31df1019e154806680d3094c68f856b02b5019e33185a32722044400180691ef60f34033406980060444a0c812f12ea02b49c281671d3a01a40dd833301a104be33185a30b6a4e44001811107a60f348dd8439084249dc593830482230aa4088411f8ee21dac19186b50e0104660c784e28223198c2d981110232089c14341198dfe0c1c2bf8b77023d044633185a32722000c08c822700ce04441d6916e82330c0c15e80030cc6168c181927726664ba42d985b50b264f2437f8c91023213941d782bb025e1164a1e83ec823305a4271803901c208cca37801a80d3080c103806882030dd41d740dd86be198a069c2c91f39019e1398f13296208a408c80d280a32a74554877d1559000e00192d7057e014431986950bc616a403383af026203741548f9d26e62d2c38c9247015a04e43c9873b0f460ec4360813d04f63c9430083db020206e497681d322123ef40ff823b254e122c5458a5f14162cf4540413d855245cc11a80391f7904e61999521046904c631883ea808b021c02240e78316039a08dc2a903b9045623081dc80e3178c038401180220cd2083cf5503bd03f63ba81b681d3115c64440dd888a0f3a066c4611525032622b81e0818713c48e640a985c2190204ac45b0a1d023e14c8b5680f700bc0da407988de4f82037c0032309019601a8ab280ab100c57b40518006097c001937300061a54315805508f218cc2d4805100de05243af843100ca187c3da81b304f613c415494a90df6070c264856080df000c34a805508f24b5c15f80ad000201442d4806f1b9a01e4032807b1f3901e634a8b7d0bfe0562037c0030b5201bc032943f1f3901be00192d7057e02b400080510d2a01940ac8dcc80ab000c2d4805508c20e3a02ac06700aa1cd439d806500064b5c15f80ad0c6616a434a862b00de09ec13682a91f3a52a492386c10df601e406182251fa20e5c08c816101e6125203cc051000609ec7ce86950c5616a415486fb2952142c01c807900f71a14218861680f3040400186950b52452492385e316fa1eec3008581096a074c9768201141629d45458a5f15020ce456b406f80ca000c2d4869500a210c430f40558002014400192d7057e0194056869500a9019e17a800280cb0aa400185a90d2a4b0c89d914908c204c45be85ff144a08d202acdcd02ea056200cc19100cd000e001805500321cfc176400380a2015434b8019057e000c315811b00de0d52001c00100a210bc02a8019000604e415f87350d2e197400780c900ca02a40478ece80df01e42a040658cb6197403d806e80070064001806500f300bc31582a91f3a52a416380bf27d1000e001854100c9019e0be8d1880cb014402a862b0d2e000c08d82bf0621000e15f801900aa1cd439f86970cba196c0338f7d234a000c03c807b22c2019417985a30d2e4b9c0f680bd035101ee8d282d51ef901e65d5800380ce014402a86970032003c32e85b5057e1cd403c800300f610bc047407b80ce0004028801900aa1a5c39f862b020e46940b487271db6012476b400380aa006439a92e7001e197439d800306461c1203cd1a51efa196c32e82d480cf014403380fd044e015434b80190cba0afc39a8bab00de02a43b087bb0d160eb420c8115040a02ba037c5b5015a052a033c0510b6a10bc000805100321c9c02a873f0b6a18ac34b810700ce003c32e8735011e014400c80550d2e1cd4973806f0f1a01e4007865d0007000c119407986523ebc163868a80df014402a869706d5019e76d8ea71a8a3b5c26c80270aca064442e40558002014400c8055027201bc2328f7d234a080c7f78435236e47bc89e82f90866164c064807b07be01e4192806680df01bc2da803d0032015404a8f6d1fa6142a04fc97507c20d2c04f807509b50256176806f80de0b44037823f00de118404a862b22c50256028801900aa1974007864f019202541ee834310cd02560008051003201bc39c80551f0e193c007865d027203a404a8b55027902562198327011f019c5d892e7064a0d24066406f80aa014400c806f08f2023c06e802f00f6057413580952a42214431a814282bb01ec2a040dd80020144047806f0032015409c8433015a2a2c03d8a8502ba3dec521408f80de11e402a862b0d320abc59680dd005e09d45aa808e81bb1a64037800100a2006402a813908660c9c03d92a905f22a2203dc62b0b4616cc32d83e280df0004028801900aa01bc0b8802f00f6055204ac34b012a548416c83ab01ba1a2a04ac62b22922cb41ee407b80a2006402a806f0c9e0324831800100a200643278055019201bc32e8171085e01ec04a835082e304e421980ad1516052c542815d1ef605c20aec5eb1b8d052e219864f151101be02a862b0d320abc037827516aa04f48a48235165a3d2209ec275005e0abc34c805500a20324047cf49046501be157869900aa000402880190c5610cc193806f2292023c59682e128e101be34c805500a20064064926300de03a607e82e10d1501be02886990002006402a800f064e10cc157813906f2019c5d883d304a208748c680e116863b2c0c88d4280ab01bc074846508f2006413282d1006a01540a140e981d20ddc03740e980de0b4400c805502ba03a403780550002014400c862b0866))))) (q (q (q (ReplayFast.packedGroup 6 0xda428c822b1b0905c66e8804502e2066a0d5c12b20a5066e236849c82e30fa405088e3252e188414d873102e105fe3a38aaa82e30a9c88b81ab17ed011667b81711ba211b4013804516d505de3988aaa827b11b409e4171800a37446798ead03664b8a0abc0011da1038e02780e301d6055a002c0051ba905b62b68e6e82a737442b28eea800b0014097c0011b810016097800502a629c422f912b23ba4dd43728429009e22641538fdf02fe0ffc2114153800a04bc01b845f2256064c9ba86e51132415c07184b682a3000476541438aca3b2a09dd2af092e2a62097c00529de001422f9533000a374402282a702e20a6c5f640458aca373a012c3250591001602280e7000a0094057813b02aa050a022c0251ba236540ed91fa804b37440028045004a039e0008d4281674ed40a94025808a0004059802514e2039a012c46d0166120c4228b6b004a0a743ea808d02d23fdc018805707ea04bc0a881351eda12b4253859301f2133c3249323045a1c9c5f28bf5157e2fa4126834104ad05460008e18825f02cc00080e7836a3b2a059c00108da158c2b28ecb1156110c70c4045a2320312002cdd1008a00040028d43192e11b407384831092407c69480b3029204bc21383ef1a9d04be80b813f025e3422073c56d1a5100160228001016637440a4800508da36542b68b6b003e00949bd8cb8800b011405981491ba2039c14e846d02a2120c42287d5011a05a43f68b6b004a0074002817702da3304a5b81978a36066a0bbd0e708b632dc7b684ad0b2616947b38b17217e45e48458cc882a315b46634045808a35540228dd101ce33aa0a5d29f0e4e1bf2022c1971ba2000402281b681cf11b40a840458b5e536418d8427088a11242af80ad0296239447180451a96354c3119296808b11b414e81770372120c422841d0faa173c0468169008a039c36a8458837315946714177826e1f544228176836f350c000846d02a233720cbcdd1032e33dc23681510afa22ac2218cba832f37440cb8563036e352c2b181b7192e158c0db846d0ac6120c424901f015a353c12e829b14a60b6c523821f0e6229841bd8048836f11b424188450faa0a748108ce3036b11b424181b3908a1f5498641979ba206cc0cb8d4a836711b424088450faa0a748108ce3032f15940568a9c8327013ca144175888a44aa0b9c45f054e0c7424380c882e3117c1539057040a3dc20b3c19102cd05be10b8a9c8087013c2168bab0bfe0e3496840418082010c1ca82b882cf50d40c0859329fd05868178191087a0c320aec29b054e294a0adc63721690316214804f006222647ef88bd0846107c22284510812101c2c685b726ee3d647ab848d0d82549414a832d06c204d40624159809e3e64a82815785e654920a1c429015e04ec22d814311410556018804f0852442c8ee91431179054e7cc92e08297109c2e584771f2e1f8a0a4c58109322a720a2d2d104fe050e02a912a827b009c06b413b8b02126409d412f82422832048c47701220c7208fc45d258e4f0208dcc91041e055a08bc77518fe046c08b87771eea31f208dc775190250647eb811a822f1dd408b811b823e2dda08cc023271d02760ce8461028a02c404e41158b0a0422088c7750b0604261f083c7188103762158f2e81a705f426f81ee81a30e2c1bf878a81831dd400740a982a6211204fc1f9219101d60018dd6801f003c23291a5032a046a038c07116162f341b78bd280e301c41c28373181101c6595836d163901a6000840e80a32d6c616836f182d004627c80110f121e04649401189f231343be8c48801f01440018011075e0aa47ce8719075a3dcc164832d064a01a48ed8115001e09241c94069875e1c640388fcb00d101c61d7871905523f2c7e8823480d300e40aa405180a245f4028827700220abca2c80c080a30abc03491db002201a403a805108c20abc001800f1f3a0aec15e92510236027c0cb92ed00e20f4c1974071832e494497682bd25d213aca58843900e101d615785b5229e12948c74051802201a423082af00063f5c7ce91db0236003c04f807507a60b9c054918d00a207ec0cd4075855e4ba421c8074813f3ea40eb4075987231c43bf8c7480d30abc00883af1f3a1c647db8fcb046a5484171819314a50046174801108c2019e31882a90ccd004600880671efa080c8d240678022019c4ba8003270a3e72033c0030022506403382af0cc616d42d992f1147201a415786630b6a164c03a80011db23524755816f1dc101d62bf805080d30be40538433176201d2008c0690552019c04f800300223e74039c66b1ee500460018011229a4a3a008c067013e037401780730006198c97885b3192203441d78f9d075a0b241968325009a05fc1c983c30022038407284f303a2174c2708f0500923c0a068c09f05fa037204fc6630b6a4ba4219809f0612089c0e5409f8cc616d4974843300e6000c978807517620b8c7ce407580020c9a039c6630b6616d42c993c91f660d4c03a8073067501d600186630b661c04191832501a501ce0b992e9086608cc01c811900e608140fc8b31168501ce62d8c390f0e31ca033c06700d31194159938080cf0aa4033802f22b2013c00181111eea4e4433193c90b4616cc03493b5284e15fc127827526ee089c03a809f07ba10941d28fdf278e04248544069809e) (ReplayFast.packedGroup 6 0x51c3a185210e321c4c008897503ee422c18c88610bb611d40ac84228087003c081803b00621dd45388b6d21ce116c1ac804309ee1d0c38c871301ce01442b1806900220a0c4ba841680a3116c0218483108a3fdc22d8775053a19242c98b8f0a420f140284043878a010c625806909d20b72028cc4111563f4c7f780508087031c63f403b801e0514021800f0eea05fc0a2800f0076010e3958e92807700040a2800f0eea12fc081800f0eea1d1c63f803b04160cfc02784292a4a010c08d4145801e2f9c0a2411b8eea15fc08d84750a8e107a0a2c00f0eea1d1c555800f0eea1d1c0818145028f10a463941458eea1d1c0a28c7f041e0f146254127824e220c220908f08f905162b78150808700c40214103801e040c865877501421d1c5f38aaa8207040c6d241258b2e3ffa081cdd51b660a6c0078cf71c121f5442280270e5a21ec24040e99126374a063c20f189500ee5ba820518fd003e01d84b90076003c050810321960284777874702ee3bf2007c00f0076031c23a81450af602840de82a70ede226479180e92a0a155a063c03b2196003c0a280a1018d044e8ab8e18818f12d40008a911d9652ec75240899b1e03646bf403b9b4a00ec0b28cf70076000c6d98063804e375c025c299289d00ee6d2803b001e018c02581571dfa11d4214804f083e133402c93150062006c9f4811307e1012e67b800f00c604bc02584750112373a03ec5cf04e23cb4a9240639baa376467b800f00c636cc14e88931c121f6c8078dcf09d204bc23a931508ea013c2bd8dd3085607d413f8421099a375c2e7814a80c7375427e84670076003c0318d550002373427e818f0e8e1cc48178b750c424d9c0d64063801e13f401d84b508ce031c0318d3700fa424c9b385df0c4212044228ff710fd01f627e81ad15f6051c5a640638af613f414e807d1b660a741f48e090fb61f4c3ec87d5201e3d1442280631c4e063424f8180818f00041ac8d43032201aa03ec47921262bec04680cf0fb6056c1dd8808807700ec6d240579126371a01dcdd900ae003c01d91991b9d015e01d800f00fa46642bd8f91026a055c0278475085240eca92841f049613340e0902d26ee4dd4224931504e23c4c83d81d68077058401d800f0af614dc09a80c703a6015c5068125153905866ea807d99ee012e14d81608077012c007803b1aa200047688eb30532009c775807d0247513c6f8403b8096003c09181a11a6e04d401681b9053615ec67c807d0bbe33f424088451062165c11083f90e4e00ea0d0c1a1053604d401692b502f21f6c3ea900f108a06e40da807d00d6496c21e8ded1e9636f20dacead034f224c77441a19f22346c7c88135005a06e45b78e3e80fb068409a802d094e06e423a857b1f221d7c9f3882d034e07dc9cd81d700fa1cf420a90bc8247000467a800f1f220004724835902f201aa025c4fd08ce04d4016800f036a021426f81230372012c6ea81db19e640bc3118eb483b71cc414d83e903b6177c11085111acd076e013889320563bda091c00f09fa119c0da800100963b4482c873106b236c426f808507d20772025c4fd08f200b4091831d009602e49d541b589fa3e4409a802d018e076c0dc81df16e606d414d873103c2345ca9e8e4683c3088472641df9f22076c27e88990172048e2bd8f9108f2056c09180ce83bb144476941db800239220a2c0a129fa05120dfc55b083d06f6050802b032a469c0de9081012e112c1449068828b15ec050802b1f0604d47c8819f028a1114224844b0436084c98a83d7037e0cbc88990d104e2091c125842f084a155414a919718da1ecc35a927883af1ee43de8f2326460dc20e6c3291ead07062bd8429039a014c09a8f2d00b207020e6c27f0ebe013c2bd84292a4a22f40299269099a40b2044c45b012a44aa021c0431f2900ee24b87f6801f001400780a10205003e002800f22b2039c00780050076456400080891da9050e0008ed2823f0004767403b800a003c01d800122b23b3201dc00108da00ec0338143090621143ea8ecb25123862044c57d0e7e047c91885b522b5019e22e803122564dd42d88193096d003e67b80050112003c23080671d6d003e6e8800508da003c07bc57d01ed0226002800301123abc0e68ee722ce388a0e6c0271de64e0c07881cc811336cc0028003011211b401781d7004e4e0c15b93c483af389c94e8eec811303c40138089039a4e0a033c73f00cd07460c881791c8102260138e5701121f544228af51bd107362c981308397211442c8568828b02840cf813503e502ce885804f085200c413f8145088a02cc20f4005800a36920e4c0011d11071e2088e9a808b4fa403e4005800a01146d9413d84fe3a92022cdd5008a04f423181c7006a54d41ec41c7827a01140158dd1038e00040e4827d1b82013c0dc827f0396414c095800c839709f40b841c9a3f6212c3f9856d005611b46e993ed26c20a9c0f3930f1ad9071e8658d94827b374409e8cf68377118c58041b984fa2c220dbc02f04fa2c24a15889904723f7c2c981f5295a0c2a022c0451ba906d671280f11c9d011602280051b6506ce0008ea4833709fc6de4171a7fe414c1e19002808b01146e740498c7e0122022cdd102e2011497188470f9e211441888590aca00d41538ca70836008c96a859322ae125c8bf823b1aea)) (q (ReplayFast.packedGroup 6 0xf4666803d008639fa040c2a9075e0bec064835d22e10186154806e808700f4030804308be415c153953880c300f40218061000633c46d680811b5211b40484081800202046d14061808600f4050800100c2019474c40a1a82e02446994061a9b2097c7484043807a010c749403d994e0afc097803d008636cc0308dcf0142029401b82ad261e35d46e8816b1b09029622f81a480c3373c6eb803708ea0ab4987845f2a0605a405090c524b6211442380610f9e35d46c28121016e017c82d80d4814300dc8678d94802b4afc22f819d27aa0cc490992330a9200548114095853e394a01ec2bf0079020622d906c807b00f46d9406988de3c1a01ec043007a0544034808102ad01a6073814321d210dca688593053e14ba01ec069008633dc01e8dcf08b611d49c38df124b6025442287d5207205a496981851b3500f667b8dcf1bae13a400f862324b6513c42282970faa3fdc81c8169017202d405590e729b200f4274845b08ea423405080a4816b496c42287d5207205a422d8475012a4b4a052c4e908b611d404a839f098e029406140a19e2649dc1198fbd060101ae9c38cfe80d3010c03480e701420544035800101023b72035c00102a201ac0738001003e0544812922101024dec0c58e1c80d715ac768806b1da901a602180b500d102e622d84ad1eda4b2c29940b599ee02868128091803e04b2035c5630d4603ec8ad9231299901a6812806b00d2024400f808d177602d4910406980d64094048801f011a377c050856324a23e4c03440a1a44205e4727406b80d60244050808d016b05b477840a1803e40949108169011a52cc0cb8e7480d7023477588ad00d3354477d94552966354201dc6a9000a1dd401d404380863692032c03d1f3a16d415485d7046d010e032804300023372021c0651b66010c0654047800633a2021c06908de010c0239115016a32bc241884510b23fdc1e080a0808f01a40218047016a11bc24188451fee216403540a1845638d2035ccc70782339a021c03709fa454459f804300d602840d4406b80d6010e01b8b3f02d211bc2da804319c902d62b88cc6814b00542124069992e54f40468ce680cb36cca35806500d2445423784af1b290286158845f08ea099407684b1095246448f486690cca1a8c89c4069811a3752032c06900ca33da034c06901233544046c2a50c6200f42da8f9d17720b94877408b9b1e000c6c6407d9b36000c6ce407180063752035c4650c624d9a034c19128a9019600f902a807700ec2c1816e80c71dd434d800480b70ebc0178361017e09249f4917280b30acc8d2802f1f3a0294039866b0352038402d4057a22e0a9c00d80e10351010e2b284d90275003e00c812f0086456400c84290062003c35486ab008a549409980530be601f49ba840b088a11240fa93151f31014e214804f2076108c077817480870064097800f04fe11dc01d903b0cf2010c13f80c5009e10a409a903f117a014c2bd939b099a285481693752256038c10a405188ea0bfa016c191053202343ed87d9201e3d1401640458bf6181c81d844526e9010e0628429009e22f423b84cd00b24c54022402d832250d4a6d818080333694007801900a24dcc016800104fa00bc02b86ab0afa010c6d84057805a000409e80518032432c0168cf30032003c0178057001e0064016803b00063acc028829d0122053c42287d5242e35c495a93a31b0501460d9802d803200b48658cf68087226406e81b90856010c09981fd285601442f9828080a3013c979842301de222a016c019005a003c017805726e61aac2be827d004e0a6404587d5108a018c06e81b908560142031c00124b6372a028c04303fa50ac5c485f300a206da016c01900060004013802d04fe37241ac80d6805b000c14c8001001e00ec0168899016a009c045921b0fa610ec2368f2b01d2379c849882d1b1a06c40bc814c808b00bc022405780761aa42be84610c620aa47ce873f00de46ac33582c90b66168c1198325217e128c8c640198032028401588150032015c05080dd0032003c03286a880af06cc0a8801906b200040f18481108a20c408940199b66373c67b801922ce35d2016c0571b91006667b80190006018a00cc135005a000400c806903723b2a034c019026a00b40dc815701ce0644398806a803303c400c8eeb034e33e200cc00f0d5218dc01d8467026a0064872889900d201c407c81691baa1cc467b806b804e4b140354071817211dc31b8313061e1bec81a8f23035e17443494069817a02e40168f6b177a03942598ba902f63e2411c86db0af61d7c135902d0f6d0066000905900020d6400c830d0002351c11e8d4480cb028431b876f20d2445c1d6819f032a0d8c35a86bb0b720192028c47525e5010e0168135161100ee35780030d59003e097803b001e030423a831f001e00ec001802f0eea3e741d782a926e601cc8f98233020e04044fb8c908077375408184b90206003c01d804300d21cb4028406988b644ac9ba8429009e442c86e805504d622f47cc93e71e59014622d912b094a4dd42d291dd00621dd45388b6d21ce051c3a185210a52142438c801104123f4ca92822300e1010e0e4800f0e5a040c01d845b008604bc27693752256484402a4043801e040c01d80310eea29c45b690e708b6010c21484ed23ba4dd489585a5094a) (ReplayFast.packedGroup 6 0xe41c88dd119ee4ea4236805d093e01ac6ba4047808e373a03ec849203e0a6c6f183c520e1011e0098023000e009c000806d1b8200fc0238d75093e455c5d18837087a403c43f403f80460fd46e984391e9a165c12e803f281a1d5a023c01d000e009c7c88d85008e01740098dd7000237042e58731053605f409385630ade37643af869b112240dc51481f7019d01ae1fd8ba280bb067c0ca8d7501b23612023c0270086001a01cc0230071010e0118cf71b9e00e609b80d7053a1f549628e43108a141c2424027803a3752009cca7004e001c165801d007202c46ea81bb004611bc5d1849724b6211c3e7884510623fdc08c85930086501c6cb8013281635da009c033033202d405d8803012e00fc0094043a4b611bc08c859500462e8c36888470f9e164c1f482591b2e361c04293df0912139c359884f014a00fc88b82a7062e06a201ccdd52a6a09646e74027804e11bc00383f319ed00760238043003a0bac035401d808600e40d1846f08ca0fd431882ab2346546457e901d003a01f49be805c80fb0a4c89f94a916c100e601c8ce300d6010c17580432a2e11bc01c82d68087010c023c039008d010e01c802780d6325c013804a807301d403e8039000e02440218089059611bc04e81188113090c073407d807202440734039811200e402180070596008c04f80a100fa0ff404ec59308c218c415580a9013a52a2054c63126bd01f6001863d1066211c03e91fb1bd1028604482430085027e9c38042811302a401cc043000e0b2ca94800724b621242d5846f0232008c5d186d10b26010c04882cb015a022414b80390c624e1c7ce849b00de033467d82b50bc6340c31286748113164c165863105520ebc7ce806f019a04e416f8d0280870284001809f1bc2000c003829701220b2c02184bd1efa469404480b0813f0a5c04880070596008c001846f02322e8c2c98039093e027c67c4039852e0b2c0018039013f027c9ff4039852e0b2c6768631051e00e403991728143028403a40a98122010a050cdcf000e11bc08c80231746496c424901f0b260244165849f014202a415584bd1ae902a66778ced2186095429140a1804611bc5d1849f012233dca8b8d748123001c0488074813f18c48d540918046012a041d2231e9501ae0038ca680bb027c922400b88da36a2003cda5000e00f4005846300ba01ac1589235012200d4a81930f02d2020c0908dd1048247ec2b6816b0b26212ca6587f303d23642041cd7901060902048d2371b2901ae00582a3007a001c005805d00d648d40488121006a028412091fb0b26211c11b87cf2775028615f90251bce3e8c0508de48123008c6bc846d0482098405e406b8546365423181a324c10176003805d00024e1c6e0405d807a001c005805d09d2118c000806b00db11e423a8dca80d70c746eb405d88de37547d180a11ba5002e003803d001633dca4b800300ba02440368d9d00d647ea036d4970122000c81280232706496c2c9884510924f143ea883f052e4a04a6580a9030a01b46cf40a98ada0762048c0031b3237a4045d25b00d721143ea818525010176a4b8003204a00049e28481108a21243ea883f250201aca4b80031bae525c001902500ba37642b5806d8e9e0342035d2811b8a2da40bc8d792746362202ec6a301ed002e003803d0016525c8b48001000601ac055805d0bc62a9c230800309d2008c1fa846f2706496c9e28845052e40f4967933508724fd4545864b0bd617941ce8a43150e11d47b0406b88c2000c00084e90af240f4422925b00bb4e1c6e5400b8016001c03580e68087000c6a9400b807a515c67b400980460492003c2bf0122010c01e8023016e40940038de90aca13649ca92e30b26211441891571afe00246f88465056203145a08d9d0116062406040099062455c6bf87eb01723672003d0250046001c005805d00122114418806d07f901761588465004646840b4819500ba159426c939510b6164c0608d6c80bb35e406c8d888017008c01983a123da002442680a880134b8c9168d98800f409401180c70196001c05f8d7904ee500c9ca4007804600cc15680071bce366c9ca92e30b26211442382370fda1f3c12a917f031201741df800923963632003c02307d2098c92d8ba3108a21640038d890ad238d2003d25b10961fcc42387cf108a20c424b88430c460fa40cc80b50a32540c003800b023a11248eb84ff0a0a3e3c8f58d988197409406387eb1ae9031e01181e4816f02dc6eb40c187d211fc0608844818b46841d08089832a022205cc85907ed02de05c80b71b2a030e0c18d74816f02dc15884650172008c23783e900662d0459f81691b2a15c4916884510620ff42c98d850183216426f9201074502de23780c1004602da060c0c10186164c156939f1baa00cc237800100460fa496c82631b8e362c92080bb03860714a3040c388de0462060c277006611bca338118817f11bc01181e5017b35ec96c8d7c81731fac011846f016f42c45d140b580661372052d1af0941024601e8043004602940488ddf1bc24e0c036c593006a3df4318806c8123024401192d91bb9029604880a184ee042a048c46f1bc1010e15f8dd7007a33dc92d88450faa4a040c8925b108a1f54940846f00464f1414b88470f9e4e0c2c9917f00862da46bb4043807205e41df8d86807b))) (q (q (ReplayFast.packedGroup 6 0x3c00f4005800a005c003919b002616d43188060802f02340024011885200c40088687021e0c942ed80528023108c01e8f56800b005c6e08007001e004c22d80310852013c8ee84ed22564dd425584a500aa29c487f86a9015e0054002877507c21bfc2c280111ec61dc40e68422802b116c23a8319037e0bc43908014803f00143ba85730229005e0118ed1000e008c00f8d95014e005c00980310c4609d4590803725ea0a84119834d25d2400c353807f0afa100c92688870fba04a46b940378046007c6ca8013004b001c8658d42803f008c7688023000e47846a1800725ea164c14f801e8047001c009845b22564dd402a80a70071007e0c294ae802f001c53880138026054400b8165000d005e00981430026055c00b8d95000e003c053910d0002004ca9e8d42802f004c0008dcb0002004c768857125ba211442c8ff70782007c2378013002e11bc00091011a61007e00f80130285007e00f91e1000d007e009846f0002372400b8cf4802700940118013003e377a009c013004a008c00f8d9a8027004c012d159000d004e00980230ae200ec01b80af004a044400240138046007c01f8eeb007e008c00f8e6f0082061c01f8007004600ec00980070852013c23a841f099a00c481d80af221643749da9015288a4b840758a288083010401fc0070852013c23a841f098e00fa020c023000e004c00f8d508077008c01d403f88ba019c1328b7e807b0c941c14023800e10a40278031001e3cdc05390f720c24374195832900a63d5c789922925c1007e00f9025004618f401d81630906211442c8ff7006e02bc6d3863d004a00140038429257e125c01e85671d4100de01b8006807b18f400384291e3e00942c994c9000900ee0038039807610a402791bf054209d40278031046604341a38038807710a40518f1f00aa4afa01ac5711621007e00f82a1000e10a40278475083e133481d8013006209d48df80350b1a16bc2ed8233064a00e61b48140806b00c411b40238c7a001c165802300720b2c01a8023204a18f400384291e3e00942c980050eea03f42c18483108a3fdca3d8727208a045a01ac023059618f40038035007302bc01bc0b3007500d60119025059618f400384291e3e4afc2c98497004a00143ba80fd0b0600d40848e76806b2dec395924f052e211480688590a2d00960038429257e3c7c02786a9008a17cc81f8f990845008e165801f800e004c0578007006210a423a804f083e133488593b5202a037c97040138852013c23a841f098e40ec22f8f1f257e163437282ff0d81001e6538007007a004c011829d003e04dc3eb87d50f9e2114012825d17863d4c842925b00be0ce40204027887e3652011c02319ed00960128dd28047008c0138007007a00d412e8013000e00f41ac906b056a0a6c4424035806a008e011802708ee001c01e82cb02e500ce14d8032806b009408f4027802618f40128007007a0b2c354802708c60574a9980b0804f373c0098007007a09646eb401d806a0a9c00e4025804a009c67b401d803a006a012c025240a008a019d1010312220a012c0270002350c012845f006e16bc15393ff0a3a415c11d80f322a5009e003803d004e001c01e80130046109c09b87d91e8a1f6c80794d902ce373a011c0071b65004e000802300263372013c35902bd008e00981570046004c8d280070002435c6d84025800e06ca011c02322ea004c1f240238026001c01e80011a6a000c0008ea9003e012a009c0230026339a011c0030026001c01e82cb0046117418d80648047001c66940138026375200ed235261e5412009c013000e00f41658003055612f401a8f9d00e619ac012918c80273754009801d0006001c01e82cb00c9007600e80071a6d0076001801f000e007401e401380e2004c00394d91b6500760258dbc8027004c00e8007007a3544034829920421f54422815309050076009825f000e00f4679801f05323b0c90d40138026001c01e8cff0532007c0914013800e004c237825f1d69004e3188475000e004c27a91871b65004e00385a904be04c434f8481108a1f5400981d12071004e69f8d391a2e034c6a0400988ee118c31b831d054e4e340644007994e001c01382cb003a004c6eb812f004611dc0048063007d00260038027059600e40588009004601ac1658d9519ee37647bb83c9027e114c1f08a088047001c013812f0002004c036803f001213a40098007000201b401c80271bae017427480231b2a33dc09b80d7053a1f540ea8e43108a1c9c24b9047090a37642b194488013001c01382cb007202c4000802300260fd401984c10b0212640a484390c26183c2fc80091ffe2a6c5228a9f0b3216542e1825b215500ce0038027025e0004009806d007e04bc01c80331b2a030c6e74033800e00e401380331b2a373c21f8189214d00ce00382cb007202c401380430026000403680231bae12049c78ba3108a164c24b8ff70066127403e4033a39e00cc2e5875f22661a6c344809b0c42422414b86470df20c4c39386ea807300e40038027008e54d467b806b8046409c06b404780720004009806d1bae11340238dc080bb118c18e40478026001c013800100da00fc67b8013000e009c01c8dd70af213a401180d7053a4b147218727092e14ac89980951bb100e602380131bae373c00380270046) (ReplayFast.packedGroup 5 0xc46ca801d033611bc8804021803e0084006803d004e15c40198e970ae2165c808884510b23fdc2394027801a007c010803d00823a4c7748007001e009c242884510923fdc80f829b213e4f4c0824041801a33e201ec03d006a001c0078e6d0b2e009c24288451fee50d201ec007001e365a00ec01d22010086006801f004200c401d8007001e00960128032806b001c0078e5c8047003c01a4021800a001c0078e64803f003467b800701460ab4905802b003e008401e80070146008a01fc007014600140208011885e013c008403d8a9a00f2010c0a324921114156920b04ea00ac01087eb00f600fc13a92f7046616b4302847080830ab490580a300f500fe22483bd00ee04cc10081ff03d60c0450a85592a0a026201ec07b04ea06a4133860506120c141e580db209d007e003920b055a09d4051800500f610bc027904f02e2001c0518005055a482c03d842f009e007c13a802b00ad007e00380a324920ab49058275005600143f5807b085e013c82783bd040207fc0f5801f28b60c041da8a14807700147564025800a410a00ec00508d636c200ac007009e0014a3f928500230054827400d89d2003423c805d19ed00360128011000e003400e829b08c6001c0158005054e415c91a809b02d200e4354842f0125007600381c9001b0a9c015930f246a11d4027846309d20144006801d211a109493b85db051a0ca41b1403980560a9c987800c806f00146d94035800a3992018c0051cfd00b600080051d4900460128011000e039c01680af01b900b60128d530c46004c92d88451fee33f45e08cf0804b001ca738007005a00c40128275005e0a840958232806300b400385df002600bc0188015037100c66a793ed1a1100b600394e701cd009600380052509008e13a92f5054200541a68fe726fd004600280070032004402780a7209e073c00a401fa1aa400c975401584ea00bc97a82a1200608ca009cd37000b00140388007025e0014009800f002a02bc86e8255003e008c047801f0046001c09784290026003c0028015015e0554018802d1b2d008e003812f000a005467b401f800e04bc0028013001e0054057815519e2364c6d3829f0069005623b903b0ba2013c21488bd0062117c78f92bf01ea064c1418f9909a20bba009c2bf000900460008024800b00140008ed30026001c538801f001e116c0188429009e4774276912b26ea015400884a504464ddc05790ff261e108c00a8158803f000400f80050026001c0118a7104ea00447714023803e001400080070026178c13a8ed30023116c8ee93752a4a1694008401f800e029c7988143000b00040024017800e)) (q (ReplayFast.packedGroup 4 0x9fc6d74023805606e413e905302560d1c1c14021856a0a9c83592350071005613f8014803b002c67b8007001219b400a80178016072200ac27d035600e2005c00919ee001c051802b0c7204ba004c00d001633dc00a8009002e00746d58021003e3772010d1fb10961fcc2b6846303ce4f646c5401d803a47ec422885910622eb40148da51092407c0038569281e427c0a88d7704aa0ad4153889901c212ea00ec01d23f6212480f846d0536427c07f8082803b47ec4228831175a00a49b08d6e802f33dc00a80268013379400a80171b52002400f8dda801300046e2859705364ff40048de8802f001c0078d98802b001c051800504de00fa009c00528c6001a005c00d0016004c00382cb001e005c0028015004a3ab200bc00700560b2c00a80170d52118c153906b0c6e4c3c1624015800e0b2c011400b801a0014003802d0026007400a800f02c63a0c72d800b1d02072c2414015803a001c00280a3002a12642c088d911b6482c156816914a236d40108049252d00860028db6802b001c0518014803b001473f94e7000d0036018801d001a007e2b88032801b00346e7401d8062007c0068021003a3a4c01d81c9000e013c01583e90bc609f40dc81c700f205c471e403b803e34ca018c01f004f001c0078d94803b00ec003800f000a) (q (ReplayFast.packedGroup 3 0xc31883af1f3a0aa4039866b00de0b242c98325009a0fe400d8009092e016c5d9887d01c24632004c081000100166d28007000247bc0028037011633da002c0351b2a001c00080a704ea004c15780050022001c017800120fa4632000cdd5000e000404380370012002c16580af001a0374097400d8016000407480368017000401b94571b490026002800728ae0062000c007001233dc005800f0046005400680070016003c6ca8001003e370a00ac0070016003c67b80090046005a006c00b000e33dc0048015003a33dc0038009001a002c0078d95000237148fd8849203e008484f401d80160024003801d002e) (ReplayFast.packedGroup 1 0xc0009373000d000e00180750001000e2378005006e0fcc00480050596001c00780010006016467b4009800a00dc165925b108a20c4003802f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30791 : (runProg 6 (evenMask 217) (s30791,get4 s30791 0) p30791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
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
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h7 h8 h36 h38 h44 h56 h71 h82 h85 h94 h104 h108
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6141 u7 7) u44 44) u71 71) u108 108)
  have u89 := (R (R (R (R Z6142 u7 7) u44 44) u71 71) u108 108)
  have u59 := (R (R (R (R Z6143 u7 7) u44 44) u71 71) u108 108)
  have u123 := (R (R (R (R Z6144 u7 7) u44 44) u71 71) u108 108)
  have u30 := (R (R (R (R (R Z7121 u7 7) u44 44) u71 71) u94 94) u108 108)
  have u40 := (R (R (R (R (R Z7145 u7 7) u44 44) u71 71) u104 104) u108 108)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s30791 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3515,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z816,Z4724,Z816,Z816⟩,⟨Z1750,(R Z5550 u36 36),Z1750,Z1750⟩,⟨Z2683,Z7196,Z2683,Z2683⟩⟩,⟨⟨Z193,Z3811,Z193,Z193⟩,⟨Z1033,(R (R Z4859 u8 8) u36 36),Z1033,Z1033⟩,⟨(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56),(R Z5849 u56 56),(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56),(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56)⟩,⟨Z2842,Z7646,Z2842,Z2842⟩⟩,⟨⟨Z512,Z4116,Z512,Z512⟩,⟨Z1248,Z5091,Z1248,Z1248⟩,⟨Z2332,(R (R Z6899 u7 7) u71 71),Z2332,Z2332⟩,⟨(R Z3100 u123 123),Z7836,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨(R u30 Z683 30),Z4444,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u30 Z1515 30),Z5215,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z7052 u7 7) u71 71),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3274⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3599,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z921 82),(R Z4760 u8 8),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1814,Z5650,Z1814,Z1814⟩,⟨Z2700,(R (R Z7272 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨Z390,Z3861,Z390,Z390⟩,⟨(R u85 (R u82 Z1122 82) 85),(R Z4887 u8 8),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R Z2140 u44 44),(R (R Z6732 u7 7) u71 71),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2898,Z7680,Z2898,Z2898⟩⟩,⟨⟨Z576,Z4184,Z576,Z576⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5127,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2367,Z6928,Z2367,Z2367⟩,(R u121 Z3149 121)⟩,⟨⟨Z710,Z4508,Z710,Z710⟩,⟨(R u27 Z1571 27),Z5356,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2573,(R (R Z7108 u7 7) u71 71),Z2573,Z2573⟩,Z3302⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3663,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u27 Z945 27),(R Z4787 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1885 37),(R Z5734 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2771,Z7356,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z447 65),(R Z3976 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1181,Z4979,Z1181,Z1181⟩,⟨Z2181,(R (R Z6772 u44 44) u108 108),Z2181,Z2181⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7760,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R Z614 u108 108),Z4272,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1404 27),(R Z5152 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2392,Z7000,Z2392,Z2392⟩,Z3201⟩,⟨⟨Z760,(R Z4572 u36 36),Z760,Z760⟩,⟨(R u30 Z1618 30),(R Z5413 u56 56),(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨Z2604,(R (R (R (R Z7138 u7 7) u44 44) u71 71) u108 108),Z2604,Z2604⟩,Z3322⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3758,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1012 u18 18),(R (R Z4834 u8 8) u56 56),(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨(R u101 Z1939 101),(R Z5773 u36 36),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2800,Z7429,Z2800,Z2800⟩⟩,⟨⟨Z491,(R Z4032 u8 8),Z491,Z491⟩,⟨Z1232,(R Z5069 u56 56),Z1232,Z1232⟩,⟨(R u37 Z2290 37),Z6855,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2978 121),Z7790,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4360,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u85 Z1493 85),Z5177,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2434,Z7027,Z2434,Z2434⟩,Z3246⟩,⟨⟨Z793,Z4652,Z793,Z793⟩,⟨(R Z1656 u94 94),(R (R Z5469 u36 36) u56 56),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2646 u123 123),(R (R Z7161 u7 7) u71 71),(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3550,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z820,(R Z4740 u8 8),Z820,Z820⟩,⟨Z1761,(R Z5594 u56 56),Z1761,Z1761⟩,⟨Z2687,Z7234,Z2687,Z2687⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3823,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1070 85),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u57 Z2070 57),(R Z5853 u56 56),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2853,(R (R Z7653 u44 44) u108 108),Z2853,Z2853⟩⟩,⟨⟨(R u91 Z541 91),Z4140,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1253,Z5097,Z1253,Z1253⟩,⟨Z2342,(R (R Z6910 u44 44) u108 108),Z2342,Z2342⟩,⟨Z3105,Z7847,Z3105,Z3105⟩⟩,⟨⟨(R u30 Z687 30),Z4460,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u30 Z1519 30),(R Z5243 u56 56),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u57 Z2490 57),(R (R Z7063 u7 7) u71 71),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3283⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z925 82),(R (R Z4764 u8 8) u56 56),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1848,(R (R Z5668 u36 36) u56 56),Z1848,Z1848⟩,⟨(R Z2722 u21 21),(R (R Z7277 u44 44) u108 108),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R Z400 u71 71),Z3866,(R Z400 u71 71),(R Z400 u71 71)⟩,⟨(R u85 (R u82 Z1128 82) 85),(R (R Z4898 u8 8) u56 56),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨Z2152,(R (R Z6742 u7 7) u71 71),Z2152,Z2152⟩,⟨(R Z2908 u104 104),Z7739,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R Z589 u44 44),Z4204,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1387 91),Z5133,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2374,(R (R Z6939 u44 44) u108 108),Z2374,Z2374⟩,(R u30 Z3167 30)⟩,⟨⟨(R Z720 u94 94),Z4524,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u91 Z1585 91),Z5370,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u82 Z2580 82),(R (R Z7113 u7 7) u71 71),(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3694,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z970 91),(R Z4800 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1891 101),(R Z5747 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7363 u44 44) u108 108),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z462,(R Z3992 u8 8),Z462,Z462⟩,⟨(R Z1199 u71 71),Z4990,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2209,Z6791,Z2209,Z2209⟩,⟨(R u57 Z2949 57),Z7767,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z618,Z4296,Z618,Z618⟩,⟨(R u91 Z1424 91),(R Z5156 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2415,Z7008,Z2415,Z2415⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z772 u71 71),(R Z4588 u36 36),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1626,Z5432,Z1626,Z1626⟩,⟨Z2621,(R (R Z7142 u7 7) u71 71),Z2621,Z2621⟩,Z3341⟩⟩,⟨⟨⟨Z176,Z3775,Z176,Z176⟩,⟨(R u82 Z1016 82),(R Z4840 u8 8),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1958,(R Z5778 u36 36),Z1958,Z1958⟩,⟨Z2804,(R (R Z7468 u44 44) u108 108),Z2804,Z2804⟩⟩,⟨⟨Z497,(R Z4040 u8 8),Z497,Z497⟩,⟨Z1236,Z5073,Z1236,Z1236⟩,⟨(R u101 Z2304 101),(R (R Z6867 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2982 121),(R (R Z7819 u44 44) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z671,Z4380,Z671,Z671⟩,⟨(R u30 Z1503 30),Z5181,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2439,Z7033,Z2439,Z2439⟩,Z3257⟩,⟨⟨(R Z803 u8 8),Z4668,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5484 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2656,(R (R Z7165 u7 7) u71 71),Z2656,Z2656⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z824,(R Z4752 u8 8),Z824,Z824⟩,⟨(R Z1787 u36 36),(R Z5604 u56 56),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2691,Z7253,Z2691,Z2691⟩⟩,⟨⟨Z285,Z3835,Z285,Z285⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4872 u8 8) u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u121 Z2106 121),(R Z5869 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2857,Z7657,Z2857,Z2857⟩⟩,⟨⟨(R u91 Z550 91),Z4148,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u82 Z1348 82),(R Z5111 u56 56),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R Z2351 u38 38),Z6915,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u30 Z691 30),(R Z4476 u36 36),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1553,Z5256,Z1553,Z1553⟩,⟨(R Z2537 u81 81),(R (R Z7067 u7 7) u71 71),(R Z2537 u81 81),(R Z2537 u81 81)⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z929 82),(R Z4772 u8 8),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5699,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7286,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3880,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1137,(R Z4902 u8 8),Z1137,Z1137⟩,⟨Z2163,(R (R Z6746 u7 7) u71 71),Z2163,Z2163⟩,⟨(R u57 Z2917 57),(R (R Z7750 u44 44) u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z593,Z4220,Z593,Z593⟩,⟨Z1394,Z5137,Z1394,Z1394⟩,⟨Z2379,Z6973,Z2379,Z2379⟩,(R u30 Z3178 30)⟩,⟨⟨Z724,(R Z4540 u56 56),Z724,Z724⟩,⟨(R u91 Z1592 91),(R (R Z5378 u36 36) u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2584,(R (R Z7128 u7 7) u71 71),Z2584,Z2584⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z982 91),(R Z4806 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1896 101),Z5751,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2791,(R (R Z7382 u44 44) u108 108),Z2791,Z2791⟩⟩,⟨⟨Z475,(R Z4008 u8 8),Z475,Z475⟩,⟨Z1206,(R Z5020 u36 36),Z1206,Z1206⟩,⟨(R (R Z2219 u108 108) u123 123),Z6826,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R u57 Z2954 57),(R (R Z7779 u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z643,Z4320,Z643,Z643⟩,⟨(R u91 Z1428 91),Z5163,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2420,(R (R Z7019 u44 44) u108 108),Z2420,Z2420⟩,(R Z3232 u59 59)⟩,⟨⟨(R Z776 u71 71),(R Z4608 u56 56),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1642,Z5443,Z1642,Z1642⟩,⟨Z2632,(R (R (R (R Z7153 u7 7) u44 44) u71 71) u108 108),Z2632,Z2632⟩,Z3359⟩⟩,⟨⟨⟨Z185,Z3784,Z185,Z185⟩,⟨Z1025,(R Z4847 u8 8),Z1025,Z1025⟩,⟨(R u37 Z1970 37),(R (R Z5783 u36 36) u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2827 u56 56),Z7474,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z501,Z4072,Z501,Z501⟩,⟨Z1240,Z5081,Z1240,Z1240⟩,⟨(R u101 Z2313 101),(R (R Z6889 u7 7) u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3074 u59 59),(R (R Z7824 u44 44) u108 108),(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z675,Z4400,Z675,Z675⟩,⟨(R u30 Z1507 30),Z5185,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u40 Z2450 40),(R (R Z7043 u7 7) u71 71),(R u40 Z2450 40),(R u40 Z2450 40)⟩,(R Z3262 u123 123)⟩,⟨⟨Z808,Z4688,Z808,Z808⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5493,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z7170 u7 7) u71 71),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3589,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z828,(R Z4756 u8 8),Z828,Z828⟩,⟨Z1801,Z5636,Z1801,Z1801⟩,⟨Z2695,(R (R Z7258 u44 44) u108 108),Z2695,Z2695⟩⟩,⟨⟨(R Z295 u69 69),Z3854,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u30 Z1109 30),(R Z4882 u8 8),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2122,Z6725,Z2122,Z2122⟩,⟨Z2889,(R (R Z7670 u44 44) u108 108),Z2889,Z2889⟩⟩,⟨⟨(R u91 Z558 91),Z4164,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1364 27),Z5121,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2358,Z6923,Z2358,Z2358⟩,(R u121 Z3138 121)⟩,⟨⟨Z702,Z4492,Z702,Z702⟩,⟨(R u27 Z1560 27),Z5327,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2558,(R (R Z7077 u7 7) u71 71),Z2558,Z2558⟩,Z3298⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3641,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 (R Z933 u81 81) 82),(R (R Z4780 u8 8) u56 56),(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z5713 u36 36) u56 56),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7303,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1174 u7 7) u21 21),(R Z4911 u36 36),(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨(R Z2167 u108 108),Z6755,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z2933 121),Z7755,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z605,Z4236,Z605,Z605⟩,⟨(R u27 Z1400 27),Z5147,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2385,Z6995,Z2385,Z2385⟩,Z3192⟩,⟨⟨Z751,(R Z4556 u36 36),Z751,Z751⟩,⟨Z1603,Z5401,Z1603,Z1603⟩,⟨Z2588,(R (R Z7133 u7 7) u71 71),Z2588,Z2588⟩,Z3314⟩⟩,⟨⟨⟨Z149,Z3743,Z149,Z149⟩,⟨Z999,(R (R Z4822 u8 8) u56 56),Z999,Z999⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5767 u36 36),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2795,Z7387,Z2795,Z2795⟩⟩,⟨⟨Z484,(R Z4021 u8 8),Z484,Z484⟩,⟨(R (R Z1225 u8 8) u56 56),Z5062,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u37 Z2278 37),Z6844,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2974 121),Z7786,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z654,Z4336,Z654,Z654⟩,⟨(R u30 Z1450 30),Z5172,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2430,Z7023,Z2430,Z2430⟩,(R Z3236 u59 59)⟩,⟨⟨Z784,Z4624,Z784,Z784⟩,⟨Z1652,Z5461,Z1652,Z1652⟩,⟨(R Z2641 u123 123),(R (R (R (R Z7157 u7 7) u44 44) u71 71) u108 108),(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3376⟩⟩,⟨⟨⟨Z189,Z3792,Z189,Z189⟩,⟨(R u82 Z1029 82),(R (R Z4855 u8 8) u56 56),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z1998 101),(R Z5788 u36 36),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2837,Z7478,Z2837,Z2837⟩⟩,⟨⟨Z508,Z4088,Z508,Z508⟩,⟨Z1244,Z5085,Z1244,Z1244⟩,⟨(R u101 Z2322 101),(R (R Z6895 u7 7) u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3089,(R (R Z7829 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R u30 Z679 30),Z4424,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u30 Z1511 30),Z5190,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2465,(R (R Z7048 u7 7) u71 71),Z2465,Z2465⟩,Z3267⟩,⟨⟨Z812,Z4704,Z812,Z812⟩,⟨(R (R Z1733 u36 36) u38 38),Z5506,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2679,Z7178,Z2679,Z2679⟩,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3539,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z817,Z4728,Z817,Z817⟩,⟨Z1752,Z5587,Z1752,Z1752⟩,⟨Z2684,Z7198,Z2684,Z2684⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3814,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1034,(R (R Z4861 u8 8) u36 36),Z1034,Z1034⟩,⟨(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),Z5850,(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56)⟩,⟨Z2847,Z7647,Z2847,Z2847⟩⟩,⟨⟨(R u27 Z518 27),Z4124,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1249,(R Z5092 u36 36),Z1249,Z1249⟩,⟨Z2335,(R (R Z6900 u7 7) u71 71),Z2335,Z2335⟩,⟨(R (R Z3101 u108 108) u123 123),Z7839,(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨Z684,Z4448,Z684,Z684⟩,⟨(R u30 Z1516 30),Z5221,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R Z2485 u104 104),(R (R Z7058 u7 7) u71 71),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3276⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3602,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z922 82),(R Z4761 u8 8),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1815,(R Z5659 u56 56),Z1815,Z1815⟩,⟨(R u37 Z2703 37),(R (R Z7273 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z391,Z3862,Z391,Z391⟩,⟨(R u85 Z1124 85),(R Z4888 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z2141 u44 44),(R (R Z6736 u7 7) u71 71),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2900,Z7682,Z2900,Z2900⟩⟩,⟨⟨Z582,Z4188,Z582,Z582⟩,⟨(R u91 Z1379 91),(R Z5128 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2368,Z6929,Z2368,Z2368⟩,(R u121 Z3150 121)⟩,⟨⟨Z712,Z4512,Z712,Z712⟩,⟨(R u27 Z1572 27),(R Z5359 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u82 Z2574 82),(R (R Z7109 u7 7) u71 71),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3689,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u27 Z951 27),(R (R Z4789 u8 8) u36 36),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5735,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7357,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3980 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1183,(R Z4981 u36 36),Z1183,Z1183⟩,⟨(R (R Z2193 u44 44) u59 59),Z6773,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨Z2946,Z7761,Z2946,Z2946⟩⟩,⟨⟨(R Z615 u108 108),(R Z4276 u36 36),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1421 91),(R (R Z5153 u36 36) u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2401,(R (R Z7002 u44 44) u108 108),Z2401,Z2401⟩,(R Z3206 u94 94)⟩,⟨⟨Z763,(R (R Z4576 u36 36) u56 56),Z763,Z763⟩,⟨(R u30 Z1620 30),Z5415,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2615 u59 59),(R (R Z7139 u7 7) u71 71),(R Z2615 u59 59),(R Z2615 u59 59)⟩,Z3326⟩⟩,⟨⟨⟨Z172,Z3762,Z172,Z172⟩,⟨(R Z1013 u18 18),(R Z4836 u8 8),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u101 Z1940 101),(R Z5774 u36 36),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2801,Z7431,Z2801,Z2801⟩⟩,⟨⟨Z492,(R (R Z4033 u8 8) u56 56),Z492,Z492⟩,⟨Z1233,Z5070,Z1233,Z1233⟩,⟨(R u37 Z2291 37),(R (R Z6863 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2979 121),Z7792,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4364,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R Z1496 u89 89) u94 94),Z5178,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2435,Z7028,Z2435,Z2435⟩,Z3247⟩,⟨⟨Z796,Z4656,Z796,Z796⟩,⟨Z1657,(R Z5472 u36 36),Z1657,Z1657⟩,⟨Z2647,(R (R Z7162 u7 7) u71 71),Z2647,Z2647⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3564,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z821,(R (R Z4741 u8 8) u36 36),Z821,Z821⟩,⟨Z1762,Z5595,Z1762,Z1762⟩,⟨Z2688,Z7235,Z2688,Z2688⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3824,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1077 85),(R (R Z4865 u8 8) u36 36),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u121 Z2093 121),(R Z5857 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2854,Z7654,Z2854,Z2854⟩⟩,⟨⟨(R u91 Z544 91),Z4141,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1307,(R Z5098 u56 56),Z1307,Z1307⟩,⟨Z2345,Z6911,Z2345,Z2345⟩,(R u57 Z3106 57)⟩,⟨⟨(R u30 Z688 30),Z4464,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1520 30),Z5245,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u57 Z2503 57),(R (R Z7064 u7 7) u71 71),(R u57 Z2503 57),(R u57 Z2503 57)⟩,(R Z3288 u56 56)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z926 82),(R Z4765 u8 8),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1854,(R Z5671 u36 36),Z1854,Z1854⟩,⟨(R u101 Z2729 101),Z7279,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3868,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u85 Z1131 85),(R (R Z4899 u8 8) u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2160,(R (R Z6743 u7 7) u71 71),Z2160,Z2160⟩,⟨(R Z2909 u104 104),Z7740,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z590 u44 44),Z4208,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1388 91),(R Z5134 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2376,Z6940,Z2376,Z2376⟩,Z3172⟩,⟨⟨(R Z721 u94 94),Z4528,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u91 Z1586 91),Z5372,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2581,(R (R Z7114 u7 7) u71 71),Z2581,Z2581⟩,Z3307⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3696,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z971 91),(R Z4801 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1892 101),(R Z5748 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2781,(R (R Z7377 u44 44) u108 108),Z2781,Z2781⟩⟩,⟨⟨Z471,(R Z3996 u8 8),Z471,Z471⟩,⟨Z1201,Z4995,Z1201,Z1201⟩,⟨Z2211,Z6819,Z2211,Z2211⟩,⟨(R u57 Z2950 57),(R (R Z7776 u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z621,(R Z4300 u56 56),Z621,Z621⟩,⟨(R u91 Z1425 91),Z5159,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2416,(R (R Z7016 u44 44) u108 108),Z2416,Z2416⟩,(R Z3210 u94 94)⟩,⟨⟨Z773,Z4596,Z773,Z773⟩,⟨Z1631,Z5436,Z1631,Z1631⟩,⟨Z2626,(R (R Z7143 u7 7) u71 71),Z2626,Z2626⟩,Z3351⟩⟩,⟨⟨⟨Z177,Z3776,Z177,Z177⟩,⟨(R u82 Z1018 82),(R Z4842 u8 8),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u40 (R u37 Z1959 37) 40),(R (R Z5779 u36 36) u56 56),(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,⟨Z2805,(R (R Z7469 u44 44) u108 108),Z2805,Z2805⟩⟩,⟨⟨Z498,(R Z4044 u8 8),Z498,Z498⟩,⟨Z1237,Z5074,Z1237,Z1237⟩,⟨(R u101 Z2307 101),(R (R Z6868 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2998,(R (R Z7820 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨Z672,(R Z4384 u36 36),Z672,Z672⟩,⟨(R u30 Z1504 30),Z5182,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u40 Z2443 40),Z7035,(R u40 Z2443 40),(R u40 Z2443 40)⟩,(R Z3258 u123 123)⟩,⟨⟨Z804,Z4672,Z804,Z804⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5487,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2662,(R (R Z7167 u7 7) u71 71),Z2662,Z2662⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3577,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z825,(R Z4753 u8 8),Z825,Z825⟩,⟨(R Z1788 u36 36),Z5606,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2692,Z7254,Z2692,Z2692⟩⟩,⟨⟨Z287,Z3837,Z287,Z287⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z4874 u8 8),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u121 Z2109 121),(R Z5870 u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2858,(R (R Z7667 u44 44) u108 108),Z2858,Z2858⟩⟩,⟨⟨(R u91 Z554 91),(R Z4152 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u82 Z1353 82),Z5115,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R Z2353 u38 38),Z6916,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 Z3132 121)⟩,⟨⟨Z698,Z4480,Z698,Z698⟩,⟨(R u27 Z1554 27),(R (R Z5273 u36 36) u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2541,(R (R Z7070 u7 7) u71 71),Z2541,Z2541⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 (R Z930 u81 81) 82),(R Z4775 u8 8),(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R Z1867 u104 104),(R Z5703 u56 56),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u101 Z2738 101),Z7289,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z405 u104 104),Z3881,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u82 Z1140 82),(R Z4903 u8 8),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R Z2164 u108 108),(R (R Z6747 u7 7) u71 71),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7751 u44 44) u108 108),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z596,Z4224,Z596,Z596⟩,⟨(R u27 Z1397 27),(R Z5138 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2380,(R (R Z6975 u44 44) u108 108),Z2380,Z2380⟩,Z3179⟩,⟨⟨Z728,Z4544,Z728,Z728⟩,⟨(R u91 Z1596 91),(R Z5379 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u82 Z2585 82),(R (R (R (R Z7130 u7 7) u44 44) u71 71) u108 108),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3311⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3718,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z985 u81 81),(R (R Z4809 u8 8) u56 56),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u101 Z1898 101),Z5752,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2792,Z7383,Z2792,Z2792⟩⟩,⟨⟨Z478,(R (R Z4012 u8 8) u36 36),Z478,Z478⟩,⟨Z1212,Z5058,Z1212,Z1212⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z6841 u44 44) u108 108),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R u57 Z2955 57),(R (R Z7780 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z647,Z4324,Z647,Z647⟩,⟨(R u91 Z1429 91),Z5165,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2425,(R (R Z7020 u44 44) u108 108),Z2425,Z2425⟩,(R Z3233 u59 59)⟩,⟨⟨Z777,Z4612,Z777,Z777⟩,⟨Z1649,(R Z5450 u56 56),Z1649,Z1649⟩,⟨Z2633,(R (R (R (R Z7154 u7 7) u44 44) u71 71) u108 108),Z2633,Z2633⟩,Z3372⟩⟩,⟨⟨⟨Z186,Z3786,Z186,Z186⟩,⟨(R u82 Z1026 82),(R Z4848 u8 8),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u37 Z1972 37),(R (R Z5784 u36 36) u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2829 u56 56),Z7475,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z504,Z4076,Z504,Z504⟩,⟨Z1241,Z5082,Z1241,Z1241⟩,⟨(R u101 Z2316 101),(R (R Z6891 u7 7) u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R (R Z3075 u44 44) u59 59),(R (R Z7825 u44 44) u108 108),(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨Z676,(R Z4408 u56 56),Z676,Z676⟩,⟨(R u30 Z1508 30),(R Z5187 u56 56),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u40 Z2455 40),(R (R Z7044 u7 7) u71 71),(R u40 Z2455 40),(R u40 Z2455 40)⟩,(R Z3263 u123 123)⟩,⟨⟨Z809,Z4692,Z809,Z809⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5499 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2674,(R (R Z7171 u7 7) u71 71),Z2674,Z2674⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3591,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z829,(R Z4757 u8 8),Z829,Z829⟩,⟨Z1808,(R Z5639 u56 56),Z1808,Z1808⟩,⟨Z2696,Z7261,Z2696,Z2696⟩⟩,⟨⟨(R Z296 u69 69),Z3858,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u30 Z1110 30),(R Z4884 u8 8),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2126,Z6727,Z2126,Z2126⟩,⟨Z2890,(R (R Z7671 u44 44) u108 108),Z2890,Z2890⟩⟩,⟨⟨Z560,Z4172,Z560,Z560⟩,⟨(R u27 Z1365 27),Z5122,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2361,(R (R Z6925 u44 44) u108 108),Z2361,Z2361⟩,(R u121 Z3142 121)⟩,⟨⟨Z704,Z4496,Z704,Z704⟩,⟨(R u27 Z1565 27),Z5340,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2563 u18 18),(R (R Z7079 u7 7) u71 71),(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 (R Z934 u81 81) 82),(R Z4781 u8 8),(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨(R u37 Z1879 37),(R Z5714 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7304,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u65 Z437 65),Z3886,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1175 85),Z4918,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2168,(R (R Z6757 u44 44) u108 108),Z2168,Z2168⟩,⟨(R u121 Z2939 121),Z7757,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z608,Z4244,Z608,Z608⟩,⟨(R u27 Z1401 27),(R Z5148 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2388,Z6996,Z2388,Z2388⟩,Z3195⟩,⟨⟨Z753,(R Z4560 u36 36),Z753,Z753⟩,⟨Z1606,(R Z5404 u56 56),Z1606,Z1606⟩,⟨Z2594,(R (R Z7134 u7 7) u71 71),Z2594,Z2594⟩,Z3315⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3746,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1006,(R Z4826 u8 8),Z1006,Z1006⟩,⟨(R u101 Z1936 101),(R (R Z5770 u36 36) u56 56),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2796,Z7424,Z2796,Z2796⟩⟩,⟨⟨Z486,(R Z4023 u8 8),Z486,Z486⟩,⟨(R (R Z1227 u8 8) u56 56),Z5065,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z2281 37),Z6845,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2975 121),Z7787,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z657,Z4340,Z657,Z657⟩,⟨(R (R Z1473 u21 21) u25 25),(R Z5174 u56 56),(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,⟨Z2431,Z7024,Z2431,Z2431⟩,Z3239⟩,⟨⟨Z787,(R Z4636 u56 56),Z787,Z787⟩,⟨(R Z1653 u94 94),Z5462,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2642 u123 123),(R (R Z7158 u7 7) u71 71),(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3378⟩⟩,⟨⟨⟨Z190,Z3799,Z190,Z190⟩,⟨(R u82 Z1030 82),(R Z4856 u8 8),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R (R Z2009 u71 71) u104 104),(R Z5812 u56 56),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨Z2839,Z7482,Z2839,Z2839⟩⟩,⟨⟨Z509,Z4096,Z509,Z509⟩,⟨Z1245,Z5086,Z1245,Z1245⟩,⟨Z2325,(R (R Z6896 u7 7) u71 71),Z2325,Z2325⟩,⟨Z3091,(R (R Z7830 u44 44) u108 108),Z3091,Z3091⟩⟩,⟨⟨Z680,Z4428,Z680,Z680⟩,⟨(R u30 Z1512 30),Z5191,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2471,(R (R Z7049 u7 7) u71 71),Z2471,Z2471⟩,Z3268⟩,⟨⟨Z813,(R Z4712 u56 56),Z813,Z813⟩,⟨(R (R Z1734 u36 36) u38 38),Z5507,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2680,(R (R Z7181 u44 44) u108 108),Z2680,Z2680⟩,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3543,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z818,Z4732,Z818,Z818⟩,⟨Z1758,Z5591,Z1758,Z1758⟩,⟨Z2685,Z7228,Z2685,Z2685⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3816,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1035,(R (R Z4862 u8 8) u36 36),Z1035,Z1035⟩,⟨(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56),Z5851,(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56),(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56)⟩,⟨Z2850,Z7648,Z2850,Z2850⟩⟩,⟨⟨(R u27 Z522 27),Z4128,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1250,Z5093,Z1250,Z1250⟩,⟨Z2336,Z6901,Z2336,Z2336⟩,⟨(R (R Z3102 u108 108) u123 123),Z7845,(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨(R u30 Z685 30),Z4452,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u30 Z1517 30),Z5235,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R (R (R Z7061 u7 7) u44 44) u71 71) u108 108),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3277⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z923 82),(R Z4762 u8 8),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1817,Z5661,Z1817,Z1817⟩,⟨(R u37 Z2712 37),(R (R Z7275 u44 44) u108 108),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z393,Z3863,Z393,Z393⟩,⟨(R u85 Z1125 85),(R (R Z4890 u8 8) u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2148,(R (R Z6738 u7 7) u71 71),Z2148,Z2148⟩,⟨Z2903,(R (R Z7734 u44 44) u108 108),Z2903,Z2903⟩⟩,⟨⟨(R Z587 u44 44),Z4196,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u91 Z1380 91),Z5131,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2369,Z6931,Z2369,Z2369⟩,Z3155⟩,⟨⟨Z715,(R Z4516 u36 36),Z715,Z715⟩,⟨(R u91 Z1580 91),Z5361,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u82 Z2577 82),(R (R (R (R Z7111 u7 7) u44 44) u71 71) u108 108),(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3304⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3690,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z954 27),(R Z4792 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1889 101),Z5736,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7359,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R Z455 u89 89),(R Z3984 u8 8),(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u85 Z1187 85),Z4986,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R Z2194 u44 44) u59 59),Z6774,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u57 Z2947 57),Z7762,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z616 u108 108),Z4280,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1422 91),(R Z5154 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2411,Z7005,Z2411,Z2411⟩,(R Z3207 u94 94)⟩,⟨⟨Z766,(R Z4580 u36 36),Z766,Z766⟩,⟨(R u30 Z1621 30),Z5417,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R Z2616 u59 59),(R (R Z7140 u7 7) u71 71),(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3337⟩⟩,⟨⟨⟨Z173,Z3763,Z173,Z173⟩,⟨Z1014,(R Z4838 u8 8),Z1014,Z1014⟩,⟨(R u101 Z1941 101),(R (R Z5775 u36 36) u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2802,(R (R Z7446 u44 44) u108 108),Z2802,Z2802⟩⟩,⟨⟨Z495,(R (R Z4035 u8 8) u56 56),Z495,Z495⟩,⟨Z1234,Z5071,Z1234,Z1234⟩,⟨(R u37 Z2294 37),(R (R Z6864 u44 44) u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2980 121),Z7793,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4368,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u30 Z1501 30),(R Z5179 u56 56),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u40 Z2437 40),Z7030,(R u40 Z2437 40),(R u40 Z2437 40)⟩,Z3251⟩,⟨⟨(R Z799 u8 8),(R Z4660 u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1658 u94 94),(R Z5477 u56 56),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2649,(R (R Z7163 u7 7) u71 71),Z2649,Z2649⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z822,(R (R Z4747 u8 8) u56 56),Z822,Z822⟩,⟨Z1763,Z5596,Z1763,Z1763⟩,⟨Z2689,(R (R Z7250 u44 44) u108 108),Z2689,Z2689⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3830,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R Z4866 u8 8) u36 36),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u121 Z2100 121),(R Z5858 u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2855,Z7655,Z2855,Z2855⟩⟩,⟨⟨(R u91 Z546 91),Z4143,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1331 u18 18) u25 25),Z5099,(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,⟨Z2348,Z6913,Z2348,Z2348⟩,(R u57 Z3110 57)⟩,⟨⟨Z689,Z4468,Z689,Z689⟩,⟨(R u30 Z1521 30),Z5253,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u121 Z2516 121),(R (R Z7065 u7 7) u71 71),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z927 82),(R Z4766 u8 8),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1860,(R Z5689 u56 56),Z1860,Z1860⟩,⟨(R u101 Z2732 101),Z7282,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3874,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u82 Z1133 82),(R (R Z4900 u8 8) u56 56),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z2161,(R (R Z6744 u7 7) u71 71),Z2161,Z2161⟩,⟨(R Z2910 u104 104),(R (R Z7748 u44 44) u108 108),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R Z591 u44 44),Z4212,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u91 Z1390 91),Z5135,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2377,Z6942,Z2377,Z2377⟩,(R u30 Z3173 30)⟩,⟨⟨(R Z722 u94 94),Z4532,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u91 Z1590 91),(R Z5376 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u82 Z2582 82),(R (R Z7115 u7 7) u71 71),(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3308⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z979 91),(R Z4802 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1894 101),(R Z5749 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2784,(R (R Z7379 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨Z472,(R Z4000 u8 8),Z472,Z472⟩,⟨Z1202,Z4997,Z1202,Z1202⟩,⟨Z2214,(R (R Z6822 u44 44) u108 108),Z2214,Z2214⟩,⟨(R u57 Z2951 57),(R (R Z7777 u44 44) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z640,Z4304,Z640,Z640⟩,⟨(R u91 Z1426 91),(R Z5161 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2417,(R (R Z7017 u44 44) u108 108),Z2417,Z2417⟩,Z3211⟩,⟨⟨(R Z774 u71 71),Z4600,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1640,(R Z5439 u56 56),Z1640,Z1640⟩,⟨Z2627,(R (R Z7144 u7 7) u71 71),Z2627,Z2627⟩,Z3352⟩⟩,⟨⟨⟨Z181,Z3780,Z181,Z181⟩,⟨(R u82 Z1019 82),(R (R Z4845 u8 8) u56 56),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u40 (R u37 Z1960 37) 40),(R Z5780 u36 36),(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,⟨Z2806,(R (R Z7470 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z499,(R Z4048 u8 8),Z499,Z499⟩,⟨Z1238,Z5076,Z1238,Z1238⟩,⟨(R u101 Z2310 101),(R (R Z6884 u7 7) u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3052,(R (R Z7821 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z673,Z4388,Z673,Z673⟩,⟨(R u30 Z1505 30),(R Z5183 u56 56),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u40 Z2444 40),(R (R Z7037 u7 7) u71 71),(R u40 Z2444 40),(R u40 Z2444 40)⟩,(R Z3259 u123 123)⟩,⟨⟨Z805,(R Z4680 u56 56),Z805,Z805⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5490 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2668 u36 36) u56 56),(R (R Z7168 u7 7) u71 71),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z826,(R Z4754 u8 8),Z826,Z826⟩,⟨Z1799,(R Z5616 u36 36),Z1799,Z1799⟩,⟨Z2693,Z7255,Z2693,Z2693⟩⟩,⟨⟨Z289,Z3839,Z289,Z289⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z4876 u8 8),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z2112,(R Z5871 u56 56),Z2112,Z2112⟩,⟨Z2886,(R (R Z7668 u44 44) u108 108),Z2886,Z2886⟩⟩,⟨⟨(R u91 Z555 91),Z4156,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1356 u89 89) u94 94),Z5116,(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,⟨(R Z2354 u38 38),Z6917,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u121 Z3136 121)⟩,⟨⟨Z699,Z4484,Z699,Z699⟩,⟨(R u27 Z1558 27),(R Z5276 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2547,(R (R (R (R Z7075 u7 7) u44 44) u71 71) u108 108),Z2547,Z2547⟩,Z3295⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3637,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 (R Z931 u81 81) 82),(R Z4776 u8 8),(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R Z1868 u108 108),Z5705,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u101 Z2740 101),(R (R Z7300 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z406,Z3882,Z406,Z406⟩,⟨Z1148,Z4908,Z1148,Z1148⟩,⟨(R Z2165 u108 108),Z6748,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 Z2931 121),(R (R Z7752 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z602,Z4228,Z602,Z602⟩,⟨(R u27 Z1398 27),Z5139,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2381,Z6992,Z2381,Z2381⟩,Z3186⟩,⟨⟨Z737,Z4548,Z737,Z737⟩,⟨(R u91 Z1597 91),(R Z5381 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u82 Z2586 82),(R (R Z7131 u7 7) u71 71),(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3312⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3721,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z989,(R Z4811 u8 8),Z989,Z989⟩,⟨(R u101 Z1899 101),(R (R Z5757 u36 36) u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2793,Z7384,Z2793,Z2793⟩⟩,⟨⟨Z480,(R Z4016 u8 8),Z480,Z480⟩,⟨(R Z1222 u8 8),Z5060,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2221 u108 108) u123 123),Z6842,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨(R u57 Z2956 57),(R (R Z7781 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z650,Z4328,Z650,Z650⟩,⟨(R u91 Z1430 91),(R Z5168 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2427,(R (R Z7021 u44 44) u108 108),Z2427,Z2427⟩,(R Z3234 u59 59)⟩,⟨⟨Z778,Z4616,Z778,Z778⟩,⟨Z1650,Z5452,Z1650,Z1650⟩,⟨Z2636,(R (R (R (R Z7155 u7 7) u44 44) u71 71) u108 108),Z2636,Z2636⟩,Z3373⟩⟩,⟨⟨⟨Z187,Z3787,Z187,Z187⟩,⟨(R u82 Z1027 82),(R (R Z4849 u8 8) u36 36),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 Z1995 101),(R (R Z5785 u36 36) u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2830 u56 56),Z7476,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z506,Z4080,Z506,Z506⟩,⟨Z1242,Z5083,Z1242,Z1242⟩,⟨(R u101 Z2317 101),(R (R Z6892 u7 7) u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R (R Z3076 u44 44) u59 59),(R (R Z7826 u44 44) u108 108),(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩,⟨⟨(R u30 Z677 30),Z4412,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u30 Z1509 30),(R Z5188 u56 56),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R Z2458 u44 44),(R (R (R (R Z7046 u7 7) u44 44) u71 71) u108 108),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3264⟩,⟨⟨Z810,(R Z4696 u56 56),Z810,Z810⟩,⟨Z1712,(R Z5503 u56 56),Z1712,Z1712⟩,⟨Z2676,(R (R Z7172 u7 7) u71 71),Z2676,Z2676⟩,Z3483⟩⟩⟩,⟨⟨⟨⟨Z35,Z3593,Z35,Z35⟩,⟨(R (R (R Z852 u18 18) u21 21) u25 25),(R (R Z4758 u8 8) u36 36),(R (R (R Z852 u18 18) u21 21) u25 25),(R (R (R Z852 u18 18) u21 21) u25 25)⟩,⟨Z1812,Z5644,Z1812,Z1812⟩,⟨Z2698,Z7262,Z2698,Z2698⟩⟩,⟨⟨(R Z297 u69 69),Z3859,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1111,(R (R Z4885 u8 8) u56 56),Z1111,Z1111⟩,⟨Z2134,Z6730,Z2134,Z2134⟩,⟨Z2894,(R (R Z7672 u44 44) u108 108),Z2894,Z2894⟩⟩,⟨⟨Z565,(R Z4176 u56 56),Z565,Z565⟩,⟨(R u27 Z1372 27),(R Z5123 u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2362,Z6926,Z2362,Z2362⟩,(R u121 Z3143 121)⟩,⟨⟨Z706,(R Z4500 u56 56),Z706,Z706⟩,⟨(R u27 Z1566 27),Z5341,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2570,(R (R Z7080 u7 7) u71 71),Z2570,Z2570⟩,Z3300⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3645,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z936,(R Z4782 u8 8),Z936,Z936⟩,⟨(R u37 Z1880 37),(R Z5715 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2753,(R (R Z7336 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z441 65),Z3891,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1176 85),Z4919,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2169 u108 108),Z6758,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 Z2940 121),Z7758,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z612,Z4248,Z612,Z612⟩,⟨(R u27 Z1402 27),(R Z5150 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2389,Z6997,Z2389,Z2389⟩,Z3196⟩,⟨⟨Z754,(R Z4564 u36 36),Z754,Z754⟩,⟨(R u30 Z1608 30),(R Z5408 u56 56),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2597,(R (R Z7135 u7 7) u71 71),Z2597,Z2597⟩,Z3316⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3749,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1008,(R Z4827 u8 8),Z1008,Z1008⟩,⟨(R u101 Z1937 101),(R Z5771 u36 36),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2797,(R (R Z7427 u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨Z488,(R Z4024 u8 8),Z488,Z488⟩,⟨Z1229,Z5066,Z1229,Z1229⟩,⟨(R u37 Z2284 37),(R (R Z6849 u44 44) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2976 121),Z7788,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z660,Z4344,Z660,Z660⟩,⟨(R u85 Z1487 85),Z5175,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2432,Z7025,Z2432,Z2432⟩,Z3240⟩,⟨⟨Z789,Z4644,Z789,Z789⟩,⟨(R Z1654 u94 94),Z5463,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2644 u123 123),(R (R Z7159 u7 7) u71 71),(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3380⟩⟩,⟨⟨⟨Z191,Z3805,Z191,Z191⟩,⟨(R u82 Z1031 82),(R Z4857 u8 8),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56),(R Z5847 u56 56),(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56),(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56)⟩,⟨Z2840,Z7643,Z2840,Z2840⟩⟩,⟨⟨Z510,Z4100,Z510,Z510⟩,⟨Z1246,Z5089,Z1246,Z1246⟩,⟨Z2329,(R (R Z6897 u7 7) u71 71),Z2329,Z2329⟩,⟨Z3096,(R (R Z7831 u44 44) u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u30 Z681 30),(R Z4432 u36 36),(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u30 Z1513 30),Z5192,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2477,(R (R Z7050 u7 7) u71 71),Z2477,Z2477⟩,Z3270⟩,⟨⟨Z814,(R Z4716 u56 56),Z814,Z814⟩,⟨(R (R Z1735 u36 36) u38 38),Z5508,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2681,Z7182,Z2681,Z2681⟩,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3546,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z819,(R Z4733 u8 8),Z819,Z819⟩,⟨Z1760,Z5593,Z1760,Z1760⟩,⟨Z2686,(R (R Z7231 u44 44) u108 108),Z2686,Z2686⟩⟩,⟨⟨Z247,Z3817,Z247,Z247⟩,⟨Z1040,(R (R Z4863 u8 8) u36 36),Z1040,Z1040⟩,⟨(R u57 Z2067 57),Z5852,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2852,Z7649,Z2852,Z2852⟩⟩,⟨⟨(R u27 Z531 27),Z4136,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1252,Z5094,Z1252,Z1252⟩,⟨Z2341,Z6902,Z2341,Z2341⟩,⟨(R (R Z3103 u108 108) u123 123),Z7846,(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨Z686,(R Z4456 u56 56),Z686,Z686⟩,⟨(R u30 Z1518 30),Z5242,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z7062 u7 7) u71 71),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3280⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z924 82),(R Z4763 u8 8),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1847,(R Z5665 u36 36),Z1847,Z1847⟩,⟨(R u37 Z2714 37),(R (R Z7276 u44 44) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z396,Z3864,Z396,Z396⟩,⟨(R u85 (R u82 Z1127 82) 85),(R (R Z4894 u8 8) u56 56),(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨Z2150,(R (R (R (R Z6741 u7 7) u44 44) u71 71) u108 108),Z2150,Z2150⟩,⟨(R Z2906 u104 104),Z7737,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z588 u44 44),Z4200,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1381 91),Z5132,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2371,Z6934,Z2371,Z2371⟩,Z3158⟩,⟨⟨(R Z718 u94 94),Z4520,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u91 Z1584 91),Z5366,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2579,(R (R Z7112 u7 7) u71 71),Z2579,Z2579⟩,Z3305⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3691,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z967 91),(R (R Z4795 u8 8) u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1890 101),Z5737,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7360,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z459,(R Z3988 u8 8),Z459,Z459⟩,⟨(R u85 Z1189 85),Z4989,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2207,(R (R Z6786 u44 44) u108 108),Z2207,Z2207⟩,⟨(R u57 Z2948 57),Z7765,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z617 u108 108),Z4292,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1423 91),(R Z5155 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2414,Z7006,Z2414,Z2414⟩,(R Z3208 u94 94)⟩,⟨⟨(R Z771 u71 71),(R Z4584 u36 36),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u30 Z1622 30),Z5431,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R Z2618 u59 59),(R (R Z7141 u7 7) u71 71),(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3339⟩⟩,⟨⟨⟨Z175,Z3764,Z175,Z175⟩,⟨(R Z1015 u18 18),(R (R Z4839 u8 8) u36 36),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R Z1957 u104 104),(R Z5776 u36 36),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2803,Z7457,Z2803,Z2803⟩⟩,⟨⟨Z496,(R (R Z4036 u8 8) u56 56),Z496,Z496⟩,⟨Z1235,Z5072,Z1235,Z1235⟩,⟨(R u37 Z2296 37),(R (R Z6866 u44 44) u108 108),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2981 121),(R (R Z7818 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4372,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u30 Z1502 30),Z5180,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2438,Z7032,Z2438,Z2438⟩,Z3252⟩,⟨⟨(R Z801 u8 8),Z4664,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1659,Z5481,Z1659,Z1659⟩,⟨Z2651,(R (R Z7164 u7 7) u71 71),Z2651,Z2651⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z823,(R Z4751 u8 8),Z823,Z823⟩,⟨Z1765,Z5601,Z1765,Z1765⟩,⟨Z2690,Z7251,Z2690,Z2690⟩⟩,⟨⟨(R Z272 u38 38),Z3833,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R (R Z4867 u8 8) u36 36),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u121 Z2102 121),(R Z5863 u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2856,Z7656,Z2856,Z2856⟩⟩,⟨⟨(R u91 Z548 91),Z4144,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u82 Z1347 82),Z5101,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R Z2350 u38 38),Z6914,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u30 Z690 30),Z4472,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u30 Z1523 30),(R Z5254 u56 56),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u121 Z2519 121),(R (R Z7066 u7 7) u71 71),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3292⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3632,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z928 82),(R Z4767 u8 8),(R u82 Z928 82),(R u82 Z928 82)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5694 u56 56),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u101 Z2734 101),Z7283,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z3875,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨(R u82 Z1134 82),(R Z4901 u8 8),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z2162,(R (R Z6745 u7 7) u71 71),Z2162,Z2162⟩,⟨(R Z2911 u104 104),(R (R Z7749 u44 44) u108 108),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z592,(R Z4216 u36 36),Z592,Z592⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5136,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2378,Z6943,Z2378,Z2378⟩,(R u30 Z3174 30)⟩,⟨⟨(R Z723 u94 94),Z4536,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u91 Z1591 91),(R Z5377 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u82 Z2583 82),(R (R Z7116 u7 7) u71 71),(R u82 Z2583 82),(R u82 Z2583 82)⟩,Z3309⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3713,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z980 91),(R (R Z4803 u8 8) u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1895 101),Z5750,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2790,(R (R Z7380 u44 44) u108 108),Z2790,Z2790⟩⟩,⟨⟨Z473,(R Z4004 u8 8),Z473,Z473⟩,⟨Z1203,Z5000,Z1203,Z1203⟩,⟨(R (R Z2217 u108 108) u123 123),Z6823,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R u57 Z2952 57),(R (R Z7778 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z642,Z4308,Z642,Z642⟩,⟨(R u91 Z1427 91),Z5162,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2418,(R (R Z7018 u44 44) u108 108),Z2418,Z2418⟩,Z3219⟩,⟨⟨(R Z775 u71 71),Z4604,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1641,Z5441,Z1641,Z1641⟩,⟨Z2630,(R (R (R (R Z7152 u7 7) u44 44) u71 71) u108 108),Z2630,Z2630⟩,Z3353⟩⟩,⟨⟨⟨Z184,Z3783,Z184,Z184⟩,⟨Z1021,(R Z4846 u8 8),Z1021,Z1021⟩,⟨(R u40 (R u37 Z1961 37) 40),(R Z5782 u36 36),(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,⟨Z2824,(R (R Z7471 u44 44) u108 108),Z2824,Z2824⟩⟩,⟨⟨Z500,Z4052,Z500,Z500⟩,⟨Z1239,(R Z5078 u36 36),Z1239,Z1239⟩,⟨(R u101 Z2311 101),(R (R Z6886 u7 7) u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R (R Z3073 u44 44) u59 59),(R (R Z7822 u44 44) u108 108),(R (R Z3073 u44 44) u59 59),(R (R Z3073 u44 44) u59 59)⟩⟩,⟨⟨(R u30 Z674 30),Z4396,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u30 Z1506 30),Z5184,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u40 Z2449 40),(R (R Z7041 u7 7) u71 71),(R u40 Z2449 40),(R u40 Z2449 40)⟩,(R Z3260 u123 123)⟩,⟨⟨Z806,Z4684,Z806,Z806⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5492,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7169 u7 7) u71 71),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3579,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z827,(R Z4755 u8 8),Z827,Z827⟩,⟨Z1800,(R Z5634 u56 56),Z1800,Z1800⟩,⟨Z2694,Z7256,Z2694,Z2694⟩⟩,⟨⟨(R Z294 u69 69),Z3840,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1095,(R (R Z4879 u8 8) u56 56),Z1095,Z1095⟩,⟨Z2117,(R (R Z6724 u44 44) u108 108),Z2117,Z2117⟩,⟨Z2887,(R (R Z7669 u44 44) u108 108),Z2887,Z2887⟩⟩,⟨⟨(R u91 Z557 91),Z4160,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1363 27),(R Z5117 u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2355 u38 38),Z6922,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u121 Z3137 121)⟩,⟨⟨Z701,Z4488,Z701,Z701⟩,⟨(R u27 Z1559 27),(R Z5308 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2553,(R (R Z7076 u7 7) u71 71),Z2553,Z2553⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 (R Z932 u81 81) 82),(R Z4777 u8 8),(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5710 u36 36),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7301,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u1 Z411 1),Z3883,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1169 u7 7) u21 21),Z4909,(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨(R Z2166 u108 108),Z6749,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2932 121),(R (R Z7753 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z603,Z4232,Z603,Z603⟩,⟨(R u27 Z1399 27),Z5140,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2382,(R (R Z6994 u44 44) u108 108),Z2382,Z2382⟩,Z3187⟩,⟨⟨Z747,Z4552,Z747,Z747⟩,⟨(R u91 Z1598 91),(R Z5399 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u82 Z2587 82),(R (R Z7132 u7 7) u71 71),(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3313⟩⟩,⟨⟨⟨Z141,Z3722,Z141,Z141⟩,⟨Z995,(R (R Z4816 u8 8) u36 36),Z995,Z995⟩,⟨(R u101 Z1901 101),(R Z5760 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2794,Z7386,Z2794,Z2794⟩⟩,⟨⟨Z481,(R Z4020 u8 8),Z481,Z481⟩,⟨(R (R Z1224 u8 8) u56 56),Z5061,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2222 u123 123),Z6843,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u121 Z2973 121),Z7783,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z651,(R Z4332 u36 36),Z651,Z651⟩,⟨Z1447,Z5171,Z1447,Z1447⟩,⟨Z2429,Z7022,Z2429,Z2429⟩,Z3235⟩,⟨⟨Z783,Z4620,Z783,Z783⟩,⟨Z1651,Z5457,Z1651,Z1651⟩,⟨Z2639,(R (R (R (R Z7156 u7 7) u44 44) u71 71) u108 108),Z2639,Z2639⟩,Z3375⟩⟩,⟨⟨⟨Z188,Z3789,Z188,Z188⟩,⟨(R u82 Z1028 82),(R Z4852 u8 8),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u101 Z1996 101),(R Z5787 u36 36),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2834,Z7477,Z2834,Z2834⟩⟩,⟨⟨Z507,(R Z4084 u36 36),Z507,Z507⟩,⟨Z1243,(R Z5084 u56 56),Z1243,Z1243⟩,⟨(R u101 Z2320 101),(R (R (R (R Z6894 u7 7) u44 44) u71 71) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R (R Z3077 u44 44) u59 59),(R (R Z7828 u44 44) u108 108),(R (R Z3077 u44 44) u59 59),(R (R Z3077 u44 44) u59 59)⟩⟩,⟨⟨Z678,Z4416,Z678,Z678⟩,⟨(R u30 Z1510 30),(R Z5189 u56 56),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2464,(R (R Z7047 u7 7) u71 71),Z2464,Z2464⟩,Z3265⟩,⟨⟨Z811,Z4700,Z811,Z811⟩,⟨Z1732,(R Z5504 u56 56),Z1732,Z1732⟩,⟨Z2677,Z7176,Z2677,Z2677⟩,Z3486⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3598,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z920 82),(R Z4759 u8 8),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1813,(R Z5648 u56 56),Z1813,Z1813⟩,⟨Z2699,Z7264,Z2699,Z2699⟩⟩,⟨⟨(R Z298 u69 69),Z3860,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u30 Z1115 30),(R Z4886 u8 8),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2135,(R (R Z6731 u7 7) u71 71),Z2135,Z2135⟩,⟨Z2896,Z7673,Z2896,Z2896⟩⟩,⟨⟨Z567,Z4180,Z567,Z567⟩,⟨(R u27 Z1374 27),Z5124,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2365,Z6927,Z2365,Z2365⟩,(R u121 Z3144 121)⟩,⟨⟨Z708,Z4504,Z708,Z708⟩,⟨(R u27 Z1570 27),Z5347,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u82 Z2571 82),(R (R Z7081 u7 7) u71 71),(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3301⟩⟩,⟨⟨⟨Z88,Z3661,Z88,Z88⟩,⟨(R u27 Z941 27),(R Z4783 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1881 37),(R Z5716 u36 36),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2762,(R (R Z7355 u44 44) u108 108),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z443 65),Z3922,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1178 85),(R Z4962 u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2170,Z6769,Z2170,Z2170⟩,⟨(R u121 Z2942 121),Z7759,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z613 u108 108),Z4252,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1403 27),(R Z5151 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2390,Z6999,Z2390,Z2390⟩,Z3198⟩,⟨⟨Z757,(R Z4568 u36 36),Z757,Z757⟩,⟨(R u30 Z1617 30),(R Z5412 u56 56),(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨Z2600,(R (R Z7136 u7 7) u71 71),Z2600,Z2600⟩,Z3319⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3756,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1011 u18 18),(R (R Z4828 u8 8) u36 36),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u101 Z1938 101),(R Z5772 u36 36),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2798,Z7428,Z2798,Z2798⟩⟩,⟨⟨Z489,(R Z4028 u8 8),Z489,Z489⟩,⟨Z1230,Z5067,Z1230,Z1230⟩,⟨(R u37 Z2285 37),Z6852,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2977 121),Z7789,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4356 u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1489,Z5176,Z1489,Z1489⟩,⟨Z2433,Z7026,Z2433,Z2433⟩,Z3245⟩,⟨⟨Z790,Z4648,Z790,Z790⟩,⟨(R Z1655 u94 94),(R Z5466 u36 36),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2645 u123 123),(R (R Z7160 u7 7) u71 71),(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3413⟩⟩,⟨⟨⟨Z192,Z3810,Z192,Z192⟩,⟨Z1032,(R Z4858 u8 8),Z1032,Z1032⟩,⟨(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),(R Z5848 u56 56),(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40)⟩,⟨Z2841,(R (R Z7645 u44 44) u108 108),Z2841,Z2841⟩⟩,⟨⟨Z511,(R Z4108 u56 56),Z511,Z511⟩,⟨Z1247,Z5090,Z1247,Z1247⟩,⟨Z2330,(R (R Z6898 u7 7) u71 71),Z2330,Z2330⟩,⟨(R (R Z3099 u108 108) u123 123),Z7833,(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨Z682,Z4436,Z682,Z682⟩,⟨(R u30 Z1514 30),Z5214,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7051 u7 7) u71 71),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3271⟩,⟨⟨Z815,(R Z4720 u56 56),Z815,Z815⟩,⟨(R Z1737 u38 38),Z5516,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2682,(R (R Z7195 u44 44) u108 108),Z2682,Z2682⟩,Z3512⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30791 ok30791)

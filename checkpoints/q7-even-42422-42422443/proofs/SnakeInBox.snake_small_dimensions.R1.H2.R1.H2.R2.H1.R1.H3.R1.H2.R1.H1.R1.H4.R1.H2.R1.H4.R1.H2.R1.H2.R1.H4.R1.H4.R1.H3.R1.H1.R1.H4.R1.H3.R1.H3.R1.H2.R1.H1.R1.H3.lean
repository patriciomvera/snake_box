import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s36157 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 57349) (lf 57349)) (node (lf 1351843) (lf 8855446045267516456984) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 1112477078823108628) (lf 565315) (lf 565315)) (node (lf 68726792478765) (lf 720660607338283034) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5435940877) (lf 3187075) (lf 5435940877) (lf 5435940877)) (node (lf 59926403915789) (lf 8412526032412612132894) (lf 59926403915789) (lf 59926403915789)) (node (lf 1827023) (lf 122052099571763) (lf 1827023) (lf 1827023)) (node (lf 1728691) (lf 8191147092427720228900) (lf 1728691) (lf 1728691))) (node (node (lf 10268893333) (lf 954870334661230632) (lf 10268893333) (lf 10268893333)) (node (lf 434227) (lf 9372062976718496792620) (lf 434227) (lf 434227)) (node (lf 14832853203) (lf 8707655913298387664908) (lf 14832853203) (lf 14832853203)) (node (lf 1153060609606910172) (lf 1153043558988234832) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1302559) (lf 1035935129564659776) (lf 1302559) (lf 1302559)) (node (lf 1126004372998078618) (lf 9150666047623862812768) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345490653) (lf 8707655914397899292686) (lf 141302345490653) (lf 141302345490653)) (lf 3326211))) (node (node (node (lf 4630618117) (lf 3539285) (lf 4630618117) (lf 4630618117)) (node (lf 99517145063587) (lf 9150341751067296202780) (lf 99517145063587) (lf 99517145063587)) (node (lf 7896134315035445444742) (lf 1112485875721568288) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104127590573) (lf 84667764604954) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161191059) (lf 878304192119652376) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 9371981904228622581790) (lf 11879702695) (lf 11879702695)) (node (lf 64327135043605) (lf 639588117464072204) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114357) (lf 9445723847825856102436) (lf 16712114357) (lf 16712114357))) (node (node (lf 85232590957989897477251082) (lf 1008913530458210348) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1098979476296319124) (lf 8412724202890844700724) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 105181121517887267174711324) (lf 1152998479011381260) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 70927023841401)) (node (node (lf 122608365609119) (lf 1026937276360065108) (lf 122608365609119) (lf 122608365609119)) (node (lf 8389140509) (lf 639588120886624268) (lf 8389140509) (lf 8389140509)) (node (lf 6778806341) (lf 1152999578523009038) (lf 6778806341) (lf 6778806341)) (lf 3178773))) (node (node (node (lf 13490135175) (lf 3375457) (lf 13490135175) (lf 13490135175)) (node (lf 11342766243) (lf 7822284264148849655836) (lf 11342766243) (lf 11342766243)) (node (lf 99740291233317385855844362) (lf 1062947929356861476) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 139653413453998) (lf 8191093047033168429088) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 99516339658901) (lf 878300893853155356) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450033) (lf 9371954888128416448552) (lf 1450033) (lf 1450033)) (node (lf 14430036119) (lf 9445399575458545303564) (lf 14430036119) (lf 14430036119)) (node (lf 2039929) (lf 1153018270220681264) (lf 2039929) (lf 2039929))) (node (node (lf 51129505521691) (lf 1080971124630487086) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564823) (lf 9298185939426093072448) (lf 1564823) (lf 1564823)) (node (lf 69825498701911) (lf 8707529813608332689422) (lf 69825498701911) (lf 69825498701911)) (lf 70926621089889)) (node (node (lf 53328528793625) (lf 1117015865977405536) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341883) (lf 98415686582284) (lf 8523341883) (lf 8523341883)) (node (lf 6912794663) (lf 8117288049742616723476) (lf 6912794663) (lf 6912794663)) (lf 3457315))) (node (node (node (lf 13691617421) (lf 3342701) (lf 13691617421) (lf 13691617421)) (node (lf 11745468579) (lf 8855464061865049227292) (lf 11745468579) (lf 11745468579)) (node (lf 6241755149) (lf 1112518862144634928) (lf 6241755149) (lf 6241755149)) (node (lf 140753663525040) (lf 8117459193125526880288) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10268893319) (lf 878300893987373086) (lf 10268893319) (lf 10268893319)) (node (lf 106114751783085) (lf 8855301941074556616748) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711852185) (lf 8191075021639542636556) (lf 16711852185) (lf 16711852185)) (node (lf 8389615725) (lf 1062971565098647620) (lf 8389615725) (lf 8389615725))) (node (node (lf 6241361933) (lf 878307492936286266) (lf 6241361933) (lf 6241361933)) (node (lf 12953526453) (lf 9371981927318366765128) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 8117288046444081840142) (lf 1843297) (lf 1843297)) (lf 141304224686305)) (node (node (lf 123708011454623) (lf 1144050657881211000) (lf 123708011454623) (lf 123708011454623)) (node (lf 8657575969) (lf 792711603165724686) (lf 8657575969) (lf 8657575969)) (node (lf 7584129065) (lf 81369229721620) (lf 7584129065) (lf 7584129065)) (lf 3506487)))) (node (node (node (node (lf 286727) (lf 3162439) (lf 286727) (lf 286727)) (node (lf 1351717) (lf 9372026936926361485336) (lf 1351717) (lf 1351717)) (node (lf 1859779) (lf 81369229582356) (lf 1859779) (lf 1859779)) (node (lf 68726792429613) (lf 9445453626350655242266) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3288604685) (lf 3383707) (lf 3288604685) (lf 3288604685)) (node (lf 15906250925) (lf 8855301933377975222302) (lf 15906250925) (lf 15906250925)) (node (lf 6510223433) (lf 129754385449040) (lf 6510223433) (lf 6510223433)) (node (lf 8121131109) (lf 990882084149559332) (lf 8121131109) (lf 8121131109))) (node (node (lf 1253527) (lf 1035935127954047016) (lf 1253527) (lf 1253527)) (node (lf 1482931) (lf 8855446057362144362542) (lf 1482931) (lf 1482931)) (node (lf 16846151899) (lf 990868890010025996) (lf 16846151899) (lf 16846151899)) (lf 70927023824991)) (node (node (lf 17044242358287) (lf 1144021520621748288) (lf 17044242358287) (lf 17044242358287)) (node (lf 8389140539) (lf 9372081019704308629600) (lf 8389140539) (lf 8389140539)) (node (lf 141302345490593) (lf 990869989521653774) (lf 141302345490593) (lf 141302345490593)) (lf 3178765))) (node (node (node (lf 1105927) (lf 3490135) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 6862963500321660567580) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120453701) (lf 98417028759584) (lf 44535120453701) (lf 44535120453701)) (node (lf 1135039063399170220) (lf 8707755000186771390490) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 29138736029715) (lf 963877532842246168) (lf 29138736029715) (lf 29138736029715)) (node (lf 97318524477583) (lf 8486367057400671240232) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510330785941) (lf 8190993956846249820172) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443547861) (lf 96762392510512) (lf 16443547861) (lf 16443547861))) (node (node (lf 102814874558611) (lf 1116999921515298860) (lf 102814874558611) (lf 102814874558611)) (node (lf 466967) (lf 9298239976024551850036) (lf 466967) (lf 466967)) (node (lf 139103322218709) (lf 8707863078881247084556) (lf 139103322218709) (lf 139103322218709)) (lf 70927023808625)) (node (node (lf 122606218043535) (lf 1135023667417153620) (lf 122606218043535) (lf 122606218043535)) (node (lf 8388976669) (lf 1112473779751305228) (lf 8388976669) (lf 8388976669)) (node (lf 6778560549) (lf 8707863079980758712334) (lf 6778560549) (lf 6778560549)) (lf 3375385))) (node (node (node (lf 13423018118) (lf 3514795) (lf 13423018118) (lf 13423018118)) (node (lf 11745419399) (lf 8486403079600620503068) (lf 11745419399) (lf 11745419399)) (node (lf 1695939) (lf 891811144321777712) (lf 1695939) (lf 1695939)) (node (lf 7584194609) (lf 7305703374689027883040) (lf 7584194609) (lf 7584194609))) (node (node (lf 810733705035423890) (lf 954870333855924252) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3288719401) (lf 8855473075661373751336) (lf 3288719401) (lf 3288719401)) (node (lf 14430150809) (lf 693631312992616460) (lf 14430150809) (lf 14430150809)) (node (lf 17249018041) (lf 8707863098672456384560) (lf 17249018041) (lf 17249018041))) (node (node (lf 1946378253) (lf 878304193998700596) (lf 1946378253) (lf 1946378253)) (node (lf 2023575) (lf 9372062987713613070400) (lf 2023575) (lf 2023575)) (node (lf 105785658228184424664186958) (lf 6493947546356924235790) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 116061638510497148122693696)) (node (node (lf 2214830105) (lf 1080989267981631588) (lf 2214830105) (lf 2214830105)) (node (lf 12953575611) (lf 1112510063635562508) (lf 12953575611) (lf 12953575611)) (node (lf 7584145509) (lf 738671707312914452) (lf 7584145509) (lf 7584145509)) (lf 3440943))) (node (node (node (lf 2080497671) (lf 3391859) (lf 2080497671) (lf 2080497671)) (node (lf 12483674284) (lf 9150620974244193681436) (lf 12483674284) (lf 12483674284)) (node (lf 15906480269) (lf 129754385449028) (lf 15906480269) (lf 15906480269)) (node (lf 2023669) (lf 990879885126402080) (lf 2023669) (lf 2023669))) (node (node (lf 10671546503) (lf 954870333990141982) (lf 10671546503) (lf 10671546503)) (node (lf 132504104607919) (lf 8412616112101741101100) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711753881) (lf 738667309266403340) (lf 16711753881) (lf 16711753881)) (node (lf 8389566573) (lf 999907975236288582) (lf 8389566573) (lf 8389566573))) (node (node (lf 86322065875085) (lf 1008913531397734458) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526441) (lf 9372062992111659581512) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329681) (lf 6493992582353198022670) (lf 70925010329681) (lf 70925010329681)) (lf 141303956250817)) (node (node (lf 123708011454617) (lf 9297870665461944008728) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744817) (lf 98415820701710) (lf 141300197744817) (lf 141300197744817)) (node (lf 8121098313) (lf 891794095449096212) (lf 8121098313) (lf 8121098313)) (lf 3277117)))) (node (node (node (node (lf 1335431) (lf 3293515) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 9150296715071022415900) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 1112511163684077588) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 110016824881924623630434348) (lf 8117306067439661121562) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1225005489071439884) (lf 3539327) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 97318390243469) (lf 8412724190796216795166) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 140754065293392) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 891802891542118436) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416393365) (lf 1144021519011135528) (lf 12416393365) (lf 12416393365)) (node (lf 1482805) (lf 8855274923874838855732) (lf 1482805) (lf 1482805)) (node (lf 1810525) (lf 891789697402585100) (lf 1810525) (lf 1810525)) (lf 14093889002893308837950)) (node (node (lf 88521357615255) (lf 1026930679290298440) (lf 88521357615255) (lf 88521357615255)) (node (lf 3959791645) (lf 9298240002412830916708) (lf 3959791645) (lf 3959791645)) (node (lf 17248821409) (lf 891790796914212878) (lf 17248821409) (lf 17248821409)) (lf 3293453))) (node (node (node (lf 1368199) (lf 3244381) (lf 1368199) (lf 1368199)) (node (lf 1026915284316102818) (lf 9297933718055750565916) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1646791) (lf 1112511164489383968) (lf 1646791) (lf 1646791)) (node (lf 17114734767) (lf 1153006175592775706) (lf 17114734767) (lf 17114734767))) (node (node (lf 46732801187861) (lf 1080971123154092056) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702671) (lf 8855337967672552390696) (lf 11879702671) (lf 11879702671)) (node (lf 1098999269653364884) (lf 5903624713299868942348) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 991351) (lf 1153018270220582960) (lf 991351) (lf 991351))) (node (node (lf 981871590655615122) (lf 878304193596047406) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564857) (lf 9298167921729048674362) (lf 1564857) (lf 1564857)) (node (lf 139103053652125) (lf 5903624714399380570126) (lf 139103053652125) (lf 139103053652125)) (lf 70927023743041)) (node (node (lf 8191210140627843104918) (lf 1035945575126450262) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11658900736126092673052) (lf 792710503654096908) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 134706081079461) (lf 693635711039127572) (lf 134706081079461) (lf 134706081079461)) (lf 3522841))) (node (node (node (lf 106507) (lf 3309929) (lf 106507) (lf 106507)) (node (lf 3288670247) (lf 8412670146501176623132) (lf 3288670247) (lf 3288670247)) (node (lf 5436448837) (lf 135801497845808) (lf 5436448837) (lf 5436448837)) (node (lf 8657969233) (lf 8707655924293503942688) (lf 8657969233) (lf 8657969233))) (node (node (lf 954862087519273109) (lf 1035935127148740636) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3288703017) (lf 6862999537914772619308) (lf 3288703017) (lf 3288703017)) (node (lf 16711868617) (lf 8707556834106585333772) (lf 16711868617) (lf 16711868617)) (node (lf 8523833403) (lf 1062958370958917700) (lf 8523833403) (lf 8523833403))) (node (node (lf 2214830101) (lf 963877534721294388) (lf 2214830101) (lf 2214830101)) (node (lf 3825639465) (lf 9371909869724328706120) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862815) (lf 8117261024846317568014) (lf 140202833862815) (lf 140202833862815)) (lf 141304359002305)) (node (node (lf 6509830169) (lf 1080990367493259366) (lf 6509830169) (lf 6509830169)) (node (lf 12819325103) (lf 1153019920293822476) (lf 12819325103) (lf 12819325103)) (node (lf 8121098343) (lf 8707601874500905631764) (lf 8121098343) (lf 8121098343)) (lf 3309873))) (node (node (node (lf 81605370723245044522893318) (lf 3539315) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3288703013) (lf 9298275991627431346204) (lf 3288703013) (lf 3288703013)) (node (lf 6376005711) (lf 135802974240838) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 8191345248612301635616) (lf 2007219) (lf 2007219))) (node (node (lf 1253401) (lf 1135014319085289502) (lf 1253401) (lf 1253401)) (node (lf 132504104607913) (lf 8412724198492798189612) (lf 132504104607913) (lf 132504104607913)) (node (lf 1117010369560772760) (lf 8191093036038052151308) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 139105067180253) (lf 8707854103567829532742) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506840682645) (lf 1116999922454822970) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711622825) (lf 9298185950421209350228) (lf 16711622825) (lf 16711622825)) (node (lf 53332555735073) (lf 8117306060842591354894) (lf 53332555735073) (lf 53332555735073)) (lf 9482770506747171700928)) (node (node (lf 1008911880453079196) (lf 7084360455804573614104) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197695649) (lf 78073312182286) (lf 141300197695649) (lf 141300197695649)) (node (lf 13282160192310947151912) (lf 1062930883168305172) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3375425)))) (node (node (node (node (lf 1597603) (lf 3260753) (lf 1597603) (lf 1597603)) (node (lf 88255274414891845003001860) (lf 8264898035527627112476) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687899719) (lf 806241100657721370) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507057823949) (lf 792718202181648410) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1812111379) (lf 878294296514854936) (lf 1812111379) (lf 1812111379)) (node (lf 1062946280693858444) (lf 8855464062964560855070) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 51132995625029) (lf 5682236762817187397644) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852433461) (lf 1062939679261327396) (lf 7852433461) (lf 7852433461))) (node (node (lf 1319065) (lf 878307491996762156) (lf 1319065) (lf 1319065)) (node (lf 93091568007182266614972436) (lf 9371846808334429126708) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 68725718556701) (lf 9445624755439914237964) (lf 68725718556701) (lf 68725718556701)) (lf 17114816735)) (node (node (lf 88521357582479) (lf 1135017070347386952) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362510365) (lf 135801497608240) (lf 4362510365) (lf 4362510365)) (node (lf 15369789603) (lf 9445624756539425865742) (lf 15369789603) (lf 15369789603)) (lf 3260687))) (node (node (node (lf 13355835527) (lf 3162463) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 6862999529118679597084) (lf 1368103) (lf 1368103)) (node (lf 745551) (lf 90165322604580) (lf 745551) (lf 745551)) (node (lf 139654084739246) (lf 738678304382681120) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 83418980840616371454885892) (lf 878288799225069596) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564847) (lf 8412670153098246389800) (lf 1564847) (lf 1564847)) (node (lf 12618104422856248672278) (lf 666609716033650700) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2040055) (lf 9445624775231123537968) (lf 2040055) (lf 2040055))) (node (node (lf 1286173) (lf 963877534318641198) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 9150593972437638709312) (lf 1564851) (lf 1564851)) (node (lf 9298167940976811278492) (lf 7305577264003856629774) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70926889590849)) (node (node (lf 1318945) (lf 1144031966183538774) (lf 1318945) (lf 1318945)) (node (lf 4362592287) (lf 98415686483980) (lf 4362592287) (lf 4362592287)) (node (lf 1099008066820260004) (lf 6493974571253223391252) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3277083))) (node (node (node (lf 3020136461) (lf 3195245) (lf 3020136461) (lf 3020136461)) (node (lf 11879653541) (lf 8412724189696705167388) (lf 11879653541) (lf 11879653541)) (node (lf 6241755205) (lf 1112510066051481648) (lf 6241755205) (lf 6241755205)) (node (lf 17248952557) (lf 990879885126303776) (lf 17248952557) (lf 17248952557))) (node (node (lf 5838659603) (lf 1144021518205829148) (lf 5838659603) (lf 5838659603)) (node (lf 7583703081) (lf 9150395803058917769260) (lf 7583703081) (lf 7583703081)) (node (lf 16711950549) (lf 720652910756888588) (lf 16711950549) (lf 16711950549)) (node (lf 17114816699) (lf 129749620490308) (lf 17114816699) (lf 17114816699))) (node (node (lf 6241394717) (lf 1080971125033140276) (lf 6241394717) (lf 6241394717)) (node (lf 8120705081) (lf 8855464086054305038408) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918371161194654) (lf 6493974567954688507918) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304358904001)) (node (node (lf 106113677910173) (lf 1117024662070427760) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325151) (lf 806232303759261710) (lf 17114325151) (lf 17114325151)) (node (lf 8121016361) (lf 8117360107336654782484) (lf 8121016361) (lf 8121016361)) (lf 3522869))) (node (node (node (lf 113261375897743) (lf 3424633) (lf 113261375897743) (lf 113261375897743)) (node (lf 7315267629) (lf 9150341752166807830558) (lf 7315267629) (lf 7315267629)) (node (lf 6375989263) (lf 1062958375723958342) (lf 6375989263) (lf 6375989263)) (node (lf 2056419) (lf 9445795903220870905888) (lf 2056419) (lf 2056419))) (node (node (lf 10330428900450345598996) (lf 878300894658461736) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1080969475564880044) (lf 9150611975841031946284) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6376104027) (lf 7305703363693911605260) (lf 6376104027) (lf 6376104027)) (node (lf 139104664527069) (lf 999920069864292432) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 990879889489084564) (lf 954870336271843392) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8254873627) (lf 8855464099248444571744) (lf 8254873627) (lf 8254873627)) (node (lf 12987084341976450695200) (lf 7305703364793423233038) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 9482761497348356702400)) (node (node (lf 2617548835) (lf 8855337958876459368472) (lf 2617548835) (lf 2617548835)) (node (lf 1153027620231119008) (lf 1062947927880466446) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1630370142566047842) (lf 8707863083279293595668) (lf 1630370142566047842) (lf 1630370142566047842)) (lf 3522881))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 8855464059666025971736) (lf 15235063971) (lf 15235063971)) (node (lf 581699) (lf 792714901700608020) (lf 581699) (lf 581699)) (node (lf 68727060930661) (lf 720660608143589402) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3288604687) (lf 3219847) (lf 3288604687) (lf 3288604687)) (node (lf 7315234829) (lf 8855247890182446678046) (lf 7315234829) (lf 7315234829)) (node (lf 14966972559) (lf 122057803939920) (lf 14966972559) (lf 14966972559)) (node (lf 9224480056518695862450) (lf 8707655926492527198244) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893333) (lf 963877533915988008) (lf 10268893333) (lf 10268893333)) (node (lf 483379) (lf 9372080991117006307372) (lf 483379) (lf 483379)) (node (lf 16846135515) (lf 9445525676248111906828) (lf 16846135515) (lf 16846135515)) (node (lf 1139548161054703836) (lf 1153051255569743952) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 18144022454287) (lf 1080971125838446656) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362559541) (lf 9298240000213807661152) (lf 4362559541) (lf 4362559541)) (node (lf 123710025212065) (lf 9445525677347623534606) (lf 123710025212065) (lf 123710025212065)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 3359063) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499043) (lf 9297915703657241051164) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486430125394151096454) (lf 135800424005664) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1135039063399366860) (lf 1062934181703090202) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 10403111059) (lf 878307490654584856) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 9298239963929923944478) (lf 12819243183) (lf 12819243183)) (node (lf 12544308438262509879316) (lf 7305550241306580729868) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980549861) (lf 8707863092075386617892) (lf 16980549861) (lf 16980549861))) (node (node (lf 85232590957988797898440714) (lf 1026927928967725100) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9002839869819446395028) (lf 8855446060660679245876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 105181121531399715324264476) (lf 8191345237617185357836) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 70927023841393)) (node (node (lf 122606218076311) (lf 1035944475614822484) (lf 122606218076311) (lf 122606218076311)) (node (lf 3557138461) (lf 1112467182681440268) (lf 3557138461) (lf 3557138461)) (node (lf 7315693637) (lf 8191345238716696985614) (lf 7315693637) (lf 7315693637)) (lf 3227925))) (node (node (node (lf 13490266247) (lf 3408225) (lf 13490266247) (lf 13490266247)) (node (lf 11745435815) (lf 8855301932278463594524) (lf 11745435815) (lf 11745435815)) (node (lf 1695949) (lf 98418102403120) (lf 1695949) (lf 1695949)) (node (lf 1974385) (lf 8707601881097975398432) (lf 1974385) (lf 1974385))) (node (node (lf 117108525703317) (lf 878304192388087836) (lf 117108525703317) (lf 117108525703317)) (node (lf 26941189365801) (lf 8486529186987256873000) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076798001593970114710) (lf 5903651734897633214476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515448) (lf 8191345257408394657840) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 15944730714125) (lf 1116999921649516590) (lf 15944730714125) (lf 15944730714125)) (node (lf 2023615) (lf 9150666030031676768320) (lf 2023615) (lf 2023615)) (node (lf 53332690001951) (lf 9445399576558056931342) (lf 53332690001951) (lf 53332690001951)) (lf 70926621089857)) (node (node (lf 4362346527) (lf 1135030264486920288) (lf 4362346527) (lf 4362346527)) (node (lf 4228243487) (lf 76973800554508) (lf 4228243487) (lf 4228243487)) (node (lf 15504007367) (lf 8191075026037589147668) (lf 15504007367) (lf 15504007367)) (lf 3227941))) (node (node (node (lf 112161730035853) (lf 3285391) (lf 112161730035853) (lf 112161730035853)) (node (lf 12550791341) (lf 9150611967044938924060) (lf 12550791341) (lf 12550791341)) (node (lf 7315496973) (lf 12013142084) (lf 7315496973) (lf 7315496973)) (node (lf 958547) (lf 8191246169420499304480) (lf 958547) (lf 958547))) (node (node (lf 14429659287) (lf 878304192522305566) (lf 14429659287) (lf 14429659287)) (node (lf 132503030849709) (lf 9150449846254446313516) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711950537) (lf 8707583855704349605900) (lf 16711950537) (lf 16711950537)) (node (lf 70926889492573) (lf 1153043558988234820) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88521223397525) (lf 900827140340645946) (lf 88521223397525) (lf 88521223397525)) (node (lf 12416622761) (lf 9150666034429723279432) (lf 12416622761) (lf 12416622761)) (node (lf 53332690051153) (lf 8191075022739054264334) (lf 53332690051153) (lf 53332690051153)) (lf 141304224686273)) (node (node (lf 106113677893785) (lf 1144052856904466556) (lf 106113677893785) (lf 106113677893785)) (node (lf 70922862469153) (lf 806241099852414990) (lf 70922862469153) (lf 70922862469153)) (node (lf 8121000009) (lf 990873288056537108) (lf 8121000009) (lf 8121000009)) (lf 3522871)))) (node (node (node (node (lf 286739) (lf 3211591) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 9372080980121890029592) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042054213) (lf 98416223453204) (lf 55531042054213) (lf 55531042054213)) (node (lf 110016824881924623630630988) (lf 6493992588950267789338) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5436088333) (lf 3408255) (lf 5436088333) (lf 5436088333)) (node (lf 11611185293) (lf 9298023791147809767454) (lf 11611185293) (lf 11611185293)) (node (lf 7583965257) (lf 135805524607056) (lf 7583965257) (lf 7583965257)) (node (lf 8121131093) (lf 999889283538518052) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805780629) (lf 1080971124227833896) (lf 10805780629) (lf 10805780629)) (node (lf 1532083) (lf 9298239972726016966702) (lf 1532083) (lf 1532083)) (node (lf 14967070875) (lf 999876089398984716) (lf 14967070875) (lf 14967070875)) (lf 14093889002893577470046)) (node (node (lf 34636696870927) (lf 954873085252239432) (lf 34636696870927) (lf 34636696870927)) (node (lf 3959857197) (lf 8855473108646722584676) (lf 3959857197) (lf 3959857197)) (node (lf 17248821469) (lf 999877188910612494) (lf 17248821469) (lf 17248821469)) (lf 3195149))) (node (node (node (lf 4764852231) (lf 3539287) (lf 4764852231) (lf 4764852231)) (node (lf 125906229469349) (lf 7084324429206577840156) (lf 125906229469349) (lf 125906229469349)) (node (lf 4899528773) (lf 135800424103968) (lf 4899528773) (lf 4899528773)) (node (lf 1135037413527748780) (lf 990876586591518746) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 29139004497941) (lf 1008913529116033048) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 9150449844055423057960) (lf 11879702695) (lf 11879702695)) (node (lf 16443482325) (lf 8707502790911056789516) (lf 16443482325) (lf 16443482325)) (node (lf 16443547829) (lf 990888681219326000) (lf 16443547829) (lf 16443547829))) (node (node (lf 102815008776339) (lf 1135014320024813612) (lf 102815008776339) (lf 102815008776339)) (node (lf 516119) (lf 9371846811632964010042) (lf 516119) (lf 516119)) (node (lf 123709890928797) (lf 9445732841830971326476) (lf 123709890928797) (lf 123709890928797)) (lf 70927023808609)) (node (node (lf 122608365592719) (lf 1144030866671910996) (lf 122608365592719) (lf 122608365592719)) (node (lf 11658630516849915559964) (lf 806232303625043980) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 59930162274341) (lf 9445795893325266255886) (lf 59930162274341) (lf 59930162274341)) (lf 3408153))) (node (node (node (lf 13423149190) (lf 3539297) (lf 13423149190) (lf 13423149190)) (node (lf 15503581351) (lf 9150485866255372320796) (lf 15503581351) (lf 15503581351)) (node (lf 1794255) (lf 96762392371248) (lf 1794255) (lf 1794255)) (node (lf 70926084186193) (lf 792721500716531744) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 954848893111279762) (lf 963877533110681628) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4362477615) (lf 9150620980841263448104) (lf 4362477615) (lf 4362477615)) (node (lf 15101255881) (lf 693631313797922828) (lf 15101255881) (lf 15101255881)) (node (lf 1153058410315284664) (lf 9445732861622180626480) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129237069837) (lf 878307492533633076) (lf 51129237069837) (lf 51129237069837)) (node (lf 9076653869361316282518) (lf 8412670170690432434248) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105784551419033653416149022) (lf 693632412504244238) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304359002361)) (node (node (lf 4362346525) (lf 1117018065000661092) (lf 4362346525) (lf 4362346525)) (node (lf 12953575599) (lf 999897532962947084) (lf 12953575599) (lf 12953575599)) (node (lf 8121016421) (lf 738671708118220820) (lf 8121016421) (lf 8121016421)) (lf 3457327))) (node (node (node (lf 3154370575) (lf 3424627) (lf 3154370575) (lf 3154370575)) (node (lf 12483657890) (lf 9150666010240467468316) (lf 12483657890) (lf 12483657890)) (node (lf 129757137707148) (lf 135805524607044) (lf 129757137707148) (lf 129757137707148)) (node (lf 2056437) (lf 999887084515360800) (lf 2056437) (lf 2056437))) (node (node (lf 14429708439) (lf 1008913529518686238) (lf 14429708439) (lf 14429708439)) (node (lf 106114751766697) (lf 8855337969871575646252) (lf 106114751766697) (lf 106114751766697)) (node (lf 1117015867253227720) (lf 7305649320498383061004) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8389501021) (lf 1062958370958999622) (lf 8389501021) (lf 8389501021))) (node (node (lf 121506572230805) (lf 1026927929907249210) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953526425) (lf 9372081006510169096264) (lf 12953526425) (lf 12953526425)) (node (lf 53332689952801) (lf 738668408778031118) (lf 53332689952801) (lf 53332689952801)) (lf 141303956119745)) (node (node (lf 864779649745649816) (lf 6641602569237720039448) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197744801) (lf 891811142040076302) (lf 141300197744801) (lf 141300197744801)) (node (lf 8121098281) (lf 8707754996888236507156) (lf 8121098281) (lf 8121098281)) (lf 3309885)))) (node (node (node (node (lf 1597575) (lf 3178833) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 6420223628153316507676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115941660810297348) (lf 1062947928283119636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 110016824868412175078228012) (lf 8707601877799440515098) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1225023082331373580) (lf 3309953) (lf 1225023082331373580) (lf 1225023082331373580)) (node (lf 130304007577765) (lf 8855446048566051340318) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134419) (lf 1062970470351863900) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 8707755005684329529380) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253525) (lf 878297596391964716) (lf 1253525) (lf 1253525)) (node (lf 3825639461) (lf 7822284277342989189172) (lf 3825639461) (lf 3825639461)) (node (lf 68725987057755) (lf 8117459182130410602508) (lf 68725987057755) (lf 68725987057755)) (lf 17249067259)) (node (node (lf 88521357615247) (lf 1035937878545055816) (lf 88521357615247) (lf 88521357615247)) (node (lf 8389091373) (lf 9150666050922397696102) (lf 8389091373) (lf 8389091373)) (node (lf 1153045214564941984) (lf 8117459183229922230286) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326221))) (node (node (node (lf 1630343) (lf 3277149) (lf 1630343) (lf 1630343)) (node (lf 1026919682362613922) (lf 8412499009715336232988) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 647245) (lf 1112518861070893088) (lf 647245) (lf 647245)) (node (lf 16174932143) (lf 8191345245313766752282) (lf 16174932143) (lf 16174932143))) (node (node (lf 83417800140907063963435012) (lf 1116999920173121560) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11745419407) (lf 9150485872852442087464) (lf 11745419407) (lf 11745419407)) (node (lf 1761367) (lf 6051198665889813790732) (lf 1761367) (lf 1761367)) (node (lf 1040503) (lf 891809488611885104) (lf 1040503) (lf 1040503))) (node (node (lf 981886983952629915) (lf 878307492130979886) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515687) (lf 9371846814931498893376) (lf 1515687) (lf 1515687)) (node (lf 9298167940976811344076) (lf 6051198666989325418510) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70927023611969)) (node (node (lf 8191210140627843104910) (lf 1080981571400237142) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564735) (lf 806241099718197260) (lf 1564735) (lf 1564735)) (node (lf 134156258156770) (lf 693635711844433940) (lf 134156258156770) (lf 134156258156770)) (lf 3162395))) (node (node (node (lf 122891) (lf 3441003) (lf 122891) (lf 122891)) (node (lf 3288670245) (lf 9150539909450900865052) (lf 3288670245) (lf 3288670245)) (node (lf 6241787981) (lf 990888681219186736) (lf 6241787981) (lf 6241787981)) (node (lf 8657969201) (lf 9445525687243228184608) (lf 8657969201) (lf 8657969201))) (node (node (lf 1237015) (lf 1080971123422527516) (lf 1237015) (lf 1237015)) (node (lf 4362477613) (lf 7084360466799689891884) (lf 4362477613) (lf 4362477613)) (node (lf 14430052505) (lf 9445426597056309575692) (lf 14430052505) (lf 14430052505)) (node (lf 17114833147) (lf 1153030364848504900) (lf 17114833147) (lf 17114833147))) (node (node (lf 51129505521685) (lf 1008913530995081268) (lf 51129505521685) (lf 51129505521685)) (node (lf 3825639449) (lf 8855446071655795523656) (lf 3825639449) (lf 3825639449)) (node (lf 140202699579551) (lf 8707556835206096961550) (lf 140202699579551) (lf 140202699579551)) (lf 141304358969585)) (node (node (lf 53330676293657) (lf 1117019164512288870) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325087) (lf 1153057303689166860) (lf 12819325087) (lf 12819325087)) (node (lf 7584145481) (lf 792714902841458708) (lf 7584145481) (lf 7584145481)) (lf 3391797))) (node (node (node (lf 95668115988614) (lf 3252619) (lf 95668115988614) (lf 95668115988614)) (node (lf 26941055082509) (lf 8264898036627138740254) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465167) (lf 990900781685899334) (lf 5436465167) (lf 5436465167)) (node (lf 2056439) (lf 8707854082677108604960) (lf 2056439) (lf 2056439))) (node (node (lf 18143619768341) (lf 1144021518340046878) (lf 18143619768341) (lf 18143619768341)) (node (lf 864788446912544936) (lf 8855446056262632734764) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1117015867253129368) (lf 8707601870102859120652) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 141304224719085) (lf 9445723866517553774662) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506840682637) (lf 1135014320964337722) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711622809) (lf 9298276022413756923988) (lf 16711622809) (lf 16711622809)) (node (lf 70925010313249) (lf 8191093037137563779086) (lf 70925010313249) (lf 70925010313249)) (lf 9482770506747171569856)) (node (node (lf 1008911880453079192) (lf 9150395792063801491480) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197630113) (lf 135799216144398) (lf 141300197630113) (lf 141300197630113)) (node (lf 13282196226605524254760) (lf 1153002877057892372) (lf 13282196226605524254760) (lf 13282196226605524254760)) (lf 3408193)))) (node (node (node (node (lf 106663500726406) (lf 3293521) (lf 106663500726406) (lf 106663500726406)) (node (lf 88255274414894044026257412) (lf 8412471988117571960860) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98530627489893313900199942) (lf 84667764465690) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507057823917) (lf 8117360110635189665818) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5570207763) (lf 878296495538143256) (lf 5570207763) (lf 5570207763)) (node (lf 1433647) (lf 9150611968144450551838) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 5903597691702104670220) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980582645) (lf 1153011673150914596) (lf 16980582645) (lf 16980582645))) (node (node (lf 1515673) (lf 900827139401121836) (lf 1515673) (lf 1515673)) (node (lf 101716973625493) (lf 8265096207105371308084) (lf 101716973625493) (lf 101716973625493)) (node (lf 105181121531399715726983244) (lf 990868890010124300) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 17114587327)) (node (node (lf 122606352326807) (lf 1144024269602144328) (lf 122606352326807) (lf 122606352326807)) (node (lf 8389140533) (lf 16576544819) (lf 8389140533) (lf 8389140533)) (node (lf 15504007331) (lf 990869989521752078) (lf 15504007331) (lf 15504007331)) (lf 3326223))) (node (node (node (lf 13355901063) (lf 3211615) (lf 13355901063) (lf 13355901063)) (node (lf 3154452519) (lf 7084360458003596869660) (lf 3154452519) (lf 3154452519)) (node (lf 876623) (lf 98417297195044) (lf 876623) (lf 876623)) (node (lf 131956832059566) (lf 7305649331493499338784) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 83418980840616371656237060) (lf 878294296783290396) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1433743) (lf 9298113868637915480104) (lf 1433743) (lf 1433743)) (node (lf 12618104419007622332438) (lf 8117234002149041668108) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2089207) (lf 990888681219424304) (lf 2089207) (lf 2089207))) (node (node (lf 18143888236565) (lf 1008913530592428078) (lf 18143888236565) (lf 18143888236565)) (node (lf 1466535) (lf 9298167925027583557696) (lf 1466535) (lf 1466535)) (node (lf 9298154428528259072156) (lf 666610815545278478) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70926889525345)) (node (node (lf 2214846493) (lf 1026943873429831776) (lf 2214846493) (lf 2214846493)) (node (lf 8523358271) (lf 135799081828364) (lf 8523358271) (lf 8523358271)) (node (lf 134156258156708) (lf 720657308803399700) (lf 134156258156708) (lf 134156258156708)) (lf 3293467))) (node (node (node (lf 81000834017453136196747268) (lf 3244397) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416524453) (lf 8855446047466539712540) (lf 12416524453) (lf 12416524453)) (node (lf 7315497029) (lf 999895880608145456) (lf 7315497029) (lf 7315497029)) (node (lf 16175177905) (lf 999887084515262496) (lf 16175177905) (lf 16175177905))) (node (node (lf 5838725143) (lf 878294296917508126) (lf 5838725143) (lf 5838725143)) (node (lf 7583834161) (lf 9297969755648862617644) (lf 7583834161) (lf 7583834161)) (node (lf 15101239449) (lf 7305631306099873546252) (lf 15101239449) (lf 15101239449)) (node (lf 16846119099) (lf 140746078945348) (lf 16846119099) (lf 16846119099))) (node (node (lf 1946329101) (lf 1116999922052169780) (lf 1946329101) (lf 1946329101)) (node (lf 3825541145) (lf 9150611991234194735176) (lf 3825541145) (lf 3825541145)) (node (lf 9371954918371161129118) (lf 720654010268516366) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358772929)) (node (node (lf 123705863954589) (lf 1135039060579942512) (lf 123705863954589) (lf 123705863954589)) (node (lf 1581121) (lf 1112477078420455438) (lf 1581121) (lf 1581121)) (node (lf 6912811049) (lf 8191147083631627206676) (lf 6912811049) (lf 6912811049)) (lf 3359031))) (node (node (node (lf 927837191354310790) (lf 3449251) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 59926672416781) (lf 9371702681051725103134) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972615) (lf 1112518863621029958) (lf 14966972615) (lf 14966972615)) (node (lf 2056403) (lf 792723698934480932) (lf 2056403) (lf 2056403))) (node (node (lf 1261038683667218452) (lf 878304193193394216) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1080969475564880040) (lf 9298185928430976794668) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6241869851) (lf 792710505600253964) (lf 6241869851) (lf 6241869851)) (node (lf 9445872513900345131228) (lf 1062970465587003472) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 990879889489084556) (lf 963877535526600768) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11585104751532957909018) (lf 9150612004428334268512) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12987084341976450596896) (lf 792711605111881742) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3162371)) (node (node (lf 6644080675) (lf 9371846792941266337816) (lf 6644080675) (lf 6644080675)) (node (lf 1153027620231053472) (lf 1112518859862933518) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1941613) (lf 9445795896623801139220) (lf 1941613) (lf 1941613)) (lf 3547567))))) (node (node (node (node (node (lf 286725) (lf 3293509) (lf 286725) (lf 286725)) (node (lf 1368227) (lf 9371972893730832941080) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 806241100255068180) (lf 1630403) (lf 1630403)) (node (lf 62129722662957) (lf 8117288053041151606810) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 5436088335) (lf 3416479) (lf 5436088335) (lf 5436088335)) (node (lf 11879686309) (lf 9297996769550045495326) (lf 11879686309) (lf 11879686309)) (node (lf 1695887) (lf 135804584968272) (lf 1695887) (lf 1695887)) (node (lf 2007157) (lf 9445525689442251440164) (lf 2007157) (lf 2007157))) (node (node (lf 10805780631) (lf 1008913530189774888) (lf 10805780631) (lf 10805780631)) (node (lf 417827) (lf 8412526041208705155118) (lf 417827) (lf 417827)) (node (lf 14832853147) (lf 891789696731480076) (lf 14832853147) (lf 14832853147)) (node (lf 1153060609204256988) (lf 9445732885811436437596) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 52229017165851) (lf 1116999922857476160) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362559533) (lf 9372026976508780085344) (lf 4362559533) (lf 4362559533)) (node (lf 17248821471) (lf 891790796243107854) (lf 17248821471) (lf 17248821471)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3408215) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436579) (lf 9371702679952213475356) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489704943750) (lf 1112497970349654048) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135039063399366828) (lf 1153006175592677402) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 7748434236364146507923) (lf 900827138058944536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702671) (lf 8412490009113151242280) (lf 11879702671) (lf 11879702671)) (node (lf 12544308434414017740820) (lf 639588118269378572) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980549845) (lf 9445795905419894161444) (lf 16980549845) (lf 16980549845))) (node (node (lf 85232590957989897410068490) (lf 1035935128222482476) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1098977826827436180) (lf 8855464075059188760628) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 121510733455517) (lf 8707854071681992327180) (lf 121510733455517) (lf 121510733455517)) (lf 70927023841377)) (node (node (lf 122606218076303) (lf 1080980471888609364) (lf 122606218076303) (lf 122606218076303)) (node (lf 8389042221) (lf 806225706555179020) (lf 8389042221) (lf 8389042221)) (node (lf 7315693605) (lf 8707854072781503954958) (lf 7315693605) (lf 7315693605)) (lf 3277077))) (node (node (node (lf 13490266265) (lf 3440993) (lf 13490266265) (lf 13490266265)) (node (lf 15503532199) (lf 9298023790048298139676) (lf 15503532199) (lf 15503532199)) (node (lf 1679555) (lf 135801497747504) (lf 1679555) (lf 1679555)) (node (lf 8657969261) (lf 9445471644047699640352) (lf 8657969261) (lf 8657969261))) (node (node (lf 117110136316053) (lf 878307490923020316) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719405) (lf 8855464068462118993960) (lf 3288719405) (lf 3288719405)) (node (lf 14430150857) (lf 6051225687487578062860) (lf 14430150857) (lf 14430150857)) (node (lf 17249018101) (lf 8707854091473201627184) (lf 17249018101) (lf 17249018101))) (node (node (lf 1946378261) (lf 1135014320159031342) (lf 1946378261) (lf 1946378261)) (node (lf 1368215) (lf 9298239982621621616704) (lf 1368215) (lf 1368215)) (node (lf 69825498701855) (lf 5903651735997144842254) (lf 69825498701855) (lf 69825498701855)) (lf 70926620958785)) (node (node (lf 6509830175) (lf 1144037463741677664) (lf 6509830175) (lf 6509830175)) (node (lf 8523341871) (lf 135799081926668) (lf 8523341871) (lf 8523341871)) (node (lf 15503777959) (lf 8707583860102396117012) (lf 15503777959) (lf 15503777959)) (lf 3309861))) (node (node (node (lf 112161730035853) (lf 3482023) (lf 112161730035853) (lf 112161730035853)) (node (lf 12550774947) (lf 9298185919634883772444) (lf 12550774947) (lf 12550774947)) (node (lf 15906611405) (lf 16576544836) (lf 15906611405) (lf 15906611405)) (node (lf 958515) (lf 8707755003485306273824) (lf 958515) (lf 958515))) (node (node (lf 10671546515) (lf 878307491057238046) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783081) (lf 9298023798844391161900) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101141145) (lf 9445453618654073847820) (lf 15101141145) (lf 15101141145)) (node (lf 8658067565) (lf 1153051255569743940) (lf 8658067565) (lf 8658067565))) (node (node (lf 88521223397517) (lf 954870335869190202) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416622745) (lf 9298239987019668127816) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329693) (lf 8707583856803861233678) (lf 70925010329693) (lf 70925010329693)) (lf 141304224555201)) (node (node (lf 123705863938201) (lf 7084252369413516525592) (lf 123705863938201) (lf 123705863938201)) (node (lf 96718788228421268019740704) (lf 792711607729127438) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8120999977) (lf 1062930883168206868) (lf 8120999977) (lf 8120999977)) (lf 3391803)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 6198817663272125448220) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926681115943860034904130) (lf 990890334245060628) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 110016824881924623630630956) (lf 738675005847797786) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5436219405) (lf 3441023) (lf 5436219405) (lf 5436219405)) (node (lf 15906218149) (lf 8265042151815214858270) (lf 15906218149) (lf 15906218149)) (node (lf 7584096337) (lf 140746078945331) (lf 7584096337) (lf 7584096337)) (node (lf 8121131061) (lf 1062939679261229092) (lf 8121131061) (lf 8121131061))) (node (node (lf 101715631349909) (lf 1116999921246863400) (lf 101715631349909) (lf 101715631349909)) (node (lf 1466531) (lf 7084387492795500675124) (lf 1466531) (lf 1466531)) (node (lf 14698569883) (lf 1062926485121695756) (lf 14698569883) (lf 14698569883)) (lf 14093889002893577470014)) (node (node (lf 52228882915343) (lf 963880284506996808) (lf 52228882915343) (lf 52228882915343)) (node (lf 3959857181) (lf 9150621013826612281444) (lf 3959857181) (lf 3959857181)) (node (lf 15101304993) (lf 1062927584633323534) (lf 15101304993) (lf 15101304993)) (lf 3244301))) (node (node (node (lf 1171591) (lf 3178845) (lf 1171591) (lf 1171591)) (node (lf 125906229502117) (lf 7379472334386467536924) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416071) (lf 990879885126164512) (lf 5436416071) (lf 5436416071)) (node (lf 17114734823) (lf 999883785980477466) (lf 17114734823) (lf 17114734823))) (node (node (lf 46731190542357) (lf 1026927927625547800) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015240155279) (lf 8412616109902717845544) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832803989) (lf 9445372553860781031436) (lf 14832803989) (lf 14832803989)) (node (lf 16443416757) (lf 999895880608284720) (lf 16443416757) (lf 16443416757))) (node (node (lf 120409073901723) (lf 1144021519279570988) (lf 120409073901723) (lf 120409073901723)) (node (lf 93696104730989123072213014) (lf 8412670162993851039802) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218653) (lf 9445795892225754628108) (lf 139103322218653) (lf 139103322218653)) (lf 70927023808577)) (node (node (lf 7010483411371519295630) (lf 1008923977362178134) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11658900736126495326236) (lf 1112477078286237708) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 107598678076771388835266596) (lf 5903651739295679725588) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424537))) (node (node (node (lf 109962438312070) (lf 3539301) (lf 109962438312070) (lf 109962438312070)) (node (lf 8486285992611741450374) (lf 9298059818845317169180) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794243) (lf 98418102501424) (lf 1794243) (lf 1794243)) (node (lf 70926084186161) (lf 8117360113933724549152) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 954862087250813074) (lf 1008913529384468508) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7583703087) (lf 9150666016837537234984) (lf 7583703087) (lf 7583703087)) (node (lf 16711950551) (lf 8117261023746805940236) (lf 16711950551) (lf 16711950551)) (node (lf 2056315) (lf 9445795912016963928112) (lf 2056315) (lf 2056315))) (node (node (lf 6241361947) (lf 900827139937992756) (lf 6241361947) (lf 6241361947)) (node (lf 1515577) (lf 8855392028460266979400) (lf 1515577) (lf 1515577)) (node (lf 105785658228184424664121374) (lf 7305604285601620901902) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304359002353)) (node (node (lf 6509830173) (lf 1135032463510175844) (lf 6509830173) (lf 6509830173)) (node (lf 12953575583) (lf 1112511163147206668) (lf 12953575583) (lf 12953575583)) (node (lf 6913040457) (lf 8117306064141126238228) (lf 6913040457) (lf 6913040457)) (lf 3178801))) (node (node (node (lf 5301854223) (lf 3473779) (lf 5301854223) (lf 5301854223)) (node (lf 12483674274) (lf 9298239962830412316700) (lf 12483674274) (lf 12483674274)) (node (lf 1695823) (lf 108857020432435) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 1062937480238071840) (lf 2007267) (lf 2007267))) (node (node (lf 14429642887) (lf 1026927928028200990) (lf 14429642887) (lf 14429642887)) (node (lf 132503030833321) (lf 9371846803936382615596) (lf 132503030833321) (lf 132503030833321)) (node (lf 1008923978503880856) (lf 738667310071709708) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 141304224768237) (lf 1153030364848586822) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 121506572230797) (lf 1035935129162006586) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711688377) (lf 8412724220483030745172) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329633) (lf 7305649321597894688782) (lf 70925010329633) (lf 70925010329633)) (lf 141303419248833)) (node (node (lf 1008894837821505688) (lf 6862963498122637312024) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115288670369) (lf 78070694699022) (lf 106115288670369) (lf 106115288670369)) (node (lf 7583899689) (lf 990873288056635412) (lf 7583899689) (lf 7583899689)) (lf 3326269)))) (node (node (node (node (lf 1335443) (lf 3211601) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044227608610) (lf 7379454319987958022172) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 97926681115943859833552900) (lf 1112518860265586708) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 110016824881924623227781164) (lf 792718201376342042) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1204243) (lf 878287699444989976) (lf 1204243) (lf 1204243)) (node (lf 130304007577741) (lf 9150593953745941037086) (lf 130304007577741) (lf 130304007577741)) (node (lf 8043744303020015894674) (lf 1153051258992459884) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852564565) (lf 990882084149657636) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416393365) (lf 878300894926897196) (lf 12416393365) (lf 12416393365)) (node (lf 3825639445) (lf 8265042163909842763828) (lf 3825639445) (lf 3825639445)) (node (lf 68725987057749) (lf 8191246158425383026700) (lf 68725987057749) (lf 68725987057749)) (lf 17249067231)) (node (node (lf 105014166282395) (lf 1080973874818842696) (lf 105014166282395) (lf 105014166282395)) (node (lf 8389091357) (lf 9298276037806919712880) (lf 8389091357) (lf 8389091357)) (node (lf 6913040483) (lf 8191246159524894654478) (lf 6913040483) (lf 6913040483)) (lf 3162383))) (node (node (node (lf 10134610055) (lf 3293533) (lf 10134610055) (lf 10134610055)) (node (lf 1026919682631049378) (lf 9150368772665060474908) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 876621) (lf 792723697793630244) (lf 876621) (lf 876621)) (node (lf 17114652847) (lf 9445795899922336022554) (lf 17114652847) (lf 17114652847))) (node (node (lf 83418980732527781374738436) (lf 1135014318682636312) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1433767) (lf 9371846801737359360040) (lf 1433767) (lf 1433767)) (node (lf 52232641470535) (lf 6493920523659648335884) (lf 52232641470535) (lf 52232641470535)) (node (lf 974951) (lf 8117459201921619902512) (lf 974951) (lf 974951))) (node (node (lf 981886983818403986) (lf 900827139535339566) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515671) (lf 8412724209487914467392) (lf 1515671) (lf 1515671)) (node (lf 8265136760400524181660) (lf 6493920524759159963662) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70926889590897)) (node (node (lf 8191210140627843072142) (lf 1117010368419266646) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592315) (lf 792710508217499660) (lf 4362592315) (lf 4362592315)) (node (lf 129757741858980) (lf 8117261028144852451348) (lf 129757741858980) (lf 129757741858980)) (lf 3195163))) (node (node (node (lf 221195) (lf 3539307) (lf 221195) (lf 221195)) (node (lf 11342766245) (lf 9298113862040845713436) (lf 11342766245) (lf 11342766245)) (node (lf 7315529805) (lf 990890336124108848) (lf 7315529805) (lf 7315529805)) (node (lf 7583965233) (lf 891800691847757856) (lf 7583965233) (lf 7583965233))) (node (node (lf 2080579607) (lf 1116999920441557020) (lf 2080579607) (lf 2080579607)) (node (lf 7583703085) (lf 8412526040109193527340) (lf 7583703085) (lf 7583703085)) (node (lf 16711868569) (lf 6051252709085342334988) (lf 16711868569) (lf 16711868569)) (node (lf 16980599003) (lf 120952453726276) (lf 16980599003) (lf 16980599003))) (node (node (lf 2214830093) (lf 1026927929504596020) (lf 2214830093) (lf 2214830093)) (node (lf 8120639541) (lf 9371954905720602493000) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918371161194702) (lf 9445426598155821203470) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358969537)) (node (node (lf 6510092321) (lf 1135033563021803622) (lf 6510092321) (lf 6510092321)) (node (lf 17114325179) (lf 806225706689396750) (lf 17114325179) (lf 17114325179)) (node (lf 7584145449) (lf 7305703368091958116372) (lf 7584145449) (lf 7584145449)) (lf 3424565))) (node (node (node (lf 113260302033030) (lf 3375481) (lf 113260302033030) (lf 113260302033030)) (node (lf 59926672416805) (lf 8412471989217083588638) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989319) (lf 1112510067527876678) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 9445723845626832846880) (lf 2023651) (lf 2023651))) (node (node (lf 31338296188949) (lf 878296496611885096) (lf 31338296188949) (lf 31338296188949)) (node (lf 8855301943827497320616) (lf 8486529189186280128556) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1117015867118911640) (lf 9445471633052583362572) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 141304224719069) (lf 8707863110767084290118) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572181645) (lf 1144021520219095098) (lf 121506572181645) (lf 121506572181645)) (node (lf 1531963) (lf 9150593984532266614870) (lf 1531963) (lf 1531963)) (node (lf 70925010214945) (lf 8707601871202370748430) (lf 70925010214945) (lf 70925010214945)) (lf 9482770506746634698944)) (node (node (lf 1008911880453062808) (lf 7822284261949826400280) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 869299194036617376) (lf 990890333842407438) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7315742819) (lf 8191345242015231868948) (lf 7315742819) (lf 7315742819)) (lf 3440961)))) (node (node (node (node (lf 1409392645) (lf 3391829) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414894044227608580) (lf 8486258964412544385052) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98531217785703672605851654) (lf 792721498770374688) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104396091565) (lf 8707655920994969059354) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10134659219) (lf 878297595049787416) (lf 10134659219) (lf 10134659219)) (node (lf 1360121175547961382) (lf 9371972897029367824414) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 64327672045637) (lf 6051171644292049518604) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114405) (lf 8191345250811324891172) (lf 16712114405) (lf 16712114405))) (node (node (lf 1269787) (lf 954870334929666092) (lf 1269787) (lf 1269787)) (node (lf 828761849185206420) (lf 8412670159695316156468) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 105180088500219139439820828) (lf 999876089399083020) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 9445881521099733975230)) (node (node (lf 105014166282383) (lf 963886881576763476) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362444829) (lf 639588116323221516) (lf 4362444829) (lf 4362444829)) (node (lf 1035953273856082082) (lf 999877188910710798) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3408145))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 6912548903) (lf 7084387479601361141788) (lf 6912548903) (lf 6912548903)) (node (lf 647179) (lf 90167940087844) (lf 647179) (lf 647179)) (node (lf 139654084542638) (lf 738678305187987488) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 99516071190675) (lf 878296495806578716) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745419407) (lf 8265105207707556298792) (lf 11745419407) (lf 11745419407)) (node (lf 14967038151) (lf 8191020978444014092300) (lf 14967038151) (lf 14967038151)) (node (lf 2023655) (lf 999895880608383024) (lf 2023655) (lf 2023655))) (node (node (lf 18143888236557) (lf 1026927929101942830) (lf 18143888236557) (lf 18143888236557)) (node (lf 1466519) (lf 9371954901322555981888) (lf 1466519) (lf 1466519)) (node (lf 9298167940976408625308) (lf 8117234003248553295886) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70926889525313)) (node (node (lf 53328528793629) (lf 1035951072684589152) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228341807) (lf 891811141905858572) (lf 4228341807) (lf 4228341807)) (node (lf 1892455) (lf 7305631310497920057364) (lf 1892455) (lf 1892455)) (lf 3326235))) (node (node (node (lf 11544002701) (lf 3260781) (lf 11544002701) (lf 11544002701)) (node (lf 12416589993) (lf 9150593952646429409308) (lf 12416589993) (lf 12416589993)) (node (lf 5167947789) (lf 999897535378866224) (lf 5167947789) (lf 5167947789)) (node (lf 17248952497) (lf 1062937480237973536) (lf 17248952497) (lf 17248952497))) (node (node (lf 10268893331) (lf 878296495940796446) (lf 10268893331) (lf 10268893331)) (node (lf 91882494649641645491191848) (lf 7084387488397454164012) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 16711852233) (lf 720652911562194956) (lf 16711852233) (lf 16711852233)) (node (lf 1144052860663316666) (lf 1062970465587003460) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 51129237020685) (lf 1135014320561684532) (lf 51129237020685) (lf 51129237020685)) (node (lf 8120639529) (lf 9371972920119112007752) (lf 8120639529) (lf 8120639529)) (node (lf 9371954918370892693662) (lf 7305631307199385174030) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304224751857)) (node (node (lf 106113677910169) (lf 1144046259834699888) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362477601) (lf 738668407637180430) (lf 4362477601) (lf 4362477601)) (node (lf 8121098341) (lf 8707655917696434176020) (lf 8121098341) (lf 8121098341)) (lf 3408183))) (node (node (node (lf 2214715405) (lf 3506553) (lf 2214715405) (lf 2214715405)) (node (lf 3020201997) (lf 8412490003615593103390) (lf 3020201997) (lf 3020201997)) (node (lf 1695943) (lf 120952453726259) (lf 1695943) (lf 1695943)) (node (lf 2056371) (lf 792723699739787300) (lf 2056371) (lf 2056371))) (node (node (lf 1261038684137005078) (lf 878307491728326696) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1080969475564863656) (lf 9298239971626505338924) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6376087579) (lf 8117360102938608271372) (lf 6376087579) (lf 6376087579)) (node (lf 1153060609606975724) (lf 1153042459476590672) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 990878240020267148) (lf 1008913531800387648) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819325083) (lf 9298185957018279116896) (lf 12819325083) (lf 12819325083)) (node (lf 12987084341976316379168) (lf 8117360104038119899150) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3227907)) (node (node (lf 10699552943005363372067) (lf 8855401009271242670104) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 9445602264933327044768) (lf 1153019920428040206) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 68726792478821) (lf 6051252716781923729434) (lf 68726792478821) (lf 68726792478821)) (lf 3178821))))) (node (node (node (node (node (lf 155655) (lf 3342661) (lf 155655) (lf 155655)) (node (lf 1859747) (lf 9298239960631389061144) (lf 1859747) (lf 1859747)) (node (lf 1728707) (lf 98416223354900) (lf 1728707) (lf 1728707)) (node (lf 68727060930605) (lf 8707583863400931000346) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5436219407) (lf 3359103) (lf 5436219407) (lf 5436219407)) (node (lf 11879686285) (lf 8412580075608140677150) (lf 11879686285) (lf 11879686285)) (node (lf 6510223439) (lf 129749620490291) (lf 6510223439) (lf 6510223439)) (node (lf 8389599349) (lf 90165322743844) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805780631) (lf 1026927928699289640) (lf 10805780631) (lf 10805780631)) (node (lf 417811) (lf 9371846805035894243374) (lf 417811) (lf 417811)) (node (lf 14967070931) (lf 76971183210508) (lf 14967070931) (lf 14967070931)) (node (lf 2089087) (lf 9445795937305731367006) (lf 2089087) (lf 2089087))) (node (node (lf 52229017165839) (lf 1135014321366990912) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362559517) (lf 9372063005305799114848) (lf 4362559517) (lf 4362559517)) (node (lf 15101321377) (lf 78070694838286) (lf 15101321377) (lf 15101321377)) (lf 3383707))) (node (node (node (lf 4630814725) (lf 3424599) (lf 4630814725) (lf 4630814725)) (node (lf 99517413531813) (lf 6641602571436743295004) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 87966299349024) (lf 1646665) (lf 1646665)) (node (lf 1080994217999302828) (lf 891797393983979546) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1220629) (lf 954870333587488792) (lf 1220629) (lf 1220629)) (node (lf 1450159) (lf 8412580081105698816040) (lf 1450159) (lf 1450159)) (node (lf 14832804051) (lf 8117206980551277395980) (lf 14832804051) (lf 14832804051)) (node (lf 16980549813) (lf 891809487940780080) (lf 16980549813) (lf 16980549813))) (node (node (lf 102815008792731) (lf 1080971124496269356) (lf 102815008792731) (lf 102815008792731)) (node (lf 516153) (lf 9298185932829023305780) (lf 516153) (lf 516153)) (node (lf 139103053766813) (lf 9445723834631716569100) (lf 139103053766813) (lf 139103053766813)) (lf 70927023841345)) (node (node (lf 122608365592731) (lf 1117009268907638868) (lf 122608365592731) (lf 122608365592731)) (node (lf 8389042205) (lf 806229005090111500) (lf 8389042205) (lf 8389042205)) (node (lf 7852564549) (lf 9445723835731228196878) (lf 7852564549) (lf 7852564549)) (lf 3293461))) (node (node (node (lf 11275534470) (lf 3490145) (lf 11275534470) (lf 11275534470)) (node (lf 15503515811) (lf 8412616103305648078876) (lf 15503515811) (lf 15503515811)) (node (lf 1794253) (lf 891809487940640816) (lf 1794253) (lf 1794253)) (node (lf 7584194641) (lf 792721499911225376) (lf 7584194641) (lf 7584194641))) (node (node (lf 117110136348821) (lf 900827138327379996) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416622121) (lf 9150611973642008690728) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711868629) (lf 6493947545257412608012) (lf 16711868629) (lf 16711868629)) (node (lf 16712114361) (lf 9445723854422925869104) (lf 16712114361) (lf 16712114361))) (node (node (lf 51129237069845) (lf 1144021519413788718) (lf 51129237069845) (lf 51129237069845)) (node (lf 2023591) (lf 9372026958916594040896) (lf 2023591) (lf 2023591)) (node (lf 69825364418591) (lf 6051225688587089690638) (lf 69825364418591) (lf 69825364418591)) (lf 70926084087873)) (node (node (lf 53330676293663) (lf 1035953271707844708) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523341855) (lf 990890333708189708) (lf 8523341855) (lf 8523341855)) (node (lf 1108012517094375590) (lf 6493992585651732906004) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3326245))) (node (node (node (lf 1171471) (lf 3359091) (lf 1171471) (lf 1171471)) (node (lf 11678351522) (lf 8855473069064303984668) (lf 11678351522) (lf 11678351522)) (node (lf 14832738445) (lf 135804450734148) (lf 14832738445) (lf 14832738445)) (node (lf 111830139851395718072385586) (lf 9445624766435030515744) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429642899) (lf 900827138461597726) (lf 14429642899) (lf 14429642899)) (node (lf 132503030849705) (lf 9371810775139363586092) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711950489) (lf 6493992581253686394892) (lf 16711950489) (lf 16711950489)) (node (lf 8658067549) (lf 990900775847329862) (lf 8658067549) (lf 8658067549))) (node (node (lf 121506840682651) (lf 963877535123947578) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622837) (lf 9372026963314640552008) (lf 16711622837) (lf 16711622837)) (node (lf 53332690051105) (lf 9445453619753585475598) (lf 53332690051105) (lf 53332690051105)) (lf 141303956250849)) (node (node (lf 123708011454621) (lf 7084261376612771282968) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691323553) (lf 1112485874513608718) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778593321) (lf 1153002877057794068) (lf 6778593321) (lf 6778593321)) (lf 3440955)))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 8412426952121298173980) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926090784102505085681668) (lf 1112510064172433428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 110016382146554406048989228) (lf 738675006653104154) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5436219425) (lf 3506559) (lf 5436219425) (lf 5436219425)) (node (lf 15906218125) (lf 9371846796239801221150) (lf 15906218125) (lf 15906218125)) (node (lf 101553901350691461298487368) (lf 140749501890640) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 8389566565) (lf 1153011673150816292) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780629) (lf 1135014319756378152) (lf 10805780629) (lf 10805780629)) (node (lf 1466515) (lf 7822257255745224917044) (lf 1466515) (lf 1466515)) (node (lf 16846119067) (lf 1152998479011282956) (lf 16846119067) (lf 16846119067)) (lf 115457138711704186634616894)) (node (node (lf 86441664369572614550798358) (lf 1008916280780783688) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8389091381) (lf 9150666049822886068324) (lf 8389091381) (lf 8389091381)) (node (lf 141302345474209) (lf 1152999578522910734) (lf 141302345474209) (lf 141302345474209)) (lf 3260685))) (node (node (node (lf 1237127) (lf 3195229) (lf 1237127) (lf 1237127)) (node (lf 810742502202319010) (lf 8855211860285916020764) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5436416069) (lf 1112510064977739808) (lf 5436416069) (lf 5436416069)) (node (lf 16175128751) (lf 1062934181703188506) (lf 16175128751) (lf 16175128751))) (node (node (lf 46732801155093) (lf 1035935126880305176) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819243183) (lf 8486403086197690269736) (lf 12819243183) (lf 12819243183)) (node (lf 134705007206549) (lf 5682263784414951669772) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298276040562678857908) (lf 1062946276330995760) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 837756402579759250) (lf 878300895061114926) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515699) (lf 9298122885732774887482) (lf 1515699) (lf 1515699)) (node (lf 139103053717661) (lf 5682263785514463297550) (lf 139103053717661) (lf 139103053717661)) (lf 70927023743073)) (node (node (lf 8191075032088930599054) (lf 1026938375871692886) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11658900732827557789724) (lf 806234502648332300) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 130307497681061) (lf 6493947549655459119124) (lf 130307497681061) (lf 130307497681061)) (lf 3490073))) (node (node (node (lf 13423149208) (lf 3211625) (lf 13423149208) (lf 13423149208)) (node (lf 1384489) (lf 9371846795140289593372) (lf 1384489) (lf 1384489)) (node (lf 119860593524930) (lf 96765009854512) (lf 119860593524930) (lf 119860593524930)) (node (lf 62129722499121) (lf 8191147090228696973344) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 954862087519248530) (lf 1026927927893983260) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 35737416605737) (lf 9298239969427482083368) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101255833) (lf 8191048000041778364428) (lf 15101255833) (lf 15101255833)) (node (lf 8523849851) (lf 108857020432452) (lf 8523849851) (lf 8523849851))) (node (node (lf 18143888187405) (lf 954870335466537012) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362543157) (lf 9371900862525073948744) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862871) (lf 693632413309550606) (lf 140202833862871) (lf 140202833862871)) (lf 141304359002337)) (node (node (lf 4362346521) (lf 1144039662764933220) (lf 4362346521) (lf 4362346521)) (node (lf 17114341567) (lf 1062947927746248716) (lf 17114341567) (lf 17114341567)) (node (lf 6913040425) (lf 8191093040436098662420) (lf 6913040425) (lf 6913040425)) (lf 3211569))) (node (node (node (lf 5301985295) (lf 3506547) (lf 5301985295) (lf 5301985295)) (node (lf 1417261) (lf 9372026939125384740892) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 108863664291910) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 1153009474127659040) (lf 2007251) (lf 2007251))) (node (node (lf 7895918115861830975622) (lf 1116999920575774750) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607917) (lf 9150539918246993887276) (lf 132504104607917) (lf 132504104607917)) (node (lf 1117015867253227672) (lf 8117306059743079727116) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 141304224768221) (lf 8191345269503022563398) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 88521223348365) (lf 1080971125435793466) (lf 88521223348365) (lf 88521223348365)) (node (lf 12416524441) (lf 9150593983432754987092) (lf 12416524441) (lf 12416524441)) (node (lf 70925010313297) (lf 738668409583337486) (lf 70925010313297) (lf 70925010313297)) (lf 9482770506747171700960)) (node (node (lf 8265006124671624773784) (lf 9297933715856727310360) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197695665) (lf 98415820800014) (lf 141300197695665) (lf 141300197695665)) (node (lf 8120770601) (lf 999880487445594132) (lf 8120770601) (lf 8120770601)) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3244369) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 7822176177757792567324) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 792718200235491354) (lf 1630279) (lf 1630279)) (node (lf 139104396091621) (lf 7305703371390492999706) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1543675923) (lf 878288798956634136) (lf 1543675923) (lf 1543675923)) (node (lf 130303739076749) (lf 9298167906335885885470) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 5460875833932270125068) (lf 1744981) (lf 1744981)) (node (lf 7852564533) (lf 999889283538616356) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416458905) (lf 878304193461829676) (lf 12416458905) (lf 12416458905)) (node (lf 3557072917) (lf 8412616116499787612212) (lf 3557072917) (lf 3557072917)) (node (lf 53332555767837) (lf 8707754992490189996044) (lf 53332555767837) (lf 53332555767837)) (lf 17249067199)) (node (node (lf 122606352326811) (lf 1117002671837872200) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362510381) (lf 9372063014101892137072) (lf 4362510381) (lf 4362510381)) (node (lf 15504023779) (lf 8707754993589701623822) (lf 15504023779) (lf 15504023779)) (lf 3211535))) (node (node (node (lf 11208351879) (lf 3342685) (lf 11208351879) (lf 11208351879)) (node (lf 1026919682631073957) (lf 9297942725255005323292) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 647235) (lf 806241101328810020) (lf 647235) (lf 647235)) (node (lf 139654084739278) (lf 6493992592248802672672) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 83418980840616371656237074) (lf 1144021517937393688) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12819226767) (lf 8265096200508301541416) (lf 12819226767) (lf 12819226767)) (node (lf 52232641372183) (lf 666609715228344332) (lf 52232641372183) (lf 52232641372183)) (node (lf 974935) (lf 8707755012281399296048) (lf 974935) (lf 974935))) (node (node (lf 981886983952621714) (lf 954870335063883822) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2023609) (lf 8855446067257749012544) (lf 2023609) (lf 2023609)) (node (lf 9298167940976811344028) (lf 666610814739972110) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70926889590881)) (node (node (lf 8191210140077751713934) (lf 1135024766928781398) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 1112485874379390988) (lf 4362592303) (lf 4362592303)) (node (lf 134155788370084) (lf 6051252713483388846100) (lf 134155788370084) (lf 134155788370084)) (lf 3244315))) (node (node (node (lf 1155085) (lf 3178861) (lf 1155085) (lf 1155085)) (node (lf 11879653543) (lf 8855401011470265925660) (lf 11879653543) (lf 11879653543)) (node (lf 5436448781) (lf 990888683031461936) (lf 5436448781) (lf 5436448781)) (node (lf 70926083956785) (lf 87966299488288) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 5838675991) (lf 1135014318951071772) (lf 5838675991) (lf 5838675991)) (node (lf 4362477609) (lf 8855247897879028072492) (lf 4362477609) (lf 4362477609)) (node (lf 15101239497) (lf 6493974566855176880140) (lf 15101239497) (lf 15101239497)) (node (lf 16980598971) (lf 122052099571780) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129505521677) (lf 1035935128759353396) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362543129) (lf 8486529204579442917448) (lf 4362543129) (lf 4362543129)) (node (lf 8265145767599913156766) (lf 6051252710184853962766) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304358904033)) (node (node (lf 88521357631641) (lf 1144040762276560998) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819226783) (lf 720654009127665678) (lf 12819226783) (lf 12819226783)) (node (lf 8121016393) (lf 792714903646765076) (lf 8121016393) (lf 8121016393)) (lf 3506485))) (node (node (node (lf 113261375774854) (lf 3408249) (lf 113261375774854) (lf 113261375774854)) (node (lf 3288702989) (lf 8486258965512056012830) (lf 3288702989) (lf 3288702989)) (node (lf 5302181903) (lf 1112511167039520838) (lf 5302181903) (lf 5302181903)) (node (lf 2023635) (lf 9445732852826087604256) (lf 2023635) (lf 2023635))) (node (node (lf 1261025489527685140) (lf 878297596123529256) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1080961229026328744) (lf 8855464070661142249516) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1794139) (lf 792710504794947596) (lf 1794139) (lf 1794139)) (node (lf 141304224653533) (lf 9445795924111591833670) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 720662262378037388) (lf 900827140743299136) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4228341787) (lf 9372081014206750490710) (lf 4228341787) (lf 4228341787)) (node (lf 12986944728738600452128) (lf 792711604306575374) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 9482770504547611443392)) (node (node (lf 1335331) (lf 9298023787849274884120) (lf 1335331) (lf 1335331)) (node (lf 1153027620231119024) (lf 1112510063769780238) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8255283307) (lf 9445723839029763080212) (lf 8255283307) (lf 8255283307)) (lf 3506497)))) (node (node (node (node (lf 2483134469) (lf 3490133) (lf 2483134469) (lf 2483134469)) (node (lf 95119098552483) (lf 8855193845887406506012) (lf 95119098552483) (lf 95119098552483)) (node (lf 127008023044231) (lf 806241101060374560) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507057627309) (lf 9445525683944693301274) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10403094675) (lf 878300893584719896) (lf 10403094675) (lf 10403094675)) (node (lf 11142112670088899641358) (lf 9150620975343705309214) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 51132995510293) (lf 6493893502061884063756) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114389) (lf 8707854084876131860516) (lf 16712114389) (lf 16712114389))) (node (node (lf 85232590831888008332066826) (lf 963877534184423468) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1098979476296319140) (lf 9298113875234985246772) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 105181121531399715726917660) (lf 1062926485121794060) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 2105473)) (node (node (lf 122606352326799) (lf 1008922877850550356) (lf 122606352326799) (lf 122606352326799)) (node (lf 8389140525) (lf 806222408020246540) (lf 8389140525) (lf 8389140525)) (node (lf 1876069) (lf 1062927584633421838) (lf 1876069) (lf 1876069)) (lf 3440913))) (node (node (node (lf 11342651527) (lf 3342687) (lf 11342651527) (lf 11342651527)) (node (lf 6912598055) (lf 7379535384781250838556) (lf 6912598055) (lf 6912598055)) (node (lf 876635) (lf 1112510065246175268) (lf 876635) (lf 876635)) (node (lf 1144046262184165550) (lf 8117306070738196004896) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 99516339626131) (lf 878297595318222876) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226767) (lf 8855446054063609479208) (lf 12819226767) (lf 12819226767)) (node (lf 14967038103) (lf 8707529812508821061644) (lf 14967038103) (lf 14967038103)) (node (lf 2023639) (lf 1062946276331094064) (lf 2023639) (lf 2023639))) (node (node (lf 2214830107) (lf 1035935128356700206) (lf 2214830107) (lf 2214830107)) (node (lf 1564839) (lf 8855464081656258527296) (lf 1564839) (lf 1564839)) (node (lf 1826911) (lf 8191020979543525720078) (lf 1826911) (lf 1826911)) (lf 70926889394241)) (node (node (lf 2214846489) (lf 1080987068958376032) (lf 2214846489) (lf 2214846489)) (node (lf 4228341791) (lf 76971183071244) (lf 4228341791) (lf 4228341791)) (node (lf 6913024071) (lf 720657309608706068) (lf 6913024071) (lf 6913024071)) (lf 3473695))) (node (node (node (lf 13691486349) (lf 3309933) (lf 13691486349) (lf 13691486349)) (node (lf 828759099802173604) (lf 9298167905236374257692) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7315628109) (lf 1062947930162167856) (lf 7315628109) (lf 7315628109)) (node (lf 141303419347121) (lf 891800692518862880) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10671562903) (lf 878297595452440606) (lf 10671562903) (lf 10671562903)) (node (lf 97318524526761) (lf 9297996777246626889772) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295834777) (lf 8117288045344570212364) (lf 14295834777) (lf 14295834777)) (node (lf 2072701) (lf 1153042459476590660) (lf 2072701) (lf 2072701))) (node (node (lf 6241361941) (lf 1144021519816441908) (lf 6241361941) (lf 6241361941)) (node (lf 8120639513) (lf 9150620998433449492552) (lf 8120639513) (lf 8120639513)) (node (lf 9371950412022486253726) (lf 720654011073822734) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304224751809)) (node (node (lf 123705863954585) (lf 1135043458626453624) (lf 123705863954585) (lf 123705863954585)) (node (lf 8657575985) (lf 806234502782550030) (lf 8657575985) (lf 8657575985)) (node (lf 7584129097) (lf 9445525680646158417940) (lf 7584129097) (lf 7584129097)) (lf 3424567))) (node (node (node (lf 3288457229) (lf 3539321) (lf 3288457229) (lf 3288457229)) (node (lf 7315234853) (lf 9297942726354516951070) (lf 7315234853) (lf 7315234853)) (node (lf 13893165199) (lf 120958292295760) (lf 13893165199) (lf 13893165199)) (node (lf 1859763) (lf 8117360116132747804708) (lf 1859763) (lf 1859763))) (node (node (lf 1261038684137005076) (lf 900827139132686376) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 1466419) (lf 9298276000423524368428) (lf 1466419) (lf 1466419)) (node (lf 14967087323) (lf 8191147079233580695564) (lf 14967087323) (lf 14967087323)) (node (lf 1153060609606975708) (lf 1062971565098647632) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 990879889489035404) (lf 1026927930309902400) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 16845856923) (lf 9371972933313251541088) (lf 16845856923) (lf 16845856923)) (node (lf 15101321437) (lf 8191147080333092323342) (lf 15101321437) (lf 15101321437)) (lf 3318163)) (node (node (lf 11208532131) (lf 8412724187497681911832) (lf 11208532131) (lf 11208532131)) (node (lf 1153027619828400288) (lf 1153057303823384590) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 59930565189677) (lf 6493974574551758274586) (lf 59930565189677) (lf 59930565189677)) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p36157 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ba444088630f6620cc7ae8ee720ce389c0b2805d0a1605940cb846d1ffa04cc380826314fd419e21e8439086605347e6811f0a4237a481ec095092e05bc81e5065890e40e4831cd1100fe3642830c20704d93ff62c48ffc8e371c6c2ad505f8d7a171c82ec66d0cf21c0a82dc7150c79416634d8702a0af0a2c032505588121a0a825d039090e412c0418d90a0a70a2c7b15051840208ba81fc165207e017a827c02d00ed41361b583f4a097121c72f50498aca147a823c31104394116008826ca0873fdc0f950419cbe0224688503f888e04c27e6c43d08723f3281dd03b0241409e0858048a0430804813501384f23baa6cac8630fd1353613c82771a2d1e4e3f78792890f10ec219847308e2408480981812072365c6ca861110ae217444088630f6620cc243808d011e328c6ae81971a9a40fc09c814d00be119c6c9503f887a10e4219811f0a3e02646c987df1a7140f608580ca9a2b023468a503b86ea0aec136801100ed40e62369037805a40d615d8076a06713fc23381750b0240c62568534905f220c417502d84da0064227501388e64084238846d087610e42199013203e365c6ca8d9920461c543088d9310ba218c419902d1aba16242ad850b1a9a0534243851ea05f093c023502d887210cc2b89018a0572174814cf3d0a3d409e145822ea04b13fc2ad502389fe1c542c0855aa043408413c8d96a04309bc13882791d260aec7b150138e3e11c4239846d087610e421990130c2221744318833090e0234047901d203e3654651901b1b26147c0af8139029a34e402f8d4d088e3d7a80fc46d202140768088d5ca037160c233817309fe156c29a85390e321a9437e501982b2147a80bc09f0e09405625680caa02711cc2368d97202300b403a500f813e142c0984f5d88ce3d72806c6bf0d76157a805c4470886402635f86bb0aa9401e2228443086221422f8c5f10821401615880768f73218c3dc500384020a62800c65d0c793ffe100826c9ffb1c542ad4ffb840208c27fcc55d10693fde1f583f106953fd6187830d00353fce127804c9fe31de431887728fa320f43e84fef833206741a5455d907a217a2acc55d089615627bcc6bb07aa3de238ec6bb0e393fb636b86fc9fd70c24060836506413fa666b814b1c993f9e2c685389fcb0cd419881b69fc7160c29c4fe18ffe20527efc3cf07ed3f7627380489fb70dac7ecc369008d3f5e44188589fab0f3c3ac83fc91130cd419881ac910f22244434fd3993e022c6bd46cb8d720dc43654fd189fa063408f4fcf83ce0fea7e6c099023d1ffe44187fe9f97047c7e4cf1d0f113f1e3c987ef100d3f160408ec09f87044c02447d590f61f527e0cd351bae020465a4fbf9ab63ef60408e569f77052c6d84245848a171a7dccdbb196e04f46d84fb78d76153c38e834109853ed635c86ca9eeb1ae47ba4fb3823207ba253c4a70d053ec608c80489f5f1ae41b88f749f231a8c7c84fad86d20f3c17883f69f47031429a48239f46208a3ecc15f19991e163c287d89f57221440e4fa999b633642148cdc9f4f3e5c07d4fa586120d8435383209f47222443a4fa186c20fda7cfc61d0e013e763fa887990f621e27cdc6a30dfd3e6607e8f978f0621f2192c30906493e5636986fc9f270c241b083209f23185c37e4f8f8fa621da0d9c4ad019d06be0d7834103653e3635386fe9f171b4c37f47f98f0a1fe27c4c119008d3e1e2cb85b28f5b21ec3d64f85814e03e27c1c6b90d3a3dec19986ca9f031ae435083670d95219e44287aa8f0f1e1c43386669eff3da43d44f7d8fa61eaa7bdc5970b8d1f4e44287d29ef31b6438e47db8f0e1f6c1964f23865a3c8c3d44f778f5a21ec3fa4f758d361b2a7b9c67d06953dc636986828f5f046402647838f061eba7b7c30b0d761b64341431f86120c7a191c30906453db675786e31d553dae089804c9ed322244114f678b1a3d96087817103e93d8e1008266816b02d47b0c8030f4b218c3d247058a0a04c218ec30906391c06382866b0e0116ee35287028b6b0edc1f2832d1e461fc21ffc5b50cda16ea1fdc3ff06620fea5c2cb3d170a1d0c5c34f5f813e04c27aec17300bd3d6e35485b28eb71d6c1e7871c9eb305bc02f4f578186017a1f7c3ef07d20d2a428c4bd084117c640285f10eff1dfc4284f55852e11a40304f5390b63d4643988009e9f0cfc1fb47df88ce05d402f429f853e0cb43e4887b0fbd108e20284229e9b0da41b781f29e970a4403047cb90ca1f2a7a4c30f01ca3c427a3c07500ee012c02480eb07ae0dbc7884f45854e18ea7a1c45b0b46183a7a0c36107f13cfe3c78f3d90c620ca79dc40108b616ac01384109e73042c0644f37804e1004208821b1e6b20143e2c83d0f893cce28386829e63142c2274f2f804e094c2d482169e5b012c0248f2b86de097a794c36b07f93c9e25c8667104a2214434480991022022792c01100953c8e44487da9e4309640254f1387b21b4c789479591021e5278fc10506953c7644087b29e371ed444187969e33217c41e87909e2f1e343e1c8730f85211e42488469e2b124425c4f138d7615443a7871c8c7f120431f4f118d7a09141a54f0f87aa1b641c04f0d890a01ea0e3c3b9038e0f925c9cf0d172617845654f0d8b92173c5664f0b8986038c27a4f098076109210fc21f003527ce1a7835713e5) (ReplayFast.packedGroup 6 0x158480983db075a0ec41ba8ef31ade0c5c7f18d3aa02704640f94fe382de043c0f64ef38516217e100826a90b3408c80d47cf84f20b0421e843b087210cc7f18d9b0dd6184442c885d10be220c431883d0f9e1fa441987910a3e148402d8561092e007400f8d3b1ade042c0f983db075a0ec41ba8311019a08040078ef304d93f8e236843d087610cc2c184ff20461c6c6d086e50c22217c41e879100b600747a181711a753d0e0f881ed1e330dac1fb4d1582c23bea642c57f2061320e815861090d30a6415d8ffe886f21a4333406f80da01bc23a846f08ee40e46ce406f80da11bc03784772072367a037cd1500de01b423b846f087610e42198279086e0f7464190391b361bac0ac861110ae217444088630f661fa441983b1075a148428f8311092e15cc6d08715190a3c6469d849f1b0d3c660b4809f019d32161ba847708de2fcc0c0846d087a10e46a7811f1f9a025469d80cd190a037c1eb81ac9de7011c14d824f05b9398e24b8d4d82260332641c3dd04f211dc237846d087a10ec21c84331906407c5f98bef1b361bac308885710ba220443187b30fd220cc1d883ad0a42147c1888375092e15842b98da10e2a156c2ac850b097e353c64282b505720d2c0e2811f012a3f3408d80cd1a753216320826d040e08142e34c83827204fc0a881591c56403c6f64c7b802208c221bc27900de01b423b846f08da10f421d8439086639a46af86eb0c22215c44087b3086e06040d28e03029a40ea545c2bb1a9910de036846f08da11dc8088d5e80df01b423b847508de11b421d843318f6119c21b806f1e023bfc6ce8e6b0dca09e4308885711021ecc8088181151604e409f81511c5a37bc282809f095a04d429d80cf18f31a9c7f64a8b88ce11d42378ef280df15fc03749f78fbe34ea433ca8b037e27da21bc58b00dd06ae09f8cca80df01b423b847508de0b04236843b086606ac1fd8c7b08ce40e46ce8d9f1abe368427f827907ba1b94308885710ba220443187b30fd201bc0c08437027204fc0a885390a6a353c69d86a5013e1bf436b8134886f11d423784771b3a13fc233846d086e219c6a7443788ea11bc23b8d9d09fe119c2368fcd1a7605d421b406f89fe119c2ad8c79075a04e429c85350d4a01ba63cc46706ea40b422786311305219e0b68437918a113a0d5c06d08ee11d423782c108da10dc6448eff1b3e39b427f9023035606940448d1f08ce219c37783811e3110de036847708ea11bc236843b086609e421b861110ae217444088630f661fa468a846718f236746af84ff20460f740c090331a7605447e683ad1a9e0dd40b68135002e113a63cc467086610ec13c861110ae22043d9847508de11b47318c83190a39ac63c86f50dde3d0c09c813f02a238b46f785050a6a0dce25483730d053d0e233846d1e853bce3ef8ef31bdd31e623784751cd6119c2368c791e871f7c6f7901103023bce02f8fcd02da38b2731c467086610ec13c861110ba218c3f4885711021ecc237846d09fe398c1ee9023034a40cc77983ad06ea3c6615d902c9de704fc0a88db29cc711bc23690230302069470190331b7e05147e64d1580da31ee23b846f2072200221bc06d08ee11d4237846d0dbe10dc23390391b3a13fc8324c79827204fc29c85051c5929fe53f8d86886f01b423b846f086e200665280891abd10de23a846f086e34740448e6a886f09e4237846d087a10ec21c8437086631e466e8d07204606040d28ccb027e10ac2d18f4310ae216c44088730f66200408f8003082131e613c846f08da408c0d280891cae380c0a48a7e98eb20bc40a4c7390b2220c40a4867a04606ac4334a7f887a10ec21980211e863c6402d47a390e61e8a413c879108920763d988810ff91f3643d88268f43080411943738812113a036c06d0dbe11b440e83731dd6345413c86e520823bb4233846d09fe16042998539092e04e40b9817502da397c6f48e2707ba026453f802d2022413c0c0806105363f343d988810f9a1e8416e824f008e0a2c0788e91062e02da53fc58109fe11b48118715209615521b9c06d08da11cc2388e6314fe40741b9808f1fc50dce80986df033e01e403a8037006a31cc3758c7b18f20dcc77b4c73833e31cc63a8ef306e73fdc15f85890e2a1dcc0f983730695407677786eb1de93f8e73286eb1cc1398e40e8f5d1cc5399e27f8fe29cc72074233847108e601b436f82c108da023c7328d5d1cc6407437281ab10ce399a832d0230e2a14e4299855502da412e07581ad079a131c3b9486789fe160438a85330aaa1afc263877307ea0ccc22784090b8e0aec320481d80da2074433808d1a29404e37286e71de1345677586eb1dcd29fe6cb86eb1b25219e68b86eb1a252076036846d103a219c53f8d149a9b09b4008807a94ff353436f843d087210cc27f85830a7214cc09c817102ce125c53f8d111bd2389c00e80992096016a53fc473202629fa825c7890f1a220443987b30f46048c1c780b890cf11b44338d159a2a41067748479206e364268ac4711a29219e40e886720c6404e236819f2021219e433808d1a2d219e239886714ff0234651486780da1b94223846d033e02347fe8d18903b4104046808f19b5121e433881c80df13fc8118f950ab501b683284872096404c81c843b08663bac6c8861100da01bc23c885710ba)) (q (ReplayFast.packedGroup 6 0x16340f6510f8b1e14e2886c363063d442e7e38410a213032406586ad063d441e10385b6a20b08bc11885b10641411e24b840b208e0342881c5e31441440615d826ca1ff125c2c685348a1f143c1bf8134a1fb0a2413350f788ca16c42d790f6a1f70aec84450f988ca188c787c6f90de2406c7878682a13f064c84f50f7a03614e429a86f1094d43d6234828f00c1439622c90e490e3108c4388420a1e711fc03b50f180663ec23eec7ef0fb943be21590e6a06b121481a50ed90f6011a875c46521d31bdc31150e78b521042872c49f081d3c561498f14a1c70d8c19050e18e961bfa86fc4430c4d437603a80350695436e32d8626a1b31e9405c506989f6048a78ac65b04b20bdc83482fd05563c7c78a50d789f2147278fc1171e3d43561e8843ca1a71a9437f50d185ca099a85dd0bb218d433e148805ca157009485550cd80660122865c7150aa943262429036a18f02640a3811ea18b1b6c1c050c38696430607280e9003542fe12782faa17b05cc23380628c03117c371864d0c2917f62fe85208bff127c012845f0c0217fc2908833212542ee40e9092a173003c02450b7850e40ca798c4811e6142d6019801aa167110c02f50b18232013a857c78301f942b682c8046a157183c7a99092a1530a2c02e50a7850e0172852c13900b9428e0b2805ca1430fcc0f9509f82c63d7a84ec4fb0241426e26b81f4a1330fcc32e82faa12f057400e805aa12b058c442486b8a1621aa849c49f082942460058216a11f1c543ba508d820a21ea83dc285046141ae27d90238132048a807c25905f9401e085900384b2011a7fec3e720d53f4608580469f97045c0fa4f4789fa21b278ad06b008d3c2e23e8420999b121480842b18562224e2428078910b027c065488184da400c134487b84ae09741a5487388fe00e403a47e18066101483d41fd83fa1f821b9c30b06e517c620085f090e300b47a347b38ce61eca437c6bf1e1521b600e8fca90d712047fe471b89021c6a432c0551fa1214623d8850881f100420744138802104a20ac40108291036200840c88231004208437b86060dea25cc6b70971215635b8f148d871ac436144bb8d6e12ea387c6b30e1d1c4635987108e171acc385470d8d661c32092c0550249048e02a812282430154090441d8806107208fc055023d0c66180831880e3014c038441b8806106a02dc05100b5214e0b18ccc90931214807480f8066401a3fdc48120451ec63fd87b08fdf21ec407400d8fde00323f6c7ef0fd91f1e3f787c68f7b1fbc3de479b8fde1e6a414c8491051207e424881e83fb21940fe4437910a10da3f2c8850fc920f641e88928fd720f43f5477d90e61df2406c87310191f0644087c08ef722043bd4839910220e2333c8710ccd20464378666901f21ac33347e190da199a2fcc8550bf11f7642985f88883204422047c1901e1102196c7e106591e063ee832c83fb1f040fe400d8f0200323bec77d00191dee3bd800ca077116c81d42458d7a09127bdc6bd1ef53eb63ac8fac8eb71aec3ad4425880a1092784c4051e1127ce1ac89f2892b101c24a40a5861e0292190c3090641171e35e85c688431014210459d88121672261c6bf09850af624282bca1171d747d75089851a3d8a843c03908fe40127e5c051028602647e5805a84cb00541328134a10b0a147b150838066042c2188048a1030c6c064507f845e1aac7c9507d88fa113a80dc503203541ee100801aa0f3097412b819503220d2a83bc4271f6141d601984311f6141ce08b825d008d41c6154834aa0df1214802506d823207d2825c10b209541ae1f69059805e4162834c3e7055e0bea833c2591ff541960f681f5008e06840cd83ed20b300c41a5504ba07a032a80ac1712029410624084ff0b06155a81ec00f008d40ee20890399ea6183a819c2a704cd40c6375851e857b00dc15e8076a05b1a8c381502b87ea407e1b0836b019140761b180c8a037140434141aba03605540d5501b99ba052470147e3865a1fec3f148838eea41643bb47b591061ed2807c2bb0c793f367e6814d02b2380a7e6ce69027e38aa3c5c8830f153c3e203844e9e1b3c340a6815f1a5d3c3669e81451aa1399e1858f0e90c725f44c4872b130920ce4198863100538ce1b481f4999f38cc691814d199d38ce0a481611c6533360c9901699070dd41364a7f819a05f24fbc02d008d0dce29c85350dae1a941b9438186160f4c1c047e98fd2055409f81591999216615d8f0c8fd31fa40b0814d19851fa666f81491c091f3e28484d10aa910ce21d843908661bac64147b38cf2171c320446d8ae6147a21ec30b070101be18880cc80db01bc036847708ea11bc81c8d9d1b3e11b40cb8d4f087a04e40a48145029a329469d8d9b08ce160c27f9030887b11bc23b84751b3a065c6a7818104f210f421d843908661f3c3f48d9b0dd6184442b885d1102218c3d988331f9a047c290903d1a751fa6237847708ea36743e781971a9e060413c843b0866119c0b98e670dbe184442b88810f663f344fb47cf84f229fc652446d80da11dc237903908ea3674037846d0f9e04e43f48ca510b2366c0a6815f1a9e403c69d47e9827205240ad81611a9e34ec80b8d9a8f9f01b423b846f2072367c13c84751b3a01bc236843b087210cc3e78ca510b2366c375861110ba218c3f488330a3e) (ReplayFast.packedGroup 6 0x9ac55982a70532140407481f304520ae41f885b30cfe42b22f8c0e7003514068f68ab3054e0a940b98b5b04d60a642938171153214042f887a096b70c34103901a95333e4c19083671fe114062808505089a112c01987e11fea02940738f09203517c612d824f0896113428282a502e205cc81b91ed040209ac074826f0a4a2acc15c82a7056a04e427f92050cfe16741a590590b7a18bc00d809501ce13b42138d2f153232ac6528ca1192e2d6c2d184550be12a666a5920b153233ec65c8d070c92168c22d85f1804a17c254cc08719ee331c2d18647031a2a626a5cd1d1952021c67f4d2f89fe34bc6a5801d241e362c0408ed69a9734fc0408dee9a5f14146a58d2f242634dc0408de0a4271174010805b0f121e3478e8f5110ca10442d18d409a5f36cc0408d2e9a97141427f84f7003a47e49078d4b010238828fcd21123f2118c22b8ed8a3f321b489191f9011a35da908c01d241f117402d878d1ea210442d1920aa40b140427f844d20360cf47fa84c3008613b2559d20f156547b62828503054a2a2e5ab91a903e50a962818505089647b415d920f054a2a2c37b91f7218a4814559520f88961af435d864096c70a0c5b1520d992e021c65c520ba416340465580871a3d482e9058ebf01023602905c08d00fe367a904c27704fa3a0a903c27923d709c46794261840a097a074c50509fe11348f581b7069203a407282611565481637a86a90a6d48061eb83d304d947b60f692010a6e1bd48f684ef0ebe07d2333c7850ccd480e2a08854a3d70d0c8f5520183ea12ac0f6850509fe11341f581b7067a0d2407480e52036081c00d51ff9b0e01fc68351fd805611dc0384f098b863c228fdc07f1b0d47e676b818d1b0d2ab601291c08bdb17b45564ad78c062b5a8fbc4470cb2188a533c5d914cd47d62398d78a3e7117489151f1889647be35e86bb0c6d2d8e13f8ce696b7191c3248d7a959b0e3c5924ab384da4184186901a8bdb2acc56685ed0bbe2b1a566cab3159a179c5c74ab38bd217bc2f18ac4956341640264aad955a2ac45ac85e516c52ac62f085eb16b52ab65588ab30bba2ab28f6c6bf0a0a13fc07581b7218a47ae19c83d720c2406a152c5030a0a111c226844b05760a9454590c51eba2202545c1ef23522a2a800c715200147a60c08556a3cf161452c506d87e641b229ec02b083914de29b84470a79479607480df0091478e36b8b569e57012402582431e554786024804b0486450a8efcf3d0a4547762339146a3b706840cd887a8e0b059c38251d98056106a832c1810342066c038887b053641940ec82f2a3af142c0cb8556a3ab0bb48e9c2e704cd474683580b9071e14828e7c6eb0a41473627d90c6a39720cc29051c99cce09b2086c10d07da07d28e3c40f106614728e2c10b07ce0fb48849059013a43b28e1c19320214706228840e8bfb17f420a50b3a166413a8dfc3f30b2241b2130c26100350a562348294a37b121482751bb805a41ba8dcc3191efa03ea8dbcf81045d46d6121825ea36703f42bd91b18f62212a8d7c0d5038203f236ac6d5089d46b630c85b2a3570f14386419d857e067403c51a9879210f28d3c1e707f143ce01c90f2a34b1b3c38651a3806610842678048a3431a2c07c919f9f2e1b0a5afc0af01f12d5e0938380955f2d5c5598aaf0b962ab25abcb5f0bca17645ab4b5f96be173c5ad519d8da61c72824c4f92091466e27f8481089d0ac62b1848e854b0a94242906f0562113c0088193233518fe38a863ea337431413651998dae09aa8cbc285040214142818f6304d60a8c21e45138a26182a8c7c165231d452e8a58f5ea32b067c0f9519382ce141429a45818b02432a8c8c17500c90ab628581691ebd0aa615682a91e3d463e0cb81eca1971204865518d82c6065c7af518b832607b28c4c483033e01d28c3c3f305f946163e088128f8f1f1c43051838e2a15628c0c817091d45fe01385a91e5e3cd4208503b8802168c324903aa2fb003c026515f8d56457a8bdc25b04aa087c8bcc09d069545de36b843ca2eb044c4fb5153804e454a8b9cf35042d02fe00d80bf046945b6143916ca2e341c40d4c1a900e945be00780cca2db0a9403b801104cd45ae284844ea2d3009c2d58414a2cf109c8b2c0110091458e01984311f8545860b4805e990b13fc0ba8c84a2bf08b418f515d8cb21c5431b515ba0220f5c8274871886211fc0198870a2b300cc202843110a1455e233816d00bd455622c849f21ca20cc86b5153a1de3cd479751518b4640ea006c00d100e10428a7c099226d45364238810a2970f4c09a50e5804a43928a4c483034a404214ac29500c11e6e3cd8836a28f0a1c030480d901a1eda8a2c57f0a65450e08d81090695450632f8628a0e301d48388076a27f168c885d10b00b544f608d8320a27700b4801507187ae41c286bc56721ad44e604f8134844b089400d5137830a44d627e811ea267162c2995131892212e42518fab104944be0889058822b0454081834aa0fb101483e488582d62212896c03d069544ae04f9129895a044c065507b840241ea2cec2070b39449e2b2851a80c711a41478062a24b1e943c75123831a21b2890c36904bd447e0089104a23b027c06482210035446e06486ad0195446636b8380a22f067c2419010a22b121415e8fef2021444e25680d0a223))) (q (q (ReplayFast.packedGroup 6 0x3634686904f08860182910c5631db1487e016825d04ae3fbc039521d8dce0eb2832c4fb214206048328f1b218d486e0ca81eaa433135c027480f8ac6203c770521781460644098521586c60c72908c25503fe08ba903c09d020203328fcc5b10b5e1a0a8fbc35506311f8e18183bf0fc5217e146885ea2db0184221916ca3e713ec0a0811ea06305642b384f908be40c28f6c02d209e47868ad91e0a3d31174010840ea33f12cc8f4516f881e20cc28d4b5f86a62d7a07fc0db10a903de07f832901ed44c6367870aa25b0d543614f8fa40206d201dc03b22593bde27f847b0aa938d600a80cc8f431e8414c49f187c227c2520c491094527d61e78b1a93e30f7c72849e59482279405680ab162527964f289f1016227d258dc36b07f1037637c86f51dee03746fd87df1a5a2c6c6fd47a79f1e0c6206ecef701e2037437c86f50d4e1a8c8988d2d08ce3d7473c8ee5004a1b7c02f8061027205b471a87a7062e0a2c75247a7813209bc05987a70fd645bc1ee91eca2df0ec418b87a11d4944ee8b780469def037435386f90d4a1bd477b8dfb01a21f7c0b88d2d1cf201f44fb8daa9def037437c86f50d4e1a94351869b1dca0094027842723e639e47ae8d2d233e11748fb805b0f121e344048f51082216347818ef70b5202346d58ea522763b328fbc26f04fa08dc75251f3808e00b46d580851e05037637c86f501ba119c7ae8e7900c23c0c04791ed850e3b3258ac2eb0b1a07d206ec6f50df234b437c86f51dca1bd435286f90d4e03748f68dfb01a205c458a51ed8dea1a9437c86a701ba467c12791f323d93bde213843109de3bdc25991d988ee47628f9c45d004209f418b805b0f221f142d4821ca3db3a9412c8ecd011a3c0a8cfc13902b603446fd4a4193ca28ec0578a40a32f026443240dd8df21bd435386a50cde03746969131a262046473c4b1b82162c568988e7881bb1f7c6fd846701e21b7c01f80451eba017c0308ee5027214b40b68e3501322c5406e80a4962b00941378e79049e2c548cb8ea5062e02cc3d387c50fd608741d8840b03aa2c6a8cbc21f080a10ac77b4b1584de39e458a83171d4a087c12c898f07f607544bb4b15962a02cc0ea87a70fd60ec2898c08b1e0540de34586c2961b14a435286fa945728ac6b585a31ae928ae2d485a51b1928a61ce83a307222c32513ca2915a6289c1c18a2a95a728a41c3838d15a53f26149862895bb116c2288d1e83670c2418781b295a3048c7e4805a945328a4568839915b9352e6028317186d1e663cc920695bf48246804adb9a962b9456d838315bd352e6a58add071e2b4a6a5c38907362b425b1c54322611856733863c8c1b399c32044358c1a10d430a4b5ba0b2006a577caef1746021c5e24aef80fe02345f940e9823203a256cc2b505720d2a56bc253158927ae2d9828d0b6d21b690292168f3309ec9044527804a2aca292c7b91031140e12984f7862e0872152c3171a6d03a6074844b0a0a0a940b88173206e149c09c84ff09ee14944f5850323ee16c46a54503854a149c0b9844b0a0a140c0b89037151614944f582c101d219c4334813909fe13dc905888105360ae4436921308b6483401287990c9e021c64c85010b462acc40287fd0aba1f4478e8615023e048c1c4818105ba07cc12783f121592ace22d85a3085e10423ccc45b004a34746658ca508f2063404c88650f6e1ee47a88799156521b6160920b00fe02342318d4f1a76361c436818103e60fc482c8049084e48424f5c2c1088e09bc4f68279241514962828503054a2a2c223844b02e640dc29389eb0a4a09bc13482a713da2d8c90549ed8cb218a24f5c5050a060a9454580e90ce219a4225817102e640dc09c84ff09ee08048cb826b1f8209bc14689eb13da482c64f8cff198e33dc22a8473031a026401288650f6e1ee47a88799193e0804135826d051a0a6c9058ab380e200a402484270b4610424f6c9eb1f82080400e808108ae016c6a48d7f0f1202644368f1d024606041ba81f304d60fc41f5828d20b2012421391f893d733ec8f98d7a8a4b03a422585050a060a940b88173206e149c292813909fe2acc4f583f30cba1b143bc49eba4160a647e089eb13da2b5c56c8081062e35a256cc31719cd2b5e18b8e7c93db0a644f681f30d8a2d6a4f6c3f1063a1abc56d8ad50ed22b5a4f5c6850ce219a40dc871f0d561a745ad81f32352220415a8ff701a627b44f58ad906be27ba4f6c9ed06a602bc57789efa33e03f24f6c9ef071e27b25adc1d916ae3fc44404ab389ee111c32c91f70c52167c144921881d3112c28282a502e205cc81b85270a4a04e427f84f723da2acc1538a9916b603a413591f7051a09bc2cf92152433486467b8cfb193e33fc65a8cc7004a1144217818d0132104440e811ea43347cc6b48d7b1aee007c22b842f221547ce0408dd71d7a38648f98ea8a42f31345f180811765485628284ff09ee352a902d21500fe02345f74d4b8b3e352c9069205242548565e08087173d484e6838087194148160129205010e33b468e8ccb062e063404c8253023e0874907c7c30f6d48160128ca5193a1144217831704a6406e2088f099e6a08726a5c59f00fe02346b78d3b003e0c5c1298d87043a1174697c7c50f22016a54cc6bf0d7213ba280cc990132325a074c44b054a05cc81b91ed16b6) (ReplayFast.packedGroup 6 0x27dc12d8fee988f11c43db87b51ea220ec315859f0822109c21484890072311a7b0c19310e6311c08e84291ec240442259104a4ff49fc04692818112309a93fc029183b30740458c4aa4fb00b4813521b84d643541335105982e427c60150dd803208ba833c09f026d3fbe1a58bdd006a0274224801a863f1aac18f4d2f8cd619e42db4bdd9fde43725ebc6bf01d60d2a17ac3ef05e9045e22e802104fa34bc90d4029801a46ec5f6800d2376022c5eb8307060a1174010840100a210bc8338411100a1ff43e2877b0052486c5ee82592006080408b810b2209419e2cf85a920ce2f7293dc42b0821491e35185b6a2e7009c8b945038046140a8dcc353237142ee01290baa157117c8554ad38d32491a514ca2915a5448e27e9122a3430d7c8d051a38862468a2ffc43f0bfd03a62c780e8a34f0d848d350ef804e43ba849c025212549461e69250a4630eec918453d88ee14f2913c3c1244d47de34691f695bb117456e516988b645a2642c4671909425e230909690d7065c435506b828e41aa81cc45b207210428c8c467232149e63538feaa4ef1a74365527584ee09f461a400d801a020403f8c4a801b0a24925800ca4e73ff40fa400d801a119432d903321b618a410386f90b6d49c67f08410801b02040068c7ca4df05ac895526d8a0a059c29c50ff82ce141487f526b85364222933c4f90a95498624f92669ec300840ae90e51ec24982934c14b24d1486e0108305060216a413e821a990f058c0ca924f079207ba5cdc6ab0b65214615382f88efb1014428400d801a00842008053060e0c1403e8081184e2e6c60d814b24d21edc3d1877d24c200a48138c08973701f40408c27173601fc625800d0042117418382ff060205846368c09093e02e43d288032126168c2d48c8698db409c085816317fe3ff490d400d98da01fc006509582164252934c307060641a2636c081086231b2006c02108ba1004029830705fe0c14015877b0ffa01f40408c271736312c00690ef190f321c78a8c38801b118c2018307060a00842d1842b0019499e1838301003a057405c52658b0614d2931c09f026a3d7c1e9810b242e43b27b5c4311ed549861838301093e02e280bc16b202d451627f9144a2ab3f84247508d82a645525ffcbff009242340254bff806200bc78f887b009d2ff66488bd301022ffa5e8cc8f17fa02045e8525f853601c292ed14300993ec60168fb0a4b710a479d5259889601d292bc44f20ab101c82a514f8276453a92ac40309f211d43e0518d8aa21c72862c50b231904b609690c4a2e745cc208515188024542929c7b3087949460ee8b1aa49f027c097524d897e155a925c2a7210949262a180fea48f02c428b8a40818b1ab4062913ca48b0d7c81b5243895a0c82911c3c12445490643c86c2a47f03ac0db523d89c2032291dc36124731a9c18f5237818205da91ac745225b1a34896523384b208c2918c727245f1b3c387522d8f0646ba915c35711221fe41f24f779eee03da8edd1db008d48a678b821aa44f1b443874fc98cb63f22912c3630d5608ac19152238da21514387521d879a0fe28cac367064145b61b386a1063d36566ca878e9fe31ab40638f929fbf118c02d4f1b86da1d547ef480f8326059481f805f001e110c03a419d831a219478d91fc80d301a4757864318d231ac76c880f010e02340478d8d1a1a3974242802d057a06748de8ccd1eba445c88a8f1f1c463b747708049008e198427d84530ac6109c1b88369091e16447f881f5102a1b7c09c882f0a3d203e239846f1b1a203c768474987be1b9c3a450f3849e42b2666c1931999431e13b8d0c80cb05b4032437386e604d2843c28b00c141c61ef921c807311fc01c887308420604259854aa0cb0d9418e480f807211fc87984310c5e108a154c08f1cb901a60348ed9055210b476842a9855201a4213880f18d231ac23f803908421304027811b20e13bde25e8ef68553363403484271db2203c0278119033f021472e40699db231a463591951a1a421c9128815105e1ed40cf82a91b1a021472e8f5d1dba114c853813902ca05bc7118de509f60264863851f10ca01a43738ee11dca0a1c2c2811920c9067e9118d8d1db2203c6348c6b005a011c0cf916d1cb9067e911819f1b19488e8ca8d0d1db2021472e8f5d24463b72912ced9232a34348438643055236340428e5d1eba3b74229848f244715bc32e8ee4a2db15ac77084830236042483842a9a32a45b4686419fa32a34346348c6b0ac2067c154802d2166075c039508788e611bc6c690871da1488663a851ea32b3b648ca80811b19465676c91950116397290fc27d00b5465608c880f13ed46168c2848ea2db0a1c8b650bd8d423faa0cfced9033e3b842b492211dca3b741f9817303e9067e0cf919509060ba403c504f8066108a407ced9209e39741738c6918d6487c6c6880f0102343256dcf790c81203e6358c69209e397417382ed217a487c6c6847304ba096417886431eba017476e813902ca05bc18e8e231bca04644078adb084e10b402480331da1203e8278e5d05da3d7476e805d02de059471181191bca01846358c6905ce487c6c684730ac2203c2b792211da23b94770802b20c92b6e27d848f102a20bc3da851f20d61b7c1ba839315b542f622984571dba42f4686504f9db20bb417380850116)) (q (ReplayFast.packedGroup 6 0x4a4e9498410a5fb03c405d52f984020a14919460fa496183a5fecffd20052f460b883048c1f06543078bd10042117414180810b461044403879300b620142ae815b20da37ca5e8c1950c1e0204010845d00ae0a0c2d18411100e1e4c02d813925f2058497e8bd117fa471297ecf671df94bee35d8638a5f3008422e82830b461044402855d20db191481ec6e50869146e27c851a8c1f183c010845d0bf628ac20888050aba0654141903d0c8a368281ec4350dca3682307c02108ba17ec5158411032a183c141906c8c1f191c010845d0bf628ac2088f51102e201c3c988050aba0a0c02d843b027215843079033021607d41f682eb207a4422307c02108ba17ec51584110506201c3c9805b0272004400a810b008e0974884443b8c1e10ec24752f7850a09aa97ac17120954bce2d592931e754bbe25f819b0ab141b6010845d100e1e4c02d88050aba056c6998d431a7616ac713c6e50c9610d227bc64b091d0656141906d09ee109c1f9802108ba4bbc2d1842f0856164408c804f03ea4284127825704ba04e402d87910f121e343e28f1d1ea2105424b84ed21e23a44882821717ae002c0d081951dd2219471352f198763a5c6e58bd72246065470744f78cba17ec836842725de28ac27b842f08562fbc6c88591023200cc02790a104ae09741eb8bd71e1513de97783f30042117417d824f085e10ac6b78d910b22046484181f51a7604e427b52ef884e4bb612c90b0a29b1ae435d8776a0db19741f9914d0b22008422e85a30822201c3c9805b027241b28a6c26f10a142ae8a6857a88f712f423d85568bfb00840ae849f215617f484b52eb8a66129e25584a68bfb10fc3c78f3d0f1a3d4422d85fc88db1b8c2364c1b804214cc29c84970272306a974c02121de201c3c992e782b6016a972c05b25c71e347a8927b88ba00842d1927aa5c316443ba51cf893e13e48e743058b1a12b429b41fd860a07f2613c1670a0a309a96fc09d09854056087901485ff11d417f52dd8c924b2a27bc05b0f221f1427b52db87fe168c96552d9885637a2101c4090406006a96bc3090199460e2c29182a5ab179453052d3898613aa968c505026d4b3e35185b8a59b044c25684f49e8f0d841a54c5d98ba30647a38c04a5970a6457b52c99ea24a1a8a8c64722a142ee27d90baa58f160c27f871aa58b05bc06452c39ff210d2960c4271f614afe0b790a8a57b19ac90d52bba1ca20cc95c52ad9e7616ac13f92aca1ff060487f854ca57313ec24f81470a39410e2c8904298e731cc24752b78d7e1aec2ac52b5902a3f5c959c5a3256309e43758434a55f3cec2d58275255b1bac94940d1844e03428e0c49723814aae375814d0a3d4aa625f8ff6856311c415852a782ce07b2952d15521c94a8e06283210d4e14da950cc7308694a7e1e583f689e71ae42794f53805a0464023825b2229184e22d84111ea6184a94ec3df1cdd3c9e24e84991e4d4a6e3b683faa533162c29c529782d201728efd0e5093e054c8ef8802a52b061427e854c9ff70a2c7fd513982d244e2840d143008d049600a8095024904460889080a5272014948c55d086945ce2d59172a51f455479d40a38146006a946c22916b14a2e27284df0a654a261139214a1b3200c18b809921b14a0e38a9282a50f009c8735285888a0182941c5850eed4a06184830d0ce219fc2d98232a4ff040404e80caa4eb096c12a834aa4d3037c1a5412b80ee1124241801b04da01cc072812aa4c300942085255892e10327f7c4710ad6123a6cac5530ee5323612d8fee90e310146468870990710bc6ca412599060492892c29904cd44162158c6e8fdb1fb443050ff8e0e212286bc00b017101962338064a0e349544169030a0cf119c8434fef863608ba7d9c55d0c25152e0c284fd0a953d860a9849f21ad0bfe02a82fe9e0b142c8334e77879a0fd2095c3d3025606c26cac42b1a2133360aa815b1b7d32360168ff49903112c221853b09ae14e263ec15502c239a262dc17f20ce05ea623c45d0042052c62381a99e7e016a01ac0350351311e27d814b0a3d30d62238628984f064c0994c1d82c2056c6e04c1b80b63f1c2074c17a1ca20748e64c03a1ca3f1c84b4b998512189a568c5510aa613ba4fbc09d020603ba429c5630ade39da212c6bd08490c1e221862885ff13f43e042b789fa06140904123861e0c2c09a411781ca037c06440298ad615d4782400d801a045c5f6808d022e00a4006828917c1045e15b8465022e02341839280822f00a414682ff02460adc0148289022e056c0a48c0310a6305a17fc28918690ade15b808d011227dc61342b785fe0adc144802885ff00a4091c289183900a6006812317da00a40068123011a2f82091c2ff08ca49fc091808d060d1ee602d8d9507550c1e183830308ba008413b911719021ee460d814909fa2b423dcc307060211740108853181243fc0ad80b9224a016a091c02924fe0bfc2328307060611740108c4b222e316c6668c17029213f409187b9188e1e3c378805b24ea080490d42ffa4fe0bfc04689f786060c0422e802118fa058413b805b0f221e243c687eb1e3a1e8c83883ab24d2498464683db183630242c8819302c63eca17fd27f00520ade6298c4b02c22e6417f845d00423d8460b92690f6e1ee43d1878f24c2016c60192750216422410082b3056e) (q (ReplayFast.packedGroup 6 0x2d4e37b910e96931bdc94c43059ece05c4186923b060928f624086410c761c543304a3b832e1c122cdc589211d091e123859b0b8d28e61a980af063128a613b827d1cf5289e5138a29147a28e41c28a3a947b0e5c1c58a3c96732d4c5a48b390e622e1a5a4c72f0e8e2d225a9c7430e821ca459e40e181be038403a49f993f2136c5a94ba580ee0f5c03a4b1f88ca1bdc4f64b138926039c0524b0f9756318a19ec497017100e619e803901022c4c5878bf896272ee401c8021011a11445d591bb18be00b488b9339183221cc9a98c37266a1e347a88b132022060462e902726ae109c8e04b13977211448dd8039011a317c4398c37175600b499c8c19266a1e347a8847f21de3122439c30b10bd0c3e2248076861b05c4087911280730cf45898b9f17560c341858309061e00b488b8bcb00722e94085902725ae032400d817108922f1c808856309ae07644a98969070625f201ccbab067a2c4c5cf911717962ea4238802d26722e9c5dc8099028a2c7c213848908522ef44398039030220ec3da811e963f0cf45dc802516262e7c8dd8bb3179e1144185885f26962ebc137831704a63c22589c33d179e019c587d34710d90cf65dc8bab26b6021c7ae92730cfa19c419d8339065e1a0419e830b061212c45f18c1318be324c985849f18821c0c18b8b1f161e1b9c1c48c9507e62c4a9adcbe321922fe2939c16f184d3ce6184830f021649ca5dccc691e72310c0468be317713ce614a91bb177202045f44c2786120c3c79c4ba986760ce4197833d061613e427e8bc7184e2ea282dc48120b54b16184830f25894d66232919aa6af042c96b535582ca017a9a9c26f26954ce6185830f26714406186830b22012eae5d5808f010e43245ec535186160c2416d8959070625ba9a7c6210b714d36145934b861a0c2c1354be3861a0c2c5f14b1187360e245884be3851e09aa5d5d34f269a02145f1808126962eaa9a7d1bb17c54d365f18bd901162e7c9a5c30d216d4c2e148930aa65b008c9965303861a0c2c981534985264c2a9a3c30d06160a24135530b84b24c2a9a2c46520f942d6186830f080a42d25f1d0c917c54d0e2568c1f82264b5a5f1cbe3010a307a9a0c46108ba3b5299fc6ab0d053c0677e85671e0120fe22d883ea67b10a48954af988ba2be2207d301081d4a8e1b292a2882b10543c65171890645c21d8c151062e09fc37283b10fda10d2986c01d26194cee40c848e8a97152c8a75339832601d42258136a66f11542298edca66b052490fc01f243d20fe23184551a0d1ef622a8fee8a97152c3de883e954b16945525333922a083c49153318cf61bf2997c02302a20c5c059532d862e086a914c15b062e48a402d4c15885e10ac7484c13982a304c1a55329885e10ac7754035890600d25d4cba9174e0d2a923c409088a18a49238626882b3d4420a53278ae2158c6704af988a2116468d4af5a0ca013a552caf5154a176457c4f09a50e16a478453238ca22c52990c1190b2242826dac14902c236d298acb1b008d38d62db86ab0d5238d2964d2c90f19498e127804e805315c401452198ae63be27b9c6731ee512a60b081551ac1028625480a10195345690c93272256117401080811a2a37c40ad93149a2b0204895932308ba00849318d15262b016c3c68f5108224a1c2cf9314a4c7322c64493209ed700cc7b55219a2564c9c22e802124321e347a884110b3e4be451552199b3e2fec5fc805b011604e40ad8161029235946a08da51aa6486463685050086498a993d3290102492c993507f84b2080483f92f8a65716f47a25329a25609f49258d74a5fb096463d823720060c4497e409d813a06da993c27d22563a625adc25916b54c96040807d1b7d4c8e040807d1cd946668cc921aa64305c45fe8f66a63f1b4c98ec69b0dfd499627f817124c94c6622e8021035305840d49318a6371ec407c53198dce41228e2c1851a9d2ff60858bfd23894c5e3738522a62b4be474c5313813e49ce0b180c8a3e7060c8f952198216011c939810b2432412a89fc10121592d6e0238ffd05f919d6142825926164be4100822f191a1aac2d98675081219e490d8267013e0a8c5ad512ba3760a0c22e80212256055489f512b8506065422e802100ae4c4c2d18411100e1e4c02d8139199a06ac8958c7ca25f012c897804ea6270a0c0ca845d0042168c208880701021e4c02d813902c205240ad8d611a8a44ac6985311879e18f2987d16d01994c261559308a5af0c3c96b530d829e016a985c309061a08ba984c2af06954c1e15382f6a60b02046ab4f4786123d1a981c2a704d94bfe153863c87631b941f083b0a20b10bc8824195a3760652866c161029238aa836c26f20653f1e37292f28c2716ac3094b158ad2123a430c45d212e3f1c849460f88f21f020cad24b0329085e7c08232832b183c213819525fe085c2158119219a3bb22fec49f1639085e981824f25fe168c141860f0042117408c85fd20da216c43087c31ea21e4c10b821d22d2016c0fb8317027205848238ded162a40ca978c2eb03e917f6981825d04ae4bfc2d185fb07fe0a0c30785fd0c8a0bac1788af68bfb04642d1842708ba35bc21586451d2211f40199159210610846e592f10bfa07cc2c68e94a607183c21390b0a603200c3d280baa5234a443c852ff885e183a89ec6ab2279) (ReplayFast.packedGroup 6 0x4a8c786813926b64db4097536fa4ae346a9b6c01504d93c3602f8443088e01e40998daf9b5e4db4786936f010e37b29b7cf0d028a021c715536d9bb2051470d4dafa6da3c34043815f029a36ba9b6c15f029a36ca9b5c161029a331a9b4c443088e156a5c9c36526ca2e4a9b3d36506ca0f2c5c9c3f517263d1a124c1dd079a06c205ec3cb04923d1a052c365017a02929b2c11306ca0c8435592f920c94d762338f4aa6b704e495187d8a69705540a48e00a25f07fc1184a69888a113429a4a678a8e03fa526c87b225d292635c86bb0edd28fe37386e51db9107e20f8494945b293451f8393145928765248a67143a174450f4a678bd6299a524ca2114d617545344a15942a175c2f78a1c942b28542ec8a48892b12549a0c6dd0d054cee30b85b2a5a31aec1e78f469f7b0c8433684310b8d36d620285c69497292c51085db14d1186630c846a972719a40878320971b11f431e4ac9818205fa562c59f15922b12565c07d1f792b1e68f8085195505de0bf92d102ed1f6656387d9195e053465d47d9828a1f62563c15b1b692b0e50a85e514952abe5618aae814b0c8433780a495872b0c2e685e70bc62b2a561cac30bae176c5634ac3958617bc5c64b8f803209b2564c5e50bba242a562c90d13b217844e5412b958a2e4c5c78ac9171900de102803702554ce60ac827f0dd62e2a841d0832593044c8325083879204641b283f504020a140899082985f30bc5d68159179130be0b08155185d4ade36b91a8a4cb483465a525799fa021c6535213a4ae47ee909808d23f5495e67b8ea9010235da8dac45f08c63422863c279218d2956375815f093e295286cc4d30846130a841c36506421aac9194225844a0c7a7e2c4f90ac63f1280ec04f217240748da50298dc641227e2c15d08ae0074214849f238d3b3625692649d971174208450d851a217c10086270c5216c42d791990dae4154341850d089d3b067bc8638888311048c287c10aba1ff4305851508193ae615382689d0b089c91c4e538b564d7270fc3170009097601081612215087608c90b104ba095c10e81a103362f5c279887a843b046495b81f31ffa012210ac52d0e01001610e800504291b6e36d921a9717116c79d8613100610fc8144613804e184a585c66b0cf216e24f4cb0b00d62a8a433c8670386073c4f44ac98baa2b1a562ce1f17162b142e58ac8971717942ec8b8a9c3f17ac2e885dd1585377e368870c9a07340c72185a91cb9340e2d185a51c71018e760934b26723f146ef8d03010a394c99c80631d963f146ef90c502de387c7668eb921b242a47424ecd80c645647654ec79e7a4cea758c6f10df2495a6c1c19b034249d2031cfc51bbe360c729806321063ae26c1ceb12682360a758c06310e23ae2681c7df1d8d018e9b28ec100c64d6c7294063902a4b246818fc51bbe05bc7ae80631d623b1c76684290c8e0ac29b2cfc51bbe4b246818eb126ca394c0b78ec10ffe4d9a9add0c926b54d9696493651a054d9e031805d1d9a496c1458e84a6cb3f146ef87df1d8e20bc81890f51d994d8e18684ad02e2163493f80a109863e042775361879a0fda9adc0851b053f167e28eb0a6af12148f640b5813200940a180b523d13f167e2934ba192360a7e2cfc51ca64d060428ec0a22304648884fc59f8a3b1c7ae93399a064b2676090c9267143c6964921e9f8b3b047e28ecb21e2394c217908ca1e33f14765856326b64d0421490f11d714d067e28ecb09f24ae624f8459004a057c8e34fc5a572057c7e252b99ca64d2c87288031e7a3b0404285711b064ae48a48e1e9f8b4d5c76093411f8a046485c935f1c3e065c81f53579f8a109c2c3811926c13f166818fc526ad4d6e24f802502be13e4213845926b54d869af918f1c3d4d7e87288031e7a1e943fe8f1d093e116401284fb013247427e2d1171f8a360a9a0c42926814d761408414a6b7471c2b18ec0a6af3b04729808b1a054d2e8ac8eb908523b029a3c04f009600c48a15341a2b23ae299cc0811b0543668648d83010a02046818eb10852394c27d8453029a43646ef8f5902de11a402e8ecd04de496c375880325e63cf4246851ea1b3053401390e5093e43628b9c45b22e548e61b19238978f090c5e3524386ce490a99bc3cd03c206d2985c22722d94bde3fa87ad25c303dc05383209f9716447e54b3b8e5a2cea20ac45d08292d4e2328b5285ff100c17f52b988b24ae295dc45925750ac622982b0a5af076473b48538ae2214a85dc4592175452e04f914a94731a6451c52c788a24cda94cc4572681496610092f6a477068496349f7805e27da849c459212530a65d58c28991300e46445047804e411a904c42b1a29133e267855ea13f00b40c99259213d47062de8715090218da8dac04f2172442411380c89f970fc47e55001890240028cfc3f325c1444e3c4878d10123d4429e85c90821443e0b790a6a11f05bc8674f6182de017264ac485206a0aec0088013089e01e4096826c9927324c77286531d5d324e32486451d6131760b0921e9893065c0be4c41888e110c8fe919f23b130662d28ce89827003c0254bf9850648225e7c42b18052f2e1e583d703e52f1e1eb8bd696771c843958b3a977b0b941b4929e882b008420a805a97730a0413d8e7a9767168c2d48cf2975f0b9c8da4ba988b23d825d3c2431fed))))) (q (q (q (ReplayFast.packedGroup 6 0x208c3614b2d86da3ed2099c3f9243a0f240994b2987ae430a564c3d724d12b0e24880af09492b0651c8f7d16bd14262848554957b074424491b29573074c1dd873301f21c3c44387a8956f035c07e45478a8e0f1c533922f155f20a444745f18d424652191c6a106ce0c8a076c0ed0be12aae17583fa838303540e08b5e81f7035c07d4aa981ae124405784bb1efe03ea553c4511e6d2a861f9859a953f188c14985b694fb0a1c53e4a9d862e2ca254dd3030bf92a5685a8c6e94bb1c5444145fd8bfa30dc1858ef314b91a0632280628bfb2974104867f0ce22f8c62f8c430b7216ac2fe8bab189917f662182090ce21a041848f5d24e6315460284b11a9617f2548c1e100e911a69a98468950b159c9334a7b8e422622538cbc1011230a2234c46914cb4324981886c88d319fc338833b06720cbc85a85c714ca17ec14a84690cb23d5401c80611f6a0fdc12f8c3b189a323c30d83df04a62aac55385cb155129966448a650c8629c253cc5d7139529c65388a79010e44047ae90b50cfe19c43408beb17ea10b42d9927317d22f5425885a3093e26845a58ff500864a0455c825317bd29e67ae90b518fe19fc338868106160c242d9927318c6302c25891050b46439424f8805163a2cb42ae838f086929c65d58c29010643245f74a65a606198432e8c4d17563d7462a8bab18be19fc33886810612310c93985b30962168c602849f163a4d346a54a5da20221b252cc55307b203ac38e867b0985294e1e180d50fb528362b785731cad165e5068596844739c41118d2294a3021464f4a47880e111429c84b0946b28d465893251a6128d651a8c97010a32e251ad325011634ea519c6dd20a928b622286290b712896272804a943b3684656808b1acd28661e582e907f9285e0129093093e4c0250accc91a12051c65b4a0d941a30840468c2a9427023476c461984b21862508d0c92415283e74185a31cf52836044808b18a121be0458d5a904f021464e466d84aa44ba30ccc7b0095165e5d68bb7011e2f1224accdf1a360214653441f997637b40468dd8844702241114365888a18aa112c08b011a02046ac422381163aea09bc1e90eda0ff2097d0c91af900fe1b29365007e0cfc062c11907e902962a283c7245d01ce4138578808312346bd403f86ca297409b82230cda02940978b93079a4d9c9689365018a0d9453c803f00e6110c2228041044a01ec31e8a590a6e28649b48a11092a284c5118a0d142e289428a806b1b4501061b280c521064b445c98343025e04dc05282230cda29e49b2803f00e61114223841f0b2e0104523459786ca031484192d117260d0c0978137014a088c3368a7926ca00fc0398445088e107c9b3831f22be28b427285370c3229ea20fc309084e21bc50a86ab044a3dec2cb841e807f0d9412f803f008a08ac11082030bda178c46a801a8bdb233c00d4203918e006a039ca79026e088c336812f17260f341a1936726ca031418485ed14b214dc101886f1432291c0208073142212545098a23141a285c39b851500d607146d38ff71ac112562f28a651466283c528851500d61252508ca5314e228d45088a210a2a12561648d7c840704dc53c80a517260d0c9689083143a01041b286ab063e0314184822504061134269849494e711243204a1d86ca1aac190915f26ca29e409b82230cda04bc50a8f8713da29ca2f6c137044619b4097936706ca17b453d831e8bdb04bc09b82230cda17b450e83651f7a29e4968936509ca1dbc5394a7ba5a208ac50e8b8d1ef51f2e3e5829c94f3044c7d24a25944a15145064a5d8d42297253ac22704bd29ce08783fa94bb044c190466d83c648da111c137014a4d94062866d08ce29740f192791fd603041fd866f0d4241942c5914522661134539801b04460182539c03300824b4a52ec66d08ce1f7c52e4a4b86ba40da336d3650cda04641fd466d822619b250aca1514952846508806b146921be43785e7220521be53185ef143519b61b2813706122e4c1a18ff710de029483283210cda1a843558a5d088a29cc02e8227009600cc5574a738082006c111805c94bb415c832486f818205e209bcb93079a4d9c841886f088e4db409b486f97260f341d9936725a24d9484190a5018241947f586ab0d42078c1fd886f0eda13942c58ac900c2089c2f6486f8182419438f8feb0d561a8433686850cde49e40628a5d15923d54030822710de010421884d300e6171c2ac8a7314f229d453d8aa10b9e2a7253ccb87158217945bf4a75838a3c3453b85430ac62ddc3758e6c94e72a1444688790f9a29cc53a81c50a8a29de7358e4f010e358a53aca7514f22a6a53ac6c306ba29d42e58a7694e72a7c5488a950bca29ca54fca9f0d860d7455b8a6715792a7e5ba8a6716dd29e653c85cf153d2a168d2870d0e221b445428b310a862cba437c4eb1826012c09b80330a1621ba557c5c7155d2976282853294b307a494d4a479586291a50cca5d14b2179450c50a5a6ce420c5c983cd249e3ffc832412f97260f349b392d126ca420c09c812f03d20fec3b690a50266112c31e50a586ca420c9b29367025e07a41fd876d0eca43ac85292c906ca457c9b2812f03d20fec3b6876b044e13942f650eb8fd22204875915f08ca18a2097c113025d3c367268e69010e3582097d36502722e4c1e693672106) (ReplayFast.packedGroup 6 0x1b5c8d4812d07920c2c1d18aed1f0e2ad41b482eb1f2e0fdc90b87631e222d9c2e88b609f0f293c360839916660e3459583a716d60e8c5768f8716ba18843518fed0ec617ac5b34fb983c641327cbc36905d60fd27c3c5e516d13dfe1e582e107e93df6595826315d93c861318b069c5702c4056889e9c0b3ee40ad8cd902763322529c6b514a501ce03986c294a708fc5294dfd8c6e092c31e4d51a2b234125ecc65d25fd2e2638a865d219613443bb4b87848e171c204801a8493037c1244ae79dba16947444ae395c62b9a279c6bf09e52cf627d814d04fe4b0c28f4b0384da399c9294ac984862b222e1c4310b86413a0a1c15d028638ac0468e1b237602046a84b018b4a10d257fcb8717121ce459e4331866a0cc40da4ae581be0f647884ae395fe2b943908ae295ff1cb43938afe95cf2c0c57387391601171614582010b8a3fea257cbd91aca111479084af1bfa3812790cdff0032359c1fa8dff00263f6a758c3f5209a3f62701c0191acf0f241e5826c97b3356c2028d5d1e420a3c64d8dff1abe359c2cf8e0317b20d94177808d1ab12f66701859f1bfe356c00c8bdb17b21ee430e83fb05e208c47584e038b3e37fc6ad844517b62f6431386230f720fec1498eb09acf357c6ad828f193611740108445081211245ed8bd90822201c3c98d671c06189c87c826f0952016a701c28f1936196c1124d679ab60a3c64d845d004210447a888171abe359c7be861b1c0608926b3c4051aba11bc6ad828f19361174204840717b62f643dc86a31ace1a0c37886511ac215bc2474f7d9ab60a3c64d845d0042104440387931abe37fc2268445002618a4137808d00b63564175804700964a2c254428f851e4a126ffcd5f1bfe356400c8f7d051240ca7bec445095e451c64d4dff9efe3df46ad8dff1aae009c2288175088a023464d82d70caa0b4c030901b051e35941cd92f29eff356c6ff8eb18b52355a703c013009537fe7038eb11ab20a2c6ff8c9a9d630a4c14884af1935381e7038175250a326c7be8f7f1d62356425782fd0c2e380a7bfc59f1ab611740108411100e1e4c00b822b04b2356413b891b122a016c0228139113603240558d309d6309dc16b88f49c0f05d47038c9b05164a12703c0191c0e09bc13b92331ab1381e7038f7f0526356475883df1acd3dfe22284090032101449182310c4e18ac122908b124a172c4944eb197b62f643dc828d06c9381e2578e069bff02346af44af9ab63df468a41759bfe326c0ba8d65095e37f4703c2251abd37fe0ba84af1bfe25fc14583fe9bff05d46b284af1ab616ac1458d569bfb356c7be8dfc895f05d46b284451c0e24620bac44d088a00642248bdb17b205d448c8dff1ab209dc64d84af04e21ee46ab850d04d6185c75886d71f1a08d26ffc17513db0064819417582ea0a246ac417582ea2f6c5ec861d0f72260c6b386571abd05d60ba8659130619546af47b98dda1bcc82a44af82ea12bc6ab828f02ea111431489190cbe09c46ac44af888a0a5c4f641759ace37fc37286e71aca35847bf8d5907f60f7c7c384af074e23143dc829702ea355c18b8d308f73359c1d3826f0dca35946ad8c9b0042117402d878d1ea21ee41468d5694f7138c4bb47b99ab6326c22e840521de3572257cf8704de359c7bf8d5907be0fec6ff86e51aca356c2028d5d095e25841ca828f1936008422e805b0f1a3d4414690ef1aad12be6b38f7f1ab20f7c1fd894b1f0e09bc6ff86e71ac21b946b28d5b089a1114204840706ea0a3c64d802108ba1ee409c815b0a7634c425792431ede29ea7c3cd671efe35641ef83fb1bfe1b9c6b0891904ee0ea41d28393193623144a5896102da46442f88e6714f729ec4c24f7f9ace37fc3728d65088a0a247004e0987923d026ffcd5b1bfe38247be8dfd051235927becd5b080a3574790c4291abd3826222892b1c063594703c2831c0b018464d4e03888a380632d86289bff359c6ac83fb07be261a6fed12b050e326a6d6c8031e7a20142ae815f0dd614846b1c43f0c15352e27c86e3224d0c8635383209a8b026427d849f21ca1ff44018f1d0f4a3cf48e840c181824192661c0e321b109867b1826104cd323e1e681b498df10bc8a84c5fa16e0a9c62aceb902ca3136123860c88831004229844098770b8c03b4c3788be1b8c9619028843b161c10e461984b21864792804f045e1aac7f54c1382621f62602c2a321f92fd67e98d5897c72f8c8648d6497c7021c7364bd5810e35925b7c0ed13ed17fe1b48a188b8b438c11a41b1974a06c2289c5131c05108e01e85c50845144e2898dff010e43246a245139c062f5470191bb1a8a020466182951c0e191c5b78dfd0b4a11545f18dad08e6014c7008401250e20143fe8f510aba205c2478bf504de018402e8467027238142ff85130f812fd670191bb1a8a020466182951c0e1154323847316de37f470092871ea2205c24783ff0b4a0a1c8a38af708ce1974702856f1c112f8e7008be316de37f48dd8d451c06020466182950fbe381c7028beb8c8e4ab25f4c6eb25e52f8e7018bd5885e38025b7d1bb1a8a380c5ea8b6e97bf00cc2188f2097ab433c7a58467171b2e340bc4b93853631025c6c2950ce92dde7bc826c96eb10ac8954b6f8102330a5a5d0c90449183e029860e96633e5c8964b2f8e964672411c68b14ce)) (q (ReplayFast.packedGroup 6 0x11247c49007048a196c1bfc63b01bb0b7c92340b58a4a018c8168d21032a3c0c1bf8a9b01ba1bc422e84ab1c621014226844500261634299849716c602d460d80f104fa400c74d4b6388563bb206ecc91089a1114204905501ba163497544ab9e063244226844502ce2d8c82a80dd095614ea5b1c44d16c50dfe2928063205a34840ca8f03080a3bb454d8efd20ca2f3c64884450032101c224826f04fa3a6c84292590a1a0dfc17391f90461419677e84051dda38c42158fd2a05b14947fac063088a451a7f6c53f09853fae00990769fcf49141af80d71f313b8e03f8da08a4b3fac2228013089210147f38edb1da6343c32a842d010e3d749aa805f1eb2363c76f8e250272379c03a91890132060477191350a4a0ac27f3c405088a3fb4009842f010e3f9c81a8cac9fcf11147ae93551eb243247f34fed9a423bb47ae935500be3d642158efd1c6204e49af8df29fd7004c046807f206a36827f3cd431b4e3f4c6aa4fdb8b4636b27e9c14526bd3ef635185b29f7723144b08395130d0bd643d82f49f4f2b7441f80689ef7035c1af8fa70d85125668d8cdf092a023c8dd8cfc9eef056c90f4f218a0a4d12337c66f266130768d880f696070a9c5814b6b8b063d925b3c56f262d2d8e23286f11fcd16c629980c70a7116be2d785b113d618a25aec45909f215948b74b1588e22c525aacaf91a3a346c65c84f90aca127c8b74b5188e24c8a5a7cdf70ad237d2599c65100c5050e0a18fbb1bc52cb622c916e965711648ef45378a6e05540ac815119752c666fe8f7b0c6d2bb622c91cb212513ae35c84ea95a70d5c7bb83e4959316dc14985b2956b0ae48924a8f8c3a1d743804a4f86de2b224fdc6d30d361d2c37e48218a82221c7b4922f0656480a3b5c52f21a519b61b482f11fa918963b1836105d24a7a2acc087008e00b464d4537983a32c40af8cde894b1b5c3814487928a1ce44a140a3805e028a07dc49101f6121c25241c183a203f20c8c6870e6e1b0a083c2ef07f5038e1e582e507f90106083804101c627ec1b681d1037e2d54547876b2439041e02080e316c61d7c5b5810716320e3c1d28b2b15da0f247cb804e820f2d8c3b48b670ebe2dac020836d22da041c1fa83c916560e4c576822d044e2ad45ae4107a2da2d8c3b58b550ed22d9c3af8b6b00820fa40838f9704562bb43128607091a39b2083cb6307d20c24071836d0d722ac2020c04103822c640838511062a13640f3876b169e293c28c819116d5010607181c116320c540208b2c838345b4071804f01c6089c11583090d720124336802f1fee3e02083c315020e2cb20dec8210f6203da0c8c6ff071a0642083c1b901c627ec18a871f0ebe16443b48b6b16aa2d9c246857d108a1eb40838a4f074e2c640de8f92820f1c7c0dc859116aa1da45b3848d0afa21143d6875f16d60fcc07189fb03b22a3c29b85f116320e941c781c115da2cac5a78107098e2d442ac85431d7914de0dc81bd814e03da083c2cd1e41040e6eb81711d75038e07181dd151e078c52784e716aa1354270810716a22d3c01f9249163220947d58ad281c7139c5aa8b33163242f401f8a4f01be038c547855916a2150c0de84e102062d3c7d285170a6e39c25b1c31516592cce18a8b3316c31d7c5964b3396662daa5abc7690d952cce35c838f16662cac18583c9268d2ad62f08ab496670e941c783a715da2cac52782eb160f0f247dc4aab81ae2d7a18ac69d16ba1a8458c869f169e1a6c5b5866b0d8a1b1c18a89fb1fa62ccc1d2838f074e2bb45958a4f07922d5c1fc8f11151e06e455a8fbd041e2b0218ac6a116321a6c5b5831507362cca18ac69f169e1a8458c8fdb151e1a6c5b586c509ce2d5428a84d516a21a147de8b630162293c92488290d6e0c045b081e3160e0f0c18a83a5065a2bb411d8aab15693f6e3628fd324a22cca7e9c69b16d61a841cd8b189f7b035406d89fb09aa2d425b0cf8116321ae41e5836d165a19c434f869d169e2d8455a82e504860ff41a5825f1e3e06e40698209158227ea5b0cb5d0bc2173c5b3862f16c13e1e310902c9efb073c07b4b698ff204b23bac52f0b750e8e06b8ac083231b5c595412d85960edc1f2404196aa1c7c0dc89fb06a601045b4912d10fa1e0c8d780f7151e02ac7de8a4e808301045e5804f04861ae41b8812d03e6064423491e5069506460f98b3316ce1dd416d8a9b069606448bb8383165504b63af8b6b071e0e947be40418e3e06e44fd804f160e01040968b3303ea0d5c16583b707ca1fd443c87ad07462c648968b6901fa03dc06b80af16a2131c5a743a38e3e2ccc1ab82cb076e0f943fa87ad07460d8c3b986a125c10e8e74291e315da0e14595412d809e0da41f583f303b2293c0968aed00ba0b1402c8a9b176e0e8c1d4905916322dac8138fa480832c1c38f81b913f62a3c0f681f321423e1c44980d500d62c640208ff10ed22d3c5b4924506be3e627dec1d916660e0c1cd8b2b23c62daa7c3cb070e3e06e44fd8353151e07cc44990a101aa01ac020876916d23e64896404196aa2d9c1668040825b013c80e8a4f25122c641c68399074e2cac5998b6b07923c447cb812d0eca07b2788c36905d60fda096ca4f071a0e641d383a316562ccc5b58aed079204b45b4836d0ebe1a6c1fb82891fd904b6527839916660e3459583a716d6) (q (ReplayFast.packedGroup 6 0xafc07185bd016a187414b85cb139a1ce48ef897e852f0afc51482270c3a46f414b859593be0e6c4ad4297a37a0afc51482270c3a038c14b89cd06330e6c4aa4297857e1b2c34291bd06fe28a411382970c3a082407185fb002611242e685950b5a21343c2928106314a161cd894c86331b2c34f8685016a0c648ca872713350c6605a84e309d243e41a7839b063226a405788b4a37b16f415f8a2923be089c10480e3130a25fc2e685952379477e5de8fad14e546f61bf85fb08921b2c342869f0b5a21343c291bd1e362ef432051bd929625dc4bc8a3909d2228a8cac9cd0b9a26628a2c9290b96248a514c37f057e038c8a280b5002611248ca85cb237a2614147921300ee18c44f0872713be18745148928a37b0dfc8de519586fe02d44e5919512fe46f61b48f4f04bd46562228739139a18740308a29124529e68ca8a79132146562e691dea28b0dfc15f80e306e2097c19f8baf0d961a7c335868521163e042de80b5088a004c2248017080a29cc38e9145250a4a8c8de895525864c3c45682cf232a296403d52c38232139c50689baa37b17344a691bd114a04642738a0d131d46f600b80f1261e46f48ca52a3931617344d052858d961a7c22291451f0202d422680130892005c02284e309a201dc9878557250a4a8c8ca899f13521cfc506921312f2076402f52a3888a25744a992130e7e283402f81d912954a1622288b51156484c39f8a0d00be07644515195815e37846e98899810e34da167c955134222b44d780fb86a603ea15fc0e3057e187416785cf0bb2176c4e689cb13223e0426e895513420d4434984d109d226bc07d88ac859f006448385cd0b9623fc48684dd1f0208cc47c8901121e1134222801709c613a42998905261e226428a80af1bc50afe071837f00320d9411882bf059e241c2e5890d1f023dd447c836d072e23f2167c5cf0bb2272c7c08f7512aa0db4105897f059e39ea15fc9230b9e23d2071c5bd06fe02d422280130892186c30b80e324a6465403082bf121e243439089112503484c88ac63100ed0afe234801308920b44622921300ee0af415f908095c702bc6e440fb815e03ea071cae324ee185c30d837f002611247aa928108d218c4071825b0bff33dc6228ea92426022c88a8e4681c702d4009844901c6277c49489e123f60b4c3928075130a27040f085fe81c702d4009844904b64a1449589e323f60b4c3958075130e270c0f080e2a50b02d400984490e421ce439b89c5131247ec54880e295c70dfc93b86170c3616f405a844508924a143208bbd15c64a6e0308a29945233dc1388ce8a50b111400984490c620184940c077242549a64cb89990e42266a933c487126546468c8890ea4b313940235253881200648db869d0b6d493e00985cd0b96173c47f890d246f13a402351df8b96265a286c4490a19474600c8f81236749dc11745258a4a46c64ec89d120cb17644854a9f9282250c39a894486ff0dfc224865b23de111420484051f021d6c7cd833306e21b1c2e390551f9218dc3698a9e9f93111420490dd0b6e189a7cdc4451eea3ed434e86228eb70cbc3388fb486ff112432d932b080a0b0454d84490cb647bc1bf875b1f362c623adc4450cb62e621bfc0b505822a6c3ad865b088a102422484050c52188c86990651632171c1e7833306fe0fe23adc4490cb647bc05a8445081210144e882450b8e2b14199833f1bfa27247cd8fc9225e434c697875b0b0e0fe27cdc4450812112478786d31f3545be8b789d4a32b24a449285d911e9464647e8739121945be4e987391301450e8a19002a2bf25dc4cb8739133128365068ed50aea3962869d0d313b6276439c8982a2a3004c22482e100ed44be88189c113861cd44df5127851218a2892c8d711a61cd446a5103a206276c3a089dea2071cec39b89d8a1f3254c399895ea1d715cc4be50d9a1b21cc43a189e0a1c7438c398873d13c5438e4ee872713b543664c487291309434e86989870e6a2612869c7430e7a277a865c7431381430e92386d323f142f683b8d20a16b004c02444cf889a1124267855a8a4b102485a89090bc217ac4e3852513a542d620485d10baa17244868525120d42962e885d5121942862048013080a09142e38047067e092c58d82faa0cb190c224863b13a60b7c2f589088a4b1a7456440b58a4a02d483b9064a1071a9c1194c3b8026112461d5077a0ee28748dd8063011e023467250778102021467250658a4a02d46908e6f011201f403191bb143914962228061050e149405a8e6f00c643240418da0a05b0a541fd5007862e406a7fac94b1fd70e3c4b04eed9392241c2f589ca8a4b14947fa4c9199220e141c4892a992324641c9898698372f3c48c838b12952f3e1c2838312292d8e451838511351bc67bd841a8a4b02d404790c901bb021c25740b5816a03748168d0e81bb149403180b52376363c0408eda816b14940318445228e1bc405a84511fd61494031801900263e2412c8cf50b524a1c06e83ff1a5a191c8ea89c88de33fac2928a9b00c6004c8378d1506ff112432d91ef0812004c2028f891e2a09141bf44ab85be18ea06ec52500c6196c292806301ba46ec65640dd8ffa20242028d1917a63fac2928a9b00c6004c224853d0b7a18ec7c48f1501b902d605a8df30a4a018c8168d21032a3c0c20284090026) (ReplayFast.packedGroup 6 0x3a2c45a81e5222a18c42438dff11e20f6406f855103694456009844922293a2e0788ae28d2f434c060869715c7004c0234697888a4a2417682991eb21892263cb0f269a4d4c3eb916d0fae257426386cb01c62b0c4e680170d3e26a434b88b515c64c3c05785a51bc91a5e204840509d209144cc85cd13a9131e4ae80e31586273434b890f041e3a2426380b5089a112427389c309aa15942b98e8b1c72075c2ab44c7880e22d457184c70d3e12c44db80a701ae46e2571c8b5002e26a49878ae2958710249aa47d781c610243eb881f8d3a16ca3ebc209003227347c0895d04661a5c8ca89c309b226a427388b514721f5c40f84cd158626da8cac0b5081210143a3873313b6278c365824505da1a7c4ea8631128a4d6c2749194a6b726a44ae8017116a033405782cb1ba54d4e00c935323a23e0411a5353a2da4d4a9aac69d0b714d4e9a6892b072e25729a6c0e30e013a360348e8d0422249a9a2c0cb0be12c3e5879344a68f038c51f80b49bff070c0358dfe961f0b0c46280b5089a005c9a38b0f11aa1d143968743119a236446986bb1e261b4c234813120aa399c353934c961f0b0c462934701c602d458788cd0e6627ec46c4b0f858623149a3869b0d72005c29484e70196163458790550be21b5c9a6c8c10706230a9a3c0b5089a111429c88d70a761ce426c88d4a68b038c05a8701147e235a999c9d913ba1c844ed53318e562762841c0190d46420a988c44907964c42995c9710e6a25ca991c60312454c760b4816b07f248741e48c5aa62f111402f53038796099a980c9290e6a249a975c445020e0182970c0d515814b4e2a88f78a5a3006413552c9992638160a1858d1c09324e00b80c909b6033a161c0190586324c94dc2ef05d2099a649c0e30cc20b0e05a80e324a64a6c161828719254a6e1618c9322a20b8417580e3016a4a6c4ed86e5258734346c680811db14a6e224863d0da627ec37e92818d463bb2649c9ed0587038c64983fb2502004c90982c3177a3e22509ca131a194a0607180b51eba1c0451f89daa4a719143288ed8a3f3243c4cc85e7139946c64e4860913b53bb65628eec942b1024202833306d2171c8d84143828628528dec1e3008d45168a291bd138a1c844e151bd8e561cdc4f1514593be278439289c09523004c2248a90a187269c4d2872913550b461688918841b4ccc105820d12a942964c380b5080a434c4c18f830e7626044be8419099a25ea832cf6f04d53f267e489e30e66270a7e4c73f0e4e27127cdc73f0e8a277a163c2c713be1d144e14f8d920a1d1c399890b0c6224427bac9e10e4e277a7a7c6b9088a102422486d71e1e4c72701c93305b6250259dc06b1aed18961ef83e11c8d17fe485836913050dfe93b9252861f1cdc4be42c78e721cfc4e042c380260c3a15fce0307ed03ee1e4826c81c70dfc07182bf01f60b1c30e86170bfe102400c840513a6272c49482450c5e24341188943041a0b0c73d45ff857e0b1c30b861d08d2038c1bf84450812006422485ff0bca189435d86d31e1e3e3411a862d088a4a6c49246258c2e187405a8aff0e5a1b1c59d890914e60da400c8625046a2eba59dc409080a171c1998f4e95ff102420289d7048a2442363c409080a260412288fc8bff185c05a8409080a271c2e3862d06660cfc4e783f70e5a25fa163c2bf080a10241bf80e301f60b1c2ff862d0b8e093c05a8aff13be278439386c713092bfe202840906fe038c15f80fb058e17fc2e3833f066618b435e824f08d202d42f792690d8e2bfc27290ac95ff2cec57f89e30e7e2622363c33f0666004c7c483fc8bff093c05a801313a627542f78737132649644de42c781f60afc07180b5058e274c8b789d512121c847d689d6862b102420289c7048a241a163c409080a0914316890d121e1c8448840fb857e0dfc05a8409080a03ec12285c70c5e18b47c18333067e3dd47da82c7062a0ff42048405048a16b60098f88862b261c47e897f1312179c392897709c625f2163cf81003208cc05a85ad062a27344a282c71cf6083c4ae4315816a1cfc39389c5139e138c2f383148b5b243c393891081f73e0415f80e312ae03ec30e869b124a2d841cb898081f73e040718957016a275434985ad13ae1c944de84e709b2133445789a301f626c22d6c0e313aa0dfc2d68f1b130116b67c0839b12ad14364e985dd138d0afe1bf80b51f92038c1bf8409080a274412285c706660cfc7cd8ac5057e0fdc4c140e381c61b1c2ff85ad016a0dfc2868fc98ca619447544c438452097a286c0e318861b1c2ff8a290b7a0dfc2fd89c913060da47e482970a193f2622284490c5208a412f82430c75310e22491ee8a1b188492384450a1928a6852906513b117fe7cd85ff06da260c2ea88fc8d8f038c05a8a291f023e6c2ff86c71f92310c86185d50e7a241c310890ea187310c4e4890b0c42176c4ed89950e7e138c4df4c438b92173c4854a2981c60afc2d6c5cb0b92276215fc3db06fe02d415f85ac8bff0dc47cd45ad880e276486989cb0ca643643108c43188a430a15fc3db0bf602d420386c10e861cb486989c913ba188435d86d3248e47e414bc03918c50a3e35d86d320a9038e07182bf052e0d947d785ad109a45145148019046a0d8c234837f051e0b4c2ff484d930a1e162e5897e8b5b0afc2de91de852f)))) (q (q (ReplayFast.packedGroup 6 0x261c43181730272005c29480cf090d381605a82c30fae2c344c289890e42261c09f8e04961b3e6c0b947d7816a05cc1878f9502e60c3c1c3c38712e10c3e0b981390586038c05a8017061e218c3eb8f750dae31e458680cf05c60e644ad47d7816a0b0c187886302e604e40718017130a262439089870dae31e4586894b019e1f5a431d37d10c50c3e16180b50812101c7b7906523660b1c4c2830f130d46ce0b9813901c6113422286a50a6a1c02832c1730272399c7d7c44d002e04d496981309eeb3dd439c872d13c53e6e09c93169c0b0b0c05a83090d4e0a3c4c4872b12fa005c0b98139089a038c63c81351c0904fe0718c7902e60b0c05a870106121a9c14780170272113409a8f9b13121cac4be8529019604e4222805f02164d2c66c813f19913e6e18486a7051e3e56396838712e9207e0b98139002e207c746c0cf095a2c3a649c6bb0da611a482a4b0f82e604e400b80cf0d4a0b0c07180b50df6324c369937d26ca25f240fc2c301c60b8c4a587d78e02121e05a80e3058605cc3128139088a121c4c4872b12fa14a44bc80b10b1a36ec0aa805f196d18962348c69130616563268a9a890f1b4c35d8139089a111400b90550d4a14d47898131071a399c4b042e3816a102420387450e5a1d0c17186a5096214a49be89bf0d761b4c23484a685c74d340b98139016a1134222853505c60f841cc83871b76257c4a485831ef10b8e09c844d002e0b3c78981311cce0e1c4a480b112c90b3e4d580b112bd05ce3eb82cf05c6038c20484870b661a8c2ca80e3016a0b3c1618487081216cc35190d305c605cc39c872d26a6278c114862d232217648b744878fae0b3c0b982e3090e2c3c16180e3016a006411982350c4a207c3a28409080a0914296937f268d18963eb8173003208d411982cf05c6121c58780b5088a3a34296852f26fa27049c0863105da18948c991c89d1b05cc3eb801904660b3c11a82c301c602d440fce8d21a51f5e16782e3090e2c3c16180e3016a14ac86987d72322207c39c8f750c5a45bc74585cf13953a2e2048b9a903f02d416780e3161e121c171852b0fae05cc8dc8e8b050a18923ebc0e3016a0b3c1618b0f090e0b8c29590d300d205cc115822726a61ce44e5860912510b3e0b980e300320b3c10bc2170e63102440f4697a6f21d1c39889c4859f0b8c05a84090032101c12786971f5e438c167930b0d424192167c0b50d2e0b8c1278faf02e60b3c9b987d68d2f05cc1718487016a1134222908b1f021b2c167869f05da14cc2c68624859f00648d9823482e705cc8b6817305c6121c58782c301c602d400c82cf0e721cb429590d30d2e46544f1452b8a5602d2167c17305c6121c58780e3016a0b3c295c52d0d4e3e549be42cf816a038c16182e302e6121c58780c115c6434c03489df242a4b3c0b886090c4a0bb449441738586038c05a8f9b02e6434c03482cf0dca277a167cf9b059e167c0b98b0f090e02d417182c70a561abc20484070e721cb44ae89e31ede0e0c4b941739f360b8c2438b0f016a14b40b990cba702432c4df53818e8e1d144ec4173816a0b8c7cd8b0f090e14b429782cf01c64e043a2895b2706083c108937b12520bb414c81730c494e0e9be844507c20e0c71c89712326399a9c0c9c127021794482538188121014122937f8b9626f29bed37d138a1cb44e0537d8e8a1ccc4f0537b920a1d144865377920a1ccc4884faf961e121c29682e3016a3ebc9bb537993ba1ccc4df537792161d1c4824f9b9f361a6c58784870a5a0b8c07180b526ee19f437e53778d361ae482a89fb0dae43e41c1896926db1ccc4ba4f9b859e167c7cd937723f24db42435377890e113422284dd09c614ca7cdc2e301c602d47cd9372a6eb093c70353738e7a4dc61cd8958a6db113422286cb0d3e14cc9afc4e326ab139c85a42cf85c6121c58780e3016a2b0c16752cf87fe273439c89ca958710242968ac3259e4d1e4dd874513952b0e56189bb0e6627ec4e742cf85c6121c58780b5268e27344aa87390e7e1a4c4e589bb0a56133427382cea68f038c1ff42e381c64d1c1ff82c3081210149aa935f130e0b8c47e824521164d9e426898085c70b0c4bf82c305c617944c242e3a68e0b0c9af8987161e121c296897d26ce252c107935501c6006434d86fd0dae258460d826d05c60a6473d81731c72023c74353678586038c05a86a722da1bf44c286d326cb1cac4c4535f81c64d5403486e501694d6e2f288fca68f02d41619347130e038c7cd93558586260c071925301694d1e9a38487161e0b0c07180b50a5a25f49aa89830e5e1d044c489fb13094d56161897f00324d544c28faf042d4d5616180b50e56262431685cb13014d1e07184091f7a0b0c07180b508124d1c40f90d2a68f0b0c07180b5130e3e6e3728068890f121c1619347269a261a746c2ed0cc1121e05a80e3147e121a263cac3124e27248b686091d1a2562243d34d098e121c5874e8b9f36270c0f28e8b11694d4e05a89df0e5a278c16190d3003246528dcc0e3081200641188b9b045d121e05a89df0e5a278c16190d30032121c8cac63104cd2cee35585b8890f02d44ef872d13c60b0c8698631016a0b0c869919505da3e6c4e180130892121c8dc81db00ee23c41658b3aa3730bb431280b4a32b02d44ef872d13c63e6c4e182c321a6) (ReplayFast.packedGroup 6 0x3f3c1e482ef04d5136e05a818f0e0e01ec4c3813706c245141d08333089a1114224853b0b26132c90e855e89770bc485643a1866626a403d8987026e0d8405a818f0e0e074c9998469228a038c934840b139a1aac18791a7074207a41fc43a18026005c065922500990cce38380b5031e0b1c8a2430f889a0d0c1e48a32826f063c05a8707228a04dc4d482c789ae0b0e00984db009104de161895d00f6261c05a818f0e0e074c9999145061e04dc163430f858627540c789df0bb2243a163c07b130e02d40c7870703a64ccc8a2836905e2097c10483fb037207840f488f125c222d209bc449026e090c3204137867e0ccc00c8013049a0ba409b80468587063c4ef80b50e0e45142048013080a091448785ef24b226620e9c7290e46277a0c7c707016a074c0c782c709b212ec1d082c312ba038c20284cd09c6139c4db8999116a102c1a989cd1f060c3c4ea43a189b20c241d042c3816a1c8c0c782c709b212ec071840512b2133427184e71366265445882c306a63e0c18789d0897726a439189a4858f0b1c3918725137d0b1e4ed872f1385063e38380b5089a11142248017058e063c27484e309ba22d426889c31f0226a429989b70aaa2574066854101ae02bc1a988551bea20ac2b9931a831f0dfc163818f13310b1e1bf846903a61c1c05a8725058e26ec26c83a109ce0dfc4aa84e309b226844568353132213344d784bb062a0c3e20c8aa8858f1b3c05a87250d66038c347830f09d2138c26e88ab09a23e044cf89ad058e254a187c0b50e4a074c009830f26aa267c270869f0bb72d5c02644bb80263fca187c6cf016a1c9435980e308160c3c4c743a18d72113400b84e70d42415436e83c9234e4d12187c0e308161a3c2738f81099a22944a6898d058f124418085a90b42199c51c41d38e0e01ec07180b5130e207c39184d9130625e40a1c37f09c625fc205897680f7038c05a83db00f61c1c393881f1eea438c27184d906fe26644d4840b139901ee1ed814300f6074c1638e06847b434c11e823b22de18bc93342c793be02d48af8409080a09142eb916e83a701ec0a189df06b21ac405a82c707b6434c4f1862d09ca132c26b916f116a26dc4d480d70922073c07e87a91ed212ec42a853f0b823de44b98303076a1f6a0a1c07b080a050c93b8f8306fe243c4ea85d513b5050e03d80e3016a27340e9830f0285074e03d89cd01c6074c4e1830f89c6266420584d91351074e03d89e30c5a275435a8f8112ba0c041a7818f133213744d484d109d226dc45a863101ae074c4a28b5f076e08fc791418f939a038c213840b13521a7c36591f880f702d403d818f1f9218c40a1418f80f6063c07184d907420c3c2718631090d0c3e1d080b50e7a038c161830e874302d439e8409080e1a741bf85ed21c501ee0c780b501c601ec1d084d90c4a176c87184e306fe121a2edc0b50e7a038c224840509c6176c7c1837f0c75176e2ed899511fe264431685cf1325176e161862d0e72102c48385db138d1ce695189a28c4b038c93b84e3090e0b8c33586ca890f266c4e7840b135501ee0c7807b07410dfe243837e874302d439f8f810736254a03dc18f01c610141d084e300f609bc1bf83651f020c64304932925090e860c780b50e7a102420390e309b226941d089c90d3a17b67b7838912dd0e8605a873d01c6102c187c4e3132901ee1d0818f01c60064009801709c601ec45e88c7090e17b420584d9119101ee0c784e3061e01ea243c61b0e6101ee00983870096004c224807b07b6038c93b84d9077237fc49e840b126d0ee6476840b11d10e1e009844900f60f6c49a8dff11cd0c3e0c784e300260794024418f816a1ce41ed80130892434c1638f75061e23bc1dc838912e21b647bc83d50c6214fc2a7926700f626d431680db22de08fc21e811d070e06e40c787bf05961f2a1c3c3db1bfd0c3e05a8f75058e1ce4969838912e10b8e1ec918c8587272420589a48367101c35684b082e738ac4a780ab114d04fe4d280b112b1038e05a80e3058605cc09c813f03660b8c1c384870c4a207c58690e300d20c3c4f186e31bc61364167430f816a121c586817305c61c9c1874b0d82e604e409f8487070e189417181b30586038c05a8989130e252c391898300d21b8c6f180ab0162228c2708978903f3f244c489870e4a25f237dc69713121cbc4c14487827e1a6c1c381730272038c2268445002e1bf436b813500be121c0ad81451991121e6d88149196d0e1e171813f02e604e400b923d019d06ce16181b3070e261c09f81730272038c05a8625147d06ce09f81730272038c05a844d088a1a6c369828f0df60c2419c846918d22cbc0d9857f1536301c29a864d09c2207a1c3c487070d207e4ac80ab1161189622684450a72136429d4487874205ca1c3c17305c60c3e1cc895c85c73e0409f41438286276c3a389c282871cf439f89be827f05cc1878487070e121c0a18625027e0b8c18487d78d4e0a3a312c487016a1ce40a1801702e604e4226830f026a0b0c07190d3058e18b4586916f0b96273474592c8890f05cc09c830f05863eec16189850286038c05a8625051e1a9c40f413f82e604e400b813f1d19050e00b8173027211341878135058602d43eb898513121c844c38b0d1c0a121c5878142890f0b0c3eb8e051296261405a89890e42)) (q (ReplayFast.packedGroup 6 0x1dc68a8041016a2a7c4ec8137041a036c20484050c8a32ac035863b11de171c2a88345266d0b8e02080b5026e083406d863513a608f41728a2881df010406d80ab026e02d400980ef041a0f3c17183fd06d20dac02642e3808203bc17189d9132e036c07180b5088a10149ba890d05d64c04314860726510b8e07780db015602d409b8041041a0f3c03d8735132a0fe42f785fe847b036c05583fa841b278439a89dc81df010406d80ab026e02d420484051c0e19b412289e124d2175c4eb40418082138c07741d3841a241c47c821111e903be9aa804181b60db405580b5026e010411e81d28083036c0558137016a11342228449002e03bc17183110606271402084e909ba22dc26885331356033405785550a2a37042b68df48607004c336804b002648da171c0ef01b60db40558a1906fe04dc07184450032004c224830305c63f5417783650462018403b8f811a2a2ecc4aa42e3826e0b8a181c66d05c73e044af40ef81b602ac009842701de0b8c336804a85c70dfc23486b901b602ac09b80e3089a121c4af869f1c1228ca077c42701b60db4055837f026e038c077849705c503be21380db06da02ac1bf813701c603bc27082e3890e08f61e783f881df036c055813701de0c44213837f06da038c00c84050d3e121c7ea866d05de08cc480820d182903be21380db0026176a06dc07b01b602d4171897d0e76260c14f88a301de074411e42e381b601ec077894b14f601ec0a184cd12f613644bc80e3081625fc93b90a511fa139c1a88aa91145050e26c89790286038a06dc07b026e2624077894b01b63de47f541bd831a144a06dc07b016a261439b897d01de252c1aa8301026e262429f854f0aa225ec4728feb01b601ec4c286b1016a434c09b89890812101c7b786310c5a499c8b783c3047e0cb441485cb10aa25fc354897881df3e0403d80b521a604dc4c480ef0d5618b4426916e81df1aec184905521a62614316916f109a34bc11585d9232102ae0558f8100f602ac07780b5037a25f439d8983053e06e411e429f86fe25fc07184e112f2102c2748976847b252c05a873b13060dfc4bf80e3114608f44bc840b12ee13444bd85a9074508f61bf897f0d3e137436589770bce23f20dec07b01de02ac266897b047a13644bc81e51146124434881b9016a3e044a580af0dce06f211ec0ef00f602ac26c89790d2213344bd81b9118a146427388c512f2124445180ad037b06f425140ef815604dc2268445047a13640f3853b03ce005c0f480cb088a017c22681e102621ae400987d911b20f3c78d84cd058203bc54d90ec847b02ac09b823d06720f3c1e4830f12ea1a841c7895e847b08f4055836d07ed08f64f682e1171e02d409b83a103a6113400c8013002e399c7bc8197206604c417591bc83a7277439d89c4831f1f6445e40ab831e074c05a8735015644bc99981e71f5e399c892839512dd02ae05583a103a508e6178804683a702ac05a818f0e6e04dc03d840921a626244be81d305c618b432d866b22de16cc3c241d380f6063c05a873712fa074c451823912c2434c05581b911ca0a7c11e88fd05da324214fc3bf01aa0c0c1af86b1065a1e0c14f4239826e01ec1d4898883a702d40c7873700f625f409b898903ca3ebc73381d2815702d40c78737026e01ec055898912fa08e41d4c5871ef108e605a818f0e6e01ec055897d026e262486986b1037210144b08303047229640ef86310c5a25ec451926722de035c1af83bd047e42bc196423980f602ac4b08303016a063c39b897d0d6206e447283bf03a60794451835f01aa0e3c648894b053e1ea43ed8239047a23f41b18a74853f0d7c07e41d380f63eea055c0b5031e1cdc05581d3053e45148978631171d0a7e3588137016a07840f381e91172236489288c3112a0efc318830306be035431688bf11a201ac11f829f058a0b242e588bd1176233c30d823b84520ffa0e9c137089a005c19981d303c2079c0988e6711b1074e35880b5228a44bc4a988cd06020d540f181d90c6218b445588eb23be24ec4de80d5120a01ac1e1823f05920a7a055c0b5031e1cdc09b81d3066602ac1d3895281571ac40f081e90476098c0f486b103c208ec05a8735075207a409c801706660324548844500be02d4318930112b222c402c80ab24c90ea61d4892c86670f247d0423b8272005c22681310032099c1e48fa107ee3c44733834d1222257c47988b7128e08ec164830101aa01ac1e1829e83a704dc1ca8975079e3e841d38948831f04dc03d898513c20f3c0c7836107ee01ec4c2818f06c20c2409b89e1079e1aec05a81d303ce078c25d912e83a701ec4c2813713c202d446a83a1225e3ebc733839512e1063e03d8985016a256c0c7857303ce44bc17783a51251063e05a807b130a04dc4f0895b0bda44bc009818f1f5a011a0c7c07b130a04dc4f083cf1e3104de03d80b50e0e063c8a281d3266604dc39089850666256c26d85ed83ce15ce1d388d489b70fec1d0c01925350cce0c7807b016a04dc39089850e0e074c999914500320d841998a191c1209b2199c361016a1c8400c81e711aa0e544b883c925360fda09bc0b5031e1c1c8a2807b089a111400b898706660e84272813703c2079c02f81310a76235c06587d8826f02d40c7870703a64ccc8a2807b130e04dc00c84db234e) (q (ReplayFast.packedGroup 6 0x11a40558013089201dc03a85db0922177c2f386bb149e01222f3c449002601d403b824f080a2bfc4cd8f2b0092096c5278bc713723ec420c8c248bbf093c2ef898915fe266c0ea89c50ece175c4f045df8892004c03a807708d21aec3ab8a4f0ba512462ed8449002601dc31884908ba7174c0e781d112f9174e45181d51155124602280410e3e262445b81cf06ae12443b384cb13c226e434385d289232624224801300ee011445b8357039e093c57f86b504862e940208469089a11142048407080a1dcc4e286b906e2137436284d117ba0d2c29989ab0d0626e406986910a2a124436681c1185a39843d485bf0f0d176e224801300ee01d4020871f08d2093c1b487690eda1d645e389c515fe27844dc86870bae266c02288b706be07442e9c0d713dd173e222805f1182089c14c45cd9f3a0f922e1cd77085235ea263c07b080e101407584c30b0a3652255cd6d010e3a42175c0851ad102ae17580ab06470bb400c91d280f701ec02089868633010409b89e285d702ac2228409080a091425582eb04b20c642ef89d48633111420485d10b92179a175c0ab04b2111405585030c4612ac263801905d643440558503098e12ac222862305d601842028409048a093c2e991bb1a2a2ecc4e6916d06310bae2028409048a093c2e985cf09d213741758017261e0c8c2e183191399170e2e485a30b5222bc4d18957015e374218cc31912fd12ae2638405081202ac1228445089227442ed89d90a06188c4e485cd0b4616a412c91bb1a2a33cc25580608a07111420485030d3a08a42e145db93b6101420480ab048a274422285cb139209642f644c7880a10240558245088a09642ed89db13a2131c4ec85cb139217b61ff85b70c521aac17585e992b20e6c4c144c7880a102405582450bb627444ed8259002e140c4e485cd132a011426e84c705d64c3c4c1832326e1131e2228623098e276a2edd1bb015609642028409048a11142ed85d10b9217a428186230bda01842a792c28bdb112425545e9881211142f3c9df13960ffc2db86290d560bac4ad839b1309176e05584050812091412c844513aa176c2efc50d07fe16dc31486ab05d6255c1cd89808bb702ac2028409048a096412785d30b9e275422285030c460c543018ed909c612344de45d38ba617a42ef89d30a060c522e7c9930ba217244cb85031321170e31485b28b630bac868454f8a9e24ac99189268a9f46c4303860513991496009923700950d460098a2515c5092e170893a81bf037c64740c187360e244a440ab8156010422684450026092c1a8865f2376012c02384e509be4a2c48289010a2a153c7a5805f00c20304177851991f20e6c47e4351849602ac020844d088a004c48591bb0096011c08484e909ca137c089928b0ef22414480803f091a145447c8ded074a0c5c47a85191d290406080803e8497111400c824b06a21494118822f0c523a2a2ccc6eb1a1115ce3758cde8aa3481c0da452586a2092c8dd8519852611147a580ab0082004c20285190a9e1bac29292c28a33113422284090032162c28c85391eb608cc2d88ff10be21de21a8c44504963d2c05580410812197c1a88e8b1eb6437461d85190a761bac2a7c54f1a123b540408d888a9f004c0258f89092a109c68a453b802610140348525a65234545638f8919c51466226844522650d4683d824b8156010432e80ab00820d44222824b0a320ffc28185250c5114664e485d5138d092e05580410812112420285c7049618f417d82f70eaa3bb414483fe86a3102422484050b9e178432e8ac513a2171c125863d0eaa0bea055c90f06a227342f089db0cba02aa1a8c35113be1114204869d0a322b242d9914123a114661a889df0a071a7420485b686a3243c281865d06a1140e09b89e3121e140c31685d913a9140e48783518bd6276a011c02306a1136e6138bfc85cb057c172430f879e0c3a266c5610df512ee392882089470dbc572446d88be352a159c65d154100de15980368877117c81444238d5a490a207c46926a10ff60108eca814b1c9405243c388fa170a1dfc45b236908563b28214877b1a6c5b043a988fa108a020c6df00810e5622a843a86ff10ac8894365804a103a1a8c27d24510ce60138f08860711648e342e588be473a171c5991c6908f6142907e8473117c236420d9e7231b2077c2710a05036e9a48f1481570104009807b130e04dc4f182c1153602ac222844901b618a4170863b1f12428206dc01320de010403d8987026e278c07182c1153602ac1e786bb054e0bdc06d828701de347c6cf807d1a2a39b42138bfe81df010403d8987026e278c1608a9b0156276c32280b481b701041538945002641bc06d807b130e04dc4f180e305822a6c05589db079e02d4325848b1a2a03bc98b81e7262903be6558ac700d6338c0f088f081b70a9c020807b130e04dc4f182c1153602ac05a80411386440c224863b01de036c4ed40ef8812101412240db808210147c189cd0bc2243a055c3cf0d76006400982e905e218b412680132101010606d80b5008203bc8a280ab13ea036c05580b5008203bc897823d228903be07784e5041a036c05583fb002608e211ec0130cda011a106c0b5026e010410680db01560f3c1fc823d016a010439a8a1501b508f611e8445224e11148a380ef084e038c00982e30892) (ReplayFast.packedGroup 6 0xede2a081370e3e07441af8ab701ae1ea43d88f6910fe12e433181de86df0cac05280ab09a6134426584c5116a277c4e189a903a20d7c1b7895d06c60edc8a280b5248a1dcc43e8783235e03dc47880ad25ae235a1dbc0a50656134c45a84d113be0d7c26289a90996270c1cf871f0eb24914263887d245a23c21cfcfad00f50dbe4ef835f138602bc07b87b110fe40dc91a91451f5a261a195c0a513321024202824513aa11a4055836f138612241cf8419136e1afc195439f880a31c41db436f814a26642048405048a2754009804909ce175c4ef434792fa24ec6ff88ea868b0d543d3912c862b101c20280eb098508ee4f085411381077e1af86c283671a4c343895a814b0104204846901561134203844904761c1c05281b3008a077c18a81b90b221dcc0f981f506e2137436284d10d06155436e83d3024e0e7c069834504be0824020871f068e22a44bd899d06ae0eec560895125ee089c1f282d3123d0d1e1a3836f246222343d687cd10aa229c1ab8ab6873f004c2248f73036e090c03b436f80821c7c4be89790a2a12ec4208578862b06cc02280a50476010418a87670996135c1b783c7073e25ea1e3c0410e3e0eec0e788b306b21a1c36183c710e90e7e020871f049e1b1c4c288a312f21a1c7bd80a7015e252c912884c86df010438f836f073e26144518fe712f10e7e24888b30712177c4508491073e098c44d44918776010438f8357156e1ea41e3c88723490dbe4da897b0bbe0e7c1c4891f04c6259a18ac1df03660114052823b0e0e0104204846901561134222840708921dcc2e984dd0d8a134429986830aaa1b7418a8347135a267428a90c91e190d1e2e986cf00821c7c2a0897d11560eec1ab8ab70f521e0c44387f723560f9449d82d304c6248218ad0c914ed077e052823b0e0e01040558337068e1ae412f87730b22111484385968367029411d8707008210242028245049e02ac22684450026005c1b78337068e1ae412f877300920c5411480610b2e077c813858f03ca304c0d9436f8026012411d80a5015611a42048405048a0f1c4bb8707089219041b78baf07362534113839f12350f1e19583b7802610140248449076e10bc08c8eb31cbe020c8f68d90876f10147678ea7011e046472a432b80260124215842d1d5204649ab8e57018b020c6c340a5814a0cac1e5836901890cae11d8707081210141228a72862b29e418a89930bc6274a0d9c8d511a2175c46340c58156004c0628048832311147dc805e814b101402280410eda1da41b48409048a11a405580130892029403b8075174a090c5e384ef065606cc4e98191115d06ce055836900821da43b68045002611240528ba508d201dc03a8bc709de0cac11d871f078e22cc4da854101ae0edc0e887a91082070407b857906a6029c28881b312b50f1e055836900821da43b68045002611240528ba508d201dc03a8bc7175e13bc195823b04861c7c0c888a90a820f1c43a912d0b96227c11588ac878f010438f83b7910e44c20c8c0410eda11a422681d106be064443e8783038203dc06980a7069619a496b8a468657010438f89c1115626b4343835f0d8621f43c18ab703720fd2052c405008a01043b6876906d208ec367871f0812091423480a5137a2704455868706be1b0c43a8887235624ec32c91a5078e172c47589bb178e3d6c27740a5880a0114020876904761b3c38f8409048a101c05289d3115e07441af819110ea21f4443878303822adc069832b13623fb438740a5808a01043b4836904761b3c38f8469076e176c05291ab11de250c5e384911369176e02280410ed222cc0e8823b0e0e176c44687ad01ee029c05584450412179c4ad9225044e272c03089290c56182490545e7911a1eb444587d314720d4c4d38ab7098a26d22edc40506d210241228449175e19021dbc369076e010438f84090bb6223443c912d0b96227c456822b0d5616da2edc6cf00821c7c0528897235622745e388a90923150438543b780821c7c1af819110ea21f4443878303820cac8d2423b80821c7c1278407080a08ec3b4876d0eb227844e28aff076e124402288b706be064443e8783108e070455b80d31372131426189ab0a7e14542bc44918bae266a1dbc24f15fe07441db88b6847701042048405048a093c11d84910ea61d5c2e980450bb61b1c4c285d712ed176e0ea89bd1382175c4c74491849e262457f81d5039e271445b876713c20ede2eb8045133508ee24880410812101412280ab076e29cc2f385db047612ba2edc989008211a42ed839f125908ee2228e471c96020466b80610cb239442d1823b139d179e234898905a624b42ed84af010e01fc72b8cdd0cb239b42d1828b07fe273a2edc44d0812101c2c8877304c61ae43629340876f010438f87530eae18c42ed8045076e2614451897d0d0e0d7c361887d0f062adc8d7897b098e23921dbc0410e3e177c4e0894311660b2c1db835707ca1fd43d68ab7235e26d426388ee8bbf010438f83590d0e1b0c43e887f0f061fe4096889d01ee0e7c1cd80a712264a2449745db8c6201043ab87530812101412280ab00260124020871f0bb6177c4e98981127e26f41ac812d1f3a06422efc5df0bae26122efc5d71382250c24482cb0232392a2edc0410e3e25dc49a899705960edc1ac868707ca49043fa44918082)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x470c90d404186d22b8a01fc44d088a004c05580a50082012c023807b0e3e064427284df226613a408c810909a6030401f8903120a24344808515092224143b988fd0c5a07544848e4d0a320b4c30d88f4807f0294009804b008e13a426f84e500f6010401f87730c5a088c4d385d91345088e02080a50026011c02584e509d201ec01f87730c5a046426f844d088a44cc0c880ab04460f6c28a81b30bb22602111c03f014a004c0238119009613a426f807b089a111489984e5032202ac4e089850a2a06ce16b83ca807f029400980470096134c084811b023213a4272819100f61c7c02080ab088a1d6401f81b3061e09244da89e10446151c02f92d711dd092622684490aaa0d743618875074e09244a884bb12bd0e9e4d689c50a8e39dc4754249874e0e3c1248967160e232a124cf69249212ec479897511b2049c124430f814a004c023804b09ca134c03d80410eb2042401f811b023213a426f81910e3e02ac4cf899d134e26ac4a78541225a21d4443922f07660fd2060c0a50026011c02584e909be030448089a10bca269a060c0a50026011c02584d3021213a4272819100f61c7c02080c1120624144868907061e12463ac803f122223e425d887522590c3e0528013008e012c27284e900f601043b9862d249e2422060c0a50026011c084804b09d201ec2728041018200fc3b9862d061d0f6e02080a50026011c02584e509d201ec3b9862d0bb226f21e5c1d51c990c3e05280130096011c274830f0bca493c4e9430f939617644e340c1814a004c023804b0236046427484df008211a405586af01820f2c18783f484470294009804700961394226844909a6155408c84e909be01ec2229133032202ac4e089b50a2a08ec11143cb930a17944bf40c1814a004c025804709d2137c35784e5032201ec204840707b61dcc7b780c08633274c92789ca832302940098047009613940528013008e04644e18191130e0754052890f05ae01ec0098047009602ac22684451c8e137c89981131352393424f8db883230294009804701560dac0c883f5138601ec020875913c61244052890f01561134009844907962e941e689450ab623c4164806b1afd06464e1807b00821d644f18491014a004c02380ab089a1114224801703ba0fac0f1855b0262064446b8539199d01ee0528013008e0104055807b06320dac08c8fd48a3324342e589071d1614622dac53f0a820c5448144c7896a1e1a248c53f0a8a15044788315136d037604780dc868316a42d280688083010403d80a50026012c02385250b69041611684c680830104052810500820d8405583f5068200fc24841058026011c082803e87a707a4794433f8042442a0c7ce7b1c1639fc95d8dc68083063c055833f016a010418c83d3225e276c4ae88d71f5e0e34733932a867f063c05284910a1a063c20484050b8e0cfc05280ab0026012c7c4904d0b6b13943bc45198a32243a2a7c943130a37fc477450d945224244e885eb13a512460528ae287a702d403d8fcf225d0e6e20485b71eaa16ca1afc0130892005c2028dfd170e18da0efc1df12160b5c4c141df85b20b6c47e418f8a4a029605281df06be0e6c1e98491031e08a4286860312b20e3c299c26312dd14364aa838f04c625aa281c503048a0dba281c409080a27641d2c245073d063e0ef850d07960da41e9839b06be010405280ab088a01842a785030a661dbc020844d002e0e941fa860703ce07a40f0858f019204c40c745338c6a14cc1d2c927074a2562299c6070a662492286c3d307360d7c02081df014a14342a785030ee218d42da86070bd116d649289270a671744494450d87a60d7c0ef8263018112461cd85fb014a02ac248829907fe153a248c44500c2077c055826307a60d7c121912101810f4e052839b07a61242263c40916751246204854f04561aac51643d386c6077c12180ab14e90e6e1af80a5088a0e6c31184c703be0104314849107a634bc13180c10812101c184933e87370f4c0ef82430156097c26383d306be077c055844506c603041318061098a24641cd8914818303047fa44c787a6077c12180ab224113165fc91eb15bd0f4e22280a507a608a4314806101562842248c6b90d761dc21e9c0a5088a188c05590c9210e482a1dbc36f076d0e7e1b7839f13a10ede1db89d086df0dbc286435f814a276c0ef84910c6a275405583d305b6261c78d835e8923077c052844904861024202849087a702940ef82430812112420283d30923171c31b43d383be18d44ea80a5089247bc4ed83d3177a01ea1e9ca9b0812101c38986830d8a0d7a1e3c4091b690ede4ec839f8b9627221b7c5c90ba2272a1afc5d113bd077e0528409089210140ef432b810601fc66e423f99f601f472541df848a18ea09bce0305960b344c140a5814a0cac1e380a506de26dc09b839f13be1024202824513aa035c1db807b130e1c7c0ef86311289077e0e7835f0d6a08fc165812d0b6a1fd4332887903bd0ede7d68136873f1d4c1cf4137814a0dbc4db832b08d2102420389e3026e1c7c1db898707760f4c4ef86b909c6137427486c5138626a445a86830a82035c3668855155e1c3a1e9c98713c604dc38f86c106b21dcc26b84e5135222d492280d7039e3e621dbc0a513c604dc1b789b706561db43b489c313be0edc1e3c0451169) (ReplayFast.packedGroup 6 0x1d044f0810789c2137402440fb81560b0454d80b5018200fc4cf83a1134a1cbc3a089ab134e035634d828e81570104060803f074202ac16389ab11920f3c7d781e9129e4adc1c6896481571c1c05a80d50e52035405a80c1007e101c00980fb26be02ac86140fb888a010402f80c1007e113429489a711920db4271858d131604cc24581aa81ab030401f84070026269429480ab8d4a12c426b8fc2808300fc00980ab01aa0b0407d8a9b00820854816820f1636041a020c0d5058203ec54d8041015600fc0608013133e14bc0618701205a083c083cfd907f103ee06a8041007e030438f87630ea21d943af89c5133e27047f886a50a5e04fc4a980a7225a1a3443a8345110e082407d8969094a0a2492340fb8da20e2c8d5824b1241035602080ab007e030400983fb0e3e1d943af899f13823fc4352813f0186254c05388ab225a21f43c180f7037e23ac7ec92d6808302ac01f80c101aa03ec083804107f61d8c3a881d3116e24b40e882d502031234725404185822a6c0f18041020e03ec05580c1007e1d8c3a887b903a622dc0e8848d1855010601f80ab02020b0454d81e3041e03ec02083f8841f1134222840908920d0c1e483cd1e1e316a0f1c107007e030410781e307d20f3c380852f1355083e07d804083c7041c07d80ab007e03041fc87630ea21d7c4d589e10a5e16ec00980472006095c1e38b0b073d041e08380d525a1041e01f80ab020e0404297817b03c61d8c352840701f60354204801306161b5c1e484a50d060cdc1fa9003248d078e352813f089a02d41fd931d0e5e1cac1b683a113b1041e05580c1020e02d41fd872f0e5626944d382f10a49041e06080d5015600fc00c8763134a123410791e304d503ee06a80ab007e030493c80c3129e03ec4d581070e3e1d8c3af89a5134e1234896820f10ea221c0f1410780324c0c58d40fb8ea227d206ac0ab007e030408380fb04920afc3af80c305d22692061c0c301a90ba648085eb134d0afe124803f0156041c08080c1089a494458d83c9079e316c29789ab134a12341074249815603ec57141078ec6041a080c445057e04047ab8ae30156111403080fb80320da47cb8f7f01f5074e4ee8751049104062228061015600fc06081d302021d8c3af89a5134e123410783cd1f2e17ac480420f8e0e15842268449041d0afe2b080ab018200fc22684491f4a03544a781d30e0e040438f87630ebe26944d3848d225a21d444381e3041f23a42ad81c50a8a39aa0f1d1e312ca489c29f8541062a2672080c0c1016a4bac08041d3815600fc06089ab0ea202d4975902d04921d044fd89a682031cbc4d240d58d4a04fa055c03f03b2078c0f381b90182040405589bf133e22ac4758ff10d4a14bc09f80d512a6029c1a980f90f6221fc10786ff0da6074c4e2420f8e3e1d7c89689c083a703044cf80b50e52270426e82e8815704040f1803f03a602ac05a872f0e560ef44ec40ab802600fc20484050ebe0fcc02382450155082e4d288e9091a1cbc2a280b51a3a36741f9807f1d79074e060803f03a60c247f886a7051e26aa0e9c03f03b2078c0dc80c103a61c7c3a8875f12be082c59889e083a700fc06081d3129e083c4af41d3807e03040e98249934a2774107c6d30ed5074e05a81d903c606e401f80c1091a1d040e987b104161b4c3b588a711d203541a981c0841726ac47988b70d4a04fc06a83531f09074e0dc80c1007e212c0e983bd13c1074e36983cf233a1dac29f89a70aee1a6c28886fe820300fc3b180b503ce030408086a50d461a6c4cf89a1134e1cac4d58fad0bca2402080c03f0ec602d423481e701820a3c080813f133e26ac39589a702ef422c292413f880e14bc2584101807e1d8c00c816302e2083a060c0c1049e004c09f803f020249e40234101807e04fc7d28497002e0404065413f8416125c01f8445002e05dc02f8a69019e04fc0e982490a6e1d8c00c88c1015e22541b58a191f3e099a124c1d3027e125c00b8177019e111402f803f0ec6092451a420f9f3e46620e9c0c1049e16b209fc497002e05dc067820b14d2111402f82bf018200fc00988d3027e26fc0e6851703a632ec6f6841f1b8230346078081169e0fb48b88d3c82ef0afc060824f007e11140bb87630ebe074c4ac80af11620dac0f1820f00c23dfc4a082c915360c3a107c03f0ec61d7c060824f14ca0c3a0bbc351002e083c1ae836b03c649441fc92eb079205da1aec0c1049e2b8a107c0c1049e004c023836b03c64c441fc41d388121c7c3b1875f12b2276434c83450412074c107835d13910d4600b8e6284170304127835083a7093c00c822f0812074c35185b90c2e2564105892683d33e943b28017234e3d040f480ca86bb1a8c9a7430f8812101c2868eed0d7a0d7c3518f70857f0afc06082d90c862a6c127803f061e4a04147430f8c860d7a15fc0c10447093c29240c18182088c38f80190b620da415f42e98026409a111c0c1007e088c488835105d2241448587410a4a2432174c6d30d76102420384690c5a1a0c48486a30d36241c2e5890c844700fc060822306a22412124c013089201dc17483fa84471cac1de890c832316d42a288da818300fc05a87630ea20d7a055c3b7007e102435185b3073616dc31086ed10e601ee3dc807b014b2bbc5f38bb70102314203dc0190892)) (q (ReplayFast.packedGroup 6 0xa644b486cd041209b41bd862f0fce26f43ea91f70b96254c08289ba81bb016405681ab016a06ec61480410d8200fc147877703a6102420381bf01ba069448b81dd8dae165c34141a5925a0eec0bf80a706b200fc22683750da2316c5e79279018e226c48e91a1206e035c43a891f110e0c5429f870e81bb01640bf80a702f6047405681ab016a06ec61480410d8200fc147877703a6113430e84a50e060a6462d86cd041203743e987e523ee06941da837a834b00fc4a48e85020a23ec2f2896a81bb0d644458877206e03744ba83bb0e1e14fc2a080fb862a259a06ec7f3111600fc1da83e5070603740d292270a8203ec4a841a592be031c4d540dd90860c5429f81a501ba15ea0e9c03f051e02d4020844d131205ec08e81bf12321874252870318b6258436683c106f61f944459227039b14fc18a8106837f06fc6108cd70f720a0c72841bf84ee2eb43dc81b384f22f8a0d5c6c1008200fc43181b3051e1d043a281aa837700fc02c80410ba6030c360927900321c7c0dd81d512f2252c0e2868b11ca478c4b0817f014e0d141048c1b05321874310826d13061ddc31a836e837700fc02085d324f225f44a981c302e723ac8f180b1870625a2056c059007e1a9c00b86a5015735340bf4059808200fc00b80590ba607d4056871f01561a1435286a30d361a9c88d86f30a6e225446488cf11aa23040578dbb1b8a16ac1a240ab8162010402c85d303ea30a401f828f015a1c7c2268409080e005c05588c5112a23641ab83bb02e61ee434184a50d9a04d44618513037e06ec29f9227111e224442387f90af60f940468385070615642e788bc8377144c02088c506ae101c2028315098622e40698545037506fe1ab88d9089a11242aa88cb01ae15040ddcab91cb62af47e98e7082e7113422486bf201230c42a088ca815702b402080590ba607d4614803f185e102420380aa816302b402080590ba607d4614803f0812101c4668c2f015702ac34140ad808201642e981f5185200fc2268409080e005c05a8133015a25f446680b103660a3c34186970dae422c09a89050a260b5c7f440b1919a01040fa8017223614da056c0b5008201640fa85d3007e005c05681bf019605cc34d86a70162218a0b9c733185200fc0b9828f0be223644d582cf037506fe05680b500b200fc20380170d4a12c40b98f81019102b605a804100b207d42e9803f080e005c0df80ad09620324184828f03933e0443140ad9146231400b80cb12f2145c0568dc0837f0104462803f002e1a94353911b13ca25e40ddc5171b8102c600b80cf27021d1431889a711aa256c4a1851701620b2c6ec41b3808225f401f886313820a3c3a18469137d0646020803f016a06444318985051e1d040d5c4691305064605a8041007e0a7c266828f023230a20b9c041007e4e04649886282671ae435d886280b3046402c4123808200fc46288cd11aa23044658745225a04cc05a405980b2005c01f844d0a1e048c0208409080e05cc2cb86830d4a1a9c0678537118a2334469810183aa0b6c0804173802e113402c8135024600fc020801902e602d43808f9f1e9e099c318886282e7005c2268059026a010401f871f0eba044c08d85370642231446688d5118207541ac912d10fe1fe40968397117e098c45e41338e9a21f446c88470a8215ea083c97b0a82262207dc2d705a6037c742891f0a8224b206fc1911221030601f885f0e05016608c8059008a109c02087e9118a233445d82d703aa06cc72385131fa6044c6dc4059808200640098449002e04643f488c5119a080c2cb81d5091230a472582cb065622fc8f084ae808300646b38059007e004c020876507a63f641fb404180b2004c7588059088a010402f80c1007e004c22480df133e232453480fb1356041c1fb8763134a123409981dd099e01d41054133802e032c7d28173083e058465c410787e20db405a872b134d03ee02080df14d203044648059007e004c3a8919d07ee3d0c8c48197020e36ba06fc059007e1a9406f8751051e0cbc1fb40df81f6037a083c017203d03ee01f80590082005c08580c906c20fdc3b1835e81bf00fc3528059008211342048407002610142588119008e01241b484dd048a0fdc3b18b531eb60eda055c44d002e1b5c37781350fd1016601f80ab0eca1d8c1f483f30ebe1d44222804100be030400980591f2e4544023804b084e037c08384af01f62b2c68a86211dd903ee07d848d19b9041e01f80ab0ec61d943af83f307d201647cb80df039a06aa07dc44d089226944ee88d3099207342aa89b30a82338206fc9bf138217ac4824059858200fc055876515360fcc3a884450082017c060844d0026112407d88cd133e24843528059020e07240dd88ab01be23aa083c409080e2eb41c886830dae25a207dc2c1007e02ac3b2876315360fcc222804100be030408388d3117a12340d580fb050604ca0d5c0c10082232405583f3007e1d943a8844d002611240e881c5112a22e406fc4c90aaa401406f413398561ee47364107889a11142248017039a03ec02c8927091a06ac6158ccd06e631f207dc4090032101c00b8bad19ba12344d286a50d06143c8cc40ab80324a6c05580b5026603ec083872f0e522702083d331137d03ee07d8013020d04ce05582c1153600fc07d86a5051e02d400989c513ba) (ReplayFast.packedGroup 6 0x475402c4105873222ea080c34f01aa00fc34d80ab00b20b0408091e3064624349bd88db225a3e740e34101815601641c188fb05da03761cb891681ab01044be80ab00b200fc06a8953018e1a8c34d89bb02020374482410185da0e5c49040dd8bca2702063c04112fa11a401f8409080e031c34186d701610356055846900b2010401f86a7051e035432f81c901690356055803f00b2033e32e8700818f102435e86b9026626f44e080b50cbe16cc2e589ba815702ac1af40c18e1a257a055c0c7007e01641608a9b051e1a9c05680b500f61b4c2dd8017018202ac1608a9b015a4c8405a40c1807e01641608a9b051e1a9c35180ad016a010403d86d30b761d2c00b80cf03e20302063c03f00b20b0454d828f0d4e1a8c05680b500f61b4c2dd874b0026005c1ec80c720de035406780dd018314dc06040dd85822a6c020844903ea0a9c7a284a305f5035618a80d503ae13ba06ac55102fd031e01f805905822a6c14786a70d4602b405a807b0da616ec3a58017018e02ac00b81d7032e29fa063c017019e030429b81970fb1030646988d50bba233a056c041007e047406a810080f7010401f914d0f710166020803f002611242028059027202b406e80b500f64534060897d1306123406385fb0f722a6c14b8bc1240a0b5422e802100b601d40c9878d02fa307c7a88497220a47a2063c0dd016a010403d80c114ca25f40c88299041e260c24680590272031c3248a10818f09bc2028a1110d23aa41df81be818300fc02c80c104de010406e80b500f6453409c8405020a07743dc8299026e28441df820f12d225bc246886919f6031c754420f8082037405a807b229a00fc3dc80ad00b21b5c8f184a5110607cc84183d504aa3c7a09bc041026e0b6c29941058082037405a807b229a00fc1c181d3020a1ee40eec40f1535074e01f86a30d361a9c4aa895b0bba2562082c383007e030403d80dd016a010438186d30eee04140ef930b05b62562082c0dd016a010403d803f00b21c0c369877707060ed405681b9020a256493c85f11162029c569410581820e0c1ba886904de016409c803f002610145089213077e06fc246810512a506fe67d80c79d6635ec010837f00b5030602080dd016a01ec8a6803f003206ec54d87b901821a9c0df40c180f606ec02080dd016a453401f8a9b0f7200645e780c10d361cc42528235018e245a060c1bb008202d48a6803f15361ee400c8777051e1a8c11a80c1018e249c2ee8922818f0e5c26289590c0a2552060c95b072e24a203dc0dd016a02b402c803f0812006420284690eba1d3403d81d303ba091406080c704d5034e061912d0d861a2c4a740c7808200fc2268407002611248f181f30ab6030c6618215072e256c4af894f11c2083c4a840c18372010401f86a724f20d8c91c80c703e60c8411591e3014e08cc11d80d30ce6030211dc23b12e225ac2e5896c84770e145b18929123a0d5c2e6924484670eec1da897481a706e416982cb1252247444d89132342090c5e580d306950856494892d123a237448f820f86b2208a0eec5ad0159074e01f840903a600fc02c861d053201ec06e80b50e9a1d7405681b9003207748418233094a1c0c13686cd0c5e031c18c820f042a0d644e789071342084452540c7818e04fa10ac5e50b962422108c3bb10ea21fc44387f90e1e037e1f282d701bd083e48285e51375077601f8e8508121014122807b01ba02d43a6875d03ba098c539420b80261124203844d0ab6330c1ac86c310ea21fc44387f9041e082c096894684170eec105420f825a24e2105c5410e2107760f181dd12aa0e0c4b541e392b60e0c4b841dd8b96255c1c1896c80f7037405a803f0eba0104204840500f607740f181e9848a4d9a0f1c04112fe02d401f875d26b626120eec03f0812074e35189ea80f711a406e80b5015a00fc0e986ed00f5074e06e80b50323064401f8019037f129413541918082246401f80190d461a9c379897f129608d42628bf9042209e467340dd808200fc00c871f01ba218c0808f9f232905de00c804110c64654080d0cb12fa26143a0898281bb1c7c020803f0d3603748458f8b0239037601f871f008203740ef81bf1f3e040206ec03f0d362a6c14780dc8203010416888fc81bb00fc34d804102661c7c05681b9002603744be8191008d037634d8409080e2a6c34186d70e3e1a5c0e98f9f22da43e41cb8bcf122d02b6020803f015a03740808469051e05dc43141d3a11600647cf91b6837f0b2c16b8f8d11ed0696009829f008d0406020803f02020a3c08ec4cd0d2e25f2080ca9b175630a463f83e321d50376056803f0812101c06e830b03b9037602c817b023a02d406e8041007e113462d81010eba1d344c2897113c20ed4368837b0fca222c387853f04760c544da4101834a04020ddc2d305b6249a0d2ca9b175629c2080c041016a4534226805918b602b406e81a502f6047401f8409080e0a3c34186cd0202260c4b789dd076a0dec3f2888b0e1e14fc2a08315136504060208101131225841e0837b0fca222c38641a5808200fc2048407002625f44e086b90eba26fc16d8a9b0d061b5c4b48383070a254c4908105a4f23a1402340dd815a0164020803f00321b040d580b5037630a4147877702f605fc0df80dd023a029c490897d138a18741dd84a50e06))) (q (q (ReplayFast.packedGroup 6 0x4cc2248445007e0f7c54d8f0f015a1c7c00c80b11586030406188630c62031c1768266818f1124009863100ee038c2d1853a8187102402c804100e604cc2248445007e0f7c54d8f0f015a101c34d89fb0d0643e436b838326da031a060d16d0a5502c62048059008201cc0998449088a00fc1ef8a9b1e1e1c7c00c80b121060a3c10b8862816301cc1ef8a9b064602b2039c059007e11142048407016a1bd4377807b03ba0a3c34180b10a5e017c060844d0892402435c86bf0a22030c039839901a62f34256815b182101ce46a88c111b2232c1ac868d0a8201ca069c95f0a822542061c95307322332060c1cb03aa2332058c05914d202d403d803f0d7e1ae435d80b112a6267c4e289ad13820d3c4118172816302d435d86bf016201ec02c8511007e0754060835901a621f443f88470ff215e42be8489018626e44c683bb008a037a061c1d50a82150c4cd88f3008a478c488823305ae0f92060c44d0892402435d86b906861afc00b89e1136a078c2a091e322ee1c1461840b1816202ae0558a98816300fc02c86ef0dea102420381dd0d0502ae02085d300f6016401f86f70dde111420480170a5e017c06481f51852129c27986bf0d7245346008bad1866308c213815b2256048c0468c2080f700fc02c86ef0dea102420383090d060cdc190807b095a2a6203dc44d088a49e47d14059807e01ec222805900be49e40308e8515c501ee020807b088a0164030803f015626243698f8712fe02c44c280c30e021d3406040c3808201ec01f844500b201840558989016226143698f8712fe1874060c5dd130502c6369869b21c102ae020807b015625844be844500b2018401f844d08921c1c058861d023a02d405786f30eee22344478879108e03ec2aa8107018502c6383804100f602ac4b0894b12fa00fc22684490e021c7c057888d111e21e442380fb0aaa041c060866b018602c207dc71f008201ec4a58013225a261426884d50091030e020897d007e111402c806100be2a3c4c1848d1df203ec09f80c31eb2174c73540fb9dae1c7c020897d12f2127c2bd8def0226174a060c03f0e021c7c02087030d3602c68968984815f1b441e0870724461c3c0e688e4815701044be803f088a0164030805f089a004c22486d723c6098c7c3807511ca24cc4bf81c500d605d40b28e671312156c82990f50a8a362c6d485ab1ae501ee01f844500b2018402f80ab12a60d3c060807b151e270434686c310fe1fe41c1896923c6098c475893b038604b203dc0b1018202d403d803f088a016402f80410dae478c44188eb038602ba060c03f088a0164030871f1f3e02b44df82db153502ae01f844500b20184055871f0e661d143a38f9f13ba4c7c4ec40ab83aa00fc05a807b01561b4c3a6870303a602bc1c1803f088a016403080b50da63e1c3a6874b12e225bc2ee896a815f00fc3a6844500b2018402f83751cce098c09b916102ca414c1438db9062e38da055c059007e02ac057866b0d9a1b5c11980c113e6078c0df8875110e03ec1c1895f0e1e488c29f854111c20c544a840fb92ea1c3c29f85450a8203ec47140c1807e02ac05786d704661b340ea844500b2018454780c1020a0e0c09b4105869e08cc0ea83e507061fc408289748183256444f80c105b648aa0dfc6c3225a1a241cd8954815f02ac05a807b007e111402c806100be1dd438186850d3606fc4f981d5015e098c11983e50fea21e436181e2815f27cc0e380af0fe9071e1f2812d0776251a057c9f310f21eb436189a712b622cc0578f7c837f02d403d80411106102420282cb05ae06fc317824511ed06fe05a807b007e111402c806101561c0c342869b13e63e1c224864104c608cc0f186c310ea221c0df85cb13ae377c4b641bf939e377c4b54191934e268c2e589a08203439424f80d588b63f6a055c0b500f60354055407b807e111402c80610c3a077403d40d5807e111402c805f018602d40ea806100821b3436b823301aa1ddc080834f070604dc4ba83e50fe20416443870c820307544ac894f12be0b6c386888d11221f343fc83e50652480c26a895081ab00fc222805900c2017c54780d502020e0c4ad41018dae08cc33e867303aa0d64069887510fe221c3fc812d07ca0b5c08040d5807e111402c8061151e1b5c11986cd03aa10242038013089210144b8894912ea0d6489688750422221c122870f0a7e15046618966815700fc222805900c2017c226801308921c0c7c3869b0156256c4f0838312e2478c13180750ab623bc4a1806b0a8a0b2c1438d7e815700fc34286710cd2111402c805f018607541ac86c310ea21fc44387f9025a02ac11983e505ae041406a8964820b19c43348101870623e44af892f2446293c47040d5889a112449888fb12d625d40228a4f12c6238c2ad84890816151476b40ab86b2075401f844500b2017c361887f0ff204b40308409080a478c131820b11be09140e382d711ed016602c803f01560354082869b0202093c020803f0e3e218c3188f9f05e5041606a80ab08d2016401f828f0cba010405a822310c50356055846900b2010401f80d5051e0c8c47e93770203197405a40d5808200fc20484050d461a6c06a81e911f9035601f86a70d361a1406a80ab00b20754080895b11f21d141ac86c305ce21fc5b4892e8203040408280190156) (ReplayFast.packedGroup 6 0x439440187a51e7a4bf4291859f091a36b20e1d1cb081906fe05191dd014604a414a8e5d085211447398287214e451c09c844303564a5c6e2849f21ca1ff440188091e7a14f45b385bd1cf206ee32e8f448357028c0d2d147088606461438eb9216e0a9c6264129814643246ae91dd1ac2356c21482951aca429c09c80ab2496355a055c6eb0349028e05190c91c92021c6ae40a38026432405180871c8e04a40c884670fbe455c02f80611b72144c09c8099051638dc92d87fd1e3a219405541919e1a028c0438e470852114437581911b72127c872815f10063cf4291848d1fb5064637585fb1c8e30845d581910a26053405f8e37034b09fc5c5848d25e502fe00990a905163bcc1008c8d1ec6486c1e8866b0cf241642d980be832305a48b0805d2152110c223826f1c6e02ec89c92f304c6190c325863d0e2a018a094c08721ea3942051c01308de35646ad8451085243d46b2864f0146119c3ef915700be01846988513027209bc04c828b1aae496c2d58317100a1ff47a88f372336157478e8809102e002453b9135072a150c20d40a39ab643d421480131e1a35646b2864f08a22f6c5d581b30dd64bcc6ab90a905163bcc10080611ec60f4405181792332486c6468afd0cd619e482c91ad017d028e0098bdb02d204a40518d31003649d424f90e518f6167c6d64177a4ea42b20bac24f000905ce35284b10cf616ea0a3c4292575050e24f851c827f19cc90d4137802642241008c8d056a2b645948b6e82671b6c135412d89f2158c28f40e38026038c7988e6682471af497d411da64e337a083c45308ae337a082c715163103ee27f858081f31bac22a8611086631ca071c48125fd037e3d190d681bb197431c8bd908fa091a06bc6eb1679034e0a38d44818f43246bf40bb8026027c098914b036a099486040b78176000c05b40c380263cc47bc40c186c608ac18f40b5816a0304046807f2192357a060c0b51696392a05ac07d011602248648d7a8163337466b80872192326a057d29f1ffd02b600e92e68157466c727407b8062093203bc03308fa10c42104073810235e202cc2671ec6441a020d1bb1d4d00fe13f82791cf5006635f84ea802f0f3c1b6875507f1004e055807708d201cc05a8059007e005c00984e309ae269c39689ab051e1a8c3168190802701640098fdd002e02ac03b8073016a0164020803f0032269c39689ab1e2618c488a80b111d224dc06084f080330b0c02c4017892e02ac03980e3016a016405680af09ce01ec00b84870e5a265c20589ca802f02b401f8059015e02ac03b84690032004c00b8f130c620a3c35380c3070e25340f283990405030e02c8077222a00fc3188f13092e01cc07180af00f602ac020840b077224f4060c1191bfd01ee01f86a300f502c60398059007e101c20286d31f6d02be85a80ad8156016427184cb09ca02b41ab8359116502b6055807700e602d402c803f015a02bc35180b1139622b44d78301039e1cb455589cf0f523c4c31888ed127a18b452989c6815f02ac03b8073016a00fc20480af0e5a4cec4e540b18d461a9c4aa40af80ee11a401f828f00f6273a056c0ab00ee11a403980b5007e102400984050d2a011c12280af015a1cb42e589d70fae255a056c03f12b602b41b180a7064102be03980e30b5202ac05885cb136a02bc45940b1815626c445780af839e0e8a056c0ab00ee11a40398059007e256c4da88b30d4e073c06b828f01f227843d487ab1ed23eac42a8a67148214fc47785110b26076c46a8f9f073a24a2055c077008201cc02c8143007e102405586a3267502ae4c2884d12fe1794363407b80ee00fc204933a80ef010403d8983007e01dc03d89d9015601cc05a80410026005c202872d13ba0a3c197833b15362e1c16081df0376310c1db40ab8812101433886a3074a0c3a03dc07700e602d4020803f0812101432990d915360a3c18786a30a0501de9af805880e7016401f874f0ec20d7a02cc041007e01cc03b80b500b21d7403d898480b300fc02c8077016a1bbc37a804100e625f42048407130645342468683153629948648f5d17de020c614407b808201cc03b80b500f6252c3468355007e016437786f512fa14442268409080e112420284690e9a1a0c4c486bf0d7a40244bd8107130231dc05586c3083221d443e8977110e211c26f80af0af229a44b081c523c6239203bc04100e600fc38f8077015a218c4c286d31f2225fc9ad807300821c7c01f8077015a218c20486d31f2210140f440ad80ee1c7c058407780ee01cc0208983015a165464440b1808201cc01f908b034901de0398059008200fc222840908921bdc37c80b5035604cc4c2875b1e1d01ce02c8041007e11342228409080e1124039813307be2a6c0568f0f00ee017c29a86a5051e1a0c43186d70846422c3988a2701861e8203bc40900b2010403981330892111401f83e107be2a6c787807700c23d740588f4b1a062b0a058c3e107be1c7c07189f105162b0c2d58e3680ef102402c804100e604cc2248445007e0f7c54d8f0f015a1c7c00c8013002e02c406088630c6201dc13691e31ef2399c51d854f0e8a0d1a060c03f0032422c10b40b18162102402c804100e604cc2248445007e0f7c54d8f0f0e3e101c14c80c102ee306c34d89fb0d0643e436b80dc8163102402c804100e6)) (q (ReplayFast.packedGroup 6 0x2c0fc81fb06220c4c78e93131996053427d811f20d21f040c4837906d90e360a6886483570e346bd8d6f1b3610ac13b81aa871b01fc1c68e7d1d7616a4215825c872f105c1db8cfb19da320c1da8cb88707080c1cb83052426105c1db8cfb19da320c1c18cb8876f008422e83b71af635bc69d8253085609c42d49006876f117403f838d07164ba473e4397a4260c141cb8cfb194a33b46658d1d197216a40a2809901de483c4324397885611741cb8d7b1ade34ec1dac25304e20c5c19c4397872e0e2a1d9c2bb109240d47339044874f2fd440083a5811e01621d1cd491afa3f4c69a43a1874202349b78c971fa632621d0cd491afa3f4c7e0439f9e7a21ac5b3806282531ff42b08128873b39f40418e3c8737375c0418dbe87332b2c683423f865608fa1cbc38d072301fc75e91231c310e3603f827d1cf90e2e65c807f1bad0e1e2328ecc870b053466542c38216105c16143838b52009c232858d2326125c209837f9e6a03ba0dec18703790cee0ad81491b650a3614690890c66189a161c171202a0b0c19d437b892e464a1b9c09f02c644221b7c49b094210da1b6c7e30bf10dae27c83030a8647621b1c5651a410d7e26d81ea8037027c00d435d9ba2305c709435984924a747254357943e286c2ee8a2086ab124c26143538b120b4a19bc4ad25e9036e149825901b63e2419b911e86a31c643d9434f8b4e1274206434982ce3f921a3c2930cb6036c12c86690ce647bc8c386ff060d0d16232865921d10d0e24d814520460de43ee433b8b1a2f4418684ad0dee1be418d8fb509dd0cbe6548bcd1ea50ca66568bd31ea50c8e22985630a3504de146813685eb13ec9554269828a326211cc45108a634220a0c14109f608e20bfd193092e2ab2098c28921fa09a400a820506fa04c417a89f702fd081e65091171a1507c6232865b054e0a245cc82671c022c7c3518247040e0a9c75c81f11d810c8632d82a7051240cc75c82f9048e0f9c1f98f450c72120436c871c863f46ec6b94319a37635c218ac17109b62daa187c2031afd0c2e6c691171dc10c2614d888086030ad47fb42f38ad23ab2174d0c91b490b9e0b290ce85c7091c15f42d79aea36345158aa685ab43246c042d3851e2972168c48102660732167c57100b10b2e8dd8d32858f0a9c80042c381424b7a15fc2a71d72399c31c429f89b607d2068c10b01a2412a14bc003082104162408104851f12040f2426b947e3b7a132c5bd045f197431f40bd802200bc05e822e84c71bac6b18216849b0d241a181ad2019092e3da8e15229e374a124c3dd07c2018a122c4bf13ed08ee8dd91491d5908d66b591bb1cf508ce8648d72845743246a342239b1a46ec757421fa19235d210bc6eb2031084624091f1201107c624081f10421085615d8266842312048f78f33039906fe21790e6814704e406540598146016466d81bf237602046ae420fa1fe2162009c0132181082e0098b2881db004c076420380264d620f8c0130da907a6009919a83cb004c8b541e3802645ea0ebc0131e61074e009911c839b004c22741c98026087a00dc0130035016602c81c9016a4cf40e941c9814601647d480b1249607220e5c79b23f907260588cd90bf6432464d8bad08aa2eac66a925b04fe1ff47a88809102e0a9c29e85bd03923d1431c84430896120467083ff0c8e2d442ce92f319ca1b7c2b98713094e44ca0e4c6430cba4bcc3728ce4838b214c73a413f8ade3d44328918080b3016409f924b016904fe02c80a319c6492c05190fb019d0166051813f03ae04fc02c80a308a210a40e481cd2376071451a41c9802610a42288ce319aa07249438f51102e0a2458f907716a24d6467041c999aa32c418b80270852114429b8cdf093e439440288030f8a1e9479e80b916ce002c85e865f0b523cdc10c826f049e4c1a09fc0a3027e016405181c9039610a4228808d1b72071613e815b0389072e0468e368393335c67181c90395077e90a8af4839733546588317004e09c421484510a6e337c24f90e510061e9405c800b22a5016605181bf03ae072c0df8059039a10a42289287100e1e4c99a926f0a2507768f28a4c80b3072c0df80a319c60a2402c41db895a044c89d405988ca380486d86f9054e01620e5c1bf0146072c0ebccd903a746ec7df41cb8146041c0df8429039609bc0e981cd010246ec0d58d6083a70a2467141cb8852028c08381bf0396073404091bb095243c20e6d1bb2609072e05181bf19c6044c32d9033054e0b8c12390df0c7507262328c95019d07162d4833e837f028c86480ce835716a412e413f99b2023472340cf844a335c0438c9a8147033c72a80a3052a39945d5813f1c763d2c86782910c32119c09c84271cc2071405f8dbc827f033c051813f23ba398209fc0cf01460a5473285ab08aa04fc6de815f093e424c055848b1b5904fe06780a3052a39942d58455050e429c94b81390a2602ac245848901ad04a63ca88091881033e051924b019d02fe1008287052a4a5c09f80be819f028c0df8129050e0a548a384671c7209fc72c86eb07fe340c3238afb019e2bda094c0a3228e119c22190a702720a1c22a8129085206ac94b81c9015636dc24f90e50ffa200c4048f3d0a7a2d9c2de81bb1c89072622a8dc11c7e0c5c13f85ab038f3cdc0fb90b6838b1bac22a849f004a) (q (ReplayFast.packedGroup 6 0x347aa84170bf600e402c808501160e9c5d1865b052604de12c80c385ee0bf415782ab017b02f48a14051801a105c061813700a2105c1608a9b03e1030e006841700b2021406190f5074d030e20b85fb007207c4028c00d082e01440618137a1ea036a061c051001a0a5403c80c3194a361c215813681870034061839880f301e467640c388562be432d92870ffa202429e85bd054e0a2475c8f45057e18e417c8443060e1d44061413784fa31f41c140dd84fa0e0a06dc23f074d01e66b7807d1c790146006841700b2023c042808b00a243d464f4051801a105c02c808b010a11bc32d8295092a327411c842d19424a1c7a8881706da287415382892066037417c82470ea20c1c7a2400d80f243ec0bb80db00a204dc6bd80791eaa484c0e9886d014a09dc10a842b17e20034010845d08ca17ec0ad833f00b616842d387890f1a163478e8f5123d2125c8c98d4f0406367427e834305fd04de03c8f5502ee036c43680a5026e01440e9807f00f23d540bb80db0716056c1468e190132080c8448ebd053606720e9c05100f23d540e98cb9194a05dc935828d1996051404c819d04063472146c0791eaa05dc06d886d014a11940b38505039a0a342c690f683a701e40bb8387058505de03c8f55068e484c02881d30856366c6bd817710da029413b8c03042b04dc69d41d380f23d541a3921302ee21b40528079068e014403f842b1d7600847aa8af902c2085403181d30dce3f4c24f90e51c322d743fe88031d7a202479e848123b2148c259856123ad085603c834700a201fc75d8f5503a6058403f842b005611dc01080791fa6127c8728e190ffa21ac3ca88091d7a42241b5925e82ef01e47aa8051194a0d1c67d936f082e0e5c4369213014a05dc0e9c137071505fe08581630b2206aa0bbc0791eaa49ac7e9849f21ca00940af8ccb100a1ff441e8795101247f48ec818106d612cc68e848103ae142c4358c410abe34842b087070ca61d22028c07921f6014209fcfe116a1014609f80791eaa05dc06d9213014a0234040842d0bf600e402881371a690146046808117c22f9422b846f080617ec0ad817f1a92074c031830f0ca2115c02884fd16a215a440a91850f6a1ffc8f482bb07f9074e1a28b1f0b3e09bc19f417f88ca115c040808d02ce14141878b5300c62d4440a87ff0b1a0dec8f44177827e01e47aa83472426029421685fb007204dc04680811afa058422b83a31f82127c8728fc510060e7c6bf413f827e080c09f80791eaa074c0bf82c3241904460b8810b0a0a027c90b914b022205da0bfc1d300f23d540438655173a2e8409f80db242610b42fd803908de100c0bf8c99042a080c197421580aa009422885fb007213f410a83290ad22d448c288150f6a1ffc5568411057712842d08342842b11941a286590dee16ba0bfc45108ca17ec01c81670a0a075c5a98ca906522d4440a858d0ffe05fa0e9c0791eaa04fc06d80a50bf600e40e9813f01b601e47aa8215198e327c0a280990576080c67f42bba4d6067210ac0791eaa04fc06d921308a2119421681670a0a075c5a98cff00c62d4440a87ff24de16340bf8fc081b701e406d8259066d04fe03c8f55085a17ec01c8347014a484c09f8215010e04dc1d0421580f23d542fd8039068e04fc90980a524ae10b46638fd303a704dc7e0413fa426029492b8239085a04fc04386550232074c90690c502c642540d58ca9092e164415882150651074e0af849f21ca200c7a88f3d102e2d9c1588cad10d60cba09fd21324ae08e4216846f03a633fc862886b1f82018c09f90e483a7046405281d30272057c7e09095092e06ac2c8806306da08563738815105e0c8a0e9c4f90ac60464052831300c616440c98fc102c606ae04f8c87022241640e990ac8327127c012830280f306ac24282bb192a40d403c80110326085430f83b2876f05841c141ab882e0c840d543979906341a122c19b0489037e18b8f770046037c3c643838b520cf622e833e835743d40d54339874635da189c4530dce48841b641ab8356484c189833d021610a4228846f0706327464f825321de16a432a8271100a1ff47a8915306721dfc78e8809102e002400583110be6106c24793130d8212cc2b08c99060a13bc92b8497029a13ec0e1838f20d10e0e0d5921306260cf4085842908a211bc0438ce7004e06fc3fe8f511012205c29e85bd060a495c1c1848106da4574031438388a2339c01381bf1ea2205c4018f3d0ffa3c742d48cff16a2018c1c181631f960dca1c1c4f908a2331c9b5818d10ca04b4090800b07260e3c79b433da42610a42288081011a35a487788071ea21e4c40b833c86db15bc328848e867b16a4228827d266a487c12e8d49027235f4282830f16a62d44031431383560c4c214845106da021c19e8ce719fa3f0418b815f0b52009c0df849f1fa620143fe88031ea2331c3e288090f4a3cf440b853d01722d9c0058063043221ac2ea82b119fd0db664e8c9f076a325a19ec3130852021c6738fc1062e080c2288ce7004e06fc7a8881710061e942d4846519fe2d4403186f7163e09bc79b80e900162d24899813906790c4e2288081011a34d46b490ef100e1e4c7bb41ab870617ec9098af90806105c1cb810b035633ec652936f19da2f0c641805308ee16a4013827104a64a1c8bf901b0ffa) (ReplayFast.packedGroup 6 0x10ac066401ba19201fc0528a6504f6006c6b785ab0556042c01780310022432455a905920863f2c0b18fe4882b43249094413885e2d62207c5ab07fe4b7200dc07f1ade366c2d582ab204e3f44213824f22e60cf40fb814b0036353a19fd0c9067d102656c8f62880f000c432411d8ad60472202c2b118ea041a201ce95062e37b21fed1570fbe144c8cb8dbe87f3169456b40df82b6037a1fac031005e3fda1edc07f1b350dfe00a837e87af09d413d8cec878f0f1c1eb8ec9018e3ab40408cff085e168c32380851c9e3d7476183db1d020fa495f8dda87d3127c1aa90e487b710bc5f543d7878e0f5c046808707b608ce11990c91b5108ce22a864f1eba43246c58da30b4610bc1f482332562216c7a8840d21ca125c69f816f01a201721f4c42f0c9e4aba1f2d2b107c71f1c00243dba19232a21ebc3c72192023c53b43c79d7a0f1c8648d9d07b63d741eb43dba19236741ed8ebc878f3bfc77c845f1d7a192476b85a321923674958885b1ea2424c6f783e31d2e43bc1e343e3a562216c7a890931bde01fc68e845f010639ac085816f00ba4074068842724a90f6e03f8d1c87af020c73541a988c206a21eacfe121250f4e650808519b10c7e18f8e8087a305740a58dd31c2a49f426b90948287057484b8f3f02850dbe013831701320dbc05c43cf8102339a1e5c3171eee3c5c00243c7a2c63ba209fc42f027e06fa0d4c01f04fa06a211bc69b046d0bde59c82f7078e1d143998b96878f0bdc59c8b470e562d0a1e0c1710b1a0c34087831b06690a4e149900e85932c241648abe84734a6457c82391a0d0e1e1c38ee70aca3ba21dfc3cf2339050e22c814286db114c1b6435189020d4210bc45f042d0b460eb82d081a7009406942f588be0bd21a7c459069d06fe22881be8657021c19543bda2023d4a1dcc6b71e4d0e9e013901a874716145c440d788be035a1aac45f1b590d0e0068a3c84bb114c5b340cd88c20972009c013036d01e6276920706aa0332006c0791eaa00320e2c4590385003603c90fb068600340e280bc87430fec1b4804506690e7e2c68119094e13d212dc11904b50e662408d830b0e493438d9274870f15bc2b48eee84b7161c6c181f283c7096c82c81e2870b016472f43678be20d9c0858ab080e701cc67c437f892603b42614269811a021c134920c86c73b8c6904357806610c43d7402980520d5c1b192191cd50dee0de91c51abd0dae23e803305e610c41d4925c809b11f401982f307523c7c026402980523c0473743638ada159473443578aea214c2b48e70868f3b542b28ed6846f3e043658236868b158c695434380f23d5483a81c510e2031219fd075018900ee1d4803a866b07b49b081f4865f018c043808d19590bce35f8424844b0bcc03140c5818a033e0678225011e2942194cbd7247e154c6fe432187b20f5c31e43138626346c0af8cb8862705840ad8dec861f43341c28d1a860f346c1b18d1c8473115c11c42ff8e2a16243bb42f796722e145c0872d166d0af61ab82bd0bd64b5215eca6b0bc2298a0e2d24b00f100ee5eb803b1e1500a601481c483a716a418741b18b520aba096c153055d041e229812c81c313ec0a6831280eb00b48dd8485057a014602881b100e901e686490f505ee456407082f7020e01e423e80c50436074a03cc07905ee0a5411fc03308620bfa062c23f10022fd203cc0e105ee031408380790b520c1c1948d1b02b2456419043298b5201f413e916305550c8668e84f90ace0abc8b18cb8818b0c1c0838321052a03147544321820e03841cc8d86860f43d4183430f86fe424a157c459055d0c1e070810719ba39a472b82f71c7a16a413e88610513458c6df4177a2c634d2083d0f505ee03840838f2102ee0c1c144808b004211446ab8513037e201c3c99334851305dc17b810701c2456464d8215163e023c1448bf4860f0c1c0bb80e110dd0c1e6508177810205da17fc3a91e5905de17b915902ee041c070808508a233546708027085e021c0df8cd71ea2205c5a88ce504370a2458f4177810a086a083c2f722b2041a098d13f0695041e098810701c205dc04580e105ee041c0988177194e32a4217908d22c628d20bbc4511aae326c01381bf100e1e4c254921e8263041c070886f1941041e04282f722b20384083808119a9041e07082f708fa086c013810708e617ec01c8081092a033c0bb81bf19c204745d6865b054e0a240e987fd09f24bfc75c88390e0e1d44733854d0a9230d40c084b30261086e070808119b101be00f84150436125c03742f785fe038400682f71b223acc0418e5e85ef0034070805905fe0bdc0478d7885fb021417e42ff852a038400682ff1b22344403e8e5e85ff0a5402c82f705fb022c65142f7810a0162070d0f501c10b0e0438d38857f021c6c442bb80fe34ea157d0931066050a155cd9b10c234ea146c49f15d9085664e8ca1195232b401385a908a210bc9388b50840709f413b8d6883e3195459941d38cb60a2475c8f7925fd038683a80e082ef196c153828905f1038600683210179036e0659047049e45f205ec0bd20c63aca05ec0bd1946021c67c40bd811a01ca006d0c9001901460168ba5066a038412f90ac801b003420b80511eaa05dc06d865b05264d2412c82f705fa0abc15580bd18562f1403e8bf2817b096405e417780a2))))) (q (q (q (ReplayFast.packedGroup 6 0x19c03c80091eba484a03cc2dd00f2432400480f503910946128832c85bb0b740049067062201e416e80092192023c7ae833f9aae16ac228842f250e20143ef87c501de34c216ec0792192033c1888079219200241e3833f065e4324046827917462e7c2c7864f08a204641bb8ca30852168c1bc8c97004a104481c88050ffa10fc100855d0fa23c7421a80e9193209a42809023226a0dd41c4818104da07cc14d82b907e243cc16e40e981d2059c90b80e51f9610221bcd26f05910dde21883570b4610bc9468aea867f09e4327808d193a16ac0db4311810e01e2164c58f02e207ee5e884ad021e3d9c3af84ef03da0fac91f41f9813e405209dca5b14ae15045374079a19201e46cf831100f2002407acf5d142101e603c8009078e43241648bf117da357c06287df08ce09e48ab8d3b00c2353c8a787bb0f6e1f143f587a307ba03cc1458d6e81e7026409d85ab062e4cb499783ab03f207ec07a80f306f20ddc1b787808593432404180c522ae1f7c6df846704f206bc1bd805f00c204e41fe87bb0f6e0a2c3e28f51073a3cec2d58317084e00140ef82d9150506d67af914b24fe06d203cd0c900123d7403c8362844f163c7b283f51fa101e683a8078836f0ffc96540a9840249bc1868bd1044e466203cc0091eba432403c80a917de32945f98d9104f6168c215833d0292056c0cccd4f022234ea054c00900f23d7486483c714ca01fc05280bd072e09e42d1864900fe163c7ae8119033228045798b7901ca08a4116813902ce05c41648b2319960e2c14d80a90339066608c82790b4619247ae807f17862efc0dc845b0a2215f442288410f5a06641c58025207610442fb85f5100a1ff42ae8809086a476437484c68333163c0dc80a7202a2f4425680f706fe13bc4fe874b0a82282203cc5a307fe3d741eb92dc80130f1c00480791dca3b7476c8563258e11c4047808d010e39746868d8d101e388c0168c6b1db2322483a85911da23e242168655091e20543da81991bca4734835818106ea224c7a682431de6097a0ccc591023205bc7f190b303ea06645d34079801201e417480871df501e68648009036e01e40e4c08f17a901e61e381b70ac613e4864800900f20cfc0438dab039210a483a8d9683932fec64492b91a8205bc0e4433f878e06dc8648009010e36ac2b1859107fe28ac32a8b78836f43240048d9f036e0c460418e6c836f00247818079036e41d46458c890622072602e80e5823216447e581ed03ea0fac82c90ad0392039493a431188b205bc0b28df11c5e4ca406941b7a1923a6483a84590232164499485a904a609c40e983a71be20c447ac816f1fc64c4c064844301ca0c840db4079a192482c004c33f00f200241fc83b3011e39621d9c087076636221fcc00900f2109419f842300f200241fc8425811e021c02c88711ab50fe603c8087078e078e86483ff14560fe2004c0792192078c004808f1e190026004833f08470a2c10090a902de059490d841f8cd619e42d985c483c701e41e3864f0ac60cfc00490c9011e021c0d580590862458c01980491a6203c424f842f13f22d320d5d0750825034608c8f5902de49cc221805d01a2407426b81ab1fc63f9419081e32159104e14582011de642a4030816f02ca110c90d8e670cd62c642e240098826432403c83c7011e3c3483a80871ae216ac13a864f08e2364c214925b25e620143fe87c50efe202408c86e907fe280c1298f2f01de17cc00486f0882701e420f83a50c9e0ffc2d184310825107e03c83c707fe168c1fcc64f0ac62de43758b910b221c021d9c80f0765085e172883321c902761b9910907d6027203cc33f078e01e476a8217083e395c20a8d87005a19240ac82790ace10cc2b3820f89f240c44168839041d085e1fc8216882b020c72b42179daa395c2b38e8709f219242d2821687f33b54144ce8704ea0ffc32485a507f22bdc37592b11722216c74287c301de3784085816f262629840a68e2080f30cfc1e390c900f2366c0418e69051241d4207c2790c92168c1458ef32152018457b81650886399c58c4289a0ea11e4773804580563a542d5827508b60ffc324842b21de0fe41298b5925e620143fe83a7008a1dfc4048693140617cc20d83171ef501e603c833f0c92168c14582790dd62bdc20a8afc80f301e41e390c90846103c041839d03a60a22211c079078e4324211840f8c92103a211c083073a0e14210c2750c9210ac5f44079a0ea0cfc03c841f8c9210663758279051608048548afd02ca466203cc3c7219209e437580791b2235bc324842b25e501e63248078869f057c14640798dd609e40dc84f908b610041ff85a317222bdc958870110ae216c404860f1ea217dc2fa90930232280c07b87a9069e164403c434f987a30e42558c1523b20d3c263407988b64bcc8b490ef07f2109c24b8de91d0a01e220ad05d1f79103e27c8d5f1ade159c2d58217842e3fe4958433f881e0cfc1e38415011a343c6848bbb0ac6023c9098059077a33a413a864f0b220a645794415881e193c1e3833f2192023405e936f08524ad4158440f867e0f1c20a90c9083203142078ca5107e346c2d18649072e2f146908bc1083e215c42d8f1d1ea20fa42088cb9000605fc1c68cca881f33b41eb840e883f19249594419882a432419f82ab817a01fc13d8d9b0b46) (ReplayFast.packedGroup 6 0x6d46f98f5d1dfa3c0c38086eb02be083c718824189f6168c146420f9be63d7477e815f02ca192453641b59eba3bf478190c502de38c438086eb029a29b416682db05b228dc5228bbd144501160a58f5d005a445c83a81e5036a3bec6cd8ed51dce103c23b8044836b0a2422c85890232463c83a8f5d0a7e06e4144820f20ba3ef40da849f04523bac32485a3048106d66f886490b462de40da8a0285133b64324827b88320a22107d075041e3bac6f482438c92168c24f824186aa424a107c589149204648c7859b07d60fc410782298856034c71786490201083e6f88c0b04f21bac85686490b4610ac9798afd172208a46e541e5823216247f192c51eb24314122816f025e0684221900b03ea3f2c7fb90ad048609041368e67223246a43e7876e829700340a5419b861e431418941858b460cf20a5c14b005a06140cd41cf8ff607a40ec85310b35066e016911701a1061624091170e2a21ac82d8dfd0572066c3fd818501f5066e68d83db1d750616436819b0b0e084424083291fee1b2417f414b8a2200b4240846b0296018c2fe871520b637f415c81ce829700b40a591170902144423581cd0a0e07940eb80a702fa05ac15a82b9030a0d8c0e7c58704221c5416983f125de0d2a0c2c0a70a2219c46448c6309621c0c52a414b805a445c0a58cb90576375a0a5c511005a456486281851d7e33ec7598e191d52052c2d1842b05060cf20dacc1d0af50616016846b0902431412285870422456488b816b056a0d8c38a82d30c6e3fdc33f85c682d7185444041478ac613e4214819281e73a5c0e98dee81a30d8c0314037862e0e9a016c00d00130f1c0048063005a00dc0688e511d7e021416a40d19eba3afc7628a9b05aa3abc06890751d6d0346033856309f210a463085910232034470e81471bba05bc7f1805d1f9607d4072809c81a30464630816500ba3f2c07283732572377202fc16b036900de508802d878e0024031803701a200b402f80f3039e21c4042856b1afa10c48ab858b035e35240c28a9309162a320e7ce471c9a43246ac87df1b7206768ab82750a2503ce02f8a9b18a2392c75d87df22ae00cc2188dd71c32012404c914f01e2042408d87b70f464cbc56c90531cf9017e864805f00b215ac0428d7d22ae162c0d78d49030a191c549405f989e312c7258ea91d663aec86484671af6455c3ef805f1c32375c09c80610132453c137819d0f761edc14d87c50fd61e8c8298e7d265e073c0794153810a35da016c02d10e20f1c00480d1005a054c10780851aee10bc164420f8dd6391c21883c30c8e10bc2d18b651f7a2d620a9c4f91c963aa42b391631bae054c2d182ae805b0f1c068827b00b20b74016856308e2083a16ec0d104f601641e38009010a35e42e182c9a0623cf440c86470f7909ee068803700120f1c7548eb32192392c6bd818700a611d42b38c4b189e117c27c903120e220b441885f70bea1e5441c8f5123fa2a142a6829b235612d4829888b1cfa10dc24e916881a30f1c004806301a200da097c16f0216407402e40d1a0ea0344209812e83f7191c24741c18b4610d20c7c42d085e3a9a097c11920ea16447ae81fb031e09ec0e0812e831f3d74137827f00ba39fc0b781650ac6063a0e0c3ff0b2211c413d8c5718a63ad47558e7f0056168c013925b0c8e31bc3fe8b7914064bcc2fb85f50f2a2024374853d23b2170425b84b50a8620443f780710f061f240e08327053909ee1ff85910ac609ec507864716f109ee2c886470b4a2de20fdc3ff091612245bc85a5141d034675490c920ea3acc2158f5d1d7604642c88c51042e375c7ac816f1fc603442218fcb064203d61b99109002a004a01bc009006e03d4081d2131d52311432383bd19ee0a0c16e8e7a81eb02d467b4037a192031401b90c90012018c1e380f5020607ec6638c9f04ea0b247e04275804a051404c8ab3103a21920fdc103219207ec83a80bc83f710bc0b38c9f08e2163c015811924de44440fa8fc10302009455987fd0f2a2024038853d053616f431c87510c76110c9364103a192116c01082830102040c6a4814900b61e347a88ab2820710bc14190c9014a2a6c32385a3036e0cf4088815b1f8103d60048063006e163c288845b219233ec6bd828301ea0e446eb810303f503d667d828320ea33ec759926f1bae056c03cc5a308560cf201bd0c9018a116c864800900c60f1c03c847101ea09d49b78c9f198e13e4375856326d6063428f882d0f2a3c7401b838c84eb0a0c0408d7d1a921bac2b18c4681eb01e43238079219210bc0528a9b04f6020413a936f04fe085c07a8ce684f735f464f86eb02c2101213ac0a5153602049b786eb042e4bcc1e780f582fe3f0203cc45b21923aec67d8d7b09f21bac0b08021050611e402d87890f1e1e5478e8f3d05ca14846eb8497212a38641c6818d006f04840038375061201c2004c00900f200dc5098ed91eba0aa2058c3e3086900de004803720ce00dc07a8079011e023490980b1011a2eec1de404da4ea0132054d27506d501460548356806f03d403c800904f600b413a8f5d22ae2eac01b808f1846016423f805084eb03d4327807904ea023460c81b684f703d403c800904f63d74196c08f010e356a13dc079242509d613a827b19d103d603c80f5062343246c342dd8b4a06da07ac079082a)) (q (ReplayFast.packedGroup 6 0x33fc21887951012205c2c38cf906da14f467e85bd09fe12040e68b93068503be22a846f0852455492d40db80f24324022802d010235a4140864b085e061497986e302b635f41828d3480f3284403c90c7008a1154016865701b6021c909820708e215a4077855d10364b0424740ef8dca2eec21a83bd183101e613c80792192011401686570e3e4b6c06d80870b461b9421a885b07823d442938c9681b702340224079805a1c7c38090c9008a01e4060c08d24ad01e632b86e3085e168c5b2860108621574036881b06d901160228ebf005a191403c8057008a06e475f802d1eba3aec371871f0e02024c3cf87ad1d52046450380f702be29b40b282411c3101e6016804501823afc37286451d7e3aa422d8dd719f60a0c03c40c1805a0114754871f20ea3acc06083c10609030667d8ebf0506008475d816125c63f7a022c0451eba030477d80db005a1c7c37386531be23d7477d815f0e023b6422c8a6d02ca41d41148eea81b700b43298f59088e042c7ae802d02de3bec38f870107be1b9c5368b45029a036c71740c1805a01140608f5d1daa193413d40dba6260ccc89c40c1808a00b43268f5d0e3e1c0413c86e515fa0a2c016864d008a02be7ae871f0e021b94039c5a307fe2e42027c49701b50116022804f2192367a027c045009e018e8648ca4809f00b437282790c9a20fc022871f009e018c03990c90dca361c69d8079815a05f43c840738b1a10c47b58bd1061a4b3406092391d0a08da031c431023200b438f870115fa0a6485c87e0809f00b4372827907be193441f80450e3e013c031807306760c44864802125ca3642039c58d023214140b39217231606246ce8d3b02b629b4521866f077e130c09d4063805a1c7c031817124de2f44186911718f2353c0a48a2f14860a641b080ae809f00b438f870100e60c4c027830e80e71b945a28a6d03ce2e0c03991171b0e01e46c84073870e01e41a3404fa18a427c6ce8d872632366a022c067241601cc016864d008a456438f83df04f21b9403f8d0719723474077804f199602640c68145226a1eec0bec55d0381013e2c68431023200b438f8167066a38cc02740ef8e020c4c1838b4514da3f3c5c14073a2c60116033920b01de00b4326883f008a046438f83df04f21b940be807f17822f146838cb9004a01cc027818b06d248ec1fb418b95c2096c14c41898b0e04640cb92a680e7109c039417d88d61c041898a6d03ae05f2077c045218a00b432685870e3e0f7c13c86e501de4d0c7668bd1061a110c80586a70dfa1b4c284902503423e8417b8ae1261613441b340ef805a0f7c05381190e3e06e4380830f140e2d1453680f703b21e0c03f8aa313d22f0c5df8ccb0312062c94f8bbd069a0944567404580ce482c016864d107e011413c86e5071601fc6838025072e01ce2d19292808b0114016871f00c601fc68d406382324d8a022c067241600b402286e30a22019c1c5921300fe00941cb8b54808b00b4022864d00fe347a022c067241614440168045061e1b8c288823900ce484c05e807f19963474824818d105a1e5478e91fd213a0a6c16283751ffe30dc2d58cec808b1b8c288871f212a125c380807f1a3a0c1c2368b83106a135c26c855d16ca2e542f192b0805b03bc03180731eba0114016911720ea04642c3918f010e363c6cc8da71aaa114421481b501a6350a0dac587023205bc7f181f503423e84064800f21720e847c441059012052a077c07321ea01cc01685890232463c83a8f5d008a445c0f2810501aa0ce401687150902445c022807320ea3d740f2810501aa4b1c2c48119231e14fc077830b0c9e3624375841307fe28ac31b8dfd20be2e42077c1b51b4a34f42d18025156620143e2841301de35c20dac655036a04040698d52836b35042098daf015634ca06ac42d01a9041601680731eba079402292c70b1204648c79075020a063c0da81b6839f43946ee41b79d4e3ad470b80d31ba906d638a8589042212040c785fd258e463c0a5880b0f6a1ffc0da8e151ba63aac8e68181230607cc6fe92a8836b43bc0da8ec50a4e37620dad0e50826371a0a5d1c10a790416043804480e7003403940d5885e3612039c02d222e482c082807301aa00b488b80451f82018c8ac80bd19ee445c64f802b08e600942148ab30ffa20248e0841c820b00b488b804501aa456405e81190102018c2c492130b8604140cb81ed027205aa082c045010200b488b85c3041d03560169117241601140169117065e00b4022864f01aa445c436808d014a484c92b827909fe45642d181b70732080408281cf01ca08c206ac02d222e482c0169159008a193c0399117011a484c90680bd085a127c06a8aac80e700b488b920b036a00b40a58063008a445c90980a50b1217f4862824500e610a41078cfd1eca089c18282551fed083e040816b02923522039d15900e506d601691170296018c052851108d616242fe824509021c541698dfd1fed05ae1418184829700b40229117065e00b488b920b029600b42c4810b008a445c327827910da023492b80a5242605c411381ed1b064b6a0a5c51108d600b42c490c5222e091443680a5090205ac18082d2808b00b40a5804500c643d40f28ebf1eba3aec3758dd71d5206d470c84fb0b460d3a0dac5890232463a022c14b21ea052c01680451db6) (q (ReplayFast.packedGroup 6 0x473e8ebb0b5209f443080cd1bae10ac8b18eb28003432405790c9000200b400d804d00a200047ae802d01a201fc00d800d014a482c7ae8c83040209e42d180870b1e11447ae84690c86046405080e9192e32642808269004a31bc208843f100a1ff4401855d1e3a1e9421a9023023e0dd41c781811ffe02e40f982b5092e1da47fb80ed09dd01fe0008051003600b4068807f005a0136218804c80ff3d741cb8d11001a347c7d38ca5178a11a4321827900fe009465c80a182e2042c050858f08d22f4418681f9095a1bd43b186ef063649fc34181ef15b24464830407f80563d740068d1f0b46014c5e18bc5080208242089039100a1ff42fa85f70aba202421a91d90a7a1b7c37484b30b8203ec68e84b503fa2f443bd8cb9013203a46654051a192023403f404d88fa1f8401984691e16413c073862f1ffe01341be8050809b00cc23e82f3009901fe83a807e80a31f840288b1300ed01fe00d8001005a1174234800d04ee01fc6c88d9f085649ec0c288070f262fcc0568149033103062d5903c8037432400d40af80023d748fd40378b1e042c0b88f6503da0fac1f880f4803700047ae91fb005a000400d809d01a1006e00680011eba482c0168001001a0c147ae8fa7003602343cc85a31906021c90680db1939006e0008f5d001a1e64182802d1f4e006c6768cb90b560c5c1cb8253074d006e0008305005a3d740068fa70036168c05e807f1a7635bc129842b006d02762c7803308fa0bcc234807708620f0c26083a9209e3fdc316835704be0dc41cf86ef0ee5006e1eb80af1a3d000686490750036027415f800121ea000403680e100360274000806d113200b40348643010e03cc6b5409d801a000403680e1000201b400d809d085e0304043801b08a20ba45158d7104f2036e12980368183021c69e409d801a0004036802d0036190c070809d085e021c08081d3043d02761618429010e35049578d3280db3d64223844302de042c01680d101ca164480490a90139000686491fb00360304000801b011a4834016842f001a190c080920a80ab15bc1a24001801a006c060802d0c8641d403684010472006c234920b014a023404380bd0dd62e845ce842904f22fa464e80d102fe168c64c92b100aa13ec0a6885710b61f040e180791e3a20247a885f50bee126424e8563156610dc0008003104a106c07f811e8037432406d90f50035036e06d8ed500363b64632802d0c8603946f080f31d0e0386779905321520ae407040f384f20c5c12985a507c9039601680d1023211a40b7805d01ca03ca07cc5ab074d03860b2841f0879036e00d802d01a204642c880db1de642a40b78165083e2a2a06dc119003641d401680d101c2036c77d8e951dce168c22d825308560e9c20180f381e60272070c27104f23a6206dc459023241d401680d10c86038443580f301b6372c60a80d31c1d03ce01680d10b2204642348f5902de3f8c122900b1f96068456c9109215a3d241a140e1813a03cc06d8e991b96305410b40db83a637c496c8be8813b16440b78fe31f9602740fa401b805a006c38f80d1801a1982057c3d704e63a6200dc00d0035018e334867709622a6200dd0c923fe006c016866110d6456411c8643015e347c0318d111a362f0c5df83971996014c23b85a309f6100429f81b903361bac95881c310ae217424e84990f823cf42fa85f721560bd2057c2ab2415006e83a801b01a200b42348643015e347c03183971a3a341c2d18d071a362f1411c8217256232e442b885b02fe3c747a8830f1996101c20840afa4160aac8fd401b86c600b4321801b1a3e346c1cb8d0719da0f5c5f4401ba416006c8fd402d801a00b203cc45501f210cc21f9221091d01ce237842d027501162398471195100b603980791eba02bc762802d008a3abc16a86e70e3e1c042b7847320ea063c0f880e106da2e0c5b28e1d102a135c3ff9095039d02be06d802d00e601e4057804520ea3a9c2378e7b1eba3aac7b6864b0e3e1c0413f8103084e04ee2d28160820739ec0978dd303be2a72057c0af01b706ac03c40af808a00b403c864b015d01ce016804500e601e406d8f5d1dba15bc83a8ed108de021c6c6880f085a038471140db805a01cc03c83df1eba1c7c38090c9008a195c83a806d085e021c6d2856f0dce0db40708b83168a20546a981e10ffe40fc04f90e51a8101ce03c81ab00e5035638f8a3f0e022e0a039c079005a0114039808701aa3ec42138f5d258e195c88b8233162a20547eb8279147e10d40f18ae681ab41d432b8f5d258e09e46c48d850ade11bc06a848f102a3f5c515860081ab41d42168d8480e74324043827920ea195c06a8f5d0e3e036c371870100e5036e7e38d7080f3284403c8103008a432403c80db0276327c239802d08aa1c7c21785a302fa2acc2068025092e32d484a83c1198e33f42b780e082fb01e409d8045005a192c8648c9f20ea33e4217847308aa1ff47a887951012205c8ec853d162a0db425985bd19fe33f48208481030247f414d863a82c3192c37192a106d904ee022802d00420a0c55988050aba168c71340db80f2036c67b8045005a192c38f80811aee445c0638225177239ec1ff85a516f2163475583d1186d036e03c80db19ce16ac01380452192327c239802d0c9611541ff842f156604fc5ac87fd1ea2) (ReplayFast.packedGroup 6 0x2146c2842d0dd602140ac80b10469033608c8587019a3d640b78148819b191c08c8587231e46ec8ac81b505822a6c10e842708aa05cc24788151fae036c22a848f019a2054706882f05e905ce2b78173058e379a0b9c56f0232161c8c782c1153608742139159237605cc24b819b22da0c7419286a709de0fb4259901303022b443b98ed31b1e38948ec880d2399066e1ff819a836f0ffc8dd82c10381066e0db831704fe16940cd41738dd60ffc0b9921522da0c9435386ad16e62aec2f28b7082e70ffc0b941c1846a28ac0c5827f033505ce37581b7062e16945938173163906de1638e8e81b7036c6e441b588de11cc6c241ab862e2c5a0d0c3ff015e0b0454d91bb019e319c6c48ae7010a396403d803320e60684085816f23b60d7a0d0ce8904fe378c18e831703370a1c56a40af815e46ec067819b092a1bac8ac8059059e0bf40ac842901562cac41386751469066e8ac80af05822a6c0cd821d0b0e109c37581a080c7161c08c82c11536018c7fe9013189207d20d0c0cf24960b1c5d983ff0e02191c5be80f70ade33d20cdc1b9249601ea0ccc587040219d40bf823d032e404a057c0cf1a12354492582c719d202bc68740cf819e119c0f4414d810a021c6dc40cf819e4774925814d22b206648dd8059104e01648dd82fd08de10a492d8f51102e066c07fc45501fd066e163907682db05b429c40cf829a43240674199a3760f4a0c5c2a51ad505368ac814c831307fc919913d24210536000814d04b23e240078a3b030b00440bfc259050a039433c921a82d7096497c8285227a41420a6c1b90a2201ee323805900f605ac03d8481000216941ff817f030a009c2178ab3100a15743e2814d25e61b7c15980c1216e0a1c0fb8f61265a37da0c2c0010b4a09fc16382870e0209ac57d417f80023424689925b100a15741638d2702fb09fc060416b80b233bc0008e89187e12040a6816b004a3734085816f09b6161c0fa416b9d122acc402855d03820b1c3728ea0829b09bc62f805c80f70ffc0a6827f029a169400084ff0902160c80483151eba445c03d802719062acc97988050ffa1b7c37287c510120acc6568cc1265a34640fb91d9054e09b425990410aaa475c38c838080f700047ae814d0b4a13fc240858320120c5491d91171a0a328465b842d062e02840b08d0f0dca10d442b885b10121f0c15391d90a7a4cb400284b30b7a07dc12791d700f62c0a0b0c3f30745053600084ff0902160c80483151eba445c6598ce9193a33ac200802519062acc029802b0ffa1e5440491d9096641042aa91d7030233148fe809905361dec0fb91c88293402c14f413b84020a2c1684117898221ec1b54111993a021466a40cb8c8e34a200ac00121ea0312009c58d02e23d9c256810f019607b44428015079a004a081c2cf0a3d0406677849f196503fe2ba84f681ef09fc97940bb82d2458402e8447017503d62d48e1281db0a0c05640e985de07d2073c57f1ded039683d8b9b20a103860ac814d0a25037e321864b0011036e375827f16010336375815f016309fc03c40af84fe01ca052c317016102760068d9680ff492c6b5406d8dd611642d5916900a2201421f8fb280a311648e59168809b0f241e68f04806f007406f402d8fc20df45894001a192000200dc46f23e900060008037003633dc87a8001006e3aa400d8cf7009a3d747558d77005a0344321805110ae157478e880910360ac4756907500da21ac7538dd31c2a47648e684b30302460a028ceaf0dd6190c2118e7b04fe0d0421a4037801a00b401b801b01a200040288f5d1a0201fc7ae802d176e027465a802515661ff4404842f193e11a483a80e9017a331c8ec8275096603ec67f409d8b1e11a4085817102223d9411381ed07d6360c93a80130442045a03fcf5d1a02168c2178bb708a20ffc14c8ce704fe4a1c40287c500fe32d418b932d01f22b540fb824f22da099c3178aa480ff163c2348f65044e0fc45d7826080a30144211803700a20134000802d08a20344321807f1d8a3a0c9438f51102e01b41588ddd1d923f4c4358e1c80ff00dc028804d000201fc6be847308a200b43218e7f250e3d4440b848f0ac21ff478e88050f8a009c13f8c6f087e168c068846900da376418b932d01f2002c1278f89006200bc04e40a183be2c5a04ecc591fee046482181f5030204e40b2811f1c3501fe0168643000200dc028804d0b464ab41f4806d1b8d0146000802d006e114400d80d108d2190c0dc8bb517622edc64f8d0108d633f40298473085e168c37583e9196a042c9568ce702fe331c9b584fb0882070c2fa85f7093a126410087ef0f0e22343d480f7080a1c7c67f870b0e2a0b441478a0b1f0e2812026c00120ea063a01bc01b000233ec87a8001003633ec01b8f5d1d7600b43218ebf0b460fa40368dd68037015c909801b00ae00040268081085e014402b80a5005a11a42d1828302d603340ad81491afa3f040888d48809b000400d8057009a01460068a10809b00dc628802d08d2168c141816b019a056c0a48ebb1bae044470c4037885641d4759401b803600040268057005a0344040842f1ad2080c1c1815b02923f046a490c5006d013600d8001085e02046b48d7d04060eda00dc02d01a2006c026809d005901360008e7d04fa006c759842b0706056c1828dd68037)))) (q (q (ReplayFast.packedGroup 6 0x15603a82c11536432405180af00aa02fc7a584670522433c058856317be01ec02c40b19b82021469e40558c8e0152057cf4b08ce0b0454d80b1017e02ba058c5a3085e191c1f480b08147028c23883ff085e191c03a90c90182477406580bb019e02440b580e10199033e2b5916300b1032e238842f0c8e032c2b180cd012205ca065c471085e191c6e68dc10ad60242060c5a3085e191c22a8025042e2acc7a888171fde01648ee8e3f086209fc1438ae8814710bc32380750582432405180af0fbe02c437580f7063e021472040b19b46021473840af9a7e02146e140a3a3ba028a036c27f093e057c036407581b6443c03a40ab8216412c7e884d7001e0434884407587fe01d47ae80ab085e191c14390a7027203342d1864708aa3734013827f027e2bdc32e8df68157009455988050f8a168c7ae8287214e0594055827f062e4cb456a81f701dd02ae21782171c2209d418c40a587e602ba03ac0db085e191c7ae80a3221e01d2051c5a3085e191c22a83e91d3a09fc18b81c680eb373c9568df480074324001805c80ab168c2178455004a10447a88bdf102e3fbc02c4003a496000a022d003002208f406b4003a192000c160805c8007432402e864700ea00fc864802f008a0154001811d022210bc048c455251d000e01f842f023200bc01f90c9176601d402a8a9b07fe011422a80031e763d4440b848f162a0ac42b08d2707e64c845e480f70dbe0a9c32e919f0ef2426417c8b3f0e2e1c4c9859079087a2c42001c45519de327427c82b1102a1ed43ff8411081a0a9c001849702024254662818d024a028c89a4055808a11546548cf11a4610bc79d80851ea2338440b848f00aa02ac8df40758c8e432402e8075007e2ecc1ff90c9012210bc22a8111004e3cec09f8f5120ee205c7f78059086219745ac409180ea00fc5d983ff219200bc217801308aa024405286e5162a03dc40a8cb30ffe4982048c013037232745d08b9d042a024464b80271e7609fc07b91bf0f3a200c81c86e10272059c3d285f506de3262052c013014a009c13f9039087e3cec3fe8f1d100a1f1407b86df0026163408c80b119820c5c13a932d054e028466981f704ce09b40b38f79190203a431e40b1802646fc990813902ce06047f2831d016232bc090865d159902c618b80fe814b32cc67a8275237e059c6624075807e43240178ca9019633fc678842f1e762014042855d19c2004c65e827f018234ac1f9845504fe0c5c07c865d054e42fa01fc03f00ea21c41608001065901d61608001074900fe017803f00ea0294067800101be3ab47238eab016200047238455031e3fbc40a882f2061033e5ef91bb01b6039406740db84b20b9c0c28f88814b01d422a8f5d08ce3d2c06f8ead1c8e0294058c87102a502967ae8e47031e3fbc40a91570fbe092a03ac10700ea391c04290c91aed01d603a81072376036c06785632376191c37580b1006610c48b1804b03be093c0528085036d029671c8d031b7609fc05240b18c8e02c402c41078002041c0b290a6820f41d40d2800080eb3d7454d915723ba391c622808500ea35da01fccf7249600fa06bc1f502ce05fa01fc02f07fe3064084802f1a1633a48dd864707a634242b18599007e035c42e8cc91e7a041c191815f092e425465b41099832191c67491bb07a6004c08c858d196e0c5c13f810916f22c8457882ef063a404c1a481f4821333a48dd83d3002632dc18b8d0b0ad2343c8df932102ce3f9418e80ff8cba2c9206dce5b010a362a067c1491b1103363758404815f0a1c428403f8b32036a01ad0cf05221862017c02f0002033c01a90c922b20164057808f031e006e00d800100b215c422a86470b4603fa01ac03f005e0004067845522b20164323808f0002456402c8bab0a7e3aac622818f1d4e0b3c237848f010a20546bb87b5090608ec8ad9011006a385493a8181239a45d46e9403f805e033c01f90c922b202bc217800100b2023c00d8001059e016422a8647091e20543ff8f3b05d502be0008059011e02146be407980023c3202ec001018900fe0178001019e01748ac8059007e023c0c7403fa2b2191c00082cf00b200fc375815900f101760008e59011e3aaa017c0cf015e033402e8675005e4564867829103320164167807b810a04e48dd84550c32109c03d8d390c8e168c23780ff891e20544178fd704c500be33a9159085e3d2c22384430522433c8dd8455033201640428d931a7a191c237802515663d4440b80ff091e369c2b091bb17ee0b0454d81790c3200bc80181090236134c0c4834b034e155a017d1bb17ee0b0454d8031005e0fbc1d1407b8ae2115487281931ea210e440b81fa80bb0334057915900f6017402c82cf03361bac13f8159085e2e2a0cdc5a3182a191c8dd84550dd605641f4807904de066c94b80851ada08ac2378ec705e9066e04282ca81df4af419240ab827202aa02ec5870232463c8ac828700ba0a9c85b8eb9040a0d44545407ba2b203348dd80cf00f602146b88d930c8e03bc2ba82c71b4d05ce0ac8db682d70c640428e3e819b02bc06780cd02e645640cc80e580b2433c14882590dd6066c94b8ef302d608f4072812720ba219a0cdcb8d219d05ce8dd8d89010a066472c4149810a396206dc27f0869033605791bb0582033c0d080cd0c8e456402c82cf0163) (ReplayFast.packedGroup 6 0xc6f640d5800632e2069c0031be5033e0018dbe819b000c60440cb80063af2063c0031c95030e0018e688183000c71040bf8006353a05bc0031c5d02d60018e2c8167000c70c40b1800637a2057c0031d2102ae0018d10814b000c77340a380063aca050c0031d0d02760018e968137000c73e409980063a6a04bc0031c7902460018e94811f000c6e5408d800633b2045c0031a0d021e0018bc4810b000c69d40818006357a03fc0031b3901ee0018d6e80f3000c6cd407580062fba039c0031b21018e0018ca480b3000c6cf404580063682021c0031af500e60b880388083000c0008e4a8073136c7b24003801a000c8648039058200040e44039a192000c02180590086022c8648063000601146558039008202fc6a04041808243240018063008a32ac5ef8d97085211bc021935d1b4a15c41488bfb04b200e403a86430185018e0428042808b010c04580432192000c0228059810a3602022c043037201048648451000601142b8815900b2021410f8cab1a82458c6cb83ff14564ca423792871ea2205c1b68dab00c6354c05d816923cd018e02090c90006365c2379329043e11449438f51102e0db46d588031e7a1ff478e8159037213ec08182c71b5244dc15b800b07260e3c16b4059808a0104042842f008215c48648003211a2cac6d486e7058e36aa022c0032192021465591dd1b49008618b8021016e02cc205800b0045010e02090c9008601e42178d14808701e40218045006a036c2188058808b000c03c804304b2338c5ef8d171f1201140318675197d018e0018d250082029c0af814700c634a2022c2590232163419b8044808701e4001807b012241d4043808101320234051880b008601fc6f540438c86000c01c8f59025e05bc7b080ab08860b7c021812300e501fe0018041085e432403f8d40811b01040138003085e4324228831721ca127c0af80d306ca20143fe88030f8a20243d280b9012a002c003809b012e02341ad80fd0f523da424692b9087213e425c808f083640fc0cb8ef4813341d40408003008210bc08c86511d4a164499091bf014206040b2835c8123000c02080591c8610c48b183ff1a06077c6e2842f0355021e00180412192114483a842f0102021c048809901462054247846f08e60272051c041004e1ffc0df4099a0ea020408c8003007215842b1856f01320286097816f1ec24bc405540999eba37e46fd821d007f197401f40918082009c0019075085e43242288317093e057c87280d306ca20143fe88031ea21f1440487a51e7a205c05c825d05620254005809b012e02341ad80fd0f523da425c808f02ca40fc8df81971e0d023e71491d91aa502360138213043209bc85180f4810f41d40408003008210bc08c8e93010e443c6e840878006087c239804108a2057c03a80d3028e1584709918f1d4502060018041085e3d7486484511de23a7c6d292870ffa202403fc53d0b7a451c14390a7054e110c75c81650c1901ee0018079008243242288ce3195633cc08c847307fe2ecc21792870ffa20e403f86430ca234b41f98591264201ec0c08d2508d60d4c694856309f227fc59a92b90a9a0eec569407f800633cc020842f08a24a1c7a888170ffa20243ca90c9195611cc247856100f634941b682b11a5a34a499091590302345c8fe853d0536099203dc00319e601042178451250e1ff44048bb307fe009c8648cab08020c1465f8317014210c468b802b23b212cc153807b02ce46fc8888d2d032e04fc694407b9e3a014c6688099028a1dec43281f71a5209b427f84811cce155203cc0030002394203ac4512549010600180411a1a023400180411a1a02041114041800601041608001055101060018223033e41d40204073a0e6042c0b78fd109b607ac8848257064245e2020c0031d5e01a46358039023201041488b5a8083000c7578ed1085a01a41ff80410ca2029477240418006088c7578f5d1dba01a40208ee10ac60ac440988090a7a01cc77287010dce03545b28b9109c6172c5ca407380063abc03480a48083000c76e8069007208742c3803f1dca15bc06a403f82c20fcc22383528007000c01f8041016a000c01f842f225501060ca8000807f00fc0468002807f0104104803f0006022c03a8001237601fa020c003008246ec02ac00101690106020803f000641d44374041800600fc11a82810082022c03a800123760ffc5158647085a01543c8878b0aba205421a8395000246ec15380731b16158c2b48d891b1e0c1484c865d031648545924073800246ec16386e51b1d015600091bb0502007c22a805b027246fc6c780731b120c1402a40418082361203ace472376356a02ac0ed1a6d00fe0408002805f19741f787170eed006e233850502d9000e017803f2192000c02a80df00ea01e422a842f010a3fbc40a87ff1566009403d842f011e35f40bb801a80f711542178fef102a1ffc5598025010a023c3ef8d3480f300bc01f800300ea01e402a80df2192000421785a300f635648338d61056220547eb92b080f7168c217807b000201640438f0d22c60ac41ea8db880f301d4238805501be432421780790ad60214048808f1ad101e621784710002028c03c8563012238dc0438d568147000403d833f1ab101ee000819d00021f7c0a64075a192015403a8085011e031a03ac00114ed)) (q (ReplayFast.packedGroup 6 0x1e5c405883b23fa14f48ec854d053616f42df85c1096a1c1c1e286390cba054c3718709053a492c3e4808d0fde009c24e8b2c801f000c256806700be02a40d787df0206059c0628165010e0584089916308f213f40558c830b4606843cb880b1076213c8fe91d90a7a0a6c25985bd002e18e4321865d02a615b42a6800f049e096417883ff0be61cb4543400f93ee044c256804703b6003c00880311f0244a4277852d0dca219c6b38f46802f11e438392950ac215b40e881d509de03ec3aa89e68007003400140058e2a1974240863d1bfa4c241f786c92505000e0168003000a00040d3400581ca03fc00b808b107e001403e808a800b03bc92580a102b6001200bc01701de0a9c8a38287216e429c2218c54802f03fc072801724960b1c050815b01ea494c1d84017a28e0a1c85b84431d72091c15381bb15b5000e00180550006019c68a802d26520654004c07d16ea0e12001c02d0006000402480090246000400b8176804b0f7437583ac802f00040168017004a025c03680c2804b005c000801b00da061200dc0830235005e00080170082090c0614017802e063404190530536046c09d86eb0b4610ac84981291655005e0c690530536020c065811b030e072c5d440098002048c000817708b60124000802f0012010404b838508560ed2004c46703d200bc0c680170b16005c38f80090c86012c04181510b46009422d809b01960c5c0c3842b250e4bcc81c8f370ffa1b7c21f800b1e3a006c08f80b2805f0a2c8298ef300ca107c86a40178002019c06883fb049200248ab80b5035e19145444003805a005c925802f000604940848149004a127c99490e50b52201440187c50f4a0c5c0af8a17017203c400590b70432004481740038802014c22d8003019a02c406b808f005616ac013842b250e20143fe88030aba202479e9147216e429c29e91d9088607dc12381390b7e1dec0dd80d901a61b8c0d2843b087e17dc1dc80508007168c0198003093e01b48498355015e30543fe86430c8a20240a580988067168c001806d0dd6027427c834e8007168c22d8091014a000c13f842b038d00be0b381ab01a9005e00b91dd02cd005e00b91dd01a9005e016924b07fe005c8ee845b011a02ac87788050aba0b1c0a9864502f9005e92591dd0b46116c04680ab190643bc402855d002e190c32e817d02a5005e22d90ef0ffa202429e85bd054e20143e28639002e09fc076932d07e607dc5bb401788b643bc3fe88090a7a16f41538639100a1f1413f80ed062e005c07c824f025500b60178057005a019c01d921322b203dc07280ff08c602841409123018201dc260843101c211f401982f300fa03bc858887b20f201ac99080fd035203d201dc02d005e015c033803b241601dc26081490b5210c40928c8908fa00cc179807d025e0464858916510f601ac084906d10c101ae1f3811922ca163490081f2807700bc02a802d005e0ffc0ca932505822a6c0ca85a300fa01ac04b402f805a105c033817107fe00bc07f80e5014245642d2907501ee03bc0c3811d20ea00ea017c3ff005e08fa054c0b5031d012e13c827f01350126000819a805f01dc26084b308fa10c41d4915900660bcc20b81710096059c0928145029241d423c85a9022e468c024812f09921354017813f0ada152c5b680b7093e455c084404b80ee130423e8431209e0ea48ac803305e6105c0b885a30152036c83a81172346012c02480cf09aa00bc06986450ada2de45bd862d05e22dfc3968b34815301dc23e803305e6105c0b880a903560a1c85381171d720df483a817883570234036810c8153168c20b817123ba0234035c2a7086201dc8ac847d00660bcc03381df062e09fc56a8b0500d600ec54090b120f248fc1768320807701dc2609159086211f401982f303be0c5c13f8ad515020cc47c7803b06420bb4792402d88fa00cc179841702e201dc260802d0151069e08e80ee805b0ae40168ffe824704bc04181228333109c7e941758c86193400441078dca1bac083415b8b46169405040eda4960a9c04682fb0b4a09fc18b817480470a6c0cc4005854e0a0401180ed02b60c5c0fb879104da1f143f58375000a0ebc12786e5213203d20d2c6e30c8a182a026c09f009a05a481541338516080482b81cd02d204ca07dc07d02a503ae24080fb0ff603ac19081ac8343059c3ff8f3b0cea02320cfc6e7027d067602b819b80ce031205ac183016904c612c81308043117401040f38c9203ca07cc45b01f106663cb880b1881064e2308c5c8313062490f418f837a0402076c46301d90476041811c816b061c05a418d8106028a02fc50500bd04c61008285191a421415182a10261000e00184028317000c187418980060c4a0c2c003073905fe001835882ef000c1cd417380063f320b8c003152905b60018bbe82d7000c5e141678006347a0b2c00319b905860018cca82a7000c690414d80062fca049c003012505260018e98828f000c775414580063bfa09fc0031e0504be0018e6c824b000c6f8412380063afa08ec0031d51046e0018eba8223000c628410d8006346a084c0031df5041e0018efc8207000c68e4101800639aa07fc0031db103f60018ed481ef000c76b40f580063b6a077c0031cad03a60018d8681cb000c6f040e18006318a06fc00318c9036e0018dee81af) (q (ReplayFast.packedGroup 6 0x1d40048b7500e5004e00187c5000e018c074912b0b56003c00f8281000a06e4009851102ae21847298fdf010a1e3c79e8113009e05ec81881d700fd004e001800700c600140aa8012802f021405f801b229e01fa009c00300f2000c00380630502007c7ef87891e3a03a43e285ab0bf607a403f800b017e1414904907d00e5002e001800700c600148a79137010a0254005811300dd003e001800700c617ec2138d1501d1001e0018013001e001c03d829500b24774853807901d201b495680850c8605a421880168027000c007800700f60a5402c827f00260a1c1ff8ae8801f000c007808501d2458c21580728027000c2d580e8801f000c003807b052a016400791dd00f1003e001801c800f000c0a68075000e04c4042400780064d7403c829500b21bac8678259000a06e4053800f02f100160018081000a01ec00380631eba0b9c847807901d200d405f81990109001e001800500f6096404090b1084e03a40068d14800b000c040800700060114009805900060a54031827d003203a422e8005100e1e4c99a80ad017e49bc04240058006117494390ef084e01cc8b190b1000a021200dc00321de4564039401980060a54031807500f211840d4819300fe1e3410e8f5101d2109c94340138026000c03c80e9032a01b4031910f0109004e0018018800f000c040800700b2000c00980199eba006c03140078006020400380190109004e0018007010a01e40098059003b01b407440078b22000c08583f303ea04e40b78063000e016400dc19501d1001e001810b029a001c21380dd01d1006600180810436004e001829500c64c840748003030201e400985a900fe42ec0cb80be8027000c03c849f02ba118400e84f9002602040ca80590032159402283f30cbe0a4c03d85a9006d0066001849f060606c421392ed00f5004e001807909f2127c0ae8461003a029c02b85671752050c0968831106e09bc2cf87a30f264bf40c4807a802309fc70f400f9de63fec81081270d5644f47c984a510cd00262bf84ad003213fc25e877d08f6039c276803d07b20452003c2c115362ffc8b28c04800b093c22e85a904fa0f2a001c00522c6000a002c011001e037c0028009001a01a423186430006019c000865d0026001c07a80fd01821b8c141924b0142056c94893348023006c007c011000a003402b8067028e003c0ca80bc801f00440078004802300340028067002248240004011801a001402b8067018a019c9044009801a002400080110013019c00280090046015c00180ff01be001c009846b01fa0a0c0138481054e038c7a2824704d9009e060846301ee492c15380a102b6007c99a81a90f221e2407a87c51e3a42641c6824f2121004e18a8012804706549948d1480372b2c0024009800a2b2c0338d1500124ca2008c19d0009003e03e8384800b00140008003000a443c002800f0006492c00681670116023404382c11536161c8ac821d0072320c08692ad0c8a00fc0a9400f800a00040018005001e443c045400f8006001488780050006003c081816109fa11e40b6816b001a059c16081b900ce41d40098c830156168c0c5810d034200ac375880b038a1074925849d0932024c2df808d0f3e09fc30985f70fdd003e0438003000a001e0b1810f09b6083484d9094800b00340028007034d001600380030116003c92580270142321407e848101de038406f80ff02d20ab428581a3227209fc0ac86eb000a03d43808a0d07c229145188a5f05de0b84969863c801f000c92580a101de03dc0c380ff00ce02ec1ff81af02b609fc53e4007801a001c007801b024645640088003190a00b4011808301860e1421080968047116c051809b023610ac87792ad0ffa190c08240118052000c0919159190a120401685850e2a00440618385018e168c324842b25623f5c099802320a50046240806701062a6c088813320a608049b482b5002100b6068817f0e020fec0838b45005a1924063402d81a21c041fd817f020e2d1404186808053000c01483ff0a16027c0b48135190a044c88d80c9009a12948b6910d005e03440168109025e056415e402d8b4600b2017c5850e2a1dca016c17f020e2d02014c00302d242a200dc00f03350046444820a801f003c00384810022006a013c481003745640c84011801e000c0b490a6801f001c001800f00222b740b38165021a05848ac85a3030602ac6418477005606843cb880b00e214f414d85bd045e054c0a0882d10623c747a8829723e5004600184ad000e15fc0078add02ce456408980ab0022190c32e81532496023487788050aba05f2008c1670b460594033848109fe09341608a9b000603ac0a9864500220ffc12c8137045a44ea008cb7903a2280a007c007000649bc23581d6800f00340078011004e048c01480a9000e01040808513018605d427e81730366168c958885710b63c743e1838d0242002c1ba8f2f1de60612003c0070106032a003c0290152000c089847902e6006c2b384f9010640c4059882d0f2a3c741c68121000e0dd40388ef3053606141369167267100a600180670175009e001806722c602ec05481af004e19742c980290e022a5c083819f0211009e03380030176005e14382e3216d0046007800300ce040c0b3816502d605b40868479030e159c27c80c50656458c0558c830342) (ReplayFast.packedGroup 4 0x10c90016000c004807b000e016400280430c920004040800d000609e414590a91de6018409c837508ce01e495887ed00490036002805c8013000c0038059000a010c324800101021694129808900c6003400487ba801b000c00380590b4a004400280430c92003403c92b110b63d44007400d8006001402182530022001c02c85a50c920004040808900c60024402800c8023000c003805908b603a2007c003000e01640028043001a01e4079808522c603a48778072801b000c00280430002020404480630fbe455c00b80e88013000c2ae87c52562002403c400b8006001c02c85a301d1002600187df00220212003c015000b000c002800d00b100160018005249601ea002c009000603a4007800700c6007c1408463000a053403a8791100a4c3402d9169010a04e409e8157092e49fc05f8079149a14148a540098f8a004c004800b0006021407485ab001e498c008400b80061f140098009010a03a40038063000a053c1408463261a1e343d1912b01e20082004c1130006001c2fd846b088e018c0078005029a01d40048139027a02fc80b914b03b9002600180070bf611ac03180e90b56007c1408e531fbe125c3c488851e3a02fc005807f000603a4007800700c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36157 : (runProg 6 (evenMask 217) (s36157,get4 s36157 0) p36157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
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
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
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
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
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
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h30 h52 h66 h68 h85 h94 h98 h104 h108 h116 h119
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s36157 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z5038,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6176,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2762,(R Z7297 u98 98),Z2762,Z2762⟩⟩,⟨⟨(R u8 Z357 8),Z3866,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1114,Z5241,Z1114,Z1114⟩,⟨(R u119 (R u101 Z1998 101) 119),(R Z6609 u104 104),(R u119 (R u101 Z1998 101) 119),(R u119 (R u101 Z1998 101) 119)⟩,⟨(R u121 Z2944 121),Z7507,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z593 68),Z4280,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5507,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2307 101),Z6979,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3208 u94 94),(R Z7811 u104 104),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z724,Z4536,Z724,Z724⟩,⟨(R Z1496 u94 94),Z5847,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2464,Z7115,Z2464,Z2464⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z911,Z5085,Z911,Z911⟩,⟨Z1813,Z6304,Z1813,Z1813⟩,⟨Z2797,(R (R Z7354 u98 98) u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z441 65),Z4076,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1175 85),Z5306,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2137,(R Z6891 u98 98),Z2137,Z2137⟩,⟨(R u121 Z2976 121),Z7556,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z642,Z4344,Z642,Z642⟩,⟨(R Z1356 u94 94),Z5632,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2354,(R Z7015 u104 104),Z2354,Z2354⟩,Z3265⟩,⟨⟨Z760,Z4600,Z760,Z760⟩,⟨(R u30 Z1516 30),Z6031,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u52 Z2544 52),(R Z7151 u104 104),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3412⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3758,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u91 Z964 91),Z5139,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1888 37),Z6390,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u119 (R Z2858 u117 117) 119),Z7406,(R u119 (R Z2858 u117 117) 119),(R u119 (R Z2858 u117 117) 119)⟩⟩,⟨⟨Z497,Z4140,Z497,Z497⟩,⟨Z1201,Z5402,Z1201,Z1201⟩,⟨(R u108 Z2205 108),Z6916,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3052,(R Z7666 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z675,Z4408,Z675,Z675⟩,⟨(R u91 Z1388 91),Z5741,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2388,Z7050,Z2388,Z2388⟩,Z3281⟩,⟨⟨Z784,Z4664,Z784,Z784⟩,⟨(R u27 Z1566 27),(R Z6070 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2604 52),Z7196,(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3483⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z3817,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R u85 Z1069 85),Z5179,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1914 37),Z6484,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R (R Z2911 u104 104) u116 116),Z7455,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u91 Z546 91),Z4204,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1229,Z5460,Z1229,Z1229⟩,⟨(R u108 Z2265 108),Z6941,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u30 Z3167 30),(R Z7760 u98 98),(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩,⟨⟨(R u30 Z691 30),Z4472,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1421 91),Z5782,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2435,Z7076,Z2435,Z2435⟩,Z3304⟩,⟨⟨Z813,Z4728,Z813,Z813⟩,⟨(R u30 Z1622 30),Z6121,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R u52 Z2660 52),(R (R Z7249 u98 98) u104 104),(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3642,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z883,Z5053,Z883,Z883⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6201 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2771,Z7306,Z2771,Z2771⟩⟩,⟨⟨(R u8 Z367 8),Z3881,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u85 Z1125 85),Z5264,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u8 Z2029 8),(R Z6618 u104 104),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u57 Z2948 57),(R Z7525 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4296,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5568,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2316 101),(R Z6995 u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3214⟩,⟨⟨Z735,Z4552,Z735,Z735⟩,⟨(R u30 Z1504 30),Z5852,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2471,(R Z7131 u98 98),Z2471,Z2471⟩,Z3372⟩⟩,⟨⟨⟨Z88,Z3722,Z88,Z88⟩,⟨Z922,Z5090,Z922,Z922⟩,⟨Z1819,(R Z6318 u104 104),Z1819,Z1819⟩,⟨(R Z2803 u117 117),Z7367,(R Z2803 u117 117),(R Z2803 u117 117)⟩⟩,⟨⟨Z462,Z4092,Z462,Z462⟩,⟨Z1180,Z5368,Z1180,Z1180⟩,⟨Z2150,Z6896,Z2150,Z2150⟩,⟨(R u121 Z2980 121),(R (R Z7644 u98 98) u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z650,Z4360,Z650,Z650⟩,⟨(R u27 Z1365 27),Z5648,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2367,Z7028,Z2367,Z2367⟩,Z3269⟩,⟨⟨Z768,Z4616,Z768,Z768⟩,⟨(R u30 Z1520 30),Z6040,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u52 Z2557 52),Z7164,(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3432⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3763,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u91 Z979 91),Z5152,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1894 101),Z6458,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u52 Z2872 52),Z7425,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R Z506 u66 66),Z4156,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u8 Z1207 8),Z5408,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u108 Z2253 108),(R Z6922 u98 98),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u108 Z3097 108),Z7679,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u30 Z679 30),Z4424,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u91 Z1392 91),Z5751,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2403,Z7056,Z2403,Z2403⟩,Z3288⟩,⟨⟨(R u8 Z788 8),Z4680,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u91 Z1580 91),Z6080,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2648 52),(R Z7205 u98 98),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3539⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3835,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5184,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u101 Z1941 101),(R Z6558 u98 98),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2930 121),(R Z7462 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4220,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1236,Z5467,Z1236,Z1236⟩,⟨(R u108 Z2269 108),(R Z6949 u98 98),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u30 Z3176 30),(R Z7771 u104 104),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨Z702,Z4488,Z702,Z702⟩,⟨(R u91 Z1425 91),Z5787,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2443,Z7083,Z2443,Z2443⟩,Z3308⟩,⟨⟨Z822,Z4935,Z822,Z822⟩,⟨Z1641,(R Z6130 u98 98),Z1641,Z1641⟩,⟨(R u52 Z2664 52),(R Z7257 u104 104),(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3668,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z901,Z5070,Z901,Z901⟩,⟨Z1735,Z6216,Z1735,Z1735⟩,⟨Z2777,Z7314,Z2777,Z2777⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z3886,(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨Z1133,Z5292,Z1133,Z1133⟩,⟨(R u57 Z2067 57),(R Z6628 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2952 57),(R Z7531 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z605 68),Z4312,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1307,Z5594,Z1307,Z1307⟩,⟨Z2329,(R Z7001 u104 104),Z2329,Z2329⟩,(R Z3236 u55 55)⟩,⟨⟨Z751,Z4568,Z751,Z751⟩,⟨(R u30 Z1508 30),Z5858,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u108 Z2480 108),(R Z7137 u104 104),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3378⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3745,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z932 u66 66),Z5100,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u108 (R u68 Z1853 68) 108),Z6332,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R u119 Z2841 119),(R Z7376 u104 104),(R u119 Z2841 119),(R u119 Z2841 119)⟩⟩,⟨⟨Z478,Z4108,Z478,Z478⟩,⟨(R u119 Z1184 119),Z5378,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z2168 u98 98),Z6902,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7651 u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4376,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1379 91),Z5691,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2375,Z7038,Z2375,Z2375⟩,Z3273⟩,⟨⟨Z773,Z4632,Z773,Z773⟩,⟨(R u30 Z1526 30),Z6053,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2585,(R Z7178 u98 98),Z2585,Z2585⟩,Z3439⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3799,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u52 Z996 52),Z5159,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R u37 Z1906 37),(R Z6464 u104 104),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u52 Z2876 52),Z7431,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R Z511 u66 66),Z4172,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u8 Z1213 8),Z5431,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u108 Z2257 108),Z6929,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3118 57),(R Z7738 u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u30 Z683 30),Z4440,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u27 Z1396 27),Z5767,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2418,Z7062,Z2418,Z2418⟩,Z3294⟩,⟨⟨(R u8 Z795 8),Z4696,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u91 Z1590 91),Z6098,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2652 52),Z7212,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3550⟩⟩,⟨⟨⟨Z326,Z3841,Z326,Z326⟩,⟨(R u30 Z1106 30),Z5190,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u37 Z1960 37),(R Z6572 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2934 121),Z7474,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z565,Z4248,Z565,Z565⟩,⟨Z1245,Z5488,Z1245,Z1245⟩,⟨(R u108 Z2273 108),Z6954,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3192,Z7784,Z3192,Z3192⟩⟩,⟨⟨Z710,Z4504,Z710,Z710⟩,⟨(R u91 Z1429 91),Z5805,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2450,Z7089,Z2450,Z2450⟩,Z3312⟩,⟨⟨(R Z827 u72 72),Z4980,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1651,(R Z6139 u104 104),Z1651,Z1651⟩,⟨(R u52 Z2670 52),(R Z7269 u104 104),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3692,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z907,Z5081,Z907,Z907⟩,⟨Z1773,Z6246,Z1773,Z1773⟩,⟨Z2791,(R Z7335 u104 104),Z2791,Z2791⟩⟩,⟨⟨(R u1 Z411 1),Z4060,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1147 u94 94),Z5299,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2122,Z6885,Z2122,Z2122⟩,⟨(R u57 Z2956 57),(R Z7543 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z4328,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨Z1331,Z5616,Z1331,Z1331⟩,⟨Z2348,Z7008,Z2348,Z2348⟩,(R u119 Z3251 119)⟩,⟨⟨Z755,Z4584,Z755,Z755⟩,⟨(R u30 Z1512 30),Z5906,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u121 Z2523 121),Z7144,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3750,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z936,Z5115,Z936,Z936⟩,⟨(R u37 Z1879 37),(R Z6369 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u119 (R Z2854 u117 117) 119),(R Z7401 u98 98),(R u119 (R Z2854 u117 117) 119),(R u119 (R Z2854 u117 117) 119)⟩⟩,⟨⟨Z484,Z4124,Z484,Z484⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5384,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R Z2193 u44 44),(R Z6909 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7659,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z671,Z4392,Z671,Z671⟩,⟨(R u91 Z1383 91),Z5735,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2379,Z7044,Z2379,Z2379⟩,Z3277⟩,⟨⟨Z777,Z4648,Z777,Z777⟩,⟨(R u27 Z1559 27),(R Z6062 u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2592 u98 98),Z7190,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3446⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3811,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u68 Z1027 68),Z5172,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u37 Z1910 37),Z6472,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u119 Z2887 119),(R Z7447 u98 98),(R u119 Z2887 119),(R u119 Z2887 119)⟩⟩,⟨⟨(R u27 Z528 27),Z4188,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u8 Z1220 8),Z5440,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u108 Z2261 108),(R Z6936 u98 98),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3144 121),(R (R Z7745 u98 98) u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u30 Z687 30),Z4456,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u27 Z1401 27),Z5775,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2431,Z7070,Z2431,Z2431⟩,Z3299⟩,⟨⟨Z806,Z4712,Z806,Z806⟩,⟨(R u91 Z1598 91),Z6110,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2656 52),Z7232,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3570⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3860,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u30 Z1110 30),Z5205,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u37 Z1973 37),Z6590,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2939 121),Z7487,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z588 u44 44),Z4264,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1251 u72 72),Z5496,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u37 Z2278 37),Z6973,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3201,(R Z7803 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R Z720 u94 94),Z4520,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u30 Z1457 30),Z5839,(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨(R Z2458 u44 44),Z7109,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3316⟩,⟨⟨(R u1 Z833 1),Z5017,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R Z1655 u94 94),Z6158,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2722 u21 21) u55 55),Z7284,(R (R Z2722 u21 21) u55 55),(R (R Z2722 u21 21) u55 55)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z866 65),Z5043,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6185,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2764,(R Z7299 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u8 Z361 8),Z3868,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u30 Z1115 30),Z5243,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u101 Z1999 101),(R Z6610 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2945 121),Z7509,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u108 Z595 108),Z4284,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5508,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2310 101),Z6981,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3209 u94 94),(R Z7816 u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z726,Z4540,Z726,Z726⟩,⟨(R u30 Z1501 30),Z5848,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2465,Z7117,Z2465,Z2465⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z914,Z5086,Z914,Z914⟩,⟨Z1814,(R Z6312 u98 98),Z1814,Z1814⟩,⟨(R Z2800 u117 117),(R Z7359 u98 98),(R Z2800 u117 117),(R Z2800 u117 117)⟩⟩,⟨⟨(R u65 Z443 65),Z4080,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1176 85),Z5308,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2140 u44 44),Z6892,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2977 121),Z7558,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z643,Z4348,Z643,Z643⟩,⟨Z1357,Z5634,Z1357,Z1357⟩,⟨Z2355,Z7022,Z2355,Z2355⟩,Z3266⟩,⟨⟨Z763,Z4604,Z763,Z763⟩,⟨(R u30 Z1517 30),Z6032,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u52 Z2553 52),Z7158,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3415⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3759,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R u91 Z967 91),Z5144,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1889 101),(R Z6454 u98 98),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2859,Z7408,Z2859,Z2859⟩⟩,⟨⟨Z498,Z4144,Z498,Z498⟩,⟨Z1202,Z5403,Z1202,Z1202⟩,⟨Z2222,Z6917,Z2222,Z2222⟩,⟨(R Z3075 u44 44),Z7673,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z676,Z4412,Z676,Z676⟩,⟨(R u91 Z1389 91),Z5747,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2389,Z7052,Z2389,Z2389⟩,Z3282⟩,⟨⟨(R u8 Z785 8),Z4668,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u27 Z1570 27),(R Z6071 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u119 Z2632 119),Z7197,(R u119 Z2632 119),(R u119 Z2632 119)⟩,Z3491⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3823,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u85 Z1070 85),Z5180,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1915 37),(R (R Z6538 u98 98) u104 104),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u57 Z2917 57),Z7456,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4208,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1231,Z5461,Z1231,Z1231⟩,⟨(R u108 Z2266 108),Z6943,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3172,(R Z7762 u98 98),Z3172,Z3172⟩⟩,⟨⟨Z698,Z4476,Z698,Z698⟩,⟨(R u91 Z1422 91),Z5783,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2437,Z7077,Z2437,Z2437⟩,Z3305⟩,⟨⟨Z815,Z4732,Z815,Z815⟩,⟨Z1626,Z6122,Z1626,Z1626⟩,⟨(R u52 Z2661 52),(R Z7251 u98 98),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z894,Z5056,Z894,Z894⟩,⟨Z1726,(R Z6202 u104 104),Z1726,Z1726⟩,⟨Z2774,Z7308,Z2774,Z2774⟩⟩,⟨⟨(R u8 Z368 8),Z3882,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u85 Z1127 85),Z5266,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u8 Z2030 8),(R Z6620 u104 104),(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨(R u57 Z2949 57),(R Z7526 u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z602 68),Z4300,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5582,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2317 101),(R Z6996 u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3232 u55 55)⟩,⟨⟨Z738,Z4556,Z738,Z738⟩,⟨(R u30 Z1505 30),Z5853,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u108 Z2473 108),(R Z7132 u98 98),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3724,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z924,Z5091,Z924,Z924⟩,⟨(R u52 Z1821 52),(R Z6320 u104 104),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2804 u117 117),(R Z7371 u104 104),(R Z2804 u117 117),(R Z2804 u117 117)⟩⟩,⟨⟨Z471,Z4096,Z471,Z471⟩,⟨(R u119 Z1181 119),Z5370,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u108 Z2155 108),Z6898,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2981 121),(R Z7646 u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z656,Z4364,Z656,Z656⟩,⟨(R u27 Z1372 27),Z5671,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2368,Z7030,Z2368,Z2368⟩,Z3270⟩,⟨⟨Z770,Z4620,Z770,Z770⟩,⟨(R u30 Z1521 30),Z6042,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2560,Z7171,Z2560,Z2560⟩,Z3433⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3764,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R u91 Z980 91),Z5154,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1895 101),(R Z6461 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2873,(R Z7426 u104 104),Z2873,Z2873⟩⟩,⟨⟨(R Z507 u66 66),Z4160,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u8 Z1209 8),Z5409,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2254 108),(R Z6924 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R Z3100 u116 116),Z7681,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z680,Z4428,Z680,Z680⟩,⟨(R u91 Z1393 91),Z5755,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2404,(R Z7058 u98 98),Z2404,Z2404⟩,Z3291⟩,⟨⟨(R u8 Z791 8),Z4684,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u91 Z1584 91),Z6082,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2649 52),(R Z7207 u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3540⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3837,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5187,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z6560 u98 98),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u121 Z2931 121),(R Z7463 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4228,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1238,Z5469,Z1238,Z1238⟩,⟨(R u108 Z2270 108),Z6950,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u30 Z3178 30),(R Z7773 u104 104),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z704,Z4492,Z704,Z704⟩,⟨(R u91 Z1426 91),Z5788,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2444,(R Z7085 u98 98),Z2444,Z2444⟩,Z3309⟩,⟨⟨(R Z824 u72 72),Z4953,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1642,Z6134,Z1642,Z1642⟩,⟨(R u52 Z2665 52),Z7262,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3689,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z904,Z5074,Z904,Z904⟩,⟨Z1736,Z6222,Z1736,Z1736⟩,⟨Z2778,Z7317,Z2778,Z2778⟩⟩,⟨⟨(R u8 (R Z379 u4 4) 8),Z3891,(R u8 (R Z379 u4 4) 8),(R u8 (R Z379 u4 4) 8)⟩,⟨Z1134,Z5294,Z1134,Z1134⟩,⟨(R u121 Z2106 121),Z6662,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2953 57),Z7536,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4316,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u30 Z1318 30),Z5599,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2332,Z7003,Z2332,Z2332⟩,(R u119 Z3239 119)⟩,⟨⟨Z752,Z4572,Z752,Z752⟩,⟨(R u30 Z1509 30),Z5863,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R Z2485 u104 104),Z7139,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3380⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3746,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z933 u66 66),Z5109,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u37 Z1873 37),Z6340,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u119 Z2842 119),Z7383,(R u119 Z2842 119),(R u119 Z2842 119)⟩⟩,⟨⟨Z480,Z4112,Z480,Z480⟩,⟨(R u85 Z1186 85),Z5379,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2170,Z6903,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7652 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4380,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1380 91),Z5716,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2376,Z7039,Z2376,Z2376⟩,Z3274⟩,⟨⟨Z774,Z4636,Z774,Z774⟩,⟨Z1553,Z6054,Z1553,Z1553⟩,⟨(R (R Z2588 u98 98) u116 116),(R Z7180 u104 104),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3441⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3805,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u52 Z1002 52),Z5162,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 Z1907 37),Z6469,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u52 Z2877 52),Z7433,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z512,Z4176,Z512,Z512⟩,⟨(R u8 Z1215 8),Z5432,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u108 Z2258 108),Z6931,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3132 121),(R Z7740 u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z684,Z4444,Z684,Z684⟩,⟨(R u27 Z1397 27),Z5770,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2427,Z7065,Z2427,Z2427⟩,Z3295⟩,⟨⟨Z796,Z4700,Z796,Z796⟩,⟨(R u91 Z1591 91),Z6100,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2653 52),(R Z7228 u98 98),(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3854,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1107,Z5201,Z1107,Z1107⟩,⟨(R u37 Z1962 37),Z6578,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2935 121),Z7476,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z566,Z4252,Z566,Z566⟩,⟨(R Z1248 u72 72),Z5490,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2274 108),Z6956,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3195,Z7786,Z3195,Z3195⟩⟩,⟨⟨Z712,Z4508,Z712,Z712⟩,⟨(R u91 Z1430 91),Z5814,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2451,Z7090,Z2451,Z2451⟩,Z3313⟩,⟨⟨(R Z828 u72 72),Z4988,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1652,(R Z6140 u104 104),Z1652,Z1652⟩,⟨(R u52 Z2673 52),(R Z7271 u104 104),(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3694,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z908,Z5082,Z908,Z908⟩,⟨Z1787,(R Z6261 u104 104),Z1787,Z1787⟩,⟨Z2792,Z7337,Z2792,Z2792⟩⟩,⟨⟨(R u1 Z415 1),Z4064,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1148,Z5300,Z1148,Z1148⟩,⟨Z2126,Z6886,Z2126,Z2126⟩,⟨(R u121 Z2973 121),(R Z7545 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z4332,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1347,Z5618,Z1347,Z1347⟩,⟨Z2350,(R Z7010 u104 104),Z2350,Z2350⟩,(R u119 Z3257 119)⟩,⟨⟨Z757,Z4588,Z757,Z757⟩,⟨(R u30 Z1513 30),(R Z5922 u104 104),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u121 Z2529 121),(R Z7146 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3752,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z941 27),Z5116,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1880 37),(R Z6370 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u119 (R Z2855 u117 117) 119),Z7402,(R u119 (R Z2855 u117 117) 119),(R u119 (R Z2855 u117 117) 119)⟩⟩,⟨⟨Z485,Z4128,Z485,Z485⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5388,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R Z2194 u44 44),Z6911,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7661 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z672,Z4396,Z672,Z672⟩,⟨(R u91 Z1384 91),Z5736,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2380,(R Z7045 u104 104),Z2380,Z2380⟩,Z3278⟩,⟨⟨(R u8 Z779 8),Z4652,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u27 Z1560 27),(R Z6064 u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z7192 u98 98),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3447⟩⟩,⟨⟨⟨Z272,Z3813,Z272,Z272⟩,⟨(R u68 Z1029 68),Z5174,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 Z1911 37),Z6473,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u119 Z2889 119),(R Z7448 u98 98),(R u119 Z2889 119),(R u119 Z2889 119)⟩⟩,⟨⟨(R u27 Z531 27),Z4192,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u8 Z1221 8),Z5441,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u108 Z2262 108),Z6937,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3150 121),(R (R Z7747 u98 98) u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u30 Z688 30),Z4460,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u27 Z1402 27),Z5776,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2432,(R Z7072 u98 98),Z2432,Z2432⟩,Z3300⟩,⟨⟨Z807,Z4716,Z807,Z807⟩,⟨Z1606,Z6112,Z1606,Z1606⟩,⟨(R u52 Z2657 52),Z7233,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3572⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3861,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1111,Z5207,Z1111,Z1111⟩,⟨(R u101 Z1995 101),Z6592,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2940 121),(R Z7502 u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4268,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R Z1252 u72 72),Z5497,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z2285 37),(R Z6974 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3205,(R Z7805 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R Z721 u94 94),Z4524,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1473 u21 21),Z5840,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R Z2460 u44 44),(R Z7110 u104 104),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3317⟩,⟨⟨(R u1 Z840 1),Z5020,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R Z1656 u94 94),Z6160,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2753,Z7291,Z2753,Z2753⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3639,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5046,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6186,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2766,Z7301,Z2766,Z2766⟩⟩,⟨⟨(R u8 Z362 8),Z3875,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u85 Z1122 85),Z5256,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u119 (R u101 Z2000 101) 119),(R Z6612 u104 104),(R u119 (R u101 Z2000 101) 119),(R u119 (R u101 Z2000 101) 119)⟩,⟨Z2946,Z7511,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z596 68),Z4288,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5515,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2311 101),(R Z6992 u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3210 u94 94),Z7836,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z728,Z4544,Z728,Z728⟩,⟨(R u30 Z1502 30),Z5849,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u108 Z2467 108),(R Z7128 u98 98),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z918,Z5087,Z918,Z918⟩,⟨Z1817,Z6316,Z1817,Z1817⟩,⟨(R Z2801 u117 117),(R Z7361 u98 98),(R Z2801 u117 117),(R Z2801 u117 117)⟩⟩,⟨⟨Z455,Z4084,Z455,Z455⟩,⟨(R u85 Z1177 85),Z5321,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2141 u44 44),(R Z6893 u104 104),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2978 121),Z7565,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z644,Z4352,Z644,Z644⟩,⟨(R Z1358 u94 94),Z5639,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2362,Z7024,Z2362,Z2362⟩,Z3267⟩,⟨⟨Z765,Z4608,Z765,Z765⟩,⟨(R u30 Z1518 30),Z6034,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u52 Z2554 52),Z7160,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3760,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u91 Z971 91),Z5146,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1890 101),(R Z6456 u98 98),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u52 Z2870 52),Z7410,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z501,Z4148,Z501,Z501⟩,⟨(R u8 Z1204 8),Z5404,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u108 Z2251 108),Z6918,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u108 Z3090 108),Z7675,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u30 Z677 30),Z4416,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1390 91),Z5748,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2392,Z7053,Z2392,Z2392⟩,Z3283⟩,⟨⟨(R u8 Z786 8),Z4672,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u27 Z1571 27),(R Z6072 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u119 Z2639 119),Z7199,(R u119 Z2639 119),(R u119 Z2639 119)⟩,Z3495⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3830,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u85 Z1073 85),Z5181,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1939 101),(R (R Z6540 u98 98) u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2918 57),Z7458,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4212,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1232,Z5462,Z1232,Z1232⟩,⟨(R u108 Z2267 108),Z6945,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u30 Z3173 30),(R Z7767 u98 98),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z699,Z4480,Z699,Z699⟩,⟨(R u91 Z1423 91),Z5784,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2438,Z7079,Z2438,Z2438⟩,Z3306⟩,⟨⟨Z816,Z4910,Z816,Z816⟩,⟨Z1631,Z6123,Z1631,Z1631⟩,⟨(R u52 Z2662 52),(R Z7254 u98 98),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z896,Z5057,Z896,Z896⟩,⟨Z1733,Z6210,Z1733,Z1733⟩,⟨Z2775,(R Z7310 u98 98),Z2775,Z2775⟩⟩,⟨⟨(R u8 Z369 8),Z3883,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u85 Z1128 85),Z5270,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u8 Z2031 8),(R Z6625 u104 104),(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨(R u57 Z2950 57),(R Z7528 u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z603,Z4304,Z603,Z603⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5587,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2320 101),(R Z6998 u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3233 u55 55)⟩,⟨⟨Z739,Z4560,Z739,Z739⟩,⟨(R u30 Z1506 30),Z5854,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u108 Z2474 108),(R Z7134 u98 98),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3375⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3742,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z927,Z5092,Z927,Z927⟩,⟨(R u52 Z1824 52),Z6325,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u119 Z2837 119),(R Z7372 u104 104),(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩,⟨⟨Z472,Z4100,Z472,Z472⟩,⟨Z1182,Z5376,Z1182,Z1182⟩,⟨(R u108 Z2156 108),Z6900,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2982 121),(R Z7647 u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z660,Z4368,Z660,Z660⟩,⟨(R u27 Z1377 27),Z5674,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2371,Z7035,Z2371,Z2371⟩,Z3271⟩,⟨⟨Z771,Z4624,Z771,Z771⟩,⟨(R u30 Z1524 30),Z6044,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2566,Z7173,Z2566,Z2566⟩,Z3434⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3783,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨Z985,Z5155,Z985,Z985⟩,⟨(R u101 Z1898 101),(R Z6462 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2874,Z7428,Z2874,Z2874⟩⟩,⟨⟨(R Z509 u66 66),Z4164,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u8 Z1211 8),Z5412,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u108 Z2255 108),Z6926,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3105,Z7686,Z3105,Z3105⟩⟩,⟨⟨(R u30 Z681 30),Z4432,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨Z1394,Z5757,Z1394,Z1394⟩,⟨Z2406,Z7059,Z2406,Z2406⟩,Z3292⟩,⟨⟨(R u8 Z792 8),Z4688,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u91 Z1585 91),Z6084,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2650 52),Z7209,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3545⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3839,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5188,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨Z1958,(R Z6569 u104 104),Z1958,Z1958⟩,⟨(R u121 Z2932 121),(R Z7465 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4232,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1240,Z5472,Z1240,Z1240⟩,⟨(R u108 Z2271 108),(R Z6951 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3186,(R Z7775 u104 104),Z3186,Z3186⟩⟩,⟨⟨Z706,Z4496,Z706,Z706⟩,⟨(R u91 Z1427 91),Z5796,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2445,Z7086,Z2445,Z2445⟩,Z3310⟩,⟨⟨(R Z825 u72 72),Z4954,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1649,(R Z6137 u104 104),Z1649,Z1649⟩,⟨(R u52 Z2666 52),(R Z7266 u104 104),(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3690,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,Z5078,Z905,Z905⟩,⟨Z1737,Z6224,Z1737,Z1737⟩,⟨Z2779,(R Z7333 u98 98),Z2779,Z2779⟩⟩,⟨⟨Z406,Z4052,Z406,Z406⟩,⟨Z1137,Z5295,Z1137,Z1137⟩,⟨Z2112,Z6706,Z2112,Z2112⟩,⟨(R u57 Z2954 57),(R Z7540 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u108 Z607 108),Z4320,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u30 Z1319 30),Z5610,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2341,Z7004,Z2341,Z2341⟩,(R u119 Z3245 119)⟩,⟨⟨Z753,Z4576,Z753,Z753⟩,⟨(R u30 Z1510 30),Z5869,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u57 Z2490 57),Z7140,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3747,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z934 u66 66),Z5112,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u37 Z1876 37),Z6353,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u119 Z2850 119),Z7396,(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨Z481,Z4116,Z481,Z481⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5381,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z2181,Z6905,Z2181,Z2181⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7654,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4384,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1381 91),Z5732,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2377,Z7041,Z2377,Z2377⟩,Z3275⟩,⟨⟨Z775,Z4640,Z775,Z775⟩,⟨(R u27 Z1554 27),Z6055,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2590 u98 98) u116 116),Z7182,(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,Z3443⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3809,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u68 Z1018 68),Z5163,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1908 37),Z6470,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u52 Z2878 52),(R Z7444 u98 98),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u27 Z518 27),Z4180,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u8 Z1217 8),Z5437,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u108 Z2259 108),Z6932,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3137 121),(R (R Z7742 u98 98) u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u30 Z685 30),Z4448,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u27 Z1398 27),Z5773,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2429,Z7067,Z2429,Z2429⟩,Z3297⟩,⟨⟨(R u8 Z797 8),Z4704,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u91 Z1592 91),Z6102,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2654 52),Z7229,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3858,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1108,Z5202,Z1108,Z1108⟩,⟨(R u37 Z1969 37),Z6580,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2936 121),Z7478,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z577,Z4256,Z577,Z577⟩,⟨Z1249,Z5494,Z1249,Z1249⟩,⟨(R u108 Z2275 108),Z6958,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3196,Z7788,Z3196,Z3196⟩⟩,⟨⟨Z715,Z4512,Z715,Z715⟩,⟨Z1447,Z5820,Z1447,Z1447⟩,⟨Z2455,Z7092,Z2455,Z2455⟩,Z3314⟩,⟨⟨(R Z829 u72 72),Z5003,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1653 u94 94),Z6146,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u37 Z2706 37),Z7278,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3708,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z909,Z5083,Z909,Z909⟩,⟨Z1788,Z6301,Z1788,Z1788⟩,⟨Z2794,Z7340,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z434 65),Z4068,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1170 u21 21) u55 55),Z5302,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z2134,Z6887,Z2134,Z2134⟩,⟨(R u121 Z2974 121),Z7552,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z618,Z4336,Z618,Z618⟩,⟨(R Z1354 u94 94),Z5619,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2351,(R Z7011 u104 104),Z2351,Z2351⟩,Z3260⟩,⟨⟨Z758,Z4592,Z758,Z758⟩,⟨(R u30 Z1514 30),Z6029,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R Z2537 u117 117),(R Z7147 u104 104),(R Z2537 u117 117),(R Z2537 u117 117)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z945 27),Z5127,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1881 37),(R Z6371 u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u119 (R Z2856 u117 117) 119),(R Z7403 u104 104),(R u119 (R Z2856 u117 117) 119),(R u119 (R Z2856 u117 117) 119)⟩⟩,⟨⟨Z488,Z4132,Z488,Z488⟩,⟨(R u119 Z1193 119),Z5390,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u108 Z2201 108),Z6912,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7662 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z673,Z4400,Z673,Z673⟩,⟨(R u91 Z1385 91),Z5737,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2381,Z7047,Z2381,Z2381⟩,Z3279⟩,⟨⟨Z781,Z4656,Z781,Z781⟩,⟨(R u27 Z1564 27),Z6066,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2594,Z7193,Z2594,Z2594⟩,Z3449⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z3814,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u68 Z1032 68),Z5175,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u37 Z1912 37),Z6474,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u119 Z2894 119),(R Z7450 u98 98),(R u119 Z2894 119),(R u119 Z2894 119)⟩⟩,⟨⟨(R u91 Z541 91),Z4196,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1223,Z5443,Z1223,Z1223⟩,⟨(R u108 Z2263 108),(R Z6938 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R Z3155 u117 117),(R Z7756 u98 98),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z689,Z4464,Z689,Z689⟩,⟨(R u27 Z1403 27),Z5778,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2433,Z7073,Z2433,Z2433⟩,Z3301⟩,⟨⟨Z809,Z4720,Z809,Z809⟩,⟨(R u30 Z1620 30),Z6113,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u52 Z2658 52),Z7235,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3574⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3863,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u30 Z1112 30),Z5216,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u119 (R u101 Z1996 101) 119),(R Z6605 u104 104),(R u119 (R u101 Z1996 101) 119),(R u119 (R u101 Z1996 101) 119)⟩,⟨(R u121 Z2941 121),(R Z7504 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4272,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R Z1253 u72 72),Z5504,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u37 Z2291 37),Z6976,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3206 u94 94),(R Z7807 u104 104),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R Z722 u94 94),Z4528,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u85 Z1487 85),Z5841,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2461 u44 44),Z7112,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3321⟩,⟨⟨(R Z852 u21 21),Z5032,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1657,Z6166,Z1657,Z1657⟩,⟨Z2758,Z7293,Z2758,Z2758⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5052,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6194 u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2768,Z7304,Z2768,Z2768⟩⟩,⟨⟨(R u8 Z363 8),Z3880,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u85 Z1124 85),Z5262,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u8 Z2020 8),(R Z6617 u104 104),(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨(R u57 Z2947 57),(R (R Z7523 u98 98) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 Z598 108),Z4292,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5550,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2313 101),(R (R Z6993 u98 98) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3211,Z7847,Z3211,Z3211⟩⟩,⟨⟨Z733,Z4548,Z733,Z733⟩,⟨(R u30 Z1503 30),Z5851,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u108 Z2468 108),(R (R Z7129 u98 98) u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z920,Z5089,Z920,Z920⟩,⟨Z1818,(R Z6317 u104 104),Z1818,Z1818⟩,⟨(R Z2802 u117 117),(R Z7362 u104 104),(R Z2802 u117 117),(R Z2802 u117 117)⟩⟩,⟨⟨Z459,Z4088,Z459,Z459⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5367,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u108 Z2144 108),Z6895,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2979 121),(R Z7643 u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z647,Z4356,Z647,Z647⟩,⟨(R u27 Z1363 27),Z5641,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2365,Z7026,Z2365,Z2365⟩,Z3268⟩,⟨⟨Z766,Z4612,Z766,Z766⟩,⟨(R u30 Z1519 30),Z6038,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u52 Z2555 52),Z7162,(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3418⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3762,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u91 Z977 91),Z5151,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1891 101),Z6457,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u52 Z2871 52),(R Z7424 u98 98),(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z504,Z4152,Z504,Z504⟩,⟨Z1206,Z5405,Z1206,Z1206⟩,⟨(R u108 Z2252 108),Z6920,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u108 Z3094 108),Z7677,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z678,Z4420,Z678,Z678⟩,⟨(R u91 Z1391 91),Z5749,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2401,Z7054,Z2401,Z2401⟩,Z3284⟩,⟨⟨Z787,Z4676,Z787,Z787⟩,⟨(R u27 Z1572 27),Z6078,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2644 u116 116),Z7203,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3496⟩⟩,⟨⟨⟨Z300,Z3833,Z300,Z300⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5183,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u101 Z1940 101),(R Z6548 u98 98),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2929 57),Z7460,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4216,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1234,Z5463,Z1234,Z1234⟩,⟨(R u108 Z2268 108),Z6947,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u30 Z3174 30),(R Z7770 u104 104),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z701,Z4484,Z701,Z701⟩,⟨(R u91 Z1424 91),Z5785,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2439,Z7081,Z2439,Z2439⟩,Z3307⟩,⟨⟨Z819,Z4926,Z819,Z819⟩,⟨Z1640,Z6124,Z1640,Z1640⟩,⟨(R u52 Z2663 52),(R Z7256 u98 98),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z5067,Z898,Z898⟩,⟨Z1734,Z6212,Z1734,Z1734⟩,⟨Z2776,(R Z7312 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u8 Z373 8),Z3885,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u85 Z1131 85),Z5276,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2032,(R Z6626 u104 104),Z2032,Z2032⟩,⟨(R u57 Z2951 57),(R Z7530 u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u108 Z604 108),Z4308,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5589,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2322 101),(R Z7000 u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3234⟩,⟨⟨Z747,Z4564,Z747,Z747⟩,⟨(R u30 Z1507 30),Z5857,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2477,(R Z7136 u98 98),Z2477,Z2477⟩,Z3376⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3743,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z930 u66 66),Z5098,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u52 Z1830 52),Z6328,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u119 Z2839 119),(R Z7374 u104 104),(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨Z475,Z4104,Z475,Z475⟩,⟨(R u119 Z1183 119),Z5377,(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨Z2162,Z6901,Z2162,Z2162⟩,⟨Z2998,(R Z7649 u98 98),Z2998,Z2998⟩⟩,⟨⟨(R Z665 u69 69),Z4372,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1378 91),Z5685,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2374,Z7037,Z2374,Z2374⟩,Z3272⟩,⟨⟨Z772,Z4628,Z772,Z772⟩,⟨(R u30 Z1525 30),Z6046,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2574,Z7176,Z2574,Z2574⟩,Z3437⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3794,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨Z989,Z5156,Z989,Z989⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),(R Z6463 u104 104),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,⟨Z2875,Z7429,Z2875,Z2875⟩⟩,⟨⟨(R Z510 u66 66),Z4168,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1212,Z5413,Z1212,Z1212⟩,⟨(R u108 Z2256 108),Z6927,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3106 57),(R (R Z7733 u98 98) u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z682,Z4436,Z682,Z682⟩,⟨(R u27 Z1395 27),Z5760,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2414,(R Z7060 u104 104),Z2414,Z2414⟩,Z3293⟩,⟨⟨(R u8 Z794 8),Z4692,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u91 Z1586 91),Z6090,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2651 52),Z7210,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3546⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3840,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1095,Z5189,Z1095,Z1095⟩,⟨(R u37 Z1959 37),(R Z6570 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2933 121),(R Z7467 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z560,Z4244,Z560,Z560⟩,⟨Z1242,Z5478,Z1242,Z1242⟩,⟨(R u108 Z2272 108),Z6953,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3187,Z7782,Z3187,Z3187⟩⟩,⟨⟨Z708,Z4500,Z708,Z708⟩,⟨(R u91 Z1428 91),Z5799,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2449,(R Z7087 u104 104),Z2449,Z2449⟩,Z3311⟩,⟨⟨Z826,Z4964,Z826,Z826⟩,⟨Z1650,(R Z6138 u104 104),Z1650,Z1650⟩,⟨(R u52 Z2667 52),(R Z7267 u104 104),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3691,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z906,Z5079,Z906,Z906⟩,⟨Z1765,Z6245,Z1765,Z1765⟩,⟨Z2790,Z7334,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z408 1),Z4056,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1140,Z5296,Z1140,Z1140⟩,⟨Z2117,Z6884,Z2117,Z2117⟩,⟨(R u57 Z2955 57),(R Z7541 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z608 68),Z4324,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u30 Z1324 30),Z5611,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2342,Z7006,Z2342,Z2342⟩,(R u119 Z3246 119)⟩,⟨⟨Z754,Z4580,Z754,Z754⟩,⟨(R u30 Z1511 30),Z5870,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u121 Z2516 121),Z7142,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3749,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z935 u66 66),Z5113,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u37 Z1878 37),Z6354,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u119 (R Z2853 u117 117) 119),Z7399,(R u119 (R Z2853 u117 117) 119),(R u119 (R Z2853 u117 117) 119)⟩⟩,⟨⟨Z482,Z4120,Z482,Z482⟩,⟨(R u85 Z1188 85),Z5383,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2188,(R Z6907 u98 98),Z2188,Z2188⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7657,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4388,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1382 91),Z5734,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2378,(R Z7043 u98 98),Z2378,Z2378⟩,Z3276⟩,⟨⟨Z776,Z4644,Z776,Z776⟩,⟨(R u27 Z1558 27),Z6056,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2591 u98 98) u116 116),Z7188,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,Z3445⟩⟩,⟨⟨⟨Z247,Z3810,Z247,Z247⟩,⟨(R u68 Z1021 68),Z5168,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 Z1909 37),Z6471,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2879,(R (R Z7445 u98 98) u104 104),Z2879,Z2879⟩⟩,⟨⟨(R u27 Z522 27),Z4184,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u8 Z1218 8),Z5439,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2260 108),Z6934,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3138 121),(R (R Z7743 u98 98) u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z686,Z4452,Z686,Z686⟩,⟨(R u27 Z1400 27),Z5774,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2430,Z7068,Z2430,Z2430⟩,Z3298⟩,⟨⟨Z804,Z4708,Z804,Z804⟩,⟨(R u91 Z1596 91),Z6109,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2655 52),(R Z7230 u104 104),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3569⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3859,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u30 Z1109 30),Z5203,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u37 Z1971 37),Z6584,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2937 121),Z7482,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4260,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R Z1250 u72 72),Z5495,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2276,(R Z6972 u98 98),Z2276,Z2276⟩,⟨Z3198,Z7795,Z3198,Z3198⟩⟩,⟨⟨(R Z718 u94 94),Z4516,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u30 Z1450 30),Z5837,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2457 u44 44),(R Z7108 u98 98),(R Z2457 u44 44),(R Z2457 u44 44)⟩,Z3315⟩,⟨⟨Z830,Z5010,Z830,Z830⟩,⟨(R Z1654 u94 94),Z6148,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u37 Z2708 37),Z7282,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3713,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z910,Z5084,Z910,Z910⟩,⟨Z1811,Z6302,Z1811,Z1811⟩,⟨Z2795,Z7342,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z437 65),Z4072,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1173 u55 55),Z5304,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2135,Z6889,Z2135,Z2135⟩,⟨(R u121 Z2975 121),Z7554,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z640,Z4340,Z640,Z640⟩,⟨(R Z1355 u94 94),Z5623,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2353,(R Z7013 u104 104),Z2353,Z2353⟩,Z3264⟩,⟨⟨Z759,Z4596,Z759,Z759⟩,⟨(R u30 Z1515 30),Z6030,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2541,(R Z7149 u104 104),Z2541,Z2541⟩,Z3394⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3757,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u27 Z954 27),Z5128,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1885 37),Z6380,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u119 Z2857 119),Z7405,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨Z491,Z4136,Z491,Z491⟩,⟨(R u119 Z1194 119),Z5399,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u108 Z2203 108),Z6914,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7664 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u30 Z674 30),Z4404,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1387 91),Z5739,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2382,Z7048,Z2382,Z2382⟩,Z3280⟩,⟨⟨(R u8 Z782 8),Z4660,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u27 Z1565 27),(R Z6069 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2597 52),(R Z7194 u104 104),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3464⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z3816,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R Z1037 u116 116),Z5176,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1913 37),Z6482,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2900,(R Z7453 u104 104),Z2900,Z2900⟩⟩,⟨⟨(R u91 Z544 91),Z4200,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1228,Z5452,Z1228,Z1228⟩,⟨(R u108 Z2264 108),Z6940,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3158,(R Z7758 u98 98),Z3158,Z3158⟩⟩,⟨⟨(R u30 Z690 30),Z4468,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u27 Z1404 27),Z5780,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2434,(R Z7074 u104 104),Z2434,Z2434⟩,Z3303⟩,⟨⟨Z810,Z4724,Z810,Z810⟩,⟨(R u30 Z1621 30),Z6114,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R u52 Z2659 52),Z7237,(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3575⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3864,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u30 Z1113 30),Z5233,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u101 Z1997 101),(R Z6606 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2943 121),Z7506,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4276,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1254,Z5506,Z1254,Z1254⟩,⟨(R u101 Z2304 101),Z6977,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3207 u94 94),(R Z7809 u104 104),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R Z723 u94 94),Z4532,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u85 Z1493 85),Z5842,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u108 Z2462 108),Z7113,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3326⟩,⟨⟨(R u65 Z859 65),Z5036,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1658 u94 94),Z6168,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2760,Z7295,Z2760,Z2760⟩,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36157 ok36157)
